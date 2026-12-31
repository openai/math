module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Thin.Yard
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Thin.Grid
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Samples.Pack

/-!
# Drafts

Start with the blank: placement of independent templates on
reserve. To draft: add mesh (woven sum-records). Decoupling
rule when the auxiliary records are present at matching distance:
blank with the sprigs already held in reserve.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

variable {lens : Unit} [Observer lens]

namespace Thin
open PF Desk NumberField Filter
open scoped Topology
open Real (log)

set_option autoImplicit false

namespace Yard

variable [VerticalSystem] {V : Venue} {I J L X : Type} {r : I → Request}
  [Fintype I] [Fintype J] [Finite L] [Nonempty L] [Finite X]
variable (D : Yard V r J L) (x : Signals r X)


/-- Station tendrils pulled onto reel. -/
def spool (D : Yard V r J L) (X : Type) (j : J) (i : I) :
    Tendrils (r i) (Reel J L X) :=
  fun k => (D.job j).y i k ∘ Prod.fst

def pin (j : J) (i : I) (t : ℝ) : Pad V (Reel J L X) :=
  record (V.ap.site (t • (r i).v)) (info (weave (x i) (strip j) (D.spool X j i)))

def mesh (c : J → ℝ) (t : ℝ) : Pad V (Reel J L X) :=
  plates c fun j => ⨆ i, D.pin x j i t

def board (σ : Scale) (d : ℝ) : Pad V (Reel J L X) :=
  (D.A σ d).pull Prod.fst

def stamp (σ : Scale) := press V L (X := X) (D.sites σ)
def stampPad (σ : Scale) := printPads (V := V) (X := X) L (D.sites σ)

lemma stamp_pack (σ) (a : Pad V X) :
    (D.stampPad σ a).pack = D.stamp σ a.pack := print_pack ..


lemma pin_split (j i t) :
    ((x i).aux V t).pull (strip j) ⊔ D.pin x j i t =
      ((x i).aux V t).pull (strip j) ⊔ (D.sprig j i t).pull Prod.fst := by
  rw [pin,Signal.aux,sprig, pull_record,pull_record, ← record_sup, ← record_sup,
    Code.pull_info,Code.pull_info]
  refine congrArg _ ((weave_eq (x i) (strip j) _).trans (congrArg (_ ⊔ ·) (congrArg info ?_)))
  exact (spiral_comp ..).symm

lemma mesh_split (σ t) :
    D.stampPad σ (x.aux V t) ⊔ D.mesh x (D.sites σ) t =
      D.stampPad σ (x.aux V t) ⊔
        (plates (D.sites σ) fun j => ⨆ i, D.sprig j i t).pull Prod.fst := by
  simp only [stampPad,printPads,mesh,Signals.aux,pull_plates,plates_sup,Pad.pull_iSup,
    join_iSup,pin_split]

lemma board_split (σ d t) :
    D.board σ d ⊔ (D.stampPad σ (x.aux V t) ⊔ D.mesh x (D.sites σ) t) =
      (D.shoot σ d t).pull Prod.fst ⊔ D.stampPad σ (x.aux V t) := by
  rw [D.mesh_split,shoot,board,Pad.pull_sup]
  ac_rfl


def lay (σ : Scale) (a : Pad V L) (P : V.B.Pack X) : V.B.Pack (Reel J L X) :=
  (a.pull Prod.fst).pack * D.stamp σ P

abbrev blank (σ d) := D.lay (X := X) σ (D.A σ d)

def draft (σ d) (P : V.B.Pack X) (t) :=
  D.blank σ d P * (D.mesh x (D.sites σ) t).pack

abbrev swap (σ d t) (P : V.B.Pack X) :=
  D.draft x σ d (P * (x.border V t).pack) t

lemma blank_le (σ d P t) : D.blank σ d P ≤ D.draft x σ d P t :=
  Pad.mul_pack _ _

lemma lay_sample (σ a) (P : V.B.Pack X) (p i) :
    (D.lay σ a P p i).price = (a.pack p i).price + Fintype.card J * (P p i).price :=
  press_sample ..

lemma lay_price (σ) {a} {P : V.B.Pack X} (ha : Pad.OK a) (hp : V.M.Regular P) :
    V.B.price (D.lay σ a P) = V.B.price a.pack + Fintype.card J * V.B.price P :=
  press_price _ ha hp

lemma stamp_mul (σ) (P Q : V.B.Pack X) :
    D.stamp σ (P*Q) = D.stamp σ P * D.stamp σ Q := press_mul ..

lemma draft_mul (σ d) (P Q : V.B.Pack X) (t) :
    D.draft x σ d (P*Q) t = D.draft x σ d P t * D.stamp σ Q := by
  unfold draft blank lay
  rw [D.stamp_mul]
  ac_rfl


lemma decouple (σ d P t) :
    D.draft x σ d (P * (x.aux V t).pack) t =
      D.lay σ (D.shoot σ d t) (P * (x.aux V t).pack) := by
  have h := congrArg Pad.pack (D.board_split x σ d t)
  simp only [board,Pad.pack_sup,D.stamp_pack] at h
  unfold draft blank lay
  rw [D.stamp_mul, mul_left_comm _ (D.stamp σ P),mul_assoc, mul_assoc _ (D.stamp σ _),h]
  rw [mul_left_comm]

lemma decouple_ext (σ d P t) :
    D.swap x σ d t P * D.stamp σ (x.aux V t).pack =
      D.lay σ (D.shoot σ d t) (P * extensions V.B V.ap x t) := by
  rw [swap,← D.draft_mul,D.decouple,mul_assoc,x.pack_ext]

lemma shut (σ d P) (h : P * (x.aux V 0).pack = P) :
    D.draft x σ d P 0 = D.blank σ d P := by
  rw [← h, D.decouple, D.shoot_zero]

omit [Fintype I] in
lemma sealed {a : Pad V X} (P) (ha : x.aux V 0 ≤ a) :
    P * a.pack * (x.aux V 0).pack = P * a.pack := by
  rw [mul_assoc, ← Pad.pack_sup, sup_eq_left.mpr ha]

lemma swap_zero (σ d P) :
    D.swap x σ d 0 P = D.blank σ d (P * (x.border V 0).pack) :=
  D.shut x σ d _ (sealed x _ (x.aux_zero _))


lemma draft_mono (σ d) {P Q} (h : P ≤ Q) (t) :
    D.draft x σ d P t ≤ D.draft x σ d Q t :=
  pack_mul_mono (pack_mul_mono le_rfl (press_mono L _ h)) le_rfl

lemma draft_shift (σ d) {P Q : V.B.Pack X} {c : ℝ} (h : P ≤ V.B.shift Q c) (t) :
    D.draft x σ d P t ≤ V.B.shift (D.draft x σ d Q t) (Fintype.card J*c : ℝ) := by
  unfold draft blank lay
  rw [← Samples.shift_mul, ← Samples.mul_shift]
  exact pack_mul_mono (pack_mul_mono le_rfl (press_shift L _ h)) le_rfl

lemma swap_shift (σ d t) {P Q : V.B.Pack X} {c : ℝ} (h : P ≤ V.B.shift Q c) :
    D.swap x σ d t P ≤ V.B.shift (D.swap x σ d t Q) (Fintype.card J*c : ℝ) :=
  D.draft_shift x σ d (by rw [← Samples.shift_mul]; exact pack_mul_mono h le_rfl) t

lemma pins_straight (j) : Straight (fun t => ⨆ i, D.pin x j i t) :=
  .iSup fun _ => .dot _ _ _

lemma draft_reg (σ) {d P} (hd : d ≤ 0) (hp : V.M.Regular P) {t} (ht : 0 ≤ t) :
    V.M.Regular (D.draft x σ d P t) :=
  (((D.sound.ok σ d hd).regular.pull Prod.fst).mul (press_reg L _ hp)).mul
    (plates_ok (D.pins_straight x) _ ht)


lemma swap_reg (σ) {d P} (hd : d ≤ 0) {t} (ht : 0 ≤ t) (hp : V.M.Regular P) :
    V.M.Regular (D.swap x σ d t P) :=
  D.draft_reg x σ hd (hp.mul (x.border_straight.ok ht)) ht

lemma draft_bow {σ₁ σ₂ σ : Scale} {w : ℝ} (e : σ = (1-w) • σ₁ + w • σ₂)
    {d d₁ d₂} (ea : Pad.Arc w (D.A σ d) (D.A σ₁ d₁) (D.A σ₂ d₂))
    {P P₁ P₂} (ep : Bow V w P P₁ P₂)
    {t₁ t₂ t} (h₁ : 0 ≤ t₁) (h₂ : 0 ≤ t₂) (et : t = (1-w)*t₁+w*t₂) :
    Bow V w (D.draft x σ d P t) (D.draft x σ₁ d₁ P₁ t₁) (D.draft x σ₂ d₂ P₂ t₂) := by
  have es : D.sites σ = (1-w) • D.sites σ₁ + w • D.sites σ₂ :=
    by rw [e,D.sites_add,D.sites_smul,D.sites_smul]
  exact ((ea.bow.pull Prod.fst).mul (press_bow L es ep)).mul
    (plates_arc (D.pins_straight x) h₁ h₂ et es)

lemma draft_move (σ d P) {w t₁ t₂ t} (h₁ : 0 ≤ t₁) (h₂ : 0 ≤ t₂)
    (et : t = (1-w)*t₁+w*t₂) :
    Bow V w (D.draft x σ d P t) (D.draft x σ d P t₁) (D.draft x σ d P t₂) :=
  D.draft_bow x (by rw [← add_smul]; simp) (Pad.arc_const _ _) (.const _) h₁ h₂ et


lemma swap_arc {σ₁ σ₂ σ : Scale} {w : ℝ} (e : σ = (1-w) • σ₁ + w • σ₂)
    {P : ℝ → V.B.Pack X} (hp : V.M.Dil P)
    {t₁ t₂ t} (h₁ : 0 ≤ t₁) (h₂ : 0 ≤ t₂) (et : t = (1-w)*t₁+w*t₂) :
    Bow V w (D.swap x σ 0 t (P t))
      (D.swap x σ₁ 0 t₁ (P t₁)) (D.swap x σ₂ 0 t₂ (P t₂)) :=
  D.draft_bow x e (by rw [e]; exact D.sound.shape.arc _ _ _)
    (Bow.dil (hp.mul x.border_straight.dil) h₁ h₂ et) h₁ h₂ et

lemma swap_control (σ) {t} (ht : 0 ≤ t) {w d d₁ d₂} (e : d = (1-w)*d₁+w*d₂)
    {P P₁ P₂} (ep : Bow V w P P₁ P₂) :
    Bow V w (D.swap x σ d t P) (D.swap x σ d₁ t P₁) (D.swap x σ d₂ t P₂) :=
  D.draft_bow x (by rw [← add_smul]; simp) (by rw [e]; exact D.sound.arc _ _ _ _)
    (ep.mul (.const _)) ht ht (by ring)


lemma swap_dil (σ) {P} (hp : V.M.Dil P) {t} (ht : 0 ≤ t) :
    V.M.Dil (fun b => D.swap x (b • σ) 0 (b*t) (P (b*t))) := by
  unfold swap draft blank lay mesh stamp
  simp only [D.sites_smul]
  exact (((D.sound.shape.dil σ).pull Prod.fst).mul
    (press_dil L (D.sites σ) ((hp.mul x.border_straight.dil).reparam ht))).mul
    (plates_dil (D.pins_straight x) _ ht)

lemma swap_sparse (P : ℝ → V.B.Pack X) : Sparse (fun σ t => D.swap x σ 0 t (P t)) :=
  (D.sound.sparse.and D.sites_sparse).mono fun _ h σ δ k => by
    dsimp only [swap,draft,blank,lay,stamp]; rw [h.1 k, h.2 k]

lemma swap_compare (σ) {E} (he : E.Nonempty)
    {R} {γ : Nat.Primes → ℝ} (hg : ∀ p ∈ E, 0 ≤ γ p) (hr : ∑ p ∈ E, γ p = R)
    {P} {Q : ℝ → V.B.Pack X} {c f}
    (ha : V.M.Compare E (fun d => (D.A σ d).pack) (D.A σ 0).pack c)
    (hp : V.M.Compare E P (V.B.mix fun p => Q (γ p)) f) :
    V.M.Compare E (fun d => D.swap x σ d (R/E.card) (P d))
      (V.B.mix fun p => D.swap x σ 0 (γ p) (Q (γ p))) (c+Fintype.card J*f) := by
  have hb := hp.mul ((x.border_straight (V := V) R).compare _ _ he hg hr)

  have k := ((ha.pull Prod.fst).mul (press_compare L (D.sites σ) hb)).mul
    (plates_compare (D.pins_straight x) (D.sites σ) he hg hr)
  refine k.mono .rfl (fun p _ => le_of_eq ?_) (by simp)
  rw [Samples.mix]
  unfold swap draft blank lay stamp
  simp only [Pi.mul_apply]
  exact congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl (press_congr L p _ (by rfl))) rfl

end Yard

end Thin

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
