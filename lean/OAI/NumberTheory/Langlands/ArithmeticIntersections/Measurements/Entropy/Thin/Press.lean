module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Table
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Pi
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.MarketPrices
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Samples.Pack

/-!
# Printing templates

The press copies a pack independently at sites c.
It builds the independent alphabet through medley,
and respects vertical movement via arc laws.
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

variable [VerticalSystem] {V : Venue} {J L X : Type} [Fintype J] [Finite L] [Finite X]

/-- Lay out different labels' packs at specified vertical centers. -/
def scroll (V : Venue) (c : J → ℝ) (x : J → V.B.Pack L) : V.B.Pack L :=
  ∏ j, V.B.vert (c j) (x j)

variable (V)

lemma scroll_mul (c : J → ℝ) (x y : J → V.B.Pack L) :
    scroll V c (fun j => x j * y j) = scroll V c x * scroll V c y := by
  simp [scroll, Finset.prod_mul_distrib]

variable {V}

lemma scroll_reg (c : J → ℝ) {x : J → V.B.Pack L} (h : ∀ j, V.M.Regular (x j)) :
    V.M.Regular (scroll V c x) :=
  .prod _ (fun j _ => (h j).vert _)

lemma scroll_dil (c : J → ℝ) {x : J → ℝ → V.B.Pack L} (h : ∀ j, V.M.Dil (x j)) :
    V.M.Dil (fun t => scroll V (t • c) (fun j => x j t)) :=
  .prod _ (fun j _ => (h j).vert (c j))


lemma scroll_bow {t} {u v w : J → ℝ} (e : w = (1-t) • u + t • v)
    {m a b : J → V.B.Pack L} (h : ∀ j, Bow V t (m j) (a j) (b j)) :
    Bow V t (scroll V w m) (scroll V u a) (scroll V v b) :=
  Bow.prod _ fun j _ => (h j).vert (congrFun e j)

lemma scroll_compare {E} (c : J → ℝ)
    {x : J → ℝ → V.B.Pack L} {y : J → V.B.Pack L} {d}
    (h : ∀ j, V.M.Compare E (x j) (y j) d) :
    V.M.Compare E (fun δ => scroll V c (fun j => x j δ))
      (scroll V c y) (Fintype.card J * d) := by
  simpa [scroll] using Market.Compare.prod Finset.univ (fun j _ => (h j).vert (c j))

lemma scroll_shift {c : J → ℝ} {x y : J → V.B.Pack L} {d : ℝ}
    (h : ∀ j, x j ≤ V.B.shift (y j) d) :
    scroll V c x ≤ V.B.shift (scroll V c y) (Fintype.card J * d : ℝ) := by
  classical
  have k (s : Finset J) :
      ∏ j ∈ s, V.B.vert (c j) (x j) ≤
        V.B.shift (∏ j ∈ s, V.B.vert (c j) (y j)) (s.card*d : ℝ) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      simpa [hj,add_mul,Samples.vert_shift,Samples.mul_shift,Samples.shift_mul,
        Samples.shift_shift,add_comm] using pack_mul_mono (V.B.vert_mono (c j) (h j)) ih
  exact k _


lemma scroll_congr (p : Nat.Primes) (c : J → ℝ) {x y : J → V.B.Pack L}
    (h : ∀ j, x j p = y j p) :
    scroll V c x p = scroll V c y p := by
  funext i; simp [scroll, Finset.prod_apply, Samples.vert, h]

/-- Vertical array of pads. -/
def plates (c : J → ℝ) (a : J → Pad V L) : Pad V L :=
  ⨆ j, (a j).vert (c j)

lemma plates_pack (c : J → ℝ) (a : J → Pad V L) :
    (plates c a).pack = scroll V c (fun j => (a j).pack) :=
  Pad.pack_iSup _

omit [Fintype J] in
lemma plates_sup (c : J → ℝ) (a b : J → Pad V L) :
    plates c a ⊔ plates c b = plates c (fun j => a j ⊔ b j) := by
  simp [plates,join_iSup]

lemma pull_plates (c : J → ℝ) (a : J → Pad V L) (f : X → L) :
    (plates c a).pull f = plates c (fun j => (a j).pull f) := by
  simp [plates, Pad.pull_iSup, Pad.vert_pull]

/-- Alphabet of reserve with J independent templates. -/
abbrev Reel (J L X : Type) := L × (J → X)

def strip (j : J) (a : Reel J L X) : X := a.2 j

def press (V : Venue) (L : Type) [Finite L] (c : J → ℝ) (x : V.B.Pack X) :
    V.B.Pack (Reel J L X) :=
  scroll V c (fun j => V.B.pull (strip j) x)

/-- Pad print. -/
def printPads (L : Type) [Finite L] (c : J → ℝ) (a : Pad V X) :
    Pad V (Reel J L X) := plates c fun j => a.pull (strip j)


variable (L)

lemma print_pack (c : J → ℝ) (a : Pad V X) :
    (printPads L c a).pack = press V L c a.pack :=
  plates_pack ..

variable (V)

lemma press_mul (c : J → ℝ) (x y : V.B.Pack X) :
    press V L c (x*y) = press V L c x * press V L c y := by
  simp [press, scroll_mul]

variable {V}

lemma press_reg (c : J → ℝ) {x : V.B.Pack X} (h : V.M.Regular x) :
    V.M.Regular (press V L c x) :=
  scroll_reg _ (fun _ => h.pull _)

lemma press_dil (c : J → ℝ) {x : ℝ → V.B.Pack X} (h : V.M.Dil x) :
    V.M.Dil (fun t => press V L (t • c) (x t)) :=
  scroll_dil c (fun _ => h.pull _)

lemma press_bow {t} {u v w : J → ℝ} (e : w = (1-t) • u + t • v)
    {m a b : V.B.Pack X} (h : Bow V t m a b) :
    Bow V t (press V L w m) (press V L u a) (press V L v b) :=
  scroll_bow e (fun _ => h.pull _)

lemma press_compare {E} (c : J → ℝ) {x : ℝ → V.B.Pack X} {y d}
    (h : V.M.Compare E x y d) :
    V.M.Compare E (fun δ => press V L c (x δ))
      (press V L c y) (Fintype.card J * d) :=
  scroll_compare c (fun _ => h.pull _)


lemma press_congr (p : Nat.Primes) (c : J → ℝ) {x y : V.B.Pack X} (h : x p = y p) :
    press V L c x p = press V L c y p :=
  scroll_congr p c (fun _ => funext (fun i => by simp [Samples.pull,h]))

lemma press_shift (c : J → ℝ) {x y : V.B.Pack X} {d : ℝ} (h : x ≤ V.B.shift y d) :
    press V L c x ≤ V.B.shift (press V L c y) (Fintype.card J*d : ℝ) :=
  scroll_shift (fun j => by simpa using V.B.pull_mono (strip (L := L) j) h)

lemma press_mono (c : J → ℝ) {x y : V.B.Pack X} (h : x ≤ y) :
    press V L c x ≤ press V L c y := by
  simpa using press_shift L c (x := x) (y := y) (d := 0) (by simpa)

private def medley (V : Venue) (c : J → ℝ) (x : V.B.Pack X) : V.B.Pack (J → X) :=
  ∏ j, V.B.pull (fun w => w j) (V.B.vert (c j) x)

private lemma press_eq (V : Venue) (c : J → ℝ) (x : V.B.Pack X) :
    press V L c x = V.B.pull Prod.snd (medley V c x) := by
  let f : V.B.Pack (J → X) →* V.B.Pack (Reel J L X) :=
    ⟨⟨_,V.B.pull_one Prod.snd⟩,V.B.pull_mul _⟩
  change _ = f _
  rw [medley,map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Samples.vert_pull]
  exact funext fun _ => funext fun _ => Probe.pull_comp Prod.snd (fun w : J → X => w j) _


variable {L}

private lemma medley_sample (V : Venue) (c : J → ℝ) (x : V.B.Pack X) (p i) :
    (medley V c x p i).price = (∑ _ : J, (x p i).price) := by
  simp only [medley,Finset.prod_apply, Samples.pull]
  rw [Probe.price_pi]
  simp [Samples.vert]

lemma press_sample (V : Venue) (c : J → ℝ) (a : V.B.Pack L) (x : V.B.Pack X) (p i) :
    ((V.B.pull Prod.fst a * press V L c x : V.B.Pack _) p i).price =
      (a p i).price + Fintype.card J * (x p i).price := by
  rw [press_eq, ← EReal.nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const, ← medley_sample V c]
  exact Probe.price_prod ..

lemma press_price (c : J → ℝ) {a : V.B.Pack L} {x : V.B.Pack X}
    (ha : V.M.Regular a) (hx : V.M.Regular x) :
    V.B.price (V.B.pull Prod.fst a * press V L c x) =
      V.B.price a + Fintype.card J * V.B.price x := by
  have hm : V.M.Regular (medley V c x) := .prod _ fun _ _ => (hx.vert _).pull _
  rw [press_eq,ha.price_prod hm,
    Market.Regular.price_sum _ (fun _ _ => hx) (medley_sample V c x)]
  simp [EReal.nsmul_eq_mul]


section Wire

variable {a : J → ℝ → Pad V L} (h : ∀ j, Straight (a j))
include h

lemma plates_dil (c : J → ℝ) {t} (ht : 0 ≤ t) :
    V.M.Dil (fun r => (plates (r • c) (fun j => a j (r*t))).pack) := by
  simp only [plates_pack]
  exact scroll_dil c fun j => (h j).dil.reparam ht

lemma plates_ok (c : J → ℝ) {t} (ht : 0 ≤ t) :
    (plates c (fun j => a j t)).OK :=
  Pad.OK.iSup fun j => ((h j).ok ht).vert _

lemma plates_arc {t x y z} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : z = (1-t)*x+t*y)
    {u v w : J → ℝ} (e : w = (1-t) • u + t • v) :
    Bow V t (plates w (fun j => a j z)).pack (plates u (fun j => a j x)).pack
      (plates v (fun j => a j y)).pack := by
  unfold plates
  rw [Pad.pack_iSup,Pad.pack_iSup,Pad.pack_iSup]
  exact .prod _ fun j _ => ((h j).arc hx hy hz).vert (congrFun e j)

lemma plates_compare (c : J → ℝ) {R} {E : Finset Nat.Primes} (he : E.Nonempty)
    {γ : Nat.Primes → ℝ} (hg : ∀ p ∈ E, 0 ≤ γ p) (hr : ∑ p ∈ E, γ p = R) :
    V.M.Compare E (fun _ => (plates c (fun j => a j (R/E.card))).pack)
      (V.B.mix fun p => (plates c (fun j => a j (γ p))).pack) 0 := by
  simp only [plates_pack]
  exact (scroll_compare c fun j => (h j R).compare _ _ he hg hr).mono .rfl
    (fun p _ => by rw [Samples.mix]; exact le_of_eq (scroll_congr p c (fun _ => by rfl))) (by simp)

end Wire



end Thin

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
