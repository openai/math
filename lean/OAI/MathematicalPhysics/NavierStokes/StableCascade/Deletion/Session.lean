module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.SimultaneousObservation.Statement
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Cartridge
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.DeletionVoyage
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Challenge
import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscCol
import OAI.Analysis.AsymptoticField.Integral
import OAI.Analysis.AsymptoticField.Sequence


open OAI.Analysis AsymptoticField.AnalyticDisc
open AsymptoticField.SeparatedParameters
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.Deletion
open AsymptoticField HarmonicTransfer ChronologicalExpansion SensingAperture Set Function
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale] [Params]
variable {α : Type} {α₀ : RepresentativeSequence Type} [Model α α₀] {S : Set α}

/-! ## Charges and hyper-prefixes -/

namespace Cloud

variable {X : α → Flame} {A : ℝ}

lemma price (h : Cloud X S A) {a} (ha : a ∈ S) :
    Price 1 (X a) A :=
  fun u hu => (dm_one _).le.trans (h.jet ha u (tight_subset_buffer hu)).norm

lemma smoke (h : Cloud X S A) : Smoke X S where
  gas _ ha :=
    ⟨⟨(h.reg ha).fst, _, fun u hu => (h.jet ha u hu).fst⟩,
      ⟨(h.reg ha).snd, _, fun u hu => (h.jet ha u hu).snd⟩⟩
  bound := ⟨_, fun _ => h.price⟩
  ni := h.ni

lemma comp {β : Type} {β₀ : RepresentativeSequence Type} [Model β β₀] {f : β → α} {T : Set β}
    (h : Cloud X S A) (hf : NearlyInternalOn f T) (hm : MapsTo f T S) :
    Cloud (fun b => X (f b)) T A :=
  ⟨fun _ hb => h.reg (hm hb), fun _ hb => h.jet (hm hb),
    h.ni.comp ((addCoord hf).prod NearlyInternalOn.id.snd) (fun _ hp => ⟨hm hp.1, hp.2⟩)⟩

lemma mono (h : Cloud X S A) {B : ℝ} (hab : A ≤ B) : Cloud X S B :=
  ⟨h.reg, fun _ ha u hu => (h.jet ha u hu).mono hab, h.ni⟩

end Cloud

variable {n : StepCount} {Y : α → 𝓡 → Flame} {A : ℝ}

/-- Running sums over a step index set also form a cloud. -/
lemma Cloud.scans (h : Cloud (uncurry Y) (S ×ˢ n.idx) A) :
    Cloud (fun p => scan (Y p.1) p.2) (S ×ˢ n.times) (‖n.n‖ * A) := by
  have g (a) (ga : a ∈ S) (m) (gm : m ∈ n.times) :=
    regularOn_cjet_isum (f := fun u k => Y a k u) (U := ChronologicalExpansion.buffer)
      ⟨pitch_mem, fun _ _ hx hv _ => pitch_buffer _ hx _ hv _⟩
      (h.ni.comp
        (((NearlyInternalOn.const a).prod NearlyInternalOn.id.snd).prod NearlyInternalOn.id.fst)
        (fun _ hp => ⟨⟨ga, n.init' gm hp.2⟩, hp.1⟩))
      (fun k hk => h.reg (a := (a, k)) ⟨ga, n.init' gm hk⟩)
      (fun k hk => h.jet (a := (a, k)) ⟨ga, n.init' gm hk⟩)
  constructor
  · exact fun _ hp => (g _ hp.1 _ hp.2).1
  · rintro ⟨a, m⟩ ⟨ga, gm⟩ u hu
    refine ((g a ga m gm).2 u hu).mono ?_
    rw [isize_zero gm.1 gm.2.1]
    exact mul_le_mul_of_nonneg_right (AsymptoticField.norm_mono gm.2.1 gm.2.2)
      ((norm_nonneg _).trans (h.jet (a := (a, 0)) ⟨ga, n.zero_idx⟩ u hu).norm)
  · exact n.ni_total (S := (S ×ˢ n.times) ×ˢ ChronologicalExpansion.buffer)
      (f := fun p k => Y p.1.1 k p.2)
      (h.ni.comp ((NearlyInternalOn.id.fst.fst.fst.prod NearlyInternalOn.id.snd).prod
        NearlyInternalOn.id.fst.snd)
        (fun _ hp => ⟨⟨hp.1.1.1, hp.2⟩, hp.1.2⟩))
      NearlyInternalOn.id.fst.snd (fun _ hp => hp.1.2)

lemma Cloud.slice {β : Type} {β₀ : RepresentativeSequence Type} [Model β β₀] {T : Set β}
    {X : α × β → Flame} (h : Cloud X (S ×ˢ T) A) {b} (hb : b ∈ T) :
    Cloud (fun a => X (a, b)) S A :=
  h.comp (.prod .id (.const b)) (fun _ ha => ⟨ha, hb⟩)

lemma Cloud.scan_succ (h : Cloud (uncurry Y) (S ×ˢ n.idx) A)
    {a} (ha : a ∈ S) {k} (hk : k ∈ n.idx) :
    EqOn (scan (Y a) (k + 1)) (scan (Y a) k + Y a k) ChronologicalExpansion.buffer := by
  intro u hu
  exact n.total_step (f := fun j => Y a j u)
    (h.ni.comp (((NearlyInternalOn.const a).prod .id).prod (NearlyInternalOn.const u))
      (fun _ hr => ⟨⟨ha, hr⟩, hu⟩)) hk

end StableCascade.Deletion

namespace StableCascade.Deletion
open AsymptoticField Set Function
open scoped FastCol

section Print
variable [Scale] (C : SimultaneousObservation.Params)

/-! ## Enumerate columns -/

/-- Col count of columns (positive hyperinteger). -/
def count : 𝓡 := DCol.lift fun i => (C.cols i : ℝ)

lemma represents_count : Represents (fun i => (C.cols i : ℝ)) (count C) :=
  DCol.represents_lift C.cols_pg

lemma count_int : RepInt (fun i => (C.cols i : ℤ)) (count C) := by
  simpa [RepInt] using represents_count C

def columnCount : StepCount :=
  ⟨count C, (count_int C).mem, (RepInt.one.le_iff (count_int C)).mpr
    (holds_of_all fun i => by have := NeZero.ne (C.cols i); change 1 ≤ (_ : ℤ); omega)⟩

def idx (i) (n : ℤ) : C.ColIx i :=
  if h : n.toNat < C.cols i then ⟨n.toNat, h⟩ else 0

/-- Column addressed by a hyperinteger, relevant on `[0,count)` only. -/
def key (k : 𝓡) : Ultra C.ColIx :=
  Ultra.mk fun i => idx C i ⌊reprSeq k i + 1 / 2⌋

lemma key_represents {k I} (h : RepInt I k) : Represents (fun i => idx C i (I i)) (key C k) :=
  Ultra.mk_eq_mk.mpr (((h.eq_iff (repInt_round (represents_reprSeq k) h.mem)).mp rfl).mono
    (fun _ => congrArg _))

lemma key_ni : NearlyInternalOn (key C) (columnCount C).idx :=
  niOn_irange_iff.mpr ⟨_, fun _ _ _ => key_represents C⟩

lemma idx_sum {E : Type} [AddCommMonoid E] {i} (f : C.ColIx i → E) :
    ∑ j ∈ Finset.Icc 0 ((C.cols i : ℤ) - 1), f (idx C i j) = ∑ j, f j := by
  refine Finset.sum_bij' (fun j _ => idx C i j) (fun j _ => j.val)
    (fun _ _ => Finset.mem_univ _) (fun j _ => Finset.mem_Icc.mpr (by omega))
    (fun j hj => ?_) (fun j _ => ?_) (fun _ _ => rfl)
  · obtain ⟨_, _⟩ := Finset.mem_Icc.mp hj
    rw [idx, dite_eq_left (by omega)]
    exact Int.toNat_of_nonneg ‹_›
  · simp [idx]

variable {C}
variable {Z : Type} {Z₀ : RepresentativeSequence Type} [Model Z Z₀] {S : Set Z}

section
variable {E : Type} {E₀ : RepresentativeSequence Type}
  [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]

/-- Total over the column index set, on nearly internal summands. -/
def total (f : Ultra C.ColIx → E) :=
  StepCount.total (fun k => f (key C k)) (columnCount C)

lemma ni_total [ModelVectorSpace E E₀] {f : Z → Ultra C.ColIx → E}
    (h : NearlyInternalOn (uncurry f) (S ×ˢ univ)) : NearlyInternalOn (fun z => total (f z)) S :=
  NearlyInternalOn.isum (h.comp (NearlyInternalOn.id.fst.prod
    ((key_ni C).comp NearlyInternalOn.id.snd (fun _ hp => hp.2)))
    (fun _ hp => ⟨hp.1, trivial⟩))

lemma total_add [ModelVectorSpace E E₀] {f g : Ultra C.ColIx → E}
    (hf : NearlyInternal f) (hg : NearlyInternal g) :
    total (f + g) = total f + total g :=
  isum_add (hf.after (key_ni C)) (hg.after (key_ni C))

variable [∀ i, SeminormedAddCommGroup (E₀ i)] [∀ i, NormedSpace ℝ (E₀ i)] [ModelNorm E E₀]

lemma represents_total {f : Ultra C.ColIx → E} {f₀ : ∀ i, C.ColIx i → E₀ i}
    (h : ∀ ⦃j j₀⦄, Represents j₀ j → Represents (fun i => f₀ i (j₀ i)) (f j)) :
    Represents (fun i => ∑ j, f₀ i j) (total f) := by
  have g : RepOnInt (fun i n => f₀ i (idx C i n)) (f ∘ key C) (columnCount C).idx :=
    fun _ _ _ hk => h (key_represents C hk)
  have hL : RepInt 0 (cceil 0) := (cceil_eq_self (zero_mem _)).symm ▸ RepInt.zero
  have hU := (count_int C).sub RepInt.one
  simp_rw [← idx_sum C]
  exact g.isum hL ((cfloor_eq_self hU.mem).symm ▸ hU)

end

/-! ## Sign in one cell and two-component matrix product -/

/-- Column colour in a signing (`true` = +, `false` = −). -/
def Pigment (s : C.Sign) (j : Ultra C.ColIx) (b : Bool) :=
  Ev i, reprSeq s i (reprSeq j i) = b

open Classical in
def sign (s : C.Sign) (j : Ultra C.ColIx) : 𝓡 :=
  if Pigment s j true then 1 else -1

lemma pigments (s : C.Sign) (j : Ultra C.ColIx) :
    Pigment s j true ∧ sign s j = 1 ∨ Pigment s j false ∧ sign s j = -1 := by
  unfold sign
  split
  · exact .inl ⟨‹_›, rfl⟩
  · rename_i h
    unfold Pigment at h
    exact .inr ⟨(holds_not.mpr h).mono (fun _ => Bool.eq_false_iff.mpr), rfl⟩

lemma sign_represents (s : C.Sign) {j : Ultra C.ColIx} {j₀} (hj : Represents j₀ j) :
    Represents (fun i => SimultaneousObservation.Params.sign (reprSeq s i (j₀ i))) (sign s j) := by
  have e := Ultra.ev_eq hj (represents_reprSeq j)
  rcases pigments s j with ⟨b, g⟩ | ⟨b, g⟩
  · rw [g]; exact Represents.one.congr ((e.and b).mono fun i ⟨he, hb⟩ => by rw [he, hb]; rfl)
  · rw [g]; exact Represents.one.neg.congr ((e.and b).mono fun i ⟨he, hb⟩ => by rw [he, hb]; rfl)

lemma ni_sign (s : C.Sign) : NearlyInternal (sign s) :=
  ⟨fun i j => SimultaneousObservation.Params.sign (reprSeq s i j), fun _ _ _ => sign_represents s⟩

lemma eval_matrix (s : C.Sign) (A B : C.Mat) (i : Ultra C.Row) :
    (cget (C.matSign A s) i, cget (C.matSign B s) i) =
    total (fun j => sign s j • (C.entry A i j, C.entry B i j)) := by
  have ha := represents_reprSeq A
  have hb := represents_reprSeq B
  have hs := represents_reprSeq s
  have hi := represents_reprSeq i
  refine (((C.represents_matSign ha hs).cget hi).prod ((C.represents_matSign hb hs).cget hi)).eq ?_
  have g := represents_total (f₀ := fun n j => SimultaneousObservation.Params.sign (reprSeq s n j) •
    (reprSeq A n (reprSeq i n) j, reprSeq B n (reprSeq i n) j)) (fun _ _ hj =>
    (sign_represents s hj).smul (((ha.cget hi).cget hj).prod ((hb.cget hi).cget hj)))
  exact g.congr (holds_of_all fun _ => Prod.ext (Prod.fst_sum ..) (Prod.snd_sum ..))

lemma total_first {f g : Ultra C.ColIx → 𝓡 × 𝓡} (hf : NearlyInternal f) (hg : NearlyInternal g)
    (h : ∀ j, (f j).1 = (g j).1) : (total f).1 = (total g).1 :=
  (isum_linear (hf.after (key_ni C)) (LinearMap.fst ..)).symm.trans
    ((isum_congr (fun _ _ => h _)).trans (isum_linear (hg.after (key_ni C)) (LinearMap.fst ..)))

/-! ## Printing with two flat ink choices -/

/-- Flat positive and negative per-column signals at an experiment. -/
abbrev Ink (C : SimultaneousObservation.Params) := Bool → Ultra C.Row → Ultra C.ColIx → 𝓡 × 𝓡

/-- Symmetric change width. -/
def swing (p : Ink C) i j := (2 : 𝓡)⁻¹ • (p true i j - p false i j)

/-- Offset contribution of the column. -/
def wash (p : Ink C) i j := (2 : 𝓡)⁻¹ • (p true i j + p false i j)

/-- The matrix really records both flat-colour readings at this shot. -/
structure Impression (r : C.Ref Z) (z : Z) (p : Ink C) : Prop where
  wash_ni : ∀ i, NearlyInternal (wash p i)
  signal : ∀ i j, (C.entry r.K i j, C.entry (r.dotK z) i j) = swing p i j
  smear : ∀ i, (cget r.mean i, cget (r.dotMean z) i) = total (wash p i)

/-- Signed matrix-vector product plus offset, as read in one row
(nominal and first variation). -/
def image (r : C.Ref Z) (z : Z) (s : C.Sign) i :=
  (cget (C.matSign r.K s + r.mean) i, cget (C.matSign (r.dotK z) s + r.dotMean z) i)

omit [Model Z Z₀] in
lemma Impression.image_eq {r : C.Ref Z} {z : Z} {p : Ink C} (h : Impression r z p)
    (s : C.Sign) (i : Ultra C.Row) {f : Ultra C.ColIx → 𝓡 × 𝓡}
    (hf : ∀ j b, Pigment s j b → f j = p b i j) :
    image r z s i = total f := by
  have n : NearlyInternal (fun j => (C.entry r.K i j, C.entry (r.dotK z) i j)) :=
    (ColArray.ni _).prod (ColArray.ni _)
  rw [image, cget_add, cget_add, ← Prod.mk_add_mk, eval_matrix, h.smear]
  rw [← total_add ((ni_sign s).smul n) (h.wash_ni i)]
  congr 1; funext j
  simp only [Pi.add_apply, h.signal, swing, wash]
  rcases pigments s j with ⟨b, g⟩ | ⟨b, g⟩ <;> rw [g, hf _ _ b] <;> module

/-! ## Constructing the reference -/

private lemma develop {ι E : RepresentativeSequence Type}
    [∀ i, Fintype (ι i)] [∀ i, Nonempty (ι i)]
    [∀ i, SeminormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    {f : Z → Ultra ι → DCol E} (hf : NearlyInternalOn (uncurry f) (S ×ˢ univ)) :
    ∃ a : Z → ColArray ι E, NearlyInternalOn a S ∧ ∀ z ∈ S, ∀ j, cget (a z) j = f z j :=
  ⟨_, ColArray.niOn_ofFn hf, fun z hz => congrFun (ColArray.cget_ofFn
    (hf.comp ((NearlyInternalOn.const z).prod .id) (fun _ hj => ⟨hz, hj⟩)))⟩

private lemma photo {f : (Z × Ultra C.Row) × Ultra C.ColIx → 𝓡}
    (hf : NearlyInternalOn f ((S ×ˢ univ) ×ˢ univ)) :
    ∃ a : Z → C.Mat, NearlyInternalOn a S ∧ ∀ z ∈ S, ∀ i j, C.entry (a z) i j = f ((z, i), j) := by
  obtain ⟨b, nb, hb⟩ := develop (f := curry f) hf
  obtain ⟨a, na, ha⟩ := develop (f := curry b) nb
  refine ⟨_, na, fun z hz i j => ?_⟩
  rw [SimultaneousObservation.Params.entry, ha z hz]
  exact hb (z, i) ⟨hz, trivial⟩ j

/-- Transcribe ink into a regular probe array `C.Ref`: column signals
determine the matrix, wash totals the offset. Both are nearly internal
in the probe `z`; the nominal part is independent of `z`, so take one
nominal matrix/offset. -/
lemma print {p : Z → Ink C}
    (hn : ∀ b, NearlyInternalOn (fun q => p q.1.1 b q.1.2 q.2) ((S ×ˢ univ) ×ˢ univ))
    (he : ∀ z ∈ S, ∀ w ∈ S, ∀ b i j, (p z b i j).1 = (p w b i j).1) :
    ∃ r : C.Ref Z, r.Regular S ∧ ∀ z ∈ S, Impression r z (p z) := by
  have nx : NearlyInternalOn (fun q => swing (p q.1.1) q.1.2 q.2) ((S ×ˢ univ) ×ˢ univ) :=
    (NearlyInternalOn.const _).smul ((hn true).sub (hn false))
  have ny : NearlyInternalOn (fun q => wash (p q.1.1) q.1.2 q.2) ((S ×ˢ univ) ×ˢ univ) :=
    (NearlyInternalOn.const _).smul ((hn true).add (hn false))
  have nz : NearlyInternalOn (uncurry (fun z i => total (wash (p z) i))) (S ×ˢ univ) := ni_total ny
  obtain ⟨K, _, hK⟩ := photo nx.fst
  obtain ⟨V, nV, hV⟩ := photo nx.snd
  obtain ⟨m, _, hm⟩ := develop (f := fun z i => (total (wash (p z) i)).1) nz.fst
  obtain ⟨n, nn, hn⟩ := develop (f := fun z i => (total (wash (p z) i)).2) nz.snd
  rcases S.eq_empty_or_nonempty with rfl | ⟨w, hw⟩
  · exact ⟨⟨0, V, 0, n⟩, ⟨nV, nn⟩, fun _ hz => hz.elim⟩
  refine ⟨⟨K w, V, m w, n⟩, ⟨nV, nn⟩, fun z hz => ?_⟩
  have nw z (hz : z ∈ S) i : NearlyInternal (wash (p z) i) :=
    ny.comp ((NearlyInternalOn.const (z, i)).prod .id) (fun _ hj => ⟨⟨hz, trivial⟩, hj⟩)
  refine ⟨nw z hz, fun i j => Prod.ext ((hK w hw i j).trans ?_) (hV z hz i j),
    fun i => Prod.ext ((hm w hw i).trans ?_) (hn z hz i)⟩
  · simp [swing, he w hw z hz]
  · exact total_first (nw w hw i) (nw z hz i) (fun j => by simp [wash, he w hw z hz])

end Print

open HarmonicTransfer TwoRegionControl ChronologicalExpansion SensingAperture
open scoped Matrix Matrix.Norms.Elementwise

/-! ## Printing by insertion -/

section Insert
variable [Scale] [Params]

variable {α : Type} {α₀ : RepresentativeSequence Type} [Model α α₀] {S : Set α}
variable {d e A B : ℝ} {C : SimultaneousObservation.Params}

lemma Receivers.ni_insert {r : α → Receiver} {X : α → 𝓡 → Flame}
    (hr : Receivers r d e A S) (hx : Smoke (uncurry X) (S ×ˢ times)) :
    NearlyInternalOn (fun i => (r i).insert (X i)) S :=
  NearlyInternalOn.intervalIntegral_const
    (((hr.comp NearlyInternalOn.id.fst (fun _ hp => hp.1)).play NearlyInternalOn.id.snd
    (fun _ hp => times_flight hp.2) hx).mono (prod_mono_right times_eq.subset))

variable {r s : Receiver} {X Y : 𝓡 → Flame}

namespace Receiver.OK

variable (hr : r.OK d e A)
include hr

lemma hasPlay (hx : Smoke X times) :
    HasCI tApproach tPack (fun t => r.play t (X t)) (r.insert X) :=
  ((hr.receivers.play .id times_flight hx).mono times_eq.subset).hasCI

lemma insert_add (hx : Smoke X times) (hy : Smoke Y times)
    {Z : 𝓡 → Flame} (he : ∀ t ∈ times, EqOn (Z t) (X t + Y t) tight) :
    r.insert Z = r.insert X + r.insert Y := by
  refine (((hr.hasPlay hx).add (hr.hasPlay hy)).congr ?_).eq
  rw [times_eq]; intro t ht; have hf := times_flight ht
  exact ((play_local (hr.lit hf) (he t ht)).trans
    ((hr.lens hf).play_add (hr.lit hf) (hx.gas ht) (hy.gas ht))).symm

lemma insert_sub (hx : Smoke X times) (hy : Smoke Y times) :
    r.insert (X - Y) = r.insert X - r.insert Y :=
  eq_sub_of_add_eq (hr.insert_add (hx.sub hy) hy (fun _ _ _ _ => (sub_add_cancel ..).symm)).symm

lemma play_smul (hx : Smoke X times) (a : 𝓡)
    (he : ∀ t ∈ times, EqOn (a • X t) (Y t) tight) :
    HasCI tApproach tPack (fun t => r.play t (Y t)) (a • r.insert X) := by
  refine ((hr.hasPlay hx).smul a).congr ?_
  rw [times_eq]; intro t ht; have hf := times_flight ht
  exact ((hr.lens hf).play_smul (hr.lit hf) (hx.gas ht) a).symm.trans
    (play_local (hr.lit hf) (he t ht))

lemma insert_smul (hx : Smoke X times) (a : 𝓡) :
    r.insert (a • X) = a • r.insert X :=
  (hr.play_smul (Y := a • X) hx a (fun _ _ _ _ => rfl)).eq

lemma insert_zero : r.insert 0 = 0 := by
  simpa using hr.insert_smul .zero 0

end Receiver.OK

lemma Receiver.Same.insert_eq (h : r.Same s) (hr : r.OK d e A) (hs : s.OK d e A)
    (hx : Smoke X times) (hy : Smoke Y times)
      (he : ∀ t ∈ times, ChronologicalExpansion.stem (X t) = ChronologicalExpansion.stem (Y t)) :
    (r.insert X).1 = (s.insert Y).1 := by
  refine ((hr.hasPlay hx).map (ContinuousLinearMap.fst ..)).equal
    ((hs.hasPlay hy).map (ContinuousLinearMap.fst ..)) ?_
  rw [times_eq]
  exact fun t ht => h.play hr hs (times_flight ht) (hx.gas ht) (hy.gas ht) (he t ht)

/-! ## Hyperfinite puff sums -/

/-- Interchange by telescoping. Prefixes form a single `Cloud`,
so insertion readings stay jointly nearly internal all the way across. -/
lemma insert_scan (hr : r.OK d e A) (n : StepCount)
    {F : 𝓡 → 𝓡 → Flame} (h : Cloud (uncurry F) (times ×ˢ n.idx) B) :
    r.insert (fun t => scan (F t) n) =
      StepCount.total (fun k => r.insert (fun t => F t k)) n := by
  have ni := hr.receivers.ni_insert (X := fun k t => scan (F t) k)
    (h.scans.smoke.comp (f := fun p : 𝓡 × 𝓡 => (p.2, p.1))
      (NearlyInternalOn.id.snd.prod NearlyInternalOn.id.fst) (fun _ hp => ⟨hp.2, hp.1⟩))
  have z : (fun t => scan (F t) 0) = 0 :=
    funext fun _ => funext fun _ => StepCount.total_zero _
  rw [n.total_diff ni (fun k hk => ?_) n.top, z, hr.insert_zero, sub_zero]
  exact (sub_eq_iff_eq_add').mpr
    (hr.insert_add (h.scans.slice (n.sub hk)).smoke (h.slice hk).smoke
      (fun _ ht => (h.scan_succ ht hk).mono tight_subset_buffer))

variable {v : Ultra C.ColIx → 𝓡 → Flame}

/-- Total of fields over all columns. -/
def bank (v : Ultra C.ColIx → 𝓡 → Flame) (t : 𝓡) : Flame :=
  fun u => total (fun j => v j t u)

lemma Cloud.keyed (h : Cloud (uncurry v) (univ ×ˢ times) B) :
    Cloud (uncurry fun t k => v (key C k) t) (times ×ˢ (columnCount C).idx) B :=
  h.comp (((key_ni C).comp NearlyInternalOn.id.snd (fun _ hp => hp.2)).prod NearlyInternalOn.id.fst)
    (fun _ hp => ⟨trivial, hp.1⟩)

lemma Cloud.all (h : Cloud (uncurry v) (univ ×ˢ times) B) :
    Cloud (bank v) times (‖count C‖ * B) :=
  h.keyed.scans.slice (columnCount C).top

lemma insert_bank (hr : r.OK d e A) (h : Cloud (uncurry v) (univ ×ˢ times) B) :
    r.insert (bank v) = total (fun j => r.insert (v j)) :=
  insert_scan hr _ h.keyed

lemma Cloud.smul (h : Cloud X times A) (c : 𝓡) :
    Cloud (c • X) times (‖c‖ * A) where
  reg _ ht := (RegularOn.const _).smul (h.reg ht)
  jet _ ht _ hu := (JetBound.const _).smul (h.jet ht _ hu)
  ni := (NearlyInternalOn.const _).smul h.ni

end Insert

/-! ## Recording sharp signals -/

section Session
variable [Scale] [Params]

variable {C : SimultaneousObservation.Params}
variable {Z : Type} {Z₀ : RepresentativeSequence Type} [Model Z Z₀] {S : Set Z}

abbrev mildness := SensingAperture.V (-0.2)

/-- One recording: the receiver and transmitter voyages
(`Receiver`, respectively `Ferry`), including initial waves. -/
structure Cast (C : SimultaneousObservation.Params) where
  rx : Ultra C.Row → Receiver
  tx : Ultra C.ColIx → Ferry

namespace Cast

/-- One record. -/
structure OK (d : Cast C) : Prop where
  rx : Receivers d.rx gauge mildness (Q 1) univ
  tx : Ferries d.tx gauge mildness (Q 1) univ

structure Same (d e : Cast C) : Prop where
  rx : ∀ i, (d.rx i).Same (e.rx i)
  tx : ∀ j, (d.tx j).Same (e.tx j)

/-- Family of records. One base. -/
structure Series (d : Z → Cast C) (S : Set Z) : Prop where
  rx : Receivers (fun q => (d q.1).rx q.2) gauge mildness (Q 1) (S ×ˢ univ)
  tx : Ferries (fun q => (d q.1).tx q.2) gauge mildness (Q 1) (S ×ˢ univ)
  same : ∀ z ∈ S, ∀ w ∈ S, (d z).Same (d w)

lemma Series.ok {d : Z → Cast C} (h : Series d S) {z} (hz : z ∈ S) : (d z).OK :=
  ⟨h.rx.comp ((NearlyInternalOn.const z).prod .id) (fun _ hi => ⟨hz, hi⟩),
    h.tx.comp ((NearlyInternalOn.const z).prod .id) (fun _ hi => ⟨hz, hi⟩)⟩

lemma OK.receiver {d : Cast C} (h : d.OK) i :
    (d.rx i).OK gauge mildness (Q 1) :=
  h.rx.ok (mem_univ _)

lemma OK.ferry {d : Cast C} (h : d.OK) j :
    (d.tx j).OK gauge mildness (Q 1) :=
  h.tx.ok (mem_univ _)

variable (d : Cast C) (c : Cues C) (l : Lease)

/-- Single-column emission normalized out of the scale `Λ`. -/
def puff i j t :=
  beta c l i j t ((d.tx j).wave t)

/-- Single-column response (signal by insertion into a receiver). -/
def mark i j :=
  (d.rx i).insert (d.puff c l i j)

/-- Wind from all columns at unit visibility. -/
def wind i :=
  Λ • bank (d.puff c l i)

end Cast

/-- Two-colour recording for the given probe (including both
nominal and variation readings). -/
def ink (c : Cues C) (l : Lease) (d : Bool → Cast C) : Ink C :=
  fun b => (d b).mark c l

/-- Family of leases sharing the base aperture chart and jointly NI clocks. -/
structure Sessions [FarApart] (l : Z → Lease) (S : Set Z) : Prop where
  valid : ∀ z ∈ S, (l z).Valid
  same : ∀ z ∈ S, ∀ w ∈ S, (l z).X = (l w).X
  clocks : NearlyInternalOn (fun q => (l q.1).clock q.2) (S ×ˢ times)

variable {c : Cues C} {l : Lease}

/-! ## One record and its printed marks -/

namespace Cast

variable {d : Cast C}

lemma ink_congr {m : Lease} (hx : l.X = m.X) (hk : EqOn l.clock m.clock times)
    (d : Bool → Cast C) : ink c l d = ink c m d := by
  funext b i j; apply intervalIntegral_congr; rw [times_eq]
  intro t ht
  dsimp only [puff]
  rw [beta_congr hx (hk ht)]

lemma OK.lantern (h : d.OK) :
    Lantern (fun q => (d.tx q.1).wave q.2) (univ ×ˢ times) :=
  (h.tx.comp NearlyInternalOn.id.fst (fun _ hp => hp.1)).wave NearlyInternalOn.id.snd
    (fun _ hp => times_flight hp.2)

variable [FarApart]
variable (hc : c.Caps) (hl : l.Valid)

include hc hl

lemma OK.cloud (h : d.OK) (i) :
    Cloud (uncurry (d.puff c l i)) (univ ×ˢ times) (SensingAperture.V 6) := by
  have s := beta_cloud hc hl
    (NearlyInternalOn.const i) NearlyInternalOn.id.fst NearlyInternalOn.id.snd
    (fun _ hp => hp.2) h.lantern
    (fun q hp => ((h.ferry q.1).price (times_flight hp.2)).reweight (Real.exp_pos _) _)
    (fun _ _ => hl) (fun _ _ => rfl)
    (hl.ni_clock.comp NearlyInternalOn.id.snd (fun _ hp => hp.2))
  exact s.mono (by trop [])

lemma OK.as_smoke (h : d.OK) (i j) : Smoke (d.puff c l i j) times :=
  (h.cloud hc hl i).smoke.comp (f := fun t => (j, t)) ((NearlyInternalOn.const j).prod .id)
    (fun _ ht => ⟨trivial, ht⟩)

lemma OK.wind (h : d.OK) (i) :
    Cloud (d.wind c l i) times (‖Λ‖ * (‖count C‖ * SensingAperture.V 6)) :=
  (h.cloud hc hl i).all.smul Λ

lemma Same.mark {m : Lease} (hm : m.Valid) (hx : l.X = m.X)
    {e : Cast C} (hs : d.Same e) (hd : d.OK) (he : e.OK) (i j) :
    (d.mark c l i j).1 = (e.mark c m i j).1 := by
  refine (hs.rx i).insert_eq (hd.receiver _) (he.receiver _)
    (hd.as_smoke hc hl i j) (he.as_smoke hc hm i j) (fun t ht => ?_)
  change emit c l i j t (stem _) = emit c m i j t (stem _)
  rw [emit_congr hx, (hs.tx j).wave (hd.ferry _) (he.ferry _) (times_flight ht)]

omit hl

lemma Series.ni {D : Z → Cast C} (h : Series D S) {m : Z → Lease} (hm : Sessions m S) :
    NearlyInternalOn (fun q => (D q.1.1).mark c (m q.1.1) q.1.2 q.2) ((S ×ˢ univ) ×ˢ univ) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
  · exact (NearlyInternalOn.const 0).congr fun _ hp => hp.1.1.elim
  unfold mark
  let K := (S ×ˢ (univ : Set (Ultra C.Row))) ×ˢ (univ : Set (Ultra C.ColIx))
  have hr := h.rx.comp (T := K) NearlyInternalOn.id.fst (fun _ hp => hp.1)
  have ht := h.tx.comp (T := K ×ˢ times)
    (NearlyInternalOn.id.fst.fst.fst.prod NearlyInternalOn.id.fst.snd)
    (fun _ hp => ⟨hp.1.1.1, hp.1.2⟩)
  have hx := ht.wave NearlyInternalOn.id.snd (fun _ hp => times_flight hp.2)
  obtain ⟨_, hp⟩ := hx.bound
  have s := beta_cloud hc (hm.valid z hz) (S := K ×ˢ times) (m := fun q => m q.1.1.1)
    NearlyInternalOn.id.fst.fst.snd NearlyInternalOn.id.fst.snd NearlyInternalOn.id.snd
    (fun _ hp => hp.2) hx hp (fun _ hp => hm.valid _ hp.1.1.1) (fun _ hp => hm.same _ hp.1.1.1 _ hz)
    (hm.clocks.comp (NearlyInternalOn.id.fst.fst.fst.prod NearlyInternalOn.id.snd)
      (fun _ hp => ⟨hp.1.1.1, hp.2⟩))
  have t : Smoke (uncurry (fun q => (D q.1.1).puff c (m q.1.1) q.1.2 q.2)) (K ×ˢ times) := by
    unfold puff uncurry
    exact s.smoke
  exact hr.ni_insert t

end Cast

section
variable [FarApart]

/-- Printing before choosing the signs. -/
lemma session (hc : c.Caps) {d : Z → Bool → Cast C} (h : ∀ b, Cast.Series (d · b) S)
    {m : Z → Lease} (hm : Sessions m S) :
    ∃ r : C.Ref Z, r.Regular S ∧ ∀ z ∈ S, Impression r z (ink c (m z) (d z)) := by
  refine print (fun b => ?_) (fun z hz w hw b => ?_)
  · unfold ink; exact (h b).ni hc hm
  · unfold ink
    exact ((h b).same z hz w hw).mark hc (hm.valid z hz) (hm.valid w hw)
      (hm.same z hz w hw) ((h b).ok hz) ((h b).ok hw)

end

/-! ## Emitting from the differential voyage -/

/-- Emitter of the half-difference signal. -/
def wickDiff (d : Bool → Cast C) (j) (t) :=
  (2 : 𝓡)⁻¹ • (((d true).tx j).wave t - ((d false).tx j).wave t)

def reel (d : Bool → Cast C) (γ : 𝓡) : Reel C where
  rx i := ((d true).rx i).wave
  ell i := ((d true).rx i).reader
  tx := wickDiff d
  γ := γ

/-- Integrated leg coefficients obey the aperture motion calculation. -/
def Ignition (c : Cues C) (l : Lease) (γ : 𝓡) (z : AsymptoticVector3) (f : Fuel) :=
  ∀ ⦃s t⦄, Step s t → ∀ b, s ∈ leg b → t ∈ leg b →
    Gas (drift c l z s t) ∧
    Price gauge ((f b).drift s t - drift c l z s t) (SensingAperture.V 100 * ‖t - s‖ ^ 2) ∧
    dm gauge ((f b).covar s t - (t - s) • noise c l γ z s) ≤ SensingAperture.V 100 * ‖t - s‖ ^ 2

/-- Aperture registration. -/
structure Tracking (c : Cues C) (l : Lease) (γ : 𝓡) (d : Cast C) : Prop where
  gamma : ‖γ‖ ≤ SensingAperture.V (-1.999)
  rx : ∀ i, Ignition c l γ (c.rx i) (d.rx i).fuel
  tx : ∀ j, Ignition c l γ (c.tx j) (d.tx j).fuel

/-- Pair of records on one probe. -/
structure Both (d : Bool → Cast C) : Prop where
  ok : ∀ b, (d b).OK
  rx : (d true).rx = (d false).rx
  fuel : ∀ j, ((d true).tx j).fuel = ((d false).tx j).fuel

def RxRank (c : Cues C) (d : Cast C) :=
  ∀ I, c.rx3 I → ∀ v, ‖v‖ ≤ Q 1 *
    ‖fun k => rxProbe (d.rx (I k)).wave (d.rx (I k)).reader v‖

def TxRank (c : Cues C) (d : Bool → Cast C) :=
  ∀ J, c.tx3 J → ∀ v, ‖v‖ ≤ Q 1 *
    ‖fun k => txProbe (wickDiff d (J k)) v‖

variable {γ : 𝓡}

lemma Ignition.ride [FarApart] {f : Fuel} {z} (h : Ignition c l γ z f)
    (hf : f.Steady gauge mildness)
    {s t} (hst : Step s t) {b} (hs : s ∈ leg b) (ht : t ∈ leg b) :
    Ride c l γ z s t ((f b).run s t) := by
  obtain ⟨gas, hb, ha⟩ := h hst b hs ht
  have le := hst.2.2.1
  refine ⟨(hf b).torch hs ht le, ?_⟩
  have he : Watt gauge ((f b).spark s t - _) (SensingAperture.V 100 * ‖t - s‖ ^ 2) :=
    Watt.sear_sub (hf b).weight ((hf b).gas hs ht) gas hb ha
  rw [← sub_add_sub_cancel _ ((f b).spark s t)]
  exact (((hf b).ticket hs ht le).mono (by trop [])).add he

variable {d : Bool → Cast C}

namespace Both

variable (h : Both d)
include h

lemma tx_lantern : Lantern (uncurry (wickDiff d)) (univ ×ˢ times) := by
  unfold wickDiff uncurry
  exact ((h.ok true).lantern.sub (h.ok false).lantern).smul
    (NearlyInternalOn.const _) (fun _ _ => le_rfl)

lemma tx_price (j) {t} (ht : t ∈ times) : Price gauge (wickDiff d j t) (Q 1) := by
  have k b := ((h.ok b).ferry j).price (times_flight ht)
  exact (((k true).sub (k false)).smul _).mono (by simp)

lemma tx_move (j) {s t b} (hs : s ∈ leg b) (ht : t ∈ leg b) (le : s ≤ t) :
    wickDiff d j t = (((d true).tx j).fuel b).run s t (wickDiff d j s) := by
  have k b := (h.ok b).ferry j
  have kl b := (k b).lit (leg_flight _ hs)
  have g := ((k true).steady b).torch hs ht le
  rw [wickDiff, wickDiff, (k true).move_on hs ht le, (k false).move_on hs ht le, ← h.fuel,
    ← g.sub (kl true) (kl false), g.smul ((kl true).sub (kl false))]

variable [FarApart]

lemma swing_mark (hc : c.Caps) (hl : l.Valid) (i j) :
    HasCI tApproach tPack (fun t =>
      ((d true).rx i).play t (beta c l i j t (wickDiff d j t)))
      (swing (ink c l d) i j) := by
  have r := (h.ok true).receiver i
  have u b := (h.ok b).as_smoke hc hl i j
  unfold swing ink Cast.mark
  rw [← h.rx, ← r.insert_sub (u true) (u false)]
  refine r.play_smul ((u true).sub (u false)) _ (fun t ht x hx => ?_)
  have k b := ((h.ok b).ferry j).lit (times_flight ht)
  have hu := tight_subset_buffer hx
  rw [wickDiff, beta_smul hc hl i j ht ((k true).sub (k false)) _ hu, Pi.smul_apply,
    Pi.smul_apply, beta_sub hc hl i j ht (k true) (k false) hu]
  rfl

omit [Model Z Z₀] in
lemma anchor (hc : c.Caps) (hl : l.Valid)
    (track : Tracking c l γ (d true))
    (rxr : RxRank c (d true)) (txr : TxRank c d)
    {r : C.Ref Z} {z : Z} (hr : Impression r z (ink c l d)) :
    Anchor c l (reel d γ) r.K (r.dotK z) := by
  have g := (h.ok true).rx.comp (T := univ ×ˢ times) NearlyInternalOn.id.fst (fun _ hp => hp.1)
  have k i := (h.ok true).receiver i
  refine {
    rx := g.wave NearlyInternalOn.id.snd (fun _ hp => times_flight hp.2)
    rx_price := fun i _ ht => (k i).price (times_flight ht)
    lens := fun i _ ht => (k i).lens (times_flight ht)
    fee := fun i _ ht => (k i).fee (times_flight ht)
    vista := g.reader NearlyInternalOn.id.snd (fun _ hp => times_flight hp.2)
    tx := h.tx_lantern
    tx_price := fun _ _ => h.tx_price _
    gamma := track.gamma
    rx_step := fun i s t he => ?_
    tx_step := fun j s t he => ?_
    rx_rank := rxr
    tx_rank := txr
    signal := fun i j => by rw [hr.signal]; exact h.swing_mark hc hl i j }
  · obtain ⟨_, hs, ht⟩ := he.exists_leg
    have le := he.2.2.1
    exact ⟨_, (track.rx i).ride (k i).steady he hs ht, (k i).move_on hs ht le,
      fun _ => (k i).conserve_on hs ht le⟩
  · obtain ⟨_, hs, ht⟩ := he.exists_leg
    exact ⟨_, (track.tx j).ride ((h.ok true).ferry j).steady he hs ht,
      h.tx_move j hs ht he.2.2.1⟩

end Both

end Session

/-! ## Comparison tickets in the rough (visible) regime -/

variable [Scale] [p : Params]

/-- Wind crude cost. -/
abbrev toll := Real.exp (Expo.visc * p.B 934)
/-- Allowed noise in comparison of visible runs to the base. -/
abbrev blur := Real.exp (-(Expo.visc * p.B 935))
/-- Marker visibility factor as prescribed for `gain`. -/
abbrev visibility : 𝓡 := (cpowN (Expo.visc * p.B 936))⁻¹
/-- Required precision in reading the difference. -/
abbrev tolerance := Real.exp (-(Expo.visc * p.B 936) - 80 * Expo.visc)

def Ready (r : Receiver) := r.OK gauge mildness (Q 1)

def Close (r s : Receiver) := r.Near s gauge (Q 1) blur

variable {C : SimultaneousObservation.Params} {c : Cues C} {l : Lease}

def CountOK (C : SimultaneousObservation.Params) := ‖count C‖ ≤ Real.exp (Expo.visc * p.B 933)

/-- Difference of inserted versus deleted drifts reads as a prescribed
wind at first order, upon dividing by visibility. -/
def Cameo (v w : Fuel) (u : 𝓡 → Flame) := InsertionLaw v w u visibility gauge blur toll

variable [FarApart]

lemma count_bill (hn : CountOK C) : ‖Λ‖ * (‖count C‖ * SensingAperture.V 6) ≤ toll := by
  unfold Λ; trop [show ‖count C‖ ≤ _ from hn,
    norm_fixed (show 4 * Real.pi ≠ 0 by positivity)]

/- The colour casts `D false` and `D true` make the reference.
Both have one receiver array. Given the signing, suppose our
base cast `d` uses those receivers and the corresponding
column colours of transmitters. -/
variable (hc : c.Caps) (hl : l.Valid) (hn : CountOK C)
  {Z : Type} {D : Bool → Cast C} {r : C.Ref Z} {z : Z}
  (h : Impression r z (ink c l D))
  (s : C.Sign) {d : Cast C} (hd : d.OK)
  (hr : ∀ b, d.rx = (D b).rx) (ht : ∀ j b, Pigment s j b → d.tx j = (D b).tx j)
  (i : Ultra C.Row)
include hc hl h hd hr ht

/-- Read the signed mean-plus-matrix evaluation as full wind insertion. -/
lemma Impression.wind_insert :
    (d.rx i).insert (d.wind c l i) = Λ • image r z s i := by
  have g := hd.cloud hc hl i
  rw [Cast.wind, (hd.receiver i).insert_smul g.all.smoke, insert_bank (hd.receiver i) g]
  refine congrArg (Λ • ·) (h.image_eq s i (fun j b hb => ?_)).symm
  unfold ink Cast.mark Cast.puff; rw [ht j b hb, hr b]

include hn

/-- Evaluate the reference by comparing two nearby runs at one receiver,
keeping vs deleting the direct emission. To first order, this reads
an insertion into the base cast — exactly the signed evaluation,
up to the fixed normalization (`Λ` times visibility). -/
lemma Impression.trace {v w : Receiver} (hv : Ready v) (hw : Ready w) (he : Wings v w)
    (hcv : Close v (d.rx i)) (hcw : Close w (d.rx i))
    (hu : Cameo v.fuel w.fuel (d.wind c l i)) :
    ‖v.total - (w.total + gain • image r z s i)‖ ≤ tolerance := by
  have cloud := (hd.wind hc hl i).mono (count_bill hn)
  have hp : 0 < toll := Real.exp_pos _
  have ha : gauge ≤ 1 := by trop []
  have g : Passage v w (d.rx i) (d.wind c l i)
      visibility gauge mildness (Q 1) blur toll :=
    ⟨inv_ne_zero (cpowN_pos _).ne', ha, Real.exp_pos _, Real.exp_pos _, hp, hv, hw, hd.receiver i,
      he, hcv, hcw, cloud.smoke, fun _ hi => (cloud.price hi).mono_weight ha, hu⟩
  rw [gain, mul_smul, ← h.wind_insert hc hl s hd hr ht i, ← sub_sub]
  exact g.change.trans (by trop [])

end StableCascade.Deletion

end

end OAI.MathematicalPhysics.NavierStokes
