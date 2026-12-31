module

public import OAI.CategoryTheory.Langlands.Skew.Batch.Depth
public import OAI.NumberTheory.Langlands.UFrame.SpotRadon
import OAI.NumberTheory.Langlands.Length.Right
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Packet evaluations via essential spots
-/

@[expose] public section
noncomputable section

namespace OAI.CategoryTheory.Langlands.Skew.Batch

open NumberTheory.Langlands

open Depths _root_.MeasureTheory Filter
open scoped Ac Topology

variable {I : Type} {J : I → Type} [∀ i, Fintype (J i)]
variable {M : ∀ i, J i → Model} {B : Batch M} {U : UFrame I}

theorem thick (B : Batch M) (U : UFrame I) : U.Thick B.μ :=
  ⟨1, Eventually.of_forall fun _ => by simp⟩

abbrev fiber (z : Sample M) := (M z.1 z.2.1).w.ev z.2.2

variable [Serre.Available.{0}]

abbrev val (X : B.cat U) (i) := size (X.rep i)

abbrev obj (X : B.cat U) (z : Sample M) := X.rep z.1 z.2.1

theorem val_nonneg (X : B.cat U) (i) (e) : 0 ≤ val X i e :=
  (fiber ⟨i,e⟩).nonneg _

theorem tame (X : B.cat U) : U.Tame B.μ (val X) where
  meas := Eventually.of_forall fun i => (B.integrable_size (X.rep i)).aestronglyMeasurable
  compact := by
    obtain ⟨b,h⟩ := (B.moderate U X).size_le
    exact ⟨Set.Icc 0 b, isCompact_Icc, h.mono fun i hi =>
      hi.mono fun e he => ⟨val_nonneg X i e, he⟩⟩

variable (w : U.Spot B.μ)

def rawLength : Length (B.plan U).Seq ℝ where
  toFun X := w.eval (val ((B.plan U).q X))
  zero := w.eval_eq (tendsto_const_nhds.congr fun z => (fiber z).zero.symm)
  nonneg X := ge_of_tendsto ((tame ((B.plan U).q X)).tendsto w)
    (Eventually.of_forall fun _ => val_nonneg ..)
  add := by
    intro X Y Z f g h
    apply w.eval_eq
    refine (((tame ((B.plan U).q X)).tendsto w).add
      ((tame ((B.plan U).q Z)).tendsto w)).congr fun z => ?_
    exact ((fiber z).add (Ac.eval_exact _ z.2.1 ((B.plan U).eval_exact z.1 h))).symm

theorem raw_null (X : (B.plan U).Seq) (h : (B.plan U).negligible.null X) :
    rawLength w X = 0 := by
  let x := (B.plan U).q X
  have h0 : len _ x = 0 :=
    ((B.plan U).len_eq x).trans ((congrArg ENNReal.toReal h).trans ENNReal.toReal_zero)
  apply le_antisymm _ ((rawLength w).nonneg _)
  refine le_of_forall_gt_imp_ge_of_dense fun ε hε => le_of_tendsto ((tame x).tendsto w) ?_
  have k := UFrame.tail_eventually_lt (g := val x) (B.thick U)
    (Eventually.of_forall fun _ => B.integrable_size _)
    (Eventually.of_forall fun i => Eventually.of_forall (val_nonneg x i))
    (h0 ▸ B.tendsto_mean U x) hε
  exact w.le_tail (k.mono fun _ hz => hz.le)

def length : Length (B.cat U) ℝ :=
  (B.plan U).quo.length _ (raw_null w)

theorem reads (X : B.cat U) :
    Tendsto (fun z => fiber z (obj X z)) w.f (𝓝 (length w X)) :=
  (tame X).tendsto w

theorem unit_len (d) : length w (B.unit U d) = max d 0 :=
  tendsto_nhds_unique (reads w (B.unit U d))
    (tendsto_const_nhds.congr fun z => ((M z.1 z.2.1).w.i_len z.2.2 d).symm)

theorem tendsto_h (X : B.cat U) (t) :
    Tendsto (fun z => (fiber z).h (obj X z) t) w.f (𝓝 ((length w).h X t)) := by
  rw [h_eq]
  exact (reads w _).congr fun z => (Model.h_eq (fiber z) (obj X z) t).symm

theorem spot_balance : (length w).Balanced := by
  constructor
  intro X t
  let s := fun i j => K t (X.rep i j)
  change length w ((B.plan U).subPi X s).obj = _
  rw [← (length w).iso ((B.plan U).srcPiIso X s)]
  exact tendsto_nhds_unique_of_eventuallyEq (reads w _) (tendsto_h w _ _)
    (Eventually.of_forall fun z => (fiber z).sb_K (obj X z) t)

theorem bound (X : B.cat U) : ∃ b, ∀ w : U.Spot B.μ, ∀ t,
    (length w).h X t ≤ max t 0 * b := by
  obtain ⟨b, hb⟩ := (B.moderate U X).2
  exact ⟨b, fun w t => le_of_tendsto (tendsto_h w X t) (w.of_ae
    (hb.mono fun _ k => k.mono fun _ h => (Length.profile_zero_le_iff ..).mp h t))⟩

instance : (length w).DepthBounded where
  toBalanced := spot_balance w
  bound X := by obtain ⟨b,h⟩ := bound X; exact ⟨b,h w⟩

theorem tendsto_sec (X : B.cat U) (s t) :
    Tendsto (fun z => (fiber z).sec (obj X z) s t) w.f (𝓝 ((length w).sec X s t)) :=
  ((tendsto_h w X t).sub (tendsto_h w X s)).div_const (t-s)

theorem tendsto_profile (X : B.cat U) {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun p => (fiber p.2).profile (obj X p.2) p.1)
      ((𝓝[>] s).curry w.f) (𝓝 ((length w).profile X s)) := by
  have pos : ∀ᶠ t in 𝓝[>] s, s < t := self_mem_nhdsWithin
  rw [tendsto_order]
  constructor
  · intro a ha
    rw [eventually_curry_iff]
    have right := ((length w).continuousWithinAt_profile X s).mono Set.Ioi_subset_Ici_self
    filter_upwards [pos, right.tendsto.eventually (lt_mem_nhds ha)] with t hst ha
    have ht := hs.trans hst.le
    obtain ⟨u,hu,h⟩ := (length w).exists_sec_gt ht ha
    filter_upwards [(tendsto_sec w X t u).eventually (lt_mem_nhds h)] with z hz
    exact lt_of_lt_of_le hz ((fiber z).sec_le_profile _ ht hu)
  · intro a ha
    rw [eventually_curry_iff]
    filter_upwards [pos] with t hst
    have h := ((length w).sec_le_profile X hs hst).trans_lt ha
    filter_upwards [(tendsto_sec w X s t).eventually (gt_mem_nhds h)] with z hz
    exact lt_of_le_of_lt ((fiber z).profile_le_sec _ hs hst) hz

theorem product (X Y : B.cat U) (s : ℝ) :
    (length w).profile (X ⊗ₒ Y) s = (length w).profile X s * (length w).profile Y s := by
  rw [← (length w).profile_clamp (X ⊗ₒ Y),
    ← (length w).profile_clamp X, ← (length w).profile_clamp Y]
  have hs := le_max_right s 0
  have : ((𝓝[>] max s 0).curry w.f).NeBot := by
    constructor
    intro h
    have h' : ∀ᶠ _t in 𝓝[>] max s 0, ∀ᶠ _z in w.f, False := by
      apply (eventually_curry_iff (p := fun _ => False)).mp
      simp [h]
    exact h'.exists.choose_spec.exists.choose_spec
  exact tendsto_nhds_unique_of_eventuallyEq (tendsto_profile w (X ⊗ₒ Y) hs)
    ((tendsto_profile w X hs).mul (tendsto_profile w Y hs))
    (Eventually.of_forall fun p => (M p.2.1 p.2.2.1).w.product _
      (obj X p.2) (obj Y p.2) p.1)

end OAI.CategoryTheory.Langlands.Skew.Batch
