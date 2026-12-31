module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyLinearDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.Fld.SobPeriodicFld
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Pairs and data paths

Basic algebra and topology. High Sobolev path continuity also
controls joint continuity after pointwise evaluation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave

set_option autoImplicit false
open scoped Accelerate FastAdditive
open Filter Set
open scoped Topology

@[expose] public section
noncomputable section

open Torus

/-! ## Data -/

/-- Bundled data; product norm agrees definitionally with `ynorm`. -/
abbrev YFld (n : ℕ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  Fld 3 n E × Fld 3 ↑(n-1 : ℕ) E

variable {n : ℕ} {E F : Type}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

def YFld.val (z : YFld n E) : YData E := (z.1.val, z.2.val)

def YData.bundle (n : ℕ) (y : YData E) : YFld n E := (Fld.bundle _ y.1, Fld.bundle _ y.2)

theorem YFld.norm_eq (z : YFld n E) : ‖z‖ = ynorm n z.val := rfl

theorem YFld.has (z : YFld n E) : YHas n z.val := ⟨z.1.has, z.2.has⟩

theorem YFld.bundle_val (z : YFld n E) : z.val.bundle n = z :=
  Prod.ext (Fld.bundle_val _) (Fld.bundle_val _)

theorem YHas.val_bundle {y : YData E} (hy : YHas n y) : (y.bundle n).val = y :=
  Prod.ext (Fld.val_bundle hy.1) (Fld.val_bundle hy.2)

theorem yHas_zero : YHas n (0 : YData E) := ⟨has_zero _, has_zero _⟩

theorem ynorm_nonneg (n : ℕ) (y : YData E) : 0 ≤ ynorm n y :=
  le_max_of_le_left (hnorm_nonneg ..)

@[simp] theorem ynorm_zero : ynorm n (0 : YData E) = 0 :=
  (YFld.norm_eq (0 : YFld n E)).symm.trans norm_zero

section
variable {y z : YData E}

theorem YHas.lower (hy : YHas n y) {m} (h : m ≤ n) : YHas m y :=
  ⟨hy.1.lower (Nat.cast_le.mpr h), hy.2.lower (Nat.cast_le.mpr (Nat.sub_le_sub_right h 1))⟩

theorem YHas.ynorm_lower (hy : YHas n y) {m} (h : m ≤ n) : ynorm m y ≤ ynorm n y :=
  max_le_max (hy.1.bd.lower (Nat.cast_le.mpr h)).le
    (hy.2.bd.lower (Nat.cast_le.mpr (Nat.sub_le_sub_right h 1))).le

theorem YHas.add (hy : YHas n y) (hz : YHas n z) : YHas n (y + z) :=
  ⟨hy.1.add hz.1, hy.2.add hz.2⟩

theorem YHas.sub (hy : YHas n y) (hz : YHas n z) : YHas n (y - z) :=
  ⟨hy.1.sub hz.1, hy.2.sub hz.2⟩

theorem YHas.neg (hy : YHas n y) : YHas n (-y) := ⟨hy.1.neg, hy.2.neg⟩

theorem YHas.smul (hy : YHas n y) (c : ℝ) : YHas n (c • y) :=
  ⟨hy.1.smul c, hy.2.smul c⟩

theorem YHas.map (hy : YHas n y) (L : E →L[ℝ] F) : YHas n (y.map L) :=
  ⟨hy.1.clm _, hy.2.clm _⟩

theorem YHas.norm_bundle (hy : YHas n y) : ‖y.bundle n‖ = ynorm n y := by
  rw [YFld.norm_eq, hy.val_bundle]

theorem YHas.ynorm_eq_zero (hy : YHas n y) : ynorm n y = 0 ↔ y = 0 := by
  refine ⟨fun h => ?_, by rintro rfl; exact ynorm_zero⟩
  rw [← hy.val_bundle, norm_eq_zero.mp (hy.norm_bundle.trans h)]
  rfl

theorem YHas.ynorm_add_le (hy : YHas n y) (hz : YHas n z) :
    ynorm n (y + z) ≤ ynorm n y + ynorm n z := by
  rw [← hy.val_bundle, ← hz.val_bundle]
  exact norm_add_le (y.bundle n) (z.bundle n)

theorem YHas.ynorm_sub_le (hy : YHas n y) (hz : YHas n z) :
    ynorm n (y - z) ≤ ynorm n y + ynorm n z := by
  rw [← hy.val_bundle, ← hz.val_bundle]
  exact norm_sub_le (y.bundle n) (z.bundle n)

theorem YHas.ynorm_neg (hy : YHas n y) : ynorm n (-y) = ynorm n y := by
  rw [← hy.val_bundle]
  exact norm_neg (y.bundle n)

theorem YHas.ynorm_smul (hy : YHas n y) (c : ℝ) :
    ynorm n (c • y) = ‖c‖ * ynorm n y := by
  rw [← hy.val_bundle]
  exact norm_smul c (y.bundle n)

end

/-! ## Field paths -/

variable {I : Set ℝ}

section
variable {u v : ℝ → X 3 → E}

theorem HPath.mono (hu : HPath n I u) {J} (h : J ⊆ I) : HPath n J u :=
  ⟨fun _ ht => hu.has _ (h ht),
    fun _ ht => (hu.tends _ (h ht)).mono_left (nhdsWithin_mono _ h)⟩

theorem HPath.congr (hu : HPath n I u) (h : EqOn v u I) : HPath n I v := by
  refine ⟨fun _ ht => (h ht).symm ▸ hu.has _ ht, fun t ht => ?_⟩
  refine (hu.tends _ ht).congr' ?_
  exact eventually_nhdsWithin_of_forall fun _ hs => by simp only [h hs, h ht]

theorem HPath.eq_field (hu : HPath n I u) {t} (ht : t ∈ I) :
    u t = (Fld.bundle n (u t)).val :=
  (Fld.val_bundle (hu.has _ ht)).symm

theorem HPath.of_field {w : ℝ → Fld 3 n E} (h : ContinuousOn w I) :
    HPath n I (fun t => (w t).val) := by
  refine ⟨fun _ _ => (w _).has, fun t ht => ?_⟩
  change Tendsto (fun s => ‖w s - w t‖) _ _
  simpa only [sub_self, norm_zero] using ((h t ht).tendsto.sub_const (w t)).norm

theorem HPath.of_eq {w : ℝ → Fld 3 n E} (h : ContinuousOn w I)
    (he : ∀ t ∈ I, u t = (w t).val) : HPath n I u :=
  (of_field h).congr (fun _ ht => he _ ht)

theorem HPath.field (hu : HPath n I u) :
    ContinuousOn (fun t => Fld.bundle n (u t)) I := by
  intro t ht
  rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
  refine (hu.tends t ht).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [dist_eq_norm_sub, Fld.norm_def, Fld.val_sub, ← hu.eq_field hs, ← hu.eq_field ht]

theorem HPath.hnorm (hu : HPath n I u) :
    ContinuousOn (fun t => Torus.hnorm n (u t)) I :=
  hu.field.norm.congr fun t ht => by
    simp only [Fld.norm_def, ← hu.eq_field ht]

theorem HPath.const {u : X 3 → E} (hu : Torus.Has n u) :
    HPath n I (fun _ => u) :=
  of_field (w := fun _ => ⟨_, hu⟩) continuousOn_const

theorem HPath.zero : HPath n I (0 : ℝ → X 3 → E) := const (has_zero _)

theorem HPath.lower (hu : HPath n I u) {m} (h : m ≤ n) : HPath m I u :=
  of_eq ((Fld.lower (Nat.cast_le.mpr h)).continuous.comp_continuousOn hu.field)
    fun _ ht => hu.eq_field ht

theorem HPath.add (hu : HPath n I u) (hv : HPath n I v) :
    HPath n I (u + v) :=
  of_eq (hu.field.add hv.field) fun _ ht => congrArg₂ (· + ·)
    (hu.eq_field ht) (hv.eq_field ht)

theorem HPath.neg (hu : HPath n I u) : HPath n I (-u) :=
  of_eq hu.field.neg fun _ ht => congrArg Neg.neg (hu.eq_field ht)

theorem HPath.sub (hu : HPath n I u) (hv : HPath n I v) :
    HPath n I (u - v) := by rw [sub_eq_add_neg]; exact hu.add hv.neg

theorem HPath.map (hu : HPath n I u) (L : E →L[ℝ] F) :
    HPath n I (fun t x => L (u t x)) :=
  of_eq ((Fld.map L).continuous.comp_continuousOn hu.field) fun _ ht =>
    congrArg (fun f => L ∘ f) (hu.eq_field ht)

theorem HPath.smul (hu : HPath n I u) {c : ℝ → ℝ} (hc : ContinuousOn c I) :
    HPath n I (fun t => c t • u t) :=
  of_eq (hc.smul hu.field) fun t ht =>
    congrArg (c t • ·) (hu.eq_field ht)

theorem HPath.pair (hu : HPath n I u) {v : ℝ → X 3 → F} (hv : HPath n I v) :
    HPath n I (fun t x => (u t x, v t x)) :=
  of_eq (Fld.pair.continuous.comp_continuousOn (hu.field.prodMk hv.field)) fun _ ht =>
    congrArg₂ (fun f g x => (f x, g x)) (hu.eq_field ht) (hv.eq_field ht)

theorem HPath.pi {ι : Type} [Fintype ι] {u : ι → ℝ → X 3 → E}
    (hu : ∀ i, HPath n I (u i)) : HPath n I (fun t x i => u i t x) :=
  of_eq (Fld.pi.continuous.comp_continuousOn
      (continuousOn_pi.mpr (fun i => (hu i).field)))
    fun _ ht => funext fun x => funext fun i =>
      congrFun ((hu i).eq_field ht) x

theorem HPath.tendsto_eval {α : Type*} {l : Filter α} {t : α → ℝ} {x : α → X 3}
    {t₀ : ℝ} {x₀ : X 3}
    (hu : HPath n I u) (hn : 2 ≤ n) (ht : t₀ ∈ I) (ht' : Tendsto t l (𝓝[I] t₀))
    (hx : Tendsto x l (𝓝 x₀)) :
    Tendsto (fun i => u (t i) (x i)) l (𝓝 (u t₀ x₀)) := by
  have hn' : ((3 : ℕ) : ℝ) / 2 < n :=
    lt_of_lt_of_le (by norm_num : _ < ((2 : ℕ) : ℝ)) (Nat.cast_le.mpr hn)
  have h : Tendsto (fun i => u (t i) (x i) - u t₀ (x i)) l (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun i => embedCost 3 0 n * Torus.hnorm n (u (t i) - u t₀)) ?_ ?_
    · filter_upwards [ht'.eventually self_mem_nhdsWithin] with i hi
      exact ((hu.has _ hi).sub (hu.has _ ht)).bd.eval hn' (x i)
    · simpa only [Function.comp_apply, mul_zero] using
        ((hu.tends _ ht).comp ht').const_mul (embedCost 3 0 n)
  simpa only [Function.comp_apply, sub_add_cancel, zero_add] using
    h.add (((hu.has _ ht).cont.tendsto x₀).comp hx)

/-- Joint continuity in time and space. -/
theorem HPath.continuousOn (hu : HPath n I u) (hn : 2 ≤ n) :
    ContinuousOn (fun z : X 4 => u (z 0) z.tail) (slab I) := by
  intro z hz
  exact hu.tendsto_eval hn hz
    (continuous_apply 0 |>.continuousOn z hz |>.tendsto_nhdsWithin
      (show MapsTo (fun z => z 0) (slab I) I from fun _ h => h))
    ((show Continuous (fun z : X 4 => z.tail) from
      continuous_pi fun _ => continuous_apply _).continuousOn z hz)

variable [FiniteDimensional ℝ E]

/-- Partial derivative operator at the integer orders here. -/
abbrev fldPartial (hn : 3 ≤ n) (i : Fin 3) : Fld 3 n E →L[ℝ] Fld 3 ↑(n-1 : ℕ) E :=
  Fld.partialOp
    (lt_of_lt_of_le (by norm_num : _ < ((3 : ℕ) : ℝ)) (Nat.cast_le.mpr hn))
    (by rw [Nat.cast_sub (by omega), Nat.cast_one]) i

theorem HPath.pd (hu : HPath n I u) (hn : 3 ≤ n) (i : Fin 3) :
    HPath (n-1) I (fun t => pd i (u t)) :=
  of_eq ((fldPartial hn i).continuous.comp_continuousOn hu.field)
    fun _ ht => congrArg (StableAttractors.pd i) (hu.eq_field ht)

end

/-! ## Data paths -/

section
variable {y z : ℝ → YData E}

theorem YPath.fst (hy : YPath n I y) :
    HPath n I (fun t => (y t).1) :=
  ⟨fun _ ht => (hy.has _ ht).1, fun _ ht =>
    squeeze_zero (fun _ => hnorm_nonneg ..) (fun _ => le_max_left ..) (hy.tends _ ht)⟩

theorem YPath.snd (hy : YPath n I y) :
    HPath (n-1) I (fun t => (y t).2) :=
  ⟨fun _ ht => (hy.has _ ht).2, fun _ ht =>
    squeeze_zero (fun _ => hnorm_nonneg ..) (fun _ => le_max_right ..) (hy.tends _ ht)⟩

theorem YPath.mk' (h₁ : HPath n I (fun t => (y t).1)) (h₂ : HPath (n-1) I (fun t => (y t).2)) :
    YPath n I y := by
  refine ⟨fun _ ht => ⟨h₁.has _ ht, h₂.has _ ht⟩, fun _ ht => ?_⟩
  have h := (h₁.tends _ ht).max (h₂.tends _ ht)
  rw [max_self] at h
  exact h

theorem YPath.ynorm (hy : YPath n I y) : ContinuousOn (fun t => Wave.ynorm n (y t)) I :=
  fun _ ht => (hy.fst.hnorm _ ht).tendsto.max (hy.snd.hnorm _ ht).tendsto

theorem YPath.of_field {w : ℝ → YFld n E} (h : ContinuousOn w I) :
    YPath n I (fun t => (w t).val) :=
  mk' (HPath.of_field h.fst) (HPath.of_field h.snd)

theorem YPath.field (hy : YPath n I y) : ContinuousOn (fun t => (y t).bundle n) I :=
  hy.fst.field.prodMk hy.snd.field

theorem YPath.mono (hy : YPath n I y) {J} (h : J ⊆ I) : YPath n J y :=
  mk' (hy.fst.mono h) (hy.snd.mono h)

theorem YPath.congr (hy : YPath n I y) (h : EqOn z y I) : YPath n I z :=
  mk' (hy.fst.congr fun _ ht => congrArg Prod.fst (h ht))
    (hy.snd.congr fun _ ht => congrArg Prod.snd (h ht))

theorem YPath.const {y : YData E} (hy : YHas n y) : YPath n I (fun _ => y) :=
  mk' (HPath.const hy.1) (HPath.const hy.2)

theorem YPath.zero : YPath n I (0 : ℝ → YData E) := const yHas_zero

theorem YPath.lower (hy : YPath n I y) {m} (h : m ≤ n) : YPath m I y :=
  mk' (hy.fst.lower h) (hy.snd.lower (Nat.sub_le_sub_right h 1))

theorem YPath.add (hy : YPath n I y) (hz : YPath n I z) : YPath n I (y + z) :=
  mk' (hy.fst.add hz.fst) (hy.snd.add hz.snd)

theorem YPath.sub (hy : YPath n I y) (hz : YPath n I z) : YPath n I (y - z) :=
  mk' (hy.fst.sub hz.fst) (hy.snd.sub hz.snd)

theorem YPath.neg (hy : YPath n I y) : YPath n I (-y) := mk' hy.fst.neg hy.snd.neg

theorem YPath.map (hy : YPath n I y) (L : E →L[ℝ] F) : YPath n I (fun t => (y t).map L) :=
  mk' (hy.fst.map L) (hy.snd.map L)

theorem YPath.smul (hy : YPath n I y) {c : ℝ → ℝ} (hc : ContinuousOn c I) :
    YPath n I (fun t => c t • y t) :=
  mk' (hy.fst.smul hc) (hy.snd.smul hc)

end

/-! ## Jet -/

section
variable [FiniteDimensional ℝ E]

def YFld.jetComponent (hn : 3 ≤ n) (i : Option (Fin 4)) :
    YFld n E →L[ℝ] Fld 3 ↑(n-1 : ℕ) E :=
  match i with
  | none => (Fld.lower (Nat.cast_le.mpr (Nat.sub_le _ _))).comp (.fst ..)
  | some i => Fin.cases (.snd ..) (fun j => (fldPartial hn j).comp (.fst ..)) i

/-- First jet operator on high-regularity data. -/
def YFld.jet (hn : 3 ≤ n) :
    YFld n E →L[ℝ] Fld 3 ↑(n-1 : ℕ) (Option (Fin 4) → E) :=
  Fld.pi.comp (.pi (YFld.jetComponent hn))

theorem YFld.jet_val (z : YFld n E) (hn : 3 ≤ n) :
    (jet hn z).val = z.val.jet := by
  funext x i
  cases i with
  | none => rfl
  | some i =>
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl

theorem YHas.jet_bd {y : YData E} (hy : YHas n y) (hn : 3 ≤ n) :
    Torus.Bd ↑(n-1 : ℕ) y.jet (‖YFld.jet (E := E) hn‖ * ynorm n y) := by
  rw [← hy.val_bundle, ← YFld.jet_val _ hn, Fld.bd_iff, ← YFld.norm_eq]
  exact (YFld.jet (E := E) hn).le_opNorm (y.bundle n)

theorem YHas.jet {y : YData E} (hy : YHas n y) (hn : 3 ≤ n) :
    Torus.Has ↑(n-1 : ℕ) y.jet := (hy.jet_bd hn).has

theorem YHas.jet_sub {y z : YData E} (hy : YHas n y) (hz : YHas n z) (hn : 3 ≤ n) :
    (y - z).jet = y.jet - z.jet := by
  rw [← hy.val_bundle, ← hz.val_bundle]
  change (y.bundle n - z.bundle n).val.jet = _
  rw [← YFld.jet_val _ hn, ← YFld.jet_val _ hn, ← YFld.jet_val _ hn, map_sub, Fld.val_sub]

theorem YPath.jet {y : ℝ → YData E} (hy : YPath n I y) (hn : 3 ≤ n) :
    HPath (n-1) I (fun t => (y t).jet) :=
  HPath.of_eq ((YFld.jet hn).continuous.comp_continuousOn hy.field)
    fun _ ht => by simp only [Function.comp_apply, YFld.jet_val, (hy.has _ ht).val_bundle]

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave
