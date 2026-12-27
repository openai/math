module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Recognition.Lantern.Forcing
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Recognition.Lantern.Spectrum
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Hub.Core
import Mathlib.Algebra.Colimit.DirectLimit

/-!
# The second field tower: ambient union

We use all Laurent series with algebraic residue coefficients first.
The periodic part for the anchor action will recover the diagram
with *finite* constant extensions.

This file constructs the normed directed union of Laurent rings.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Recognition.Lantern

open Filter Function
open scoped LaurentSeries
open BSD BSD.P3 BSD.P3.Timepiece BSD.Common.Hodge
open WeilGroup Cyc Hub

variable {p : Nat.Primes} {W : Subgroup (WeilGroup p)}
  {H K : Level p}
  {D : Board W (k0 p)}

abbrev Scroll (p : Nat.Primes) := LaurentSeries (k0 p)

lemma rho_turn (g : WeilGroup p) (H : Level p) : ρ (turn g H) = ρ H := by simp [ρ]

/-- A normalized ambient union, packaged to include all the inputs. -/
structure Face (D : Board W (k0 p)) where
  accepts : Admits W
  supply : Supply p
  normal : Normal D
  F : Type
  [field : NormedField F]
  [ultra : IsUltrametricDist F]
  i (H : Level p) : Scroll p →+* F
  res {H K : Level p} : K ≤ H → ∀ x, i K (mv D 1 H K x) = i H x
  jointly (y : F) : ∃ H x, i H x = y
  norm {H : Level p} {n : ℤ} {x} : Exact n x → ‖i H x‖ = ρ H ^ n

attribute [instance] Face.field Face.ultra

lemma scroll_exact {x : Scroll p} (hx : x ≠ 0) : Exact x.order x :=
  ⟨lv_order _, isUnit_iff_ne_zero.mpr (HahnSeries.coeff_order_eq_zero.not.mpr hx)⟩

section Construction

open scoped Classical

private def mass (H : Level p) (x : Scroll p) : ℝ :=
  if x = 0 then 0 else ρ H ^ x.order

private lemma weight (H : Level p) (x : Scroll p) :
    0 ≤ mass H x ∧ (mass H x = 0 ↔ x = 0) := by
  unfold mass
  split
  · simp [*]
  · have hp := zpow_pos (ρ_pos H) x.order
    exact ⟨hp.le, iff_of_false hp.ne' ‹_›⟩

private lemma mass_add (H : Level p) : IsNonarchimedean (mass H) := by
  intro x y
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  by_cases h : x+y = 0
  · rw [(weight _ _).2.mpr h]
    exact (weight _ _).1.trans (le_max_left ..)
  rw [mass, mass, mass, _root_.ite_eq_right h, _root_.ite_eq_right hx, _root_.ite_eq_right hy, le_max_iff]
  simpa only [zpow_le_zpow_iff_right_of_lt_one₀ (ρ_pos H) (ρ_lt_one H), ← min_le_iff]
    using HahnSeries.min_order_le_order_add h

private lemma mass_mul (H : Level p) (x y : Scroll p) :
    mass H (x*y) = mass H x * mass H y := by
  by_cases hx : x = 0
  · simp [hx,mass]
  by_cases hy : y = 0
  · simp [hy,mass]
  rw [mass,mass,mass,_root_.ite_eq_right (mul_ne_zero hx hy),_root_.ite_eq_right hx,_root_.ite_eq_right hy,HahnSeries.order_mul hx hy,
    zpow_add₀ (ρ_pos H).ne']

private lemma mass_exact (H : Level p) {x : Scroll p} {n} (hx : Exact n x) :
    mass H x = ρ H ^ n := by rw [mass,_root_.ite_eq_right hx.ne_zero,hx.order]

private lemma mass_res (D : Board W (k0 p)) (h : K ≤ H) (x) :
    mass H x = mass K (mv D 1 H K x) := by
  by_cases hz : x = 0
  · simp [hz,mass]
  rw [mass_exact H (scroll_exact hz), mass_exact K ((subst_one D h).exact (scroll_exact hz)),
    zpow_mul,zpow_natCast,← ρ_eq_pow h]

theorem has_face (hw : Admits W) (supply : Supply p) (hn : Normal D) : Nonempty (Face D) := by
  let G (_ : (Level p)ᵒᵈ) := Scroll p
  let f H K (_ : H ≤ K) : G H →+* G K := mv D 1 H K
  have : DirectedSystem G (fun _ _ h => f _ _ h) := by
    constructor
    · exact fun H x => D.id_actual H x
    · intro H K L h k x
      simpa using (mul D (cross_one W k) (cross_one W h) x).symm
  let A := DirectLimit G f
  let i := DirectLimit.Ring.of G f
  let v : A → ℝ := DirectLimit.lift f (fun H => mass H) (fun _ _ h => mass_res D h)
  have eq H x : v (i H x) = mass H x := rfl
  have w : ∀ x, 0 ≤ v x ∧ (v x = 0 ↔ x = 0) := by
    apply DirectLimit.induction
    intro H x
    change 0 ≤ v (i H x) ∧ (v (i H x) = 0 ↔ i H x = 0)
    rw [eq,map_eq_zero]
    exact weight H x
  have add : IsNonarchimedean v := by
    apply DirectLimit.induction₂
    intro H x y
    change v (i H x + i H y) ≤ max (v (i H x)) (v (i H y))
    rw [← map_add,eq,eq,eq]
    exact mass_add H x y
  have mul : ∀ x y, v (x*y) = v x * v y := by
    apply DirectLimit.induction₂
    intro H x y
    change v (i H x * i H y) = v (i H x) * v (i H y)
    rw [← map_mul,eq,eq,eq]
    exact mass_mul H x y
  let abs : AbsoluteValue A ℝ :=
    ⟨⟨v,mul⟩, fun x => (w x).1, fun x => (w x).2, fun _ _ => add.add_le fun x => (w x).1⟩
  let := abs.toNormedField
  have : IsUltrametricDist A := IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm add
  exact ⟨⟨hw,supply,hn,A,
    fun H => i H, fun h => DirectLimit.Ring.of_f (f := f) h,
    DirectLimit.induction _ (fun H x => ⟨H,x,rfl⟩),
    fun hx => mass_exact _ hx⟩⟩

end Construction

namespace Face

variable (e : Face D)

def κ : k0 p →+* e.F := (e.i ⊤).comp HahnSeries.C

instance : CharP e.F p := charP_of_injective_ringHom e.κ.injective _

lemma κ_eq (H : Level p) (a) : e.κ a = e.i H (HahnSeries.single 0 a) := by
  symm
  simpa only [(subst_one D le_top).coeff] using!
    e.res (K := H) le_top (HahnSeries.single 0 a)

lemma le (H : Level p) (x) (n : ℤ) : ‖e.i H x‖ ≤ ρ H ^ n ↔ Lv n x := by
  by_cases hz : x = 0
  · rw [hz,map_zero,norm_zero]
    exact iff_of_true (zpow_pos (ρ_pos H) _).le (laur.zero n)
  have hx := scroll_exact hz
  rw [e.norm hx,zpow_le_zpow_iff_right_of_lt_one₀ (ρ_pos H) (ρ_lt_one H)]
  exact ⟨hx.lv.down, fun h => not_lt.mp (fun g => hx.2.ne_zero (h _ g))⟩

lemma residue (x : e.F) (hx : ‖x‖ ≤ 1) : ∃ a, ‖x - e.κ a‖ < 1 := by
  obtain ⟨H,x,rfl⟩ := e.jointly x
  rw [← zpow_zero (ρ H),e.le] at hx
  refine ⟨x.coeff 0,?_⟩
  rw [e.κ_eq H, ← map_sub]
  exact ((e.le _ _ _).mpr hx.split).trans_lt (by simpa using ρ_lt_one H)

lemma complete (H : Level p) : IsComplete (Set.range (e.i H)) := by
  rw [← completeSpace_coe_iff_isComplete]
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  choose x hx using fun n => (u n).property
  have hc (n : ℤ) : ∀ᶠ j in atTop, Lv n (x (j+1) - x j) := by
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hu _ (zpow_pos (ρ_pos H) n)
    filter_upwards [eventually_ge_atTop N] with j hj
    rw [← e.le H,map_sub,hx,hx,← dist_eq_norm]
    exact (hN (j+1) (by omega) j hj).le
  obtain ⟨y,hy⟩ := laur_complete x hc
  refine ⟨⟨_, y,rfl⟩, Metric.tendsto_nhds.mpr ?_⟩
  intro r hr
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hr (ρ_lt_one H)
  filter_upwards [hy n] with j hj
  rw [Subtype.dist_eq,dist_eq_norm, ← hx]
  change ‖e.i H _ - e.i H _‖ < _
  rw [← map_sub]
  exact ((e.le _ _ _).mpr hj).trans_lt (by simpa)

end Face

/-- Gluing maps defined on stages. -/
lemma glue {F E : Type*} [Field F] [Field E]
    {G : Level p → Type*} [∀ H, Field (G H)] (i : ∀ H, G H →+* F)
    (jointly : ∀ y, ∃ H x, i H x = y)
    (v : ∀ H, G H →+* E)
    (res : ∀ H K, K ≤ H → ∀ x, ∃ y, i K y = i H x ∧ v K y = v H x) :
    ∃ f : F →+* E, ∀ H x, f (i H x) = v H x := by
  choose h u hu using fun y => jointly y
  let f x := v (h x) (u x)
  have eq H x : f (i H x) = v H x := by
    let K := h (i H x)
    obtain ⟨y,ey,vy⟩ := res H (H ⊓ K) inf_le_left x
    obtain ⟨z,ez,vz⟩ := res K (H ⊓ K) inf_le_right (u (i H x))
    have e : z = y := (i _).injective ((ez.trans (hu _)).trans ey.symm)
    exact vz.symm.trans (e ▸ vy)
  have pair (x y : F) : ∃ H a b, i H a = x ∧ i H b = y := by
    obtain ⟨H,x,rfl⟩ := jointly x
    obtain ⟨K,y,rfl⟩ := jointly y
    obtain ⟨a,ha,-⟩ := res H (H ⊓ K) inf_le_left x
    obtain ⟨b,hb,-⟩ := res K (H ⊓ K) inf_le_right y
    exact ⟨_,a,b,ha,hb⟩
  refine ⟨{ toFun := f, map_zero' := ?_, map_one' := ?_, map_add' := ?_, map_mul' := ?_ },eq⟩
  · simpa using eq ⊤ 1
  · intro x y
    obtain ⟨H,a,b,rfl,rfl⟩ := pair x y
    rw [← map_mul,eq,eq,eq,map_mul]
  · simpa using eq ⊤ 0
  · intro x y
    obtain ⟨H,a,b,rfl,rfl⟩ := pair x y
    rw [← map_add,eq,eq,eq,map_add]

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Recognition.Lantern
