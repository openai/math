module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Guard.Orbit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.AbsoluteDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldAbsolute
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RelativeTower

/-!
# Restriction and inversion of orbits

* Finite-place deck orbits are carried onto deck orbits at lower
  levels, and inversion swaps the roles of x and y.
* For infinite places, charts respect lower levels (in fact
  bijectively because the two rays are distinct already there).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory Set
open scoped ENNReal

namespace BSD.P2

variable {F L K : Level}

namespace Level

def belowF (h : F ≤ L) (w : FPlace L) : FPlace F :=
  letI : Algebra F L := (incl h).toAlgebra
  w.below F

lemma below_finite (h : F ≤ L) (w : FPlace L) :
    below h (.finite w) = .finite (belowF h w) := rfl

@[simp] lemma belowF_rfl (h : F ≤ F) (w : FPlace F) :
    belowF h w = w :=
  Place.finite.inj (below_rfl h (.finite w))

@[simp] lemma belowF_trans (h : F ≤ L) (k : L ≤ K) (w : FPlace K) :
    belowF h (belowF k w) = belowF (h.trans k) w :=
  Place.finite.inj (below_trans h k (.finite w))

@[simp] lemma belowF_base (h : F ≤ L) (w : FPlace L) :
    (belowF h w).below ℚ = w.below ℚ :=
  Place.finite.inj (below_base h (.finite w))

lemma belowF_smul (h : F ≤ L) (w : FPlace L) (σ : L.G) :
    belowF h (σ • w) = restr h σ • belowF h w :=
  letI : Algebra F L := (incl h).toAlgebra
  w.below_smul_restrictNormal F σ

lemma surjective_belowF (h : F ≤ L) : Function.Surjective (belowF h) :=
  letI : Algebra F L := (incl h).toAlgebra
  FPlace.below_surjective F L

def belowI (h : F ≤ L) (w : IPlace L) : IPlace F :=
  letI : Algebra F L := (incl h).toAlgebra
  w.below F

lemma below_infinite (h : F ≤ L) (w : IPlace L) :
    below h (.infinite w) = .infinite (belowI h w) := rfl

@[simp] lemma belowI_rfl (h : F ≤ F) (w : IPlace F) :
    belowI h w = w :=
  Place.infinite.inj (below_rfl h (.infinite w))

@[simp] lemma belowI_trans (h : F ≤ L) (k : L ≤ K) (w : IPlace K) :
    belowI h (belowI k w) = belowI (h.trans k) w :=
  Place.infinite.inj (below_trans h k (.infinite w))

@[simp] lemma belowI_base (h : F ≤ L) (w : IPlace L) :
    (belowI h w).below ℚ = w.below ℚ :=
  Place.infinite.inj (below_base h (.infinite w))

lemma belowI_smul (h : F ≤ L) (w : IPlace L) (σ : L.G) :
    belowI h (σ • w) = restr h σ • belowI h w :=
  letI : Algebra F L := (incl h).toAlgebra
  w.below_smul_restrictNormal F σ

lemma surjective_belowI (h : F ≤ L) : Function.Surjective (belowI h) :=
  letI : Algebra F L := (incl h).toAlgebra
  IPlace.below_surjective F L

variable (h : F ≤ L)

@[simp] lemma p_belowF (w : FPlace L) : (belowF h w).p = w.p :=
  letI : Algebra F L := (incl h).toAlgebra
  w.p_below F

lemma restr_image_frobCoset (w : FPlace L) (n : ℤ) :
    restr h '' w.frobCoset ℚ n = (belowF h w).frobCoset ℚ n :=
  letI : Algebra F L := (incl h).toAlgebra
  w.image_frobCoset ℚ F n

lemma restr_map_upper (w : FPlace L) (u : ℝ) :
    (w.upper ℚ u).map (restr h) = (belowF h w).upper ℚ u :=
  letI : Algebra F L := (incl h).toAlgebra
  w.map_upper ℚ F u

lemma restr_map_inertiaOver (w : FPlace L) :
    (w.inertiaOver ℚ).map (restr h) = (belowF h w).inertiaOver ℚ := by
  rw [← w.upper_nonpos ℚ le_rfl, restr_map_upper, FPlace.upper_nonpos ℚ _ le_rfl]

lemma restr_conjOver (w : IPlace L) :
    restr h (w.conjOver ℚ) = (belowI h w).conjOver ℚ := by
  let : Algebra F L := (incl h).toAlgebra
  exact w.restrictNormal_conjOver ℚ F

end Level

namespace Guard

open Level

variable (h : F ≤ L)

/-- Restrict a point in a chart (the accompanying place is also restricted,
for the purposes of assigning the pin to a point). -/
def restrPoint (x : Point L) : Point F := x.map (restrTime h)

@[simp] lemma restrPoint_none : restrPoint h none = none := rfl
@[simp] lemma restrPoint_some (x) :
    restrPoint h (some x) = some (restrTime h x) := rfl

@[simp] lemma radius_restrPoint (x : Point L) :
    radius (restrPoint h x) = radius x := by cases x <;> rfl

section Restriction

variable (w : FPlace L)

@[simp] lemma period_below : period (belowF h w) = period w := by simp [period]

lemma restrTime_wind (x : L.Time) (k : ℤ) (σ : L.G) :
    restrTime h (wind w x k σ) =
    wind (belowF h w) (restrTime h x) k (restr h σ) := by
  ext <;> simp

lemma image_deck : restrTime h '' deck w = deck (belowF h w) := by
  apply Subset.antisymm
  · rintro _ ⟨x,⟨k,hk,hg⟩,rfl⟩
    refine ⟨k, by simpa, ?_⟩
    rw [← restr_image_frobCoset]
    exact ⟨_,hg,rfl⟩
  · rintro ⟨t,g⟩ ⟨k,hk,hg⟩
    rw [← restr_image_frobCoset] at hg
    change g ∈ _ at hg
    obtain ⟨g,hg,rfl⟩ := hg
    rw [period_below] at hk
    exact ⟨⟨t,g⟩, ⟨k,hk,hg⟩, rfl⟩

lemma SameOrbit.restr {w : FPlace L} {x y} (hxy : SameOrbit w x y) :
    SameOrbit (belowF h w) (restrTime h x) (restrTime h y) := by
  rw [sameOrbit_def, ← image_deck, ← map_inv, ← map_mul]
  exact mem_image_of_mem _ hxy

lemma image_orbit (x) : restrTime h '' orbit w x = orbit (belowF h w) (restrTime h x) := by
  apply Subset.antisymm
  · rintro _ ⟨_,hy,rfl⟩; exact SameOrbit.restr h hy
  intro y hy
  rw [mem_orbit, sameOrbit_def, ← image_deck] at hy
  obtain ⟨z,hz,e⟩ := hy
  refine ⟨x*z, ?_, by simp [e]⟩
  rwa [mem_orbit, sameOrbit_def, inv_mul_cancel_left]

lemma restrPoint_mem_orbit {x z} (hx : x ∈ points (orbit w z)) :
    restrPoint h x ∈ points (orbit (belowF h w) (restrTime h z)) := by
  cases x with
  | none => simp
  | some x =>
    rw [restrPoint_some, some_mem_points]
    rw [some_mem_points] at hx
    exact SameOrbit.restr h hx

lemma indices_subset_restr (x y : Point L) :
    indices w x y ⊆ indices (belowF h w) (restrPoint h x) (restrPoint h y) := by
  cases x <;> cases y <;> try exact empty_subset _
  rintro u ⟨hu,ht,hg⟩
  refine ⟨hu,ht,?_⟩
  rw [← restr_map_upper]
  exact ⟨_, hg, by simp⟩

variable (v : IPlace L) (g : L.G)

lemma restrTime_mapsTo_chart :
    MapsTo (restrTime h) (chart v g) (chart (belowI h v) (restr h g)) := by
  intro x hx
  rw [mem_chart] at hx ⊢
  simpa only [belowI_smul, restrTime_g] using congrArg (belowI h) hx

lemma restrPoint_mem_chart {x} (hx : x ∈ points (chart v g)) :
    restrPoint h x ∈ points (chart (belowI h v) (restr h g)) := by
  cases x with
  | none => simp
  | some x =>
    rw [restrPoint_some, some_mem_points]
    exact restrTime_mapsTo_chart h v g (some_mem_points.mp hx)

lemma coord_restrPoint {x} (hx : x ∈ points (chart v g)) :
    coord (restr h g) (restrPoint h x) = coord g x := by
  rcases x with _|⟨t,k⟩
  · rfl
  rcases some_mem_points.mp hx with rfl|e
  · simp
  · change k = _ at e
    simp [e, restr_conjOver]

lemma restrTime_bijOn_chart :
    BijOn (restrTime h) (chart v g) (chart (belowI h v) (restr h g)) := by
  refine ⟨restrTime_mapsTo_chart h v g, ?_, ?_⟩
  · intro x hx y hy e
    rw [← some_mem_points] at hx hy
    apply Option.some_injective _ (injOn_coord v g hx hy _)
    rw [← coord_restrPoint h v g hx, ← coord_restrPoint h v g hy,
      restrPoint_some, restrPoint_some, e]
  · rintro ⟨t,k⟩ (rfl|e)
    · exact ⟨⟨t,g⟩, Or.inl rfl, rfl⟩
    · change k = _ at e
      exact ⟨⟨t,_⟩, Or.inr rfl, by simp [restr_conjOver,e]⟩

end Restriction

section Inversion

variable (w : FPlace F)

@[simp] lemma period_smul (g : F.G) : period (g • w) = period w := by
  simp [period, FPlace.p_smul]

@[simp] lemma index_smul (g : F.G) : index (g • w) = index w :=
  w.card_inertiaOver_smul g

@[simp] lemma density_smul (g : F.G) : density (g • w) = density w :=
  funext fun _ => by simp [density, FPlace.card_upper_smul]

lemma deck_conj {x} (hx : x ∈ deck w) (c : F.Time) :
    c*x*c⁻¹ ∈ deck (c.g • w) := by
  obtain ⟨k,ht,hg⟩ := hx
  refine ⟨k, by simp [ht], ?_⟩
  rw [FPlace.frobCoset_smul]
  exact ⟨x.g,hg,rfl⟩

variable {w} {x y : F.Time}

@[simp] lemma deck_conj_iff (c : F.Time) :
    c*x*c⁻¹ ∈ deck (c.g • w) ↔ x ∈ deck w := by
  refine ⟨fun h => ?_, fun h => deck_conj w h c⟩
  simpa [mul_assoc] using deck_conj _ h c⁻¹

lemma sameOrbit_mul_inv_iff (c : F.Time) :
    SameOrbit (c.g • w) (x*c⁻¹) (y*c⁻¹) ↔ SameOrbit w x y := by
  simpa [sameOrbit_def, mul_assoc] using deck_conj_iff (w := w) (x := x⁻¹*y) c

@[simp] lemma sameOrbit_inv_iff :
    SameOrbit (x.g • w) x⁻¹ y⁻¹ ↔ SameOrbit w x y := by
  rw [sameOrbit_def, inv_inv]
  convert deck_conj_iff (w := w) (x := y⁻¹*x) x using 1
  · simp [mul_assoc]
  · exact ⟨SameOrbit.symm, SameOrbit.symm⟩

lemma SameOrbit.inv (h : SameOrbit w x y) : SameOrbit (x.g • w) x⁻¹ y⁻¹ :=
  sameOrbit_inv_iff.mpr h

variable (w) (x)

lemma inv_bijOn_orbit : BijOn Inv.inv (orbit w x) (orbit (x.g • w) x⁻¹) := by
  refine ⟨fun _ h => SameOrbit.inv h, inv_injective.injOn, fun y hy => ⟨y⁻¹, ?_, inv_inv y⟩⟩
  rwa [mem_orbit, ← sameOrbit_inv_iff, inv_inv]

def invOrbit : (orbit w x) ≃ orbit (x.g • w) x⁻¹ :=
  (inv_bijOn_orbit w x).equiv

@[simp] lemma coe_invOrbit (y) : (invOrbit w x y).val = y.val⁻¹ := rfl

@[simp] lemma coe_invOrbit_symm (y) : ((invOrbit w x).symm y).val = y.val⁻¹ := by
  obtain ⟨_,rfl⟩ := (invOrbit w x).surjective y
  simp

lemma tsum_orbit_inv {α : Type*} [AddCommMonoid α] [TopologicalSpace α] (f : F.Time → α) :
    ∑' y : orbit (x.g • w) x⁻¹, f y = ∑' y : orbit w x, f (y.val⁻¹) :=
  ((invOrbit w x).tsum_eq (fun y => f y)).symm

end Inversion

section Spacing

variable (w : FPlace F) {x y : F.Time}

private lemma log_q : Real.log w.q = w.inertiaDeg ℚ * period w := by
  rw [w.q_eq_p_pow, Nat.cast_pow, Real.log_pow, period]

lemma log_q_pos : 0 < Real.log w.q :=
  Real.log_pos (by exact_mod_cast w.one_lt_q)

lemma sameOrbit_iff_color (h : x.g = y.g) :
    SameOrbit w x y ↔ ∃ k : ℤ, y.t - x.t = k * Real.log w.q := by
  simp only [sameOrbit_iff, h, inv_mul_cancel, FPlace.one_mem_frobCoset, log_q]
  constructor
  · rintro ⟨_,ht,k,rfl⟩
    exact ⟨k, by rw [ht]; push_cast; ring⟩
  · rintro ⟨k,hk⟩
    exact ⟨_, by rw [hk]; push_cast; ring, k,rfl⟩

lemma exists_sameOrbit_iff (g : F.G) :
    (∃ t, SameOrbit w x ⟨t,g⟩) ↔ x.g • w = g • w := by
  refine ⟨fun ⟨_,h⟩ => h.place, fun h => ?_⟩
  have : x.g⁻¹*g ∈ ⋃ k, w.frobCoset ℚ k := by
    rw [FPlace.iUnion_frobCoset, SetLike.mem_coe, FPlace.mem_decompOver, mul_smul,
      inv_smul_eq_iff, ← h]
  obtain ⟨k,hk⟩ := mem_iUnion.mp this
  exact ⟨x.t+k*period w, (sameOrbit_iff w).mpr ⟨k, by simp, hk⟩⟩

lemma SameOrbit.eq_of_color {w : FPlace F} (h : SameOrbit w x y)
    (hg : x.g = y.g) (ht : |y.t - x.t| < Real.log w.q) : x = y := by
  obtain ⟨k,hk⟩ := (sameOrbit_iff_color w hg).mp h
  rw [hk, abs_mul, abs_of_pos (log_q_pos w), mul_lt_iff_lt_one_left (log_q_pos w)] at ht
  have : |k| < 1 := by exact_mod_cast ht
  have : k = 0 := by rw [abs_lt] at this; omega
  subst k
  exact TimeType.ext (by simpa [sub_eq_zero, eq_comm] using hk) hg

/-- An orbit's intersection with a compact time interval is finite. -/
lemma orbit_finite_of_bdd {A : Set F.Time} (h : A ⊆ orbit w x) {a b : ℝ}
    (ht : ∀ y ∈ A, y.t ∈ Icc a b) : A.Finite := by
  obtain ⟨m,hm⟩ := exists_nat_gt ((b-a) / period w)
  rw [div_lt_iff₀ (period_pos w)] at hm
  exact (orbit_ncard h (fun y hy z hz =>
    lt_of_le_of_lt (sub_le_sub (ht z hz).2 (ht y hy).1) hm)).1

lemma orbit_finite_compact {A : Set F.Time} (hc : IsCompact A) :
    (orbit w x ∩ A).Finite := by
  have h := hc.image TimeType.continuous_t
  obtain ⟨a,ha⟩ := h.bddBelow
  obtain ⟨b,hb⟩ := h.bddAbove
  apply orbit_finite_of_bdd w inter_subset_left (a := a) (b := b)
  intro y hy
  exact ⟨ha (mem_image_of_mem _ hy.2), hb (mem_image_of_mem _ hy.2)⟩

open Filter Topology in
lemma orbit_closed_discrete (x) : IsClosed (orbit w x) ∧ IsDiscrete (orbit w x) := by
  rw [← compl_mem_codiscrete_iff, codiscrete, codiscreteWithin_iff_locallyFiniteComplementWithin]
  intro y _
  obtain ⟨A,hc,hy⟩ := exists_compact_mem_nhds y
  exact ⟨A,hy, by simpa [inter_comm] using orbit_finite_compact w (x := x) hc⟩

lemma orbit_one : orbit w 1 = deck w := ext fun _ => by simp [mem_orbit, sameOrbit_def]

lemma deck_closed_discrete : IsClosed (deck w) ∧ IsDiscrete (deck w) := by
  rw [← orbit_one]; apply orbit_closed_discrete

lemma deck_countable : (deck w).Countable := by
  rw [← orbit_one]; exact countable_coe_iff.mp inferInstance

end Spacing

end Guard
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
