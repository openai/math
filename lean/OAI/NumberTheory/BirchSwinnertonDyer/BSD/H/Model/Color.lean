module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model.Shade
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.World
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ClosureNorm


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model

open P2 P2.Count P2.Primary


variable {F : Level}
open scoped Classical

namespace Shade

variable (s : Shade F)

/-- The branch's capacity on this tape (per unit of width). -/
def units {σ : Scale} (c : Coords σ) := cap F c / s.deg

/-- All extensions to this level (inverse convention). -/
def colors : Finset F.G :=
  Set.toFinite {g : F.G | ∀ x : s.K, g⁻¹ (s.incl x) = s.τ x} |>.toFinset

lemma mem_colors {g : F.G} : g ∈ s.colors ↔ ∀ x : s.K, g⁻¹ (s.incl x) = s.τ x :=
  Set.Finite.mem_toFinset _

/-- The place of some extension of this branch at v. -/
def Above (v w : FPlace F) : Prop :=
  ∀ x : s.K, w.abs (s.incl x) = v.abs (s.τ x)

/-- The shade for a single color of F. -/
def single (F : Level) (g : F.G) : Shade F := ⟨_, le_rfl, g⁻¹.toAlgHom⟩

/-- Turn a `Tint` allowed at this level into a branch request. -/
def ofTint : (t : Tint) → t.Good F → Shade F
  | .all, _ => ⟨⊥, bot_le, IntermediateField.inclusion bot_le⟩
  | .single L g, h => ⟨L.toIntermediateField, h, (Level.incl h).comp g⁻¹.toAlgHom⟩

lemma colors_nonempty : s.colors.Nonempty := by
  let := s.incl.toAlgebra
  let f := s.τ.liftNormal F
  refine ⟨(AlgEquiv.ofBijective f ⟨f.injective,
    (LinearMap.injective_iff_surjective (f := f.toLinearMap)).mp f.injective⟩)⁻¹, ?_⟩
  rw [mem_colors, inv_inv]
  exact fun x => s.τ.liftNormal_commutes F x

lemma card_colors : s.deg * s.colors.card = F.degree := by
  let := s.incl.toAlgebra
  have := IsGalois.tower_top_of_isGalois ℚ s.K F
  obtain ⟨g, hg⟩ := s.colors_nonempty
  let f (u : Gal(F/s.K)) : s.colors :=
    ⟨(g⁻¹ * u.restrictScalars ℚ)⁻¹, (s.mem_colors).mpr (fun x => by
      rw [inv_inv, AlgEquiv.mul_apply, AlgEquiv.restrictScalars_apply,
        show s.incl x = algebraMap s.K F x from rfl, u.commutes]
      exact (s.mem_colors).mp hg x)⟩
  have h : Function.Bijective f := by
    refine ⟨fun _ _ eq => AlgEquiv.restrictScalars_injective ℚ
      (mul_left_cancel (inv_injective (congrArg Subtype.val eq))), ?_⟩
    rintro ⟨u, hu⟩
    refine ⟨{ (g * u⁻¹) with commutes' := fun x => ?_ }, ?_⟩
    · change g (u⁻¹ (s.incl x)) = s.incl x
      rw [s.mem_colors.mp hu, ← s.mem_colors.mp hg]
      exact g.apply_symm_apply _
    · apply Subtype.ext
      change (g⁻¹ * (g * u⁻¹))⁻¹ = u
      rw [inv_mul_cancel_left, inv_inv]
  have H := Nat.card_congr (Equiv.ofBijective f h)
  rw [IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card, Fintype.card_coe] at H
  rw [← H]
  exact Module.finrank_mul_finrank ℚ s.K F

lemma cast_deg_pos : (0 : ℝ) < s.deg := Nat.cast_pos.mpr s.deg_pos

@[simp] lemma colors_single (g : F.G) : (single F g).colors = {g} := by
  ext b
  rw [mem_colors, Finset.mem_singleton]
  exact ⟨fun h => inv_injective (AlgEquiv.ext h), fun he => by subst b; exact fun _ => rfl⟩

@[simp] lemma deg_single (g : F.G) : (single F g).deg = F.degree := rfl

@[simp] lemma deg_ofTint (t) (ht : t.Good F) : (ofTint t ht).deg = t.deg := by
  cases t
  · exact IntermediateField.finrank_bot
  · rfl

@[simp] lemma colors_ofTint (t) (ht : t.Good F) : (ofTint t ht).colors = t.fiber F := by
  ext b
  rw [mem_colors]
  cases t with
  | all =>
    rw [iff_true_intro (Tint.mem_fiber_all _), iff_true]
    rintro ⟨_, q, rfl⟩
    exact b⁻¹.commutes q
  | single L g =>
    change L ≤ F at ht
    rw [Tint.mem_fiber_single ht]
    change (∀ x : L, b⁻¹ (Level.incl ht x) = Level.incl ht (g⁻¹ x)) ↔ _
    simp only [← Level.incl_restr, map_inv]
    exact ⟨fun h => inv_injective (AlgEquiv.ext fun z => (Level.incl ht).injective (h z)),
      fun he => by rw [he]; exact fun _ => rfl⟩

variable {σ : Scale} (c : Coords σ)

lemma units_nonneg : 0 ≤ s.units c :=
  div_nonneg (mul_nonneg c.volume_nonneg (Nat.cast_nonneg _)) s.cast_deg_pos.le

lemma units_eq : s.units c = s.colors.card * c.volume := by
  rw [units, cap, ← s.card_colors, Nat.cast_mul, div_eq_iff s.cast_deg_pos.ne']
  ring

@[simp] lemma units_single (g : F.G) : (single F g).units c = c.volume := by
  simp [units_eq]

lemma units_ofTint (t) (ht : t.Good F) : (ofTint t ht).units c = cap F c / t.deg := by
  simp [units]

end Shade

namespace Tariff

/-- Absolute choice of generators height bound, for the tariff charge
in period tests (uniform through the level tower). -/
def gens (K : IntermediateField ℚ Qbar) : ℝ :=
  if h : ∃ H, Generators K H then h.choose else 1

lemma gens_spec (K : IntermediateField ℚ Qbar) [NumberField K] : Generators K (gens K) := by
  rw [gens, _root_.dite_eq_left (Generators.exists_bound K)]
  exact Exists.choose_spec _

lemma gens_pos (K : IntermediateField ℚ Qbar) : 0 < gens K := by
  unfold gens
  split
  · exact Generators.pos (Exists.choose_spec _)
  · exact zero_lt_one

def r (t : Tariff) : Option Level → ℝ
  | none => t.C * (1:ℕ) ^ t.A * gens ⊥
  | some L => t.C * (L.degree : ℝ) ^ t.A * gens L.toIntermediateField

lemma r_pos (t : Tariff) (o) : 0 < t.r o := by
  cases o with
  | none => simpa [r] using mul_pos t.pos (gens_pos ⊥)
  | some L =>
    exact mul_pos (mul_pos t.pos <| pow_pos (Nat.cast_pos.mpr L.degree_pos) _) (gens_pos _)

lemma price_ofTint {σ : Scale} (t : Tariff) (c : Coords σ) (w) (B)
    (x) (hx : x.Good F) :
    let s := Shade.ofTint x hx
    t.price s (gens s.K) B (s.units c) w = cap F c * B.bound x t.r w := by
  simp only [price, Shade.units_ofTint, error, Shade.deg_ofTint, FreqBox.bound]
  have he : t.r x.level = t.C * (x.deg : ℝ) ^ t.A * gens (Shade.ofTint x hx).K := by
    cases x <;> rfl
  rw [he]
  ring

end Tariff

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model
