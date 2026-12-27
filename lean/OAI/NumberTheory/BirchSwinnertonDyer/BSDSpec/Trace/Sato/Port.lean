module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Component
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Cable
import OAI.NumberTheory.BirchSwinnertonDyer.Crew
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.MONComponent

/-!
# MT in endomorphism spaces and even tensor powers
-/

@[expose] public section
noncomputable section

/-! ## Outputs of component descent -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSDSpec.Trace.Sato
open BSD _root_.Matrix Matrix Filter Module Common Abelian
open scoped Kronecker Topology

variable {K : Type} [Field K] [NumberField K] [Places K]
  {n : Type} [Fintype n] [DecidableEq n]
  {V : Stack (Galois K) n} {ok : (standard K).V → Prop}
  {P : Matrix n n ℤ} {r : Rotor n} (s : Stow V ok P r)

abbrev coreCity (V : Stack (Galois K) n) : Subgroup (GL n ℂ) :=
  component (domain V)

omit [NumberField K] [Places K] in
theorem city_le (V : Stack (Galois K) n) : coreCity V ≤ domain V :=
  component_le _

namespace Stow
include s

/-- The two Hodge tensor inputs. -/
theorem counsel : Counsel V r := by
  exact Sato.counsel s.fan.toGlows s.ship

theorem full : OverQ (domain V) ∧ ∀ c, domain V = zcl (V c).range :=
  have h := recover s.fan.toGlows s.counsel
  ⟨h.1, fun c => (h.2 c).1⟩

theorem city : OverQ (coreCity V) :=
  ((recover s.fan.toGlows s.counsel).2 little).2

theorem fixed_core (c : View) {d} (t : Loom n d) :
    (∀ᶠ g in 𝓝 1, sends (V c g) t t) ↔ ∀ x ∈ coreCity V, sends x t t := by
  unfold coreCity
  rw [s.full.2 c]
  exact fixed_district s.fan.toGlows c t

/-- By MT, rotations lie in connected monodromy; tensors commuting
with the connected group are thus Hodge-invariant. -/
theorem rotated {d} {t : Loom n d} (h : ∀ x ∈ coreCity V, sends x t t) :
    Rotates r t := fun z =>
  h (s.rotatesUnit z).unit ((s.counsel.mumford little _).mpr fun _ _ ht => ht.2 z)

end Stow

end BSDSpec.Trace.Sato

/-! ## MT in even powers -/

namespace BSDSpec.Trace.Sato
open BSD _root_.Matrix Matrix Filter Module Common Abelian
open scoped Kronecker Topology

namespace Stow

variable {K : Type} [Field K] [NumberField K] [Places K]
  {n : Type} [Fintype n] [DecidableEq n]
  {V : Stack (Galois K) n} {ok : (standard K).V → Prop}
  {P : Matrix n n ℤ} {r : Rotor n} (s : Stow V ok P r)
  {d : ℕ} {y : Ix n (2*d) → ℂ}

include s

/-- Every local Tate tensor lies in the span of all rational Hodge
tensors here (even-degree cohomology powers, implicit twist). -/
theorem warp {c} (hy : Adrift V c y) :
    y ∈ Submodule.span ℂ {x : Ix n (2*d) → ℂ | (∀ i, x i ∈ qq) ∧ Ra r x} := by
  obtain ⟨w⟩ := s.wrapping d
  obtain ⟨t, rfl⟩ := w.wire.surjective y
  rw [w.adrift, s.fixed_core] at hy
  refine (Submodule.map_span_le w.wire.toLinearMap _ _).mpr ?_ ⟨t, s.city.span t hy, rfl⟩
  exact fun u ⟨hi, hu⟩ => Submodule.subset_span ⟨w.rat u hi, (w.ra u).mpr (s.rotated hu)⟩

/-- Conversely all those tensors are locally Tate, in every view. -/
theorem eve_row (hy : ∀ i, y i ∈ qq) (hr : Ra r y) (c) : Adrift V c y := by
  obtain ⟨w⟩ := s.wrapping d
  obtain ⟨t, rfl⟩ := w.wire.surjective y
  rw [w.ra] at hr
  rw [w.adrift, s.fixed_core]
  -- Clear denominators via spanning on the line.
  let L := Submodule.span ℂ {t}
  have stable : ∀ x ∈ L, ∀ f : ℂ →ₗ[ℚ] ℂ, x.map f ∈ L := by
    intro x hx f
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    refine Submodule.mem_span_singleton.mpr ⟨f a, w.wire.injective ?_⟩
    rw [w.map, map_smul, map_smul]
    ext i
    obtain ⟨q, hq⟩ := hy i
    change (q : ℂ) = _ at hq
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, ← hq]
    simpa [Rat.smul_def, mul_comm] using (f.map_smul q a).symm
  suffices t ∈ mates (tpow d (coreCity V).subtype) from fun x hx => this ⟨x, hx⟩
  refine Submodule.span_le.mpr ?_ (spanning L stable (Submodule.subset_span rfl))
  rintro u ⟨hi, hu⟩ x
  have ru : Rotates r u := by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
    exact fun z => by rw [Matrix.mul_smul, hr z, Matrix.smul_mul]
  exact (s.counsel.mumford little x.val).mp x.prop d u ⟨hi, ru⟩

theorem eve_col (hy : ∀ i, y i ∈ qq) (hr : ∀ z, mpow _ (r z) *ᵥ y = y) (c) :
    ∀ᶠ g in 𝓝 1, mpow _ (V c g).val *ᵥ y = cyclo K c.ℓ g ^ d • y :=
  (s.adrift_net c y).mp (s.eve_row
    (fun _ => qq.sum_mem fun _ _ => qq.mul_mem (qq.intCast_mem _) (hy _))
    ((s.ra_net y).mpr hr) c)

end Stow

end BSDSpec.Trace.Sato

end OAI.NumberTheory.BirchSwinnertonDyer
