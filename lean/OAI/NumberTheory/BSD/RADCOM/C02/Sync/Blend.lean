module
public import OAI.NumberTheory.BSD.RADCOM.C02.Sync.Passage
public import OAI.NumberTheory.BSD.RADCOM.C02.Sync.Band

/-!
# Passage via uniform mixing
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C02.Sync

open OAI.NumberTheory.HeckeWeil AR G Filter
open scoped Topology

open scoped BigOperators

variable {F : Frame} {ι : Type*} {J : ι → Slots} {A : F}
variable (U : (Σ i, J i) → Web F)

abbrev bundle (i : ι) : Web F := band (fun j => U ⟨i, j⟩)

variable {U}

def packed (x : ∀ a, U a A) (i : ι) : bundle U i A := assemble (fun j => x ⟨i, j⟩)

variable [Copies F] [∀ a, Lat (U a)] [∀ a, Blocks (U a)]
variable {W : Web F} [Lat W] [Blocks W]

namespace Passage
variable (p : Passage (bundle U) W (fun _ => 1))


/-- Mixture passage. -/
def blend : Passage U W (fun _ => 1) where
  filter := comap Sigma.fst p.filter
  positive := .of_forall fun _ => zero_lt_one
  Read f a := p.Read (fun i => 𝔼 j, f ⟨i, j⟩) a
  const _ := by simp only [Fintype.expect_const]; exact p.const _
  add' hf hg := by simp only [Finset.expect_add_distrib]; exact hf.add hg
  mul' c hf := by simp only [← Finset.mul_expect]; exact hf.mul c
  le' hf hg h := hf.le hg ((eventually_comap.mp h).mono fun _ hi =>
    Finset.expect_le_expect fun _ _ => hi _ rfl)
  Rel f x := p.Rel (packed f) x
  total x := by
    obtain ⟨g, hg⟩ := p.total x
    exact ⟨fun a => coord a.2 (g a.1), hg⟩
  cong hx e := hx.cong ((eventually_comap.mp e).mono fun _ hi => ext fun _ => hi _ rfl)
  len' hx := by simp only [div_one]; exact hx.len_one
  dist' {_ _ _ f g} hx hy := by
    simp only [div_one]
    have e := hx.dist_one hy
    simp_rw [band_dist_sq] at e
    exact e
  zero := p.zero
  shift' s hx := hx.shift s
  act' g hx := hx.act g
  ten' hx hy := hx.ten hy
  inf' hx hy := hx.inf hy
  sup' hx hy := hx.sup hy
  stack I _ _ _ hx := p.stack I hx
  mix' I _ _ _ g hx := hx.mix I g

lemma Full.blend {p : Passage (bundle U) W (fun _ => 1)} (hp : p.Full) :
    p.blend.Full := by
  rintro _ f ⟨C, h⟩
  exact hp (packed f) ⟨C, fun _ => band_dist_le (fun _ => h _)⟩

end Passage
end OAI.NumberTheory.BSD.RADCOM.C02.Sync
