module

public import Mathlib.Topology.Algebra.Group.Basic
public import OAI.NumberTheory.Langlands.FRep.SelmerMap

/-!
# Germs modulo boundaries

To represent direct limits by restriction, it is convenient to have a single receiving
vector space at the base of the tower. We can use **all** cochain germs modulo boundaries
and take images of cocycle spaces there.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FRep

open Topology Filter

variable {k G H : Type} [Field k] [Group G] [Group H] [TopologicalSpace G]
  [TopologicalSpace H] (X : FRep k G)

def germBoundaries : Submodule k (G → X) where
  carrier := {c | ∃ x, ∀ᶠ g in 𝓝 1, c g = X.ρ g x - x}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro c d ⟨x, hx⟩ ⟨y, hy⟩
    refine ⟨x + y, ?_⟩
    filter_upwards [hx, hy] with g hg hg'
    simp [hg,hg']; abel
  smul_mem' := by
    rintro a c ⟨x,hx⟩
    refine ⟨a • x, ?_⟩
    filter_upwards [hx] with g hg
    simp [hg, smul_sub]

def Germ : Type := (G → X) ⧸ X.germBoundaries

instance : AddCommGroup X.Germ := inferInstanceAs (AddCommGroup ((G → X) ⧸ X.germBoundaries))
instance : Module k X.Germ := inferInstanceAs (Module k ((G → X) ⧸ X.germBoundaries))

def germ : (G → X) →ₗ[k] X.Germ := X.germBoundaries.mkQ

lemma germ_surjective : Function.Surjective X.germ := X.germBoundaries.mkQ_surjective

lemma germ_eq_zero (c : G → X) :
    X.germ c = 0 ↔ ∃ x, ∀ᶠ g in 𝓝 1, c g = X.ρ g x - x :=
  Submodule.Quotient.mk_eq_zero _

lemma germ_eq (c d : G → X) :
    X.germ c = X.germ d ↔ ∃ x, ∀ᶠ g in 𝓝 1, c g - d g = X.ρ g x - x := by
  rw [← sub_eq_zero, ← map_sub]
  exact X.germ_eq_zero (c-d)

lemma germ_congr {c d : G → X} (h : c =ᶠ[𝓝 1] d) : X.germ c = X.germ d := by
  rw [germ_eq]
  exact ⟨0,h.mono fun g hg => by simp [hg]⟩

namespace Germ
variable {X}

@[elab_as_elim] lemma inductionOn {motive : X.Germ → Prop} (g : X.Germ)
    (mk : ∀ c, motive (X.germ c)) : motive g := by
  obtain ⟨c,rfl⟩ := X.germ_surjective g
  exact mk c

def lift {M : Type*} [AddCommGroup M] [Module k M]
    (f : (G → X) →ₗ[k] M)
    (h : ∀ (c : G → X) x, (∀ᶠ g in 𝓝 1, c g = X.ρ g x - x) → f c = 0) :
    X.Germ →ₗ[k] M :=
  X.germBoundaries.liftQ f (by rintro c ⟨x,hx⟩; exact h c x hx)

end Germ

variable {Y : FRep k H}

def mapGerm (i : H → G) (hi : Tendsto i (𝓝 1) (𝓝 1))
    (f : X →ₗ[k] Y) (hf : ∀ x, ∀ᶠ h in 𝓝 1, f (X.ρ (i h) x) = Y.ρ h (f x)) :
    X.Germ →ₗ[k] Y.Germ :=
  let e : (G → X) →ₗ[k] (H → Y) :=
    { toFun := fun c h => f (c (i h))
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  Germ.lift (Y.germ ∘ₗ e) (by
    intro c x hx
    rw [LinearMap.comp_apply, Y.germ_eq_zero]
    refine ⟨f x, ?_⟩
    filter_upwards [hi.eventually hx, hf x] with h hh he
    change f (c (i h)) = _
    rw [hh, map_sub, he])

@[simp] lemma mapGerm_germ (i : H → G) (hi) (f : X →ₗ[k] Y) (hf) (c) :
    X.mapGerm i hi f hf (X.germ c) = Y.germ (fun h => f (c (i h))) := rfl

def resGerm (i : H →* G) (hi : Continuous i) : X.Germ →ₗ[k] (X.comp i).Germ :=
  X.mapGerm i (by simpa using hi.tendsto 1) LinearMap.id (fun _ => .of_forall fun _ => rfl)

@[simp] lemma resGerm_germ (i : H →* G) (hi) (c) :
    X.resGerm i hi (X.germ c) = (X.comp i).germ (fun h => c (i h)) := rfl

lemma bijective_resGerm (i : H →* G) (hi : IsOpenEmbedding i) :
    Function.Bijective (X.resGerm i hi.continuous) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro z
    induction z using Germ.inductionOn with
    | mk c =>
      rw [resGerm_germ, germ_eq_zero, germ_eq_zero]
      have he : Filter.map i (𝓝 1) = 𝓝 1 := by simpa using hi.map_nhds_eq 1
      rw [← he]
      simp_rw [eventually_map]
      exact id
  · obtain ⟨j,hj⟩ := hi.injective.hasLeftInverse
    intro z
    induction z using Germ.inductionOn with
    | mk c =>
      refine ⟨X.germ (c ∘ j), ?_⟩
      rw [resGerm_germ]
      congr 1
      funext h
      exact congrArg _ (hj h)

def locGerm (i : H →* G) (hi : IsOpenEmbedding i) : X.Germ ≃ₗ[k] (X.comp i).Germ :=
  LinearEquiv.ofBijective _ (X.bijective_resGerm i hi)

@[simp] lemma locGerm_apply (i : H →* G) (hi : IsOpenEmbedding i) (z) :
    X.locGerm i hi z = X.resGerm i hi.continuous z := rfl

section
variable [TopologicalSpace k] [IsTopologicalRing k]

/-- Underlying germ of a class. -/
def germH1 : X.H1 →ₗ[k] X.Germ :=
  let e : X.Z1 →ₗ[k] (G → X) :=
    ⟨⟨fun c => c, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  H1.lift (X.germ ∘ₗ e) (fun _ x hx => (X.germ_eq_zero _).2 ⟨x,.of_forall hx⟩)

@[simp] lemma germH1_mkH1 (c) : X.germH1 (X.mkH1 c) = X.germ c := rfl

lemma germH1_res (i : H →* G) (hi : Continuous i) (z) :
    (X.comp i).germH1 (X.resH1 i hi z) = X.resGerm i hi (X.germH1 z) := by
  induction z using H1.inductionOn; rfl

/-- Insert level cohomology in the common germ space. -/
def atGerm (i : H →* G) (hi : IsOpenEmbedding i) :
    (X.comp i).H1 →ₗ[k] X.Germ :=
  (X.locGerm i hi).symm.toLinearMap ∘ₗ (X.comp i).germH1

lemma resGerm_atGerm (i : H →* G) (hi : IsOpenEmbedding i) (z) :
    X.resGerm i hi.continuous (X.atGerm i hi z) = (X.comp i).germH1 z :=
  (X.locGerm i hi).apply_symm_apply _

lemma atGerm_res (i : H →* G) (hi : IsOpenEmbedding i) (z) :
    X.atGerm i hi (X.resH1 i hi.continuous z) = X.germH1 z := by
  apply (X.bijective_resGerm i hi).1
  rw [resGerm_atGerm, germH1_res]

end

section
variable [IsTopologicalGroup G]

/-- Action on germs by conjugation. -/
def germRep : Representation k G X.Germ where
  toFun g := X.mapGerm (fun a => g⁻¹ * a * g)
    (by
      have : Continuous (fun a => g⁻¹ * a * g) := by fun_prop
      simpa using this.tendsto 1)
    (X.ρ g)
    (fun x => .of_forall fun a => by
      rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul]
      rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul])
  map_one' := by
    apply LinearMap.ext
    intro z
    induction z using Germ.inductionOn
    simp
  map_mul' := by
    intro g h
    apply LinearMap.ext
    intro z
    induction z using Germ.inductionOn
    simp [mul_assoc]

@[simp] lemma germRep_germ (g : G) (c) :
    X.germRep g (X.germ c) =
      X.germ (fun a => X.ρ g (c (g⁻¹ * a * g))) := rfl

lemma germRep_res [IsTopologicalGroup H]
    (i : H →* G) (hi : Continuous i) (h : H) (z) :
    (X.comp i).germRep h (X.resGerm i hi z) =
      X.resGerm i hi (X.germRep (i h) z) := by
  induction z using Germ.inductionOn
  rw [resGerm_germ, germRep_germ, germRep_germ, resGerm_germ]
  congr 1
  funext b
  rw [map_mul, map_mul, map_inv]
  rfl

variable [TopologicalSpace k] [IsTopologicalRing k]

lemma germH1_fixed (g : G) (z) :
    X.germRep g (X.germH1 z) = X.germH1 z := by
  induction z using H1.inductionOn with
  | mk c =>
    rw [germH1_mkH1, germRep_germ, germ_eq]
    refine ⟨c g, .of_forall fun a => ?_⟩
    have : c g + X.ρ g (c (g⁻¹ * a * g)) = c a + X.ρ a (c g) := by
      rw [← c.map_mul, ← c.map_mul]
      simp [← mul_assoc]
    exact sub_eq_sub_iff_add_eq_add.mpr (by simpa only [add_comm] using this)

lemma atGerm_fixed [IsTopologicalGroup H]
    (i : H →* G) (hi : IsOpenEmbedding i) (h : H) (z) :
    X.germRep (i h) (X.atGerm i hi z) = X.atGerm i hi z := by
  apply (X.bijective_resGerm i hi).1
  rw [← germRep_res, resGerm_atGerm, germH1_fixed]

end

end OAI.NumberTheory.Langlands.FRep
