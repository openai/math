module

public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.StandardPart
public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.RealClosure
import OAI.NumberTheory.Transcendence.PeriodLemmas.RealTheory.RCF
public import Mathlib.Algebra.Order.Field.Subfield

/-!
# Embedding the reals
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Nonstandard

/-!
We use the `Scale.panel` theorem from
`OAI.NumberTheory.Transcendence.PeriodLemmas.RealTheory.RCF` (credits as there and project-wide).
-/

open OAI.NumberTheory.Transcendence.PeriodLemmas.RealTheory

open Polynomial in
private theorem rcf_top {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [IsRealClosed K] : IsRealClosed (⊤ : Subfield K) := by
  let F : Subfield K := ⊤
  change IsRealClosed F
  apply IsRealClosed.of_linearOrderedField
  · intro x hx
    obtain ⟨y,hy⟩ := IsSquare.of_nonneg (show 0 ≤ (x : K) from hx)
    exact ⟨⟨y,trivial⟩, Subtype.ext hy⟩
  · intro p hp
    obtain ⟨y,hy⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree (f := p.map F.subtype)
      (by simpa)
    let x : F := ⟨y,trivial⟩
    refine ⟨x, ?_⟩
    rw [IsRoot, ← map_eq_zero F.subtype, ← eval_map_apply]
    exact hy

variable [M : World] [Arith M]

/-- The subring of limited elements. -/
def limitedSubring : Subring (★ ℝ) where
  carrier := {x | Limited x}
  zero_mem' := Limited.zero
  one_mem' := Limited.one
  add_mem' := Limited.add
  neg_mem' := Limited.neg
  mul_mem' := Limited.mul

def stHom : limitedSubring →+*o ℝ where
  toFun x := st x
  map_zero' := st_zero
  map_one' := st_one
  map_add' x y := Limited.st_add x.property y.property
  map_mul' x y := Limited.st_mul x.property y.property
  monotone' := fun x y => Limited.st_mono x.property y.property

private def scale : Scale (★ ℝ) where
  ring := limitedSubring
  mono := fun h hy => Limited.of_abs_le (Limited.abs hy) h

private theorem tiny_of_scale {x : ★ ℝ} (hx : scale.Tiny x) : Tiny x := by
  by_contra h
  exact hx ⟨fun h0 => h (h0.symm ▸ Tiny.zero), limited_inv h⟩

/--
There is an ordered field embedding of ℝ, even prescribed on an
arbitrary limited subfield via standard part.
-/
theorem exists_embed_extending (K : Subfield (★ ℝ)) (hK : ∀ x ∈ K, Limited x) :
    ∃ f : ℝ →+*o ★ ℝ, ∀ x ∈ K, f (st x) = x := by
  have : IsRealClosed (⊤ : Subfield (★ ℝ)) := rcf_top
  obtain ⟨A,hKA,p⟩ := Scale.panel (show scale.Small K from fun x hx => hK x hx) le_top
  let g : A →+*o ℝ := {
    toFun := fun x => st x
    map_zero' := st_zero
    map_one' := st_one
    map_add' := fun x y => Limited.st_add (p.small x.property) (p.small y.property)
    map_mul' := fun x y => Limited.st_mul (p.small x.property) (p.small y.property)
    monotone' := fun x y => Limited.st_mono (p.small x.property) (p.small y.property) }
  have hsurj : Function.Surjective g := by
    intro r
    obtain ⟨x,hx,rfl⟩ := exists_st r
    obtain ⟨y,hy,hxy⟩ := p.snap (show x ∈ (⊤ : Subfield _) from trivial) hx
    exact ⟨⟨y,hy⟩, ((st_eq_iff_tiny_sub hx (p.small hy)).mpr (tiny_of_scale hxy)).symm⟩
  let e := (RingEquiv.ofBijective g.toRingHom ⟨g.toRingHom.injective,hsurj⟩).symm
  have he (x : A) : e (st x) = x := e.apply_symm_apply x

  have m : Monotone e := by
    intro x y h
    by_contra! hl
    have sm : StrictMono g := g.monotone'.strictMono_of_injective g.toRingHom.injective
    have h' : e.symm (e y) < e.symm (e x) := sm hl
    simp only [RingEquiv.symm_apply_apply] at h'
    exact h.not_gt h'
  let f : ℝ →+*o ★ ℝ := { A.subtype.comp e.toRingHom with monotone' := fun _ _ h => m h }
  exact ⟨f, fun x hx => congrArg Subtype.val (he ⟨x,hKA hx⟩)⟩

theorem exists_embed : Nonempty (ℝ →+*o ★ ℝ) :=
  let ⟨f,_⟩ := exists_embed_extending ⊥ (fun _ hx => scale.small_bot hx)
  ⟨f⟩

/-- An arbitrary such embedding. There is no reason to expect it to
match interpretations of real symbols; it is external. -/
def realEmbed : ℝ →+*o ★ ℝ :=
  Classical.choice exists_embed

end OAI.AlgebraicGeometry.ZilberPink.Nonstandard
