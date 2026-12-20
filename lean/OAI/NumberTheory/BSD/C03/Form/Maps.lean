module

public import OAI.NumberTheory.BSD.C03.Form.Transport
public import OAI.NumberTheory.BSD.C03.Faithful
import OAI.NumberTheory.BSD.Cat.Exact

/-!
# Forms and faithfulness

The poset of forms has strict mass function. Transport by a generic iso
characterizes liftability to a bundle iso, and
`B.bundleIso : B ≅ᵦ B.form.bundle` is an isomorphism over the identity.

We also give integral-map criteria:
* after an inclusion, by range;
* after a surjection, by descent;
* after a pair of maps jointly surjective, by descent on both.
-/

noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj Function

namespace OAI.NumberTheory.BSD.AC
variable {A : AC} {X Y : A.G.Obj}

@[expose] public section

namespace Bundle

/-- A generic iso whose transport respects forms comes from a bundle iso.
For the converse, see `Iso.form_transport`. -/
def transportFormIso (B D : A.Bundle) (e : B.fiber ≅ₒ D.fiber)
    (h : B.form.transport e = D.form) : B ≅ᵦ D :=
  B.ofIntegralIso D e
    ((B.form_integral ..).mp (Form.transport_eq_iff.mp h).1)
    ((D.form_integral ..).mp (Form.transport_eq_iff.mp h).2)

@[simp] theorem transportFormIso_fiber (B D : A.Bundle) (e : B.fiber ≅ₒ D.fiber)
    (h : B.form.transport e = D.form) :
    (B.transportFormIso D e h).fiber = e := rfl

/-- Isomorphism with the bundle representing the form. -/
def bundleIso (B : A.Bundle) : B ≅ᵦ B.form.bundle :=
  B.transportFormIso _ (.refl _) (by rw [Form.transport_refl, Form.bundle_form])

@[simp] theorem bundleIso_fiber (B : A.Bundle) :
    B.bundleIso.fiber = Obj.Iso.refl _ := rfl

@[simp] theorem form_mass (B : A.Bundle) :
    B.form.mass = B.mass :=
  B.bundleIso.mass_eq.symm

end Bundle

namespace Form

@[simp] theorem mass_transport (L : A.Form X) (e : X ≅ₒ Y) :
    (L.transport e).mass = L.mass := by
  rw [transport, Bundle.form_mass]
  rfl

theorem Integral.mass_le {L : A.Form X} {M : A.Form Y}
    {f : X ⟶ₒ Y} (h : L.Integral M f) (hf : Bijective f) :
    L.mass ≤ M.mass :=
  Bundle.Integral.mass_le h hf

theorem Integral.symm {L : A.Form X} {M : A.Form Y}
    {e : X ≅ₒ Y} (h : L.Integral M e.hom) (hd : M.mass ≤ L.mass) :
    M.Integral L e.symm.hom :=
  Bundle.Integral.symm h hd

theorem mass_mono : Monotone (mass (A := A) (X := X)) :=
  fun _ _ h => (le_def.mp h).mass_le bijective_id

theorem eq_of_le_of_mass_le {L M : A.Form X} (h : L ≤ M) (hd : M.mass ≤ L.mass) : L = M := by
  apply h.antisymm
  have g := Integral.symm (e := Iso.refl X) (le_def.mp h) hd
  rw [Iso.symm_refl] at g
  exact g

theorem mass_strictMono : StrictMono (mass (A := A) (X := X)) :=
  fun _ _ h => lt_of_not_ge fun hd => h.ne (eq_of_le_of_mass_le h.le hd)

theorem transport_eq_of_integral {L : A.Form X} {M : A.Form Y}
    {e : X ≅ₒ Y} (h : L.Integral M e.hom) (hd : M.mass ≤ L.mass) :
    L.transport e = M :=
  transport_eq_iff.mpr ⟨h, h.symm hd⟩

end Form

namespace Bundle.Hom

variable {B D S : A.Bundle}

/-- Suppose postcomposing `g` with the inclusion `i` gives an integral map `f`.
Then `g` itself is integral iff the image of `f` lands in the image of `i`. -/
theorem integral_iff_range_le (i : B ⟶ᵦ D) (hi : Injective i.obj)
    (f : S ⟶ᵦ D) {g : S.fiber ⟶ₒ B.fiber} (hg : i.fiber.comp g = f.fiber) :
    S.Integral B g ↔ f.obj.range ≤ i.obj.range := by
  constructor
  · intro h
    have eq : i ∘ᵦ h.lift = f := ext_fiber hg
    rw [← eq, comp_obj, Obj.Hom.range_comp]
    exact Obj.Hom.map_le_range ..
  · intro h
    let e := i.obj.subIso hi rfl
    let f' : S ⟶ᵦ B := S.ofObj B (e.symm.hom.comp (f.obj.restrict _ h))
    have eq : i ∘ᵦ f' = f := by
      apply ext
      apply Obj.Hom.ext
      intro x
      exact congrArg i.obj.range.incl
        (e.apply_symm_apply (f.obj.restrict _ h x))
    have : g = f'.fiber :=
      (Obj.Hom.cancel_left (i.injective_iff.mpr hi)).mp
        (hg.trans (congrArg fiber eq).symm)
    exact this.symm ▸ f'.integral

/-- If `p` is a surjection, `g` is integral as soon as `g ∘ p` is. -/
theorem integral_desc (p : S ⟶ᵦ B) (hp : Surjective p.obj) {g : B.fiber ⟶ₒ D.fiber}
    (h : S.Integral D (g.comp p.fiber)) : B.Integral D g := by
  let f := h.lift
  have le : p.obj.ker ≤ f.obj.ker := by
    -- Restriction to the kernel vanishes. Work with the kernel as an
    -- auxiliary bundle to easily check this on the generic fiber.
    let K := Bundle.mkObj A p.obj.ker.sub (S.free.sub _)
    let i : K ⟶ᵦ S := K.ofObj S p.obj.ker.incl
    have eq : p ∘ᵦ i = 0 := by
      apply ext
      exact Obj.Hom.ext p.obj.ker.incl_mem
    have eq' : f ∘ᵦ i = 0 := by
      apply ext_fiber
      change g.comp (p ∘ᵦ i).fiber = 0
      rw [eq, zero_fiber, Obj.Hom.comp_zero]
    rw [← p.obj.ker.range_incl, Obj.Hom.range_le_ker]
    exact congrArg obj eq'
  let e := p.obj.quotIso hp rfl
  let q : B ⟶ᵦ D := B.ofObj D ((f.obj.descend p.obj.ker le).comp e.symm.hom)
  have eq : q ∘ᵦ p = f := by
    apply ext
    apply Obj.Hom.ext
    intro x
    change f.obj.descend p.obj.ker le (e.symm (p.obj x)) = _
    rw [show p.obj x = e (p.obj.ker.proj x) by simp [e],
        Obj.Iso.symm_apply_apply, Obj.Hom.descend_proj]
  have eq' : q.fiber = g :=
    (Obj.Hom.cancel_right (p.surjective_fiber hp)).mp (congrArg fiber eq)
  exact eq' ▸ q.integral

/-- Descent of integrality along two jointly surjective arrows. -/
theorem integral_desc₂ {T : A.Bundle} (p : S ⟶ᵦ B) (q : T ⟶ᵦ B)
    (hs : p.obj.range ⊔ q.obj.range = ⊤) {g : B.fiber ⟶ₒ D.fiber}
    (hp : S.Integral D (g.comp p.fiber)) (hq : T.Integral D (g.comp q.fiber)) :
    B.Integral D g := by
  let K := Bundle.mkObj A (S.obj ×ₒ T.obj) (S.free.prod T.free)
  let a := K.ofObj S (S.obj.fst T.obj)
  let b := K.ofObj T (S.obj.snd T.obj)
  apply integral_desc (p ∘ᵦ a + q ∘ᵦ b)
  · -- Surjective
    intro x
    have hx : x ∈ p.obj.range ⊔ q.obj.range := hs ▸ Obj.Cut.mem_top
    obtain ⟨_,hy,_,hz,e⟩ := Obj.Cut.mem_sup.mp hx
    obtain ⟨y,rfl⟩ := Obj.Hom.mem_range.mp hy
    obtain ⟨z,rfl⟩ := Obj.Hom.mem_range.mp hz
    exact ⟨(y,z), e⟩
  · rw [add_fiber, comp_fiber, comp_fiber, Obj.Hom.comp_add]
    exact (hp.comp a.integral).add (hq.comp b.integral)

end Bundle.Hom

end
end OAI.NumberTheory.BSD.AC
