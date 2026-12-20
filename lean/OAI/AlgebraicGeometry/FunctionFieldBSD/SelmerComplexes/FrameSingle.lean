module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.FrameAPI
public import OAI.NumberTheory.Transcendence.Geo.Topos.AbSingle

/-!
# Descent criterion for a group in degree zero
-/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence Cx
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Sel.Frame

lemma qiso_mf_lift {X : Cx} {Y : Cx} {Z : Cx} {T : Cx}
    {f : X ⟶ₖ Y} {g : Y ⟶ₖ Z} (s : Cx.ShortExact f g)
    (j : Z ⟶ₖ T) (n : ℕ) (hj : (j.mf n).Qiso) :
    let a : X ⟶ₖ fiber (j.comp g) := fiber.lift f
      (.ofEq (by rw [Cx.Hom.comp_assoc, s.comp_eq_zero, Cx.Hom.comp_zero]))
    (a.mf n).Qiso := by
  intro a
  let b : fiber (g.mf n) ⟶ₖ fiber ((j.comp g).mf n) :=
    fiber.map (.id _) (j.mf n) rfl
  have sq : (n • Cx.Hom.id _).comp (j.comp g) =
      (j.comp g).comp (n • Cx.Hom.id _) := by ext; simp
  rw [show a.mf n =
    (fiber.swap sq).comp (b.comp (s.mf n).toFiber) by
      apply Cx.Hom.ext; intro i x; simp [a,b,Cx.Hom.mf]; rfl]
  exact (fiber.qiso_swap sq).comp
    ((fiber.qiso_map _ Cx.Hom.qiso_id hj).comp (s.mf n).qiso_toFiber)

universe u
variable {A B : Type u} [AddCommGroup A] [AddCommGroup B]
    (r : A →+ B) (φ : B →+ B) (h : ∀ x, φ (r x) = r x)

abbrev point : Frame where
  ar := single 0 A
  geo := single 0 B
  Φ := single.map 0 φ
  res := single.map 0 r
  comm := by ext; apply h

lemma good_point (hinj : Function.Injective r)
    (he : Function.Exact r (AddMonoidHom.id B - φ))
    (hc : ∀ n : ℕ, 0 < n →
      Function.Bijective fun x : B ⧸ (AddMonoidHom.id B - φ).range => n • x) :
    (point r φ h).Good := by
  let d := AddMonoidHom.id B - φ
  have s := single.shortExact_map 0 r d.rangeRestrict hinj
    (fun x => (Subtype.ext_iff).trans (he x)) d.rangeRestrict_surjective
  intro n _
  apply qiso_mf_lift s (single.map _ d.range.subtype) n
  have t := single.shortExact_map 0 d.range.subtype (QuotientAddGroup.mk' d.range)
    d.range.subtype_injective
    (fun x => by rw [Set.mem_range, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]; simp)
    (QuotientAddGroup.mk'_surjective _)
  apply (t.mf n).qiso_f_iff.mpr
  apply fiber.acyclic_iff.mpr
  apply Hom.qiso_of_bijective
  intro i
  constructor
  · intro x y hxy
    exact single.ext ((hc n (NeZero.pos n)).1 (congrArg single.val hxy))
  · intro y
    by_cases e : i = 0
    · subst i
      obtain ⟨x,hx⟩ := (hc n (NeZero.pos n)).2 (single.val y)
      exact ⟨single.mk _ x, single.ext hx⟩
    · exact ⟨0, (single.subsingleton e).allEq ..⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Sel.Frame
