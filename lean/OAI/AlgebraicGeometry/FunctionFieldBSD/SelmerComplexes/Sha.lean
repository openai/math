module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.Sequence
public import OAI.AlgebraicGeometry.FunctionFieldBSD.TateShafarevich.Spec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.DualAbelianFamily
public import OAI.AlgebraicGeometry.FunctionFieldBSD.GlobalFunctionFields.LineLocal

/-!
# The rightmost term of the low exact sequence
-/

public noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Sel

attribute [local irreducible] CxSh.sectionCx CxSh.Arrow.rg AbSh.Arrow.H

private lemma restrict_zero {X Y T : Scheme} [IsLocallyNoetherian T]
    (A : AGp T) (s : X ⟶ T) (t : Y ⟶ T) (i : Y ⟶ X) (hi : i ≫ s = t)
    (x : (A.et (𝟙 _)).H 1) (hx : (A.etPull s (Category.comp_id _)).H 1 x = 0) :
    (A.etPull t (Category.comp_id _)).H 1 x = 0 := by
  subst t
  rw [← A.etPull_comp s (Category.comp_id _) i rfl,
    AbSh.Arrow.comp_H, AddMonoidHom.comp_apply, hx, map_zero]

open La Line

variable {p : ℕ} [Fact p.Prime]

lemma mem_endKer (A : AGp (Sp (G p))) (x) :
    x ∈ (win p).endKer A ↔ ∀ v, (A.pocket.bank.res v).H 1 x = 0 := by
  have e (v) : Sp.map (localEquiv p v).toRingHom ≫ Sp.map (endpt p v).loc ≫ (win p).η =
      (tip p v).hom := by
    change _ ≫ _ ≫ Sp.map (generic p) = _
    rw [← Sp.map_comp, ← Sp.map_comp, localEquiv_generic]
    rfl
  simp only [Window.endKer, AddSubgroup.mem_iInf, AddMonoidHom.mem_ker, Pocket.H_res]
  constructor
  · intro h v
    have hv : endpt p v ∈ (win p).ends := Finset.mem_map.mpr ⟨v,Finset.mem_univ _,rfl⟩
    exact restrict_zero A _ _ _ (e v) x (h _ hv)
  · intro h w hw
    obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp hw
    refine restrict_zero A (tip p v).hom _ (Sp.map (localEquiv p v).symm.toRingHom) ?_ x (h v)
    rw [← e, ← Category.assoc, ← Sp.map_comp]
    rw [RingEquiv.symm_toRingHom_comp_toRingHom, Sp.map_id, Category.id_comp]
    rfl

lemma Condition.sha [ShaOpen] (f : Family (win p)) (D : Condition f.A) :
    Nonempty ((D.diffMap.H 1).ker ≃+ (B p).Sha f.Aη) := by
  obtain ⟨e⟩ := ShaOpen.ends (win p) f.A f.dual.left.toGood f.dual.left.proper _ f.aη
  obtain ⟨k⟩ := D.sealAr.diagram.ker_equiv (i := 1) (fun v => by
    have : Subsingleton ((D.sealAr.diagram.D v).E 1) :=
      Cx.single.subsingleton (by decide)
    infer_instance) ((win p).endKer f.A) (mem_endKer f.A)
  exact ⟨k.trans e.symm⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Sel
