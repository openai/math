module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Zip
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Presents

/-!
# Small set of transports
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Plate.QP

open BSD.Common AlgebraicGeometry CategoryTheory

variable {R : Type} [CommRing R]

/-- Landing in a standard projective space. -/
theorem exists_immersion_fin (X : QP R) :
    ∃ (n : ℕ) (i : X ⟶ ps R (Fin n)), IsImmersion i.hom.scheme.left := by
  obtain ⟨I, hI, u, hu⟩ := X.exists_immersion
  obtain ⟨n, _, _, e⟩ := PS.isVeryAmpleClosed R I
  have := e.closed
  let v := LineBundle.Generated.toPS e.generated
  refine ⟨n, ⟨u.hom ≫ v⟩, ?_⟩
  change IsImmersion (u.hom ≫ v).scheme.left
  rw [Sch.scheme_comp, Over.comp_left]
  infer_instance

/-- Small up to isomorphism. -/
theorem has_representatives (R : Type) [CommRing R] :
    ∃ (I : Type) (p : I → QP R), ∀ X, ∃ i, Nonempty (X ≅ p i) := by
  let F := toSch R ⋙ Sch.toOver R
  let P n := F.obj (ps R (Fin n))
  let J := Σ (n : ℕ) (U : (P n).left.Opens), U.toScheme.IdealSheafData
  let model (j : J) := Over.mk (j.2.2.subschemeι ≫ j.2.1.ι ≫ (P j.1).hom)
  let I := {j : J // ∃ X, Nonempty (F.obj X ≅ model j)}
  refine ⟨I, fun i => i.2.choose, fun X => ?_⟩
  suffices ∃ j, Nonempty (F.obj X ≅ model j) by
    obtain ⟨j, e⟩ := this
    let i : I := ⟨j, X, e⟩
    exact ⟨i, ⟨F.preimageIso (e.some ≪≫ i.2.choose_spec.some.symm)⟩⟩
  obtain ⟨n, u, hu⟩ := X.exists_immersion_fin
  let f := u.hom.scheme.left
  let e := asIso f.liftCoborder.toImage
  refine ⟨⟨n, f.coborderRange, f.liftCoborder.ker⟩,
    ⟨Over.isoMk e ?_⟩⟩
  change f.liftCoborder.toImage ≫ f.liftCoborder.imageι ≫
    f.coborderRange.ι ≫ (P n).hom = _
  rw [Scheme.Hom.toImage_imageι_assoc, Scheme.Hom.liftCoborder_ι_assoc]
  exact Over.w _

end BSD.Plate.QP

namespace BSD.Plate.Dia

open CategoryTheory DMat

variable {C : Type*} [Category* C]

private theorem basis_change (D : Dia C) (s : Index) (Y : s.I → C)
    (e : s.I ≃ D.I) (f : ∀ i, Y i ≅ D.X (e i)) (hd : ∀ i, D.deg (e i) = s.deg i) :
    ∃ (d : DMat Y Y) (dg : d.Deg s.deg s.deg 1) (dd : d ≫ₘ d = 0),
      Nonempty (D.Iso ⟨s, Y, d, dg, dd⟩) := by
  let u : DMat Y D.X := single e (fun i => (f i).hom)
  have ud : u.Deg s.deg D.deg 0 := Deg.single (by simp [hd])
  obtain ⟨v,hv⟩ : ∃ v : DMat D.X Y, ∀ i, v (e i) = Word.single ⟨i,(f i).inv⟩ :=
    (Equiv.piCongrLeft _ e).symm.surjective _ |>.imp fun _ h => congrFun h
  have vd : v.Deg D.deg s.deg 0 := by
    intro j
    obtain ⟨i,rfl⟩ := e.surjective j
    rw [hv]
    exact .single (by simp [hd])
  have uv : u ≫ₘ v = DMat.id _ := by
    funext i
    simp [seq_apply, u, hv]
  have vu : v ≫ₘ u = DMat.id _ := by
    funext j
    obtain ⟨i,rfl⟩ := e.surjective j
    simp [seq_apply, u, hv]
  have sq : (u ≫ₘ D.δ ≫ₘ v) ≫ₘ (u ≫ₘ D.δ ≫ₘ v) = 0 := by
    rw [DMat.seq_assoc, DMat.seq_assoc, ← DMat.seq_assoc v, vu, DMat.id_seq,
      ← DMat.seq_assoc D.δ, D.δδ, zero_seq, seq_zero]
  have cl : D.δ ≫ₘ v = v ≫ₘ (u ≫ₘ D.δ ≫ₘ v) := by rw [← DMat.seq_assoc, vu, DMat.id_seq]
  exact ⟨_, ud.seq (D.δ_deg.seq vd), sq,
    ⟨.ofMat (.mk₀ v vd cl) u ud vu uv⟩⟩

private theorem smallWord {α : Type*} [Small.{0} α] : Small.{0} (Word α) :=
  small_of_injective (f := Word.coeff) (fun _ _ e => Word.coeff_ext (congrFun e))

attribute [local instance] smallWord

/-- Small up to isomorphism passes through `Dia`. -/
theorem has_representatives [LocallySmall.{0} C]
    (h : ∃ (I : Type) (p : I → C), ∀ X, ∃ i, Nonempty (X ≅ p i)) :
    ∃ (J : Type) (p : J → Dia C), ∀ D : Dia C, ∃ j, Nonempty (D.Iso (p j)) := by
  obtain ⟨I,F,t⟩ := h
  let J := Σ (n : ℕ) (g : Fin n → ℤ) (x : Fin n → I),
    {d : DMat (F ∘ x) (F ∘ x) // d.Deg g g 1 ∧ d ≫ₘ d = 0}
  let rep (j : J) : Dia C :=
    ⟨.many _ j.2.1, _, j.2.2.2.1, j.2.2.2.2.1, j.2.2.2.2.2⟩
  let s := equivShrink.{0} J
  refine ⟨_, fun j => rep (s.symm j), fun D => ?_⟩
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin D.I
  choose x f using fun i => t (D.X (e.symm i))
  obtain ⟨d,a,b,z⟩ := D.basis_change (.many _ (D.deg ∘ e.symm)) (F ∘ x)
    e.symm (fun i => (f i).some.symm) (fun _ => rfl)
  refine ⟨s ⟨n, _, x, d, a, b⟩, ?_⟩
  beta_reduce
  rw [s.symm_apply_apply]
  exact z

end BSD.Plate.Dia

namespace BSD.Plate.QP

open CategoryTheory Filter

/-- All single transports form a small set: use naturality on diagram isomorphisms. -/
theorem Zip.small {R : Type} [CommRing R] (s t : R →+* ℂ)
    (A : Type) [CommRing A] : Small.{0} (Zip s t A (pure ())) := by
  have : LocallySmall.{0} (QP R) := ⟨fun _ _ => inferInstance⟩
  obtain ⟨I,F,hF⟩ := Dia.has_representatives (has_representatives R)
  apply small_of_injective (f := fun z => (z.auto, fun i => z.move (F i)))
  intro x y h
  apply Zip.ext _ _ _ (Prod.mk.inj h).1
  funext D u
  obtain ⟨i,⟨e⟩⟩ := hF D
  have he : Function.Surjective ((e.hom.pt s).B A) :=
    ((e.pt s).ev_bijective (Sing A)).surjective
  have h₀ : x.move (F i) = y.move (F i) := congrFun (Prod.mk.inj h).2 i
  cases u
  refine DG.Hom.ext ?_
  rintro z
  obtain ⟨z,rfl⟩ := he z
  rw [eventually_pure.mp (x.natural e.hom), eventually_pure.mp (y.natural e.hom), h₀]

end BSD.Plate.QP

end OAI.NumberTheory.BirchSwinnertonDyer
