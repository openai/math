module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.Top
import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.LisseGen
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.Strict
import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.AGpEtExtras

/-!
# Tame Kummer coefficients
-/

public section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Transcendence.AGp


namespace Hom

variable {S : Scheme} {A B : AGp S} (f : A ⟶ B)
  {R T : Type} [CommRing R] [CommRing T] {r : Sp R} {t : Sp T}
  {s : S.pt R} {s' : S.pt T}

/-- The relation “lying over `b`”, spelled in morphisms. -/
private lemma pt_iff {a : A.pt s} {b : B.pt s} :
    f.pt s a = b ↔ a.val.hom ≫ f.alg.hom = b.val.hom := by
  change _ ↔ (f.alg.hom.pt a.val).hom = _
  rw [alg_val]
  exact ⟨fun h => by rw [h], fun h => AGp.pt.ext (Scheme.pt.ext h)⟩

private lemma lift_pt {a : Sp R ⟶ A.alg.X} {b : B.pt s} (h : a ≫ f.alg.hom = b.val.hom) :
    ∃ x : A.pt s, x.val.hom = a := by
  refine ⟨A.mkPt ⟨a⟩ (Scheme.pt.ext ?_), ?_⟩

  · change a ≫ A.alg.π = _
    rw [← f.alg.over, ← Category.assoc, h]
    exact congrArg Scheme.pt.hom b.property
  · rw [val_mkPt]

variable [Etale f.alg.hom]

lemma surjective_strict [Surjective f.alg.hom] (hr : IsStrictCenter r) :
    Function.Surjective (f.pt s) := fun b => by
  obtain ⟨a,h⟩ := hr.liftEtale f.alg.hom b.val.hom
  obtain ⟨x,rfl⟩ := lift_pt f h
  exact ⟨x,(pt_iff f).mpr h⟩

variable [IsProper f.alg.hom]

lemma finite_strict (hr : IsStrictCenter r) (b : B.pt s) :
    Set.Finite {a | f.pt s a = b} :=
  ((hr.finiteLifts f.alg.hom b.val.hom).preimage (f := fun a : A.pt s => a.val.hom)
    fun _ _ _ _ h => AGp.pt.ext (Scheme.pt.ext h)).subset fun _ h => (pt_iff f).mp h

lemma bijOn_strict (hr : IsStrictCenter r) (ht : IsStrictCenter t)
    (φ : R →+* T) (e : s.map φ = s') (b : B.pt s) :
    Set.BijOn (A.map φ e) {a | f.pt s a = b} {a | f.pt s' a = B.map φ e b} := by

  have maps (a) (ha : f.pt s a = b) : f.pt s' (A.map φ e a) = B.map φ e b := by
    rw [f.naturality, ha]
  have lift (a) (ha : f.pt s' a = B.map φ e b) :
      ∃! x, f.pt s x = b ∧ A.map φ e x = a := by
    obtain ⟨y,⟨hy,hya⟩,un⟩ := hr.properLift ht f.alg.hom b.val.hom (Sp.map φ) a.val.hom <| by
      rw [pt_iff, val_map] at ha
      exact ha
    obtain ⟨x,rfl⟩ := lift_pt f hy
    refine ⟨x, ⟨(pt_iff f).mpr hy, AGp.pt.ext ?_⟩, ?_⟩
    · rw [val_map]; exact Scheme.pt.ext hya
    · rintro z ⟨hz,rfl⟩
      rw [val_map] at un
      exact AGp.pt.ext (Scheme.pt.ext (un _ ⟨(pt_iff f).mp hz,rfl⟩))
  exact ⟨maps, fun x hx y hy h => (lift _ (maps _ hy)).unique ⟨hx,h⟩ ⟨hy,rfl⟩,
    fun a ha => (lift a ha).exists⟩

end Hom


theorem Hom.kernel_et_lisse {S X : Scheme} {A B : AGp S} [IsLocallyNoetherian S]
    [IsLocallyNoetherian X] (f : A ⟶ B) [Etale f.alg.hom] [IsProper f.alg.hom]
    (s : X ⟶ S) : (f.et s).kernel.Lisse := by
  apply AbSh.Lisse.of_gen
  · intro x y g
    have h := f.bijOn_strict x.strict_loc y.strict_loc _ (et_genPt s g) 0
    rw [map_zero] at h
    refine (congrArg Function.Bijective ?_).mpr h.bijective
    funext a
    exact Subtype.ext <| (g.act_map (f.et s).kernelι.map a).symm.trans (A.et_gen s g _)
  · intro x
    exact f.finite_strict x.strict_loc (s := s.pt x.locPoint) 0

end OAI.NumberTheory.Transcendence.AGp


namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Elle.Tame

open scoped Sel

theorem of_etale {p : ℕ} [Fact p.Prime] (A : AGp (Sp (La.G p))) (n : ℕ)
    [Etale (n : A.End).alg.hom] [IsProper (n : A.End).alg.hom]
    [Surjective (n : A.End).alg.hom] : Tame A n where
  surjective s x := by
    have h := (n : A.End).surjective_strict (s := s.pt x.locPoint) x.strict_loc
    rw [AGp.natCast_pt] at h
    exact h
  lisse := by
    have h := (n : A.End).kernel_et_lisse (𝟙 _)
    rw [AGp.end_natCast] at h
    exact h
  bijOn f h y := by
    have H := (n : A.End).bijOn_strict (y.push f).strict_loc y.strict_loc _ (AGp.etPullPt f h y) 0
    rw [map_zero, AGp.end_natCast] at H
    exact H

end OAI.AlgebraicGeometry.FunctionFieldBSD.Elle.Tame
