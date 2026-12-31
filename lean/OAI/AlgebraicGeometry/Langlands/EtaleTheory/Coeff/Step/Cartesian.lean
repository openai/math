module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Coeff.Step.StepStalk
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.LES

/-! # Cartesian arrows for pushforward -/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Coeff.Step

open CategoryTheory Function NumberTheory.Langlands.AG.Space

variable {X Y Z V W : Spc} {A : Coeff X} {B : Coeff Y} {C : Coeff Z}

/-- Pullback squares give isomorphisms. -/
def Cartesian (t : A.Step B) : Prop :=
  ∀ ⦃V W : Spc⦄ ⦃g : W ⟶ V⦄ ⦃v : V ⟶ X⦄ ⦃w : W ⟶ Y⦄
    (sq : IsPullback g w v t.f) i, Bijective ((t.cross g sq.w).f i)

lemma cross_one (t : A.Step B) (w : W ⟶ Y) :
    t.cross (𝟙 _) (u := w ≫ t.f) (v := w) rfl = t.τ.app w := by
  ext i x; exact congrArg _ (A.res_id i x)

lemma ext {t t' : A.Step B} (h : t.f = t'.f)
    (e : ∀ {W} (w : W ⟶ Y), t.τ.app w =
      t'.cross (𝟙 _) (u := w ≫ t.f) (v := w) (by rw [h]; rfl)) : t = t' := by
  rcases t with ⟨f,τ⟩
  rcases t' with ⟨_,τ'⟩
  cases h
  refine congrArg _ (Coeff.Hom.ext (funext fun W => funext fun w => ?_))
  exact (e w).trans (cross_one _ w)

namespace Cartesian

private lemma factor {M N P : Cx} (f : M.Hom P) (g : N.Hom P)
    (h : ∀ i, Bijective (g.f i)) :
    ∃ k : M.Hom N, g.comp k = f := by
  let q i := (AddEquiv.ofBijective _ (h i)).symm.toAddMonoidHom.comp (f.f i)
  have hq i x : g.f i (q i x) = f.f i x :=
    (AddEquiv.ofBijective _ (h i)).apply_symm_apply (f.f i x)
  have c i x : N.d i (q i x) = q _ (M.d i x) := (h _).1 (by
    rw [hq, ← g.comm, hq, f.comm])
  exact ⟨⟨q,c⟩, by ext i x; exact hq i x⟩

variable {s : B.Step C} (hs : s.Cartesian)
include hs

lemma qi {g : W ⟶ V} {v : V ⟶ Y} {w : W ⟶ Z}
    (sq : IsPullback g w v s.f) :
    (s.cross g sq.w).QI :=
  Cx.Hom.qi_of_bijective _ (hs sq)

lemma run : s.run.QI :=
  hs.qi (IsPullback.of_vert_isIso
    (show CommSq s.f (𝟙 Z) (𝟙 Y) s.f from ⟨rfl⟩))

lemma cancel {t t' : A.Step B} (p : t.f = t'.f) (e : t.next s = t'.next s) :
    t = t' := by
  apply Step.ext p
  intro V v
  rw [← cross_one]
  have sq := pb.isPullback v s.f
  have eq : (s.cross _ sq.w).comp
      (t.cross (𝟙 _) (u := v ≫ t.f) (v := v) rfl) =
      (s.cross _ sq.w).comp (t'.cross (𝟙 _) (u := v ≫ t.f) (v := v) (by rw [p]; rfl)) := by
    rw [cross_cross, cross_cross]
    exact cross_change _ e _ _
  ext i x
  exact (hs sq i).1 (congrArg (fun m => m.f i x) eq)

variable (r : A.Step C) (f : Y ⟶ X) (h : s.f ≫ f = r.f)

private lemma component (v : V ⟶ Y) :
    ∃ m : (A.val (v ≫ f)).Hom (B.val v),
      ∀ {W} (w : W ⟶ Z) (g : W ⟶ V) (e : g ≫ v = w ≫ s.f),
        (s.cross g e).comp m = r.cross g (by rw [← Category.assoc, e, Category.assoc, h]) := by
  have sq := pb.isPullback v s.f
  have d : pb.fst v s.f ≫ v ≫ f = pb.snd v s.f ≫ r.f := by
    rw [← Category.assoc, sq.w, Category.assoc, h]
  obtain ⟨m, hm⟩ := factor (r.cross _ d) _ (hs sq)
  refine ⟨m, fun {W} w g e => ?_⟩
  let l := pb.lift g w e
  exact calc
    _ = (C.res l rfl).comp ((s.cross _ sq.w).comp m) := by
      change _ = ((C.res l rfl).comp (s.cross _ sq.w)).comp m
      rw [res_cross]
      rfl
    _ = _ := by rw [hm, res_cross]; rfl

include h in
lemma lift : ∃ k : (A.pull f).Hom B, (Step.mk (A := A) _ k).next s = r := by
  choose m hm using fun {V} (v : V ⟶ Y) => hs.component r f h v
  have nat {V V'} (v : V ⟶ Y) (j : V' ⟶ V) (i x) :
      (B.r v j).f i ((m v).f i x) =
        (m (j ≫ v)).f i ((A.r (v ≫ f) j).f i x) := by
    have sq := pb.isPullback (j ≫ v) s.f
    let k := s.cross _ sq.w
    have eq : (k.comp (B.res j (u := v) rfl)).comp (m v) =
        (k.comp (m (j ≫ v))).comp (A.res j rfl) := by
      unfold k
      rw [cross_res, hm, hm, cross_res]
    exact (hs sq i).1 (congrArg (fun t => t.f i x) eq)
  refine ⟨⟨m,nat⟩, Step.ext h ?_⟩
  intro W w
  have eq := hm (w ≫ s.f) w (𝟙 _) rfl
  rw [s.cross_one] at eq
  exact eq

end Cartesian
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Coeff.Step
