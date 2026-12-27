module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slicing.Disk
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slicing.Gauss.GaussSolvable
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalLift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AffineFunc
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HomDescent
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Solvable

/-!
# Deck descent and affine restriction
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Filter BSD.Common

namespace BSD.P4.Slicing

open Sch Interp

variable {k : Type} [Field k] {U Y V : Sch k} {G : Type} [Group G]

namespace Deck


variable {f : Y ⟶ U} (d : Interp.Deck f G)

lemma over_app (g) {A : Type} [CommRing A] {a : k →+* A} (x : Y.pt a) :
    f.app a ((d.act g).app a x) = f.app a x := by
  rw [← comp_app,d.over]

lemma mul_app (g h) {A : Type} [CommRing A] {a : k →+* A} (x : Y.pt a) :
    (d.act (g*h)).app a x = (d.act g).app a ((d.act h).app a x) := by
  rw [d.mul]; rfl

def pullAct (j : V ⟶ U) (g : G) : fiberProd f j ⟶ fiberProd f j where
  app a z := ⟨((d.act g).app a z.1.1,z.1.2),(over_app d g _).trans z.2⟩
  naturality i h z := Subtype.ext (Prod.ext ((d.act g).naturality i h z.1.1) rfl)

def pull (j : V ⟶ U) : Interp.Deck (fiberSnd f j) G where
  act := pullAct d j
  one := by
    apply hom_ext; intro A _ a z
    refine Subtype.ext (Prod.ext ?_ rfl)
    change (d.act 1).app _ _ = _
    rw [d.one]; rfl
  mul g h := by
    apply hom_ext; intro A _ a z
    exact Subtype.ext (Prod.ext (mul_app d g h z.1.1) rfl)
  «over» _ := by apply hom_ext; intros; rfl

  transitive y z e := by
    change y.1.2 = z.1.2 at e
    have h := y.2.trans ((congrArg _ e).trans z.2.symm)
    obtain ⟨g,hg,hu⟩ := d.transitive _ _ h
    exact ⟨g,Subtype.ext (Prod.ext hg e),fun h eh => hu _ (congrArg (fun x => x.1.1) eh)⟩


variable [IsAlgClosed k] [LocallyOfFiniteType U.scheme.hom] [Etale f.scheme.left]

lemma transitive_local {A : Type} [CommRing A] [IsLocalRing A] {a : k →+* A}
    (x : (fiberProd f f).pt a) :
    ∃ g, (d.act g).app _ x.1.1 = x.1.2 := by
  have : LocallyOfFiniteType Y.scheme.hom := by rw [← Over.w f.scheme]; infer_instance
  have : Etale (fiberSnd f f).scheme.left := MorphismProperty.of_isPullback
    (P := @Etale) (fiberSquare f f).scheme inferInstance
  have : LocallyOfFiniteType (fiberProd f f).scheme.hom := by
    rw [← Over.w (fiberSnd f f).scheme]
    infer_instance
  have := LocallyOfFiniteType.jacobsonSpace (fiberProd f f).scheme.hom
  obtain ⟨p,hp,h⟩ := nonempty_inter_closedPoints
    ((Set.singleton_nonempty ((fiberProd f f).support x)).imp (fun _ h => subset_closure h))
    isClosed_closure.isLocallyClosed
  rw [← range_support] at h
  obtain ⟨y,rfl⟩ := h
  obtain ⟨g,hg,_⟩ := d.transitive _ _ y.2
  obtain ⟨V,hV⟩ := Control.exists_eq_open f (fiberFst f f ≫ d.act g) (fiberSnd f f)
  have hy := (V.contains_local y).mp ((hV y ((over_app d g _).trans y.2)).mpr hg)
  exact ⟨g, (hV x ((over_app d g _).trans x.2)).mp ((V.contains_local x).mpr
    ((specializes_iff_mem_closure.mpr hp).mem_open V.opens.isOpen hy))⟩


lemma desc [Surjective f.scheme.left] (g : Y ⟶ V) (h : ∀ i, d.act i ≫ g = g) :
    ∃ v, f ≫ v = g := by
  have e : fiberFst f f ≫ g = fiberSnd f f ≫ g := by
    apply hom_ext_local
    intro A _ _ a x
    obtain ⟨i,hi⟩ := transitive_local d x
    change g.app _ x.1.1 = g.app _ x.1.2
    rw [← hi, ← comp_app,h]
  apply FpqcEpi.desc (fpqcEpi_smooth f) g
  intro A _ a x y he
  exact congrArg (fun u : fiberProd f f ⟶ V => NatHom.app u a ⟨⟨x,y⟩,he⟩) e

lemma desc_sum [Surjective f.scheme.left] [Fintype G] (b : Y.Func) :
    ∃ v : U ⟶ (GS.Ga k).space, ∀ {A} [CommRing A] {a : k →+* A} (x : Y.pt a),
      v.app _ (f.app _ x) = ∑ i, Y.eval ((d.act i).app _ x) b := by
  let g : Y ⟶ (GS.Ga k).space := {
    app _ x := ∑ i, Y.eval ((d.act i).app _ x) b
    naturality j h x := by
      change (∑ i, Y.eval _ b) = j (∑ i, Y.eval _ b)
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [(d.act i).naturality,eval_map_apply] }

  have hg (j) : d.act j ≫ g = g := by
    apply hom_ext
    intro A _ a x
    change (∑ i, Y.eval ((d.act i).app _ ((d.act j).app _ x)) b) =
      ∑ i, Y.eval ((d.act i).app _ x) b
    simp_rw [← mul_app]
    exact Equiv.sum_comp (Equiv.mulRight j) (fun i => Y.eval ((d.act i).app _ x) b)
  obtain ⟨v,hv⟩ := desc d g hg
  exact ⟨v,fun x => by rw [← comp_app,hv]⟩

end Deck


local notation "Ω" => AlgebraicClosure ℚ

namespace World

variable {v : BSD.P2.AbsPlace} (A : World v) {X Z : Sch Ω} {r s : ℝ}

/-- Disk lifting through specified center; after shrinking by level cost. -/
def CanLift (f : X ⟶ Z) (hs : 0 < s) (he : s ≤ r) (z : Z.pt (A.disk r)) : Prop :=
  ∀ x : X.pt A.σ, f.app _ x = A.eval Z 0 (by simpa using hs.trans_le he) z →
    ∃ u, f.app _ u = A.res Z he z ∧ A.eval X 0 (by simpa) u = x

lemma canLift_of_affine (f : X ⟶ Z) (deck : Interp.Deck f G)
    [Etale f.scheme.left] [IsFinite f.scheme.left] [Surjective f.scheme.left]
    [LocallyOfFiniteType Z.scheme.hom]
    (hs : 0 < s) (he : s ≤ r) (z : Z.pt (A.disk r)) (hz : ∃ g : Z.AffChart, g.contains z)
    (affine : ∀ {X Z : Sch Ω} [X.Aff] [Z.Aff] [LocallyOfFiniteType Z.scheme.hom] (q : X ⟶ Z)
      [Etale q.scheme.left] [IsFinite q.scheme.left] [Surjective q.scheme.left],
      Interp.Deck q G → ∀ w, A.CanLift q hs he w) :
    A.CanLift f hs he z := by
  intro x hx
  obtain ⟨g,hg⟩ := hz
  obtain ⟨w,rfl⟩ := (g.contains_iff_range _).mp hg

  let q := fiberSnd f g.hom
  have sq := (fiberSquare f g.hom).scheme
  have : LocallyOfFiniteType (spec g.a).scheme.hom := by
    rw [← Over.w g.hom.scheme]
    infer_instance
  have : Etale q.scheme.left := MorphismProperty.of_isPullback (P := @Etale) sq inferInstance
  have : IsFinite q.scheme.left := MorphismProperty.of_isPullback (P := @IsFinite) sq inferInstance
  have : Surjective q.scheme.left :=
    MorphismProperty.of_isPullback (P := @Surjective) sq inferInstance
  have : IsAffine (spec g.a).scheme.left := Aff.scheme _
  have : (fiberProd f g.hom).Aff := ⟨isAffine_of_isAffineHom q.scheme.left⟩
  rw [eval_app] at hx
  let k : (fiberProd f g.hom).pt A.σ := ⟨⟨x,_⟩,hx⟩
  obtain ⟨u,hu,eu⟩ := affine q (Deck.pull deck _) w k rfl
  refine ⟨u.1.1,?_, congrArg (fun s => s.1.1) eu⟩
  rw [u.2,res_app,← hu]; rfl

end World


namespace World

open PowerSeries

variable {v : BSD.P2.AbsPlace} (A : World v) {X Z : Sch Ω} {r s : ℝ}

lemma center_val (d : X.pt (A.disk r)) (hr : ‖(0 : A.K)‖ < r) :
    (X.bc A.σ).center (A.val X d) = A.eval X 0 hr d := by
  have e : constantCoeff.comp A.formal = A.σ := RingHom.ext fun _ => constantCoeff_C _
  change X.map _ e (A.val X d) = _
  rw [val,X.map_map]
  exact X.map_congr (RingHom.ext fun _ => (DiskSeries.eval_at_zero ..).symm) _

lemma exists_disk [X.Aff] (a : X.pt A.formal)
    (h : ∀ b, DiskSeries.Converges (X.eval a b) s) :
    ∃ d : X.pt (A.disk s), A.val X d = a := by
  let u : X.Func →+* DiskSeries A.K s :=
    (X.eval a).codRestrict (DiskSeries.algebra A.K s).toSubring h
  have w : u.comp (algebraMap Ω _) = A.disk s :=
    RingHom.ext fun x => DiskSeries.val_injective (X.eval_algebraMap _ _)
  obtain ⟨d,hd⟩ := eval_surj w
  refine ⟨d,eval_injective ?_⟩
  rw [val, eval_map,hd]
  rfl


lemma val_injective_aff [X.Aff] : Function.Injective (A.val (r := r) X) := by
  intro d d' e
  apply eval_injective
  have h := congrArg X.eval e
  rw [val,eval_map,eval_map] at h
  exact RingHom.ext fun b => DiskSeries.val_injective (DFunLike.congr_fun h b)

lemma canLift_of_converges [X.Aff] [Z.Aff] (f : X ⟶ Z) [Etale f.scheme.left]
    (hs : 0 < s) (he : s ≤ r) (z : Z.pt (A.disk r))
    (h : ∀ a, f.app _ a = A.val Z z → ∀ b, DiskSeries.Converges (X.eval a b) s) :
    A.CanLift f hs he z := by
  intro x hx
  rw [← center_val] at hx
  have := prop_bc (@Etale) f inferInstance A.σ
  obtain ⟨a,ha,e⟩ := ((f.bc A.σ).existsUnique_arc _ _ hx).exists
  obtain ⟨d,rfl⟩ := A.exists_disk a (h a e)
  refine ⟨d,A.val_injective_aff ?_,?_⟩
  · rw [val_app,val_res]
    exact e
  · rw [← center_val]
    exact ha


lemma canLift_nonarch [X.Aff] [Z.Aff] (f : X ⟶ Z) [Etale f.scheme.left]
    [Surjective f.scheme.left] [LocallyOfFiniteType Z.scheme.hom]
    (d : Interp.Deck f G) [Finite G] [_root_.Group.IsSolvable G]
    (hs : 0 < s) (he : s ≤ r) (z : Z.pt (A.disk r))
    (hu : IsUltrametricDist A.K)
    (small : s ≤ r * ‖(Nat.card G : A.K)‖ ^ 2) :
    A.CanLift f hs he z := by
  apply A.canLift_of_converges
  intro a e
  let y : X.Func →+* G → A.K⟦X⟧ :=
    RingHom.pi fun g => X.eval ((d.act g).app _ a)
  have base (b : Z.Func) :
      y (f.pullFun b) = fun _ => DiskSeries.val (Z.eval z b) := by
    funext g
    change X.eval _ (f.pullFun b) = _
    rw [eval_pullFun, Deck.over_app, e,val,eval_map_apply]
    rfl
  have shift (g : G) (b : X.Func) : ∃ c, ∀ i, y b (g*i) = y c i := by
    refine ⟨(d.act g).pullFun b, fun i => ?_⟩
    change X.eval ((d.act (g*i)).app _ a) b = X.eval _ ((d.act g).pullFun b)
    rw [Deck.mul_app, eval_pullFun]
  let := Fintype.ofFinite G
  have sum (b : X.Func) : DiskSeries.Converges (∑ i, y b i) r := by
    obtain ⟨m,hm⟩ := Deck.desc_sum d b
    change DiskSeries.Converges (∑ i, X.eval ((d.act i).app _ a) b) _
    rw [← hm,e,← val_app]
    exact DiskSeries.converges (m.app _ z)

  have he' : f.pullFun.toRingHom.Etale :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mp
      ((prop_pullFun f (@Etale)).mp inferInstance)
  intro b
  have h := (Gauss.affine_converges _ (he'.formallyUnramified _) y
    (fun b => ⟨_, base b⟩) shift sum b 1).mono small
  change DiskSeries.Converges (X.eval ((d.act 1).app _ a) b) s at h
  rw [d.one] at h
  exact h

end World
end BSD.P4.Slicing

end OAI.NumberTheory.BirchSwinnertonDyer
