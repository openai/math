module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.TateShafarevich.Low
public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.Kummer
public import OAI.NumberTheory.Transcendence.Deep.Et.LocalSpec

/-!
# Relative Picard sheaf via higher direct image

We use `R¹ f_* 𝔾_m` and specialize low degree Leray.
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence EtSite

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.RelPic

open Mu

variable {X S Y T Z U : Scheme.{0}}
  {f : X ⟶ S} {g : Y ⟶ T} {h : Z ⟶ U} {i : T ⟶ S} {j : Y ⟶ X}
  {k : U ⟶ T} {l : Z ⟶ Y}


abbrev R (f : X ⟶ S) : AbSh (EtSite S) :=
  (map f).higher (units X) 1

def edge (f : X ⟶ S) : X.Pic →+ (R f).Sections :=
  ((map f).lerayEdge (units X) 1).comp (lineClass X)

@[implicit_reducible]
def res (w : j ≫ f = g ≫ i) : (R f).Arrow (R g) :=
  (unitsMap j).higher (i := map i)
    (by rw [unitsMap_base, ← map_comp, ← map_comp, w]) 1

lemma res_edge (w : j ≫ f = g ≫ i) (x : X.Pic) (q : T.GeomPt) :
    (res w).app q (edge f x (q.push i) ()) = edge g (j.picMap x) q () := by
  rw [edge, edge, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, ← pullU_lineClass]
  exact (unitsMap j).higher_edge _ _ _ _

lemma res_comp (a : j ≫ f = g ≫ i) (b : l ≫ g = h ≫ k)
    {r : Z ⟶ X} {s : U ⟶ S} (c : r ≫ f = h ≫ s)
    (er : l ≫ j = r) (es : k ≫ i = s) :
    (res b).comp (res a) = res c := by
  subst r s
  unfold res AbSh.Arrow.higher
  rw [← CxSh.Arrow.comp_H, CxSh.Arrow.Rpush_comp]
  congr 2
  · rw [unitsMap_comp, AbSh.Arrow.single_comp]
  · exact (map_comp ..).symm


structure Pointed (f : X ⟶ S) : Prop where
  sec : ∃ s, s ≫ f = 𝟙 _
  push : (unitsMap f).IsPush

lemma isPull_unitsMap (f : X ⟶ S) [StrictUniqueLift f] : (unitsMap f).IsPull := by
  intro x
  exact Units.map_bijective (x.bijective_mapO f)


lemma sec_lift (pb : IsPullback j g f i) (s : S ⟶ X) (hs : s ≫ f = 𝟙 _) :
    ∃ t : T ⟶ Y, t ≫ g = 𝟙 _ ∧ t ≫ j = i ≫ s :=
  ⟨pb.lift _ _ (by rw [Category.assoc, hs, Category.comp_id, Category.id_comp]),
    pb.lift_snd .., pb.lift_fst ..⟩

section
variable [EtLocalBC.{0}] [QuasiCompact f] [QuasiSeparated f] [StrictUniqueLift i]

lemma Pointed.bc (p : Pointed f) (pb : IsPullback j g f i) : Pointed g := by
  have : StrictUniqueLift j := StrictUniqueLift.base_change pb.flip
  constructor
  · obtain ⟨s,hs⟩ := p.sec
    obtain ⟨t,ht,-⟩ := sec_lift pb s hs
    exact ⟨t,ht⟩
  exact (AbSh.Arrow.push_iff_pull p.push (isPull_unitsMap j)
    (by rw [← unitsMap_comp, ← unitsMap_comp, pb.w])
    (unitsMap_base f) (unitsMap_base g) (unitsMap_base j) (unitsMap_base i) (EtLocalBC.push_bc pb _)).mpr (isPull_unitsMap i)

lemma isPull_res (pb : IsPullback j g f i) : (res pb.w).IsPull := by
  have : StrictUniqueLift j := StrictUniqueLift.base_change pb.flip
  exact (isPull_unitsMap j).higher (EtLocalBC.bc pb (AbSh.single.boundedBelow _ _)) 1

end


lemma Pointed.low (p : Pointed f) : Function.Surjective (edge f) ∧
    ∃ e : (R f).H 1 →+ br X, Function.Injective e := by
  obtain ⟨s,hs⟩ := p.sec
  obtain ⟨sur,emb⟩ := p.push.split_low (unitsMap_base f) (unitsMap s)
    (by rw [← unitsMap_comp, hs, unitsMap_id])
  exact ⟨sur.comp (lineClass_bijective X).2, emb⟩

lemma Pointed.edge_bijective (p : Pointed f) (z : Subsingleton (HU S 1)) :
    Function.Bijective (edge f) := by
  refine ⟨Function.Injective.comp (g := (map f).lerayEdge _ 1) ?_
    (lineClass_bijective X).1, p.low.1⟩
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨y,rfl⟩ := (p.push.exact_lerayEdge (unitsMap_base f) x).mp hx
  rw [z.allEq y 0, map_zero]

lemma surj_zero (w : j ≫ f = g ≫ i) (p : Pointed g) (h : Function.Surjective j.picMap) :
    Function.Surjective ((res w).H 0) := by
  intro y
  obtain ⟨a,rfl⟩ := (R g).hZero.surjective y
  obtain ⟨x,rfl⟩ := (p.low.1.comp h) a
  refine ⟨(R f).hZero (edge f x), ?_⟩
  rw [AbSh.Arrow.H_hZero]
  exact congrArg _ (Sheets.Hom.ext (funext₂ fun q _ => res_edge w x q))

end OAI.AlgebraicGeometry.FunctionFieldBSD.RelPic
