module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Cofin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Unit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.DerivedCore

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Quasi
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ExtractMaps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Local

/-!
# Geometric points

Preliminaries for dévissage over an algebraically closed field.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Moon

open Plate Modular.Auto Common

section

open Function Plate.DG
variable {A B I : DG}

/-- Extension of additive functions of mixed degree into divisible groups. -/
theorem Divisible.extend_ihom (h : Divisible I) (f : A.iHom B) (hf : Injective f)
    (df : (A.iHom B).Deg 0 f) (t : A.iHom I) :
    ∃ s : B.iHom I, iHom.comp s f = t := by
  induction t using DG.induction with
  | add u v hu hv =>
    obtain ⟨s,rfl⟩ := hu
    obtain ⟨t,rfl⟩ := hv
    exact ⟨s+t,DFunLike.ext _ _ fun _ => rfl⟩
  | deg i t dt =>
    obtain ⟨s,e⟩ := extend_divisible h f.val hf t.val
    refine ⟨iHom.cut i s, iHom.ext_deg fun _ x dx => ?_⟩
    rw [iHom.comp_apply,iHom.cut_apply i s (df.graded dx), show s (f x) = t x from e x]
    exact (dt.ofDeg dx).eq

theorem Divisible.boundaries (h : Divisible A) : Divisible A.boundaries.dg :=
  h.of_surjective (f := A.d.codRestrict A.boundaries.toAddSubgroup (fun _ => boundary_d ..))
    (by rintro ⟨_,y,rfl⟩; exact ⟨y,rfl⟩)

theorem Divisible.classMap_split (h : Divisible A) :
    ∃ s : A.H.Hom A.cycles.dg, ∀ x, A.classMap (s x) = x := by
  let f := DG.Sub.inclusion A.boundaries_le_cycles
  obtain ⟨r,e⟩ := extend_divisible h.boundaries f.toAddMonoidHom
    (DG.Sub.injective_inclusion _) (AddMonoidHom.id _)
  let g := Hom.mkZero (iHom.cut 0 r).val (iHom.deg_cut 0 r).graded (fun x => by
    rw [d_cycles,map_zero]
    exact Subtype.ext (Boundary.cycle (by exact (_ : A.boundaries.dg).prop)).eq)
  have eg : g.comp f = A.boundaries.dg.id := iHom.ext_deg fun _ x dx => by
    change iHom.cut 0 r (f x) = x
    rw [iHom.cut_apply _ _ (f.deg₀ dx),show r (f x) = x from e x,add_zero,dx.eq]
  let w := A.cycles.dg.id - f.comp g
  have ew (x) (hx : A.classMap x = 0) : w x = 0 := by
    change x - f (g x) = 0
    let y : A.boundaries.dg := ⟨x,(classMap_eq_zero _).mp hx⟩
    rw [show g x = y from DFunLike.congr_fun eg y, sub_eq_zero]
    rfl
  refine ⟨A.classMap.desc w A.surjective_classMap ew, ?_⟩
  rintro x
  obtain ⟨x,rfl⟩ := A.surjective_classMap x
  rw [Hom.desc_apply]
  change A.classMap (x - f (g x)) = _
  rw [map_sub,(classMap_eq_zero (f (g x))).mpr (g x).prop,sub_zero]

theorem Divisible.split (h : Divisible A) :
    ∃ s : A.H.Hom A, s.QI := by
  obtain ⟨t,e⟩ := h.classMap_split
  let s := A.cycles.ι.comp t
  refine ⟨s,((A.H.bijective_classIso A.d_H).of_comp_iff s.H).mp ?_⟩
  have : s.H ∘ (A.H.classIso A.d_H) = _root_.id := funext fun x =>
    (s.H_cl x (A.d_H x)).trans (e x)
  rw [this]
  exact bijective_id

theorem ihom_of_bdd (al : A.BddBelow) (au : A.BddAbove) (bl : B.BddBelow) (bu : B.BddAbove)
    (f : A →+ B) : ∃ t : A.iHom B, ∀ x, t x = f x := by
  obtain ⟨l,hl⟩ := al
  obtain ⟨u,hu⟩ := au
  obtain ⟨m,hm⟩ := bl
  obtain ⟨v,hv⟩ := bu
  refine ⟨iHom.mk (s:=Finset.Icc (m-u) (v-l)) f ?_,fun _ => rfl⟩
  intro k hk i x dx
  rw [Finset.mem_Icc] at hk
  by_cases h : i < l
  · rw [hl h dx,map_zero,map_zero]
  by_cases h' : u < i
  · rw [hu h' dx,map_zero,map_zero]
  by_cases g : i+k < m
  · exact hm g (B.deg_part ..)
  exact hv (by omega) (B.deg_part ..)

end

namespace Box

variable {K : Type} [Field K] [Countable K] [IsAlgClosed K]
variable (p : Nat.Primes) (x : (spec K).Pt) {A : Box (spec K)}

include x in
theorem ac_inj (h : Divisible (A.stalk x)) : A.Inj := by
  constructor
  intro B C f df hf t
  obtain ⟨s,e⟩ := h.extend_ihom (f x) (hf x) ((germ x).deg₀ df) (t x)
  obtain ⟨v,rfl⟩ := (ac_germ C A x).2 s
  exact ⟨v,(ac_germ B A x).1 e⟩

include x in
theorem ac_unit_inj : (U p (spec K)).Inj :=
  ac_inj x divisible_pmod

include x in
theorem ac_unit_scalar (f : U p (spec K) ⟶ U p (spec K)) :
    ∃ z, f = dcl (uScale p _ z) := by
  obtain ⟨u,-,rfl⟩ := (ac_unit_inj p x).exists_dcl f
  obtain ⟨z,e⟩ := PMod.end_scalar (u x).val
  refine ⟨z,congrArg _ ((ac_germ _ _ x).1 (DFunLike.ext _ _ fun y => ?_))⟩
  exact (e y).trans (uScale_apply ..).symm

variable {B : Box (spec K)}

theorem ac_cycle (ha : ∀ a, (A.stalk x).d a = 0) (hb : ∀ b, (B.stalk x).d b = 0)
    (f : A.raw B) : (A.raw B).Cycle f := by
  apply (ac_germ _ _ x).1
  rw [map_zero,← DG.Hom.d_apply₀]
  exact DG.iHom.cycle_iff.mpr (fun a => by rw [ha,hb,map_zero])

/-- Over an algebraically closed field, the mixed derived category allows
folding a bounded split object to its underlying group, placed in degree zero. -/
theorem ac_fold (ha : ∀ a, (A.stalk x).d a = 0)
    (al : (A.stalk x).BddBelow) (au : (A.stalk x).BddAbove) :
    Nonempty (A ≅ constant _ (A.stalk x)) := by
  let B := constant (spec K) (A.stalk x)
  have hs : (B.stalk x).Single 0 := constant_rawSingle _ _ x
  obtain ⟨u,eu⟩ := ihom_of_bdd al au ⟨_,hs.ge⟩ ⟨_,hs.le⟩ (AddMonoidHom.id _)
  obtain ⟨v,ev⟩ := ihom_of_bdd ⟨_,hs.ge⟩ ⟨_,hs.le⟩ al au (AddMonoidHom.id _)
  obtain ⟨f,rfl⟩ := (ac_germ A B x).2 u
  obtain ⟨g,rfl⟩ := (ac_germ B A x).2 v
  have cf := ac_cycle x ha hs.d f
  have cg := ac_cycle x hs.d ha g
  change Nonempty (A ≅ B)
  refine ⟨dcl f,dcl g,?_,?_⟩
  · rw [← dcl_comp cg cf,← dcl_rid]
    exact congrArg _ ((ac_germ _ _ x).1 (DFunLike.ext _ _ fun y => (ev _).trans (eu y)))
  · rw [← dcl_comp cf cg,← dcl_rid]
    exact congrArg _ ((ac_germ _ _ x).1 (DFunLike.ext _ _ fun y => (eu _).trans (ev y)))

end Box

namespace Box

open Preadditive

variable {X : Land} {p : Nat.Primes} {A B : Box X}

/-- A finite frame after inverting p. Both arrows can be mixed. -/
def HasFrame (p : Nat.Primes) (A : Box X) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (u : I → (U p X ⟶ A)) (v : I → (A ⟶ U p X)) (n : ℕ),
    ∑ i, v i ≫ u i = p.val ^ n • 𝟙 A

theorem HasFrame.of_iso (h : HasFrame p A) (e : B ≅ A) : HasFrame p B := by
  obtain ⟨I,i,u,v,n,hu⟩ := h
  refine ⟨I,i,fun j => u j ≫ e.inv,fun j => e.hom ≫ v j,n,?_⟩
  apply (show ∑ j, (e.hom ≫ v j) ≫ u j ≫ e.inv =
      e.hom ≫ (∑ j, v j ≫ u j) ≫ e.inv by simp [comp_sum,sum_comp]).trans
  rw [hu,nsmul_comp,comp_nsmul,Category.id_comp,Iso.hom_inv_id]

theorem hasFrame_constant {M : Type} [AddCommGroup M] (h : Cofin p M) :
    HasFrame p (constant X M) := by
  classical
  obtain ⟨I,i,f,hf⟩ := h.embed
  obtain ⟨n,r,hr⟩ := h.scaled_retract f hf
  let := Fintype.ofFinite I
  let u (j) := constant.map X (r.comp (LinearMap.single ℤ (fun _ => PMod p) j).toAddMonoidHom)
  let v (j) := constant.map X ((Pi.evalAddMonoidHom (fun _ => PMod p) j).comp f)
  have cu (j) : (u j).Closed 0 := constant.closed_map ..
  have cv (j) : (v j).Closed 0 := constant.closed_map ..
  refine ⟨I,inferInstance,fun j => dcl (u j),fun j => dcl (v j),n,?_⟩
  refine (Finset.sum_congr rfl (fun j _ => (dcl_comp (cu j).cyc (cv j).cyc).symm)).trans ?_
  rw [← dcl_sum _ _ (fun j => ((cu j).comp (cv j)).cyc),← dcl_rid,← dcl_nsmul (closed_rid _).cyc]
  refine congrArg dcl (raw.ext' fun x a => ?_)
  rw [raw.sum_apply, DG.iHom.sum_apply,raw.nsmul_apply,DG.iHom.nsmul_apply]
  simp only [u,v,raw.comp_apply,DG.iHom.comp_apply,constant.map_apply]
  change ∑ j, r (Pi.single j (f a j)) = p.val ^ n • (a:M)
  rw [← map_sum,Finset.univ_sum_single,hr]

end Box

end BSD.Moon

open Function

namespace BSD.Moon

open Common Plate
open scoped TensorProduct

namespace Box

open CategoryTheory

variable {K : Type} [Field K] [Countable K] [IsAlgClosed K]
variable (x : (spec K).Pt) (A : Box (spec K))

theorem cohom_tail {X : Land} (A : Box X) (x : X.Pt) : (A.stalk x).H.BddBelow := by
  obtain ⟨i,h⟩ := A.bdd
  exact ⟨_,(h x).H⟩

theorem ac_const_of_qi {M : DG} (b : M.BddBelow) (u : M.Hom (A.stalk x)) (qu : u.QI) :
    ∃ f : const _ M b ⟶ A, Deg 0 f ∧ IsIso f := by
  let e := (A.eval x).inverse₀ (A.ac_eval x)
  have qe : e.QI := e.qi_of_bijective
    ⟨LeftInverse.injective ((A.eval x).apply_inverse₀ _),
      fun y => ⟨_,(A.eval x).inverse₀_apply _ y⟩⟩
  let v := const.lift b (DG.iHom.ofHom (e.comp u))
  have dv : v.Closed 0 :=
    ⟨(const.lift _).deg₀ (DG.iHom.deg_ofHom _), (const.lift _).cycle (DG.iHom.cycle_ofHom _)⟩
  have qv : v.QI 0 := by
    refine ⟨dv,fun y => ?_⟩
    rw [show dv.hom y = (A.eval y).comp (e.comp u) from DFunLike.ext _ _ fun _ => rfl]
    exact ((A.eval y).qi_of_bijective (A.ac_eval y)).comp (qe.comp qu)
  exact ⟨dcl v,dv.deg_dcl,qv.iso⟩

/-- Over a geometric point, any complex splits. -/
theorem ac_split :
    ∃ f : const _ (A.stalk x).H (A.cohom_tail x) ⟶ A, Deg 0 f ∧ IsIso f := by
  let B := A.inflate
  obtain ⟨s,qs⟩ := (divisible_expand (A.stalk x)).split
  let u : (A.stalk x).H.Hom (B.stalk x) := s.comp (expandIn (A.stalk x)).H
  obtain ⟨f,df,hf⟩ := ac_const_of_qi x B (A.cohom_tail x) u
    (qs.comp (DG.Hom.qi_of_bijective _ (qi_expandIn _)))
  exact ⟨f ≫ inv (dcl A.infIn), df.comp A.closed_infIn.deg_dcl.inv, by infer_instance⟩

theorem ac_cofin_fold {p : Nat.Primes} (h : Cofin p (A.stalk x).H) :
    Nonempty (A ≅ constant _ (A.stalk x).H) := by
  obtain ⟨f,_,hf⟩ := ac_split x A
  obtain ⟨e⟩ := ac_fold (A:=const _ _ (A.cohom_tail x)) x
    (DG.d_H _) h.bounded.1 h.bounded.2
  exact ⟨(asIso f).symm ≪≫ e⟩

/-- Over a geometric point, the rational identity factors through a finite
sum of copies of U by mixed morphisms, provided stalk cohomology is cofinite. -/
theorem exists_frame {p : Nat.Primes} (h : Cofin p (A.stalk x).H) :
    HasFrame p A :=
  (hasFrame_constant h).of_iso (ac_cofin_fold x A h).some


open Modular.Auto

/-- The unit detects cohomology over AC. -/
theorem ac_detect {p : Nat.Primes} (ha : primary p (A.stalk x).H) (i)
    (h : ∀ f : A ⟶ U p _, Deg (-i) f → f = 0) :
    (A.stalk x).H.Vanishes i := by
  intro a da
  by_contra hne
  obtain ⟨f,hf⟩ := PMod.detect (ha a) hne
  let B := const (spec K) (A.stalk x).H (A.cohom_tail x)
  obtain ⟨g,dg,hg⟩ := ac_split x A
  let T := U p (spec K)
  let t : (B.stalk x).iHom (T.stalk x) := DG.iHom.cut (-i) f
  obtain ⟨u,hu⟩ := (ac_germ B T x).2 t
  have st := rawSingle_U p _ x
  have cy := ac_cycle (A:=B) (B:=T) x (DG.d_H _) st.d
  have cu : u.Closed (-i) := by
    refine ⟨(ac_germ _ _ x).1 ?_, cy u⟩
    rw [← (germ x).part_apply₀, hu]
    exact DG.iHom.deg_cut ..
  have e := h (inv g ≫ dcl u) (dg.inv.compL cu.deg_dcl)
  have hu' : dcl u = 0 := by rw [← cancel_epi (inv g),e]; simp
  obtain ⟨v,hv⟩ := ((ac_unit_inj p x).dcl_eq_zero cu.cyc).mp hu'
  rw [(cy v).eq] at hv
  have : t = 0 := by rw [← hu,← hv,map_zero]
  have z := DG.iHom.cut_apply (B:=T.stalk x) (-i) f da
  change t a = _ at z
  rw [this, add_neg_cancel, (st _).eq] at z
  exact hf z.symm

end Box
end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
