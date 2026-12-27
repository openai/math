module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Character.Hue
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Character.Space.Post
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.VB.Gm

/-!
Unit-loop normalization by Mayer–Vietoris on the projective line.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

open BSD.Plate

namespace BSD.P6.PathMark.Character

open Dia Joist Space

namespace Lariat

abbrev root := (QP.gm ℚ).toTrivial

abbrev X := loop root root

@[instance_reducible]
def link {i j : spring.Obj} : (i ⟶ j) → (VB.one (X.obj i) ⟶ VB.one (X.obj i))
  | Arrow.id _ => 𝟙 _
  | Arrow.plus => VB.gm.hom
  | Arrow.minus => 𝟙 _

@[instance_reducible]
def line : VRep X :=
  VRep.make (fun _ => VB.one _) link
    (fun _ => rfl)
    (fun f g => by cases f <;> cases g <;> rfl)
    (fun f => by cases f <;> unfold link <;> infer_instance)

theorem rank : line.Rank 1 := fun _ => VB.one_rank _

def isoTwirl : twirl VB.gm ≅ line.pull (toss root) :=
  VRep.ofArrows _ _ (fun _ => .refl _) (fun f => by cases f <;> rfl)

@[instance_reducible]
def scatter : two ⟶ fork.fold ⋙ X :=
  triple (𝟙 _) (QP.toTrivial _) (QP.toTrivial _) rfl rfl

abbrev guest := (line.pre fork.fold).pull scatter

abbrev H := (VRep.psHyper fork.Obj (Fin 2)).pull shut

def sec (n : Fin 2) : VRep.one two ⟶ H :=
  VRep.gen two n ≫ (VRep.psQuot _ (Fin 2)).pull shut

open BSD.Common Function

abbrev frameAt (n : Fin 2) (i : fork.Obj) :
    VB.one (two.obj i) ⟶ H.obj i :=
  (sec n).app i

theorem cross (n) {i j} (f : i ⟶ j) :
    (frameAt n j).pull (two.map f) = frameAt n i ≫ H.arrow f :=
  (sec n).arrow f

abbrev v : (i : fork.Obj) → (two.obj i).space.All → Fin 2 → ℂ
  | .src, x => ![1,(Additive.toMul x.pt : ℂˣ).val]
  | .tgt true, x => ![1,x.pt]
  | .tgt false, x => ![x.pt,1]

theorem coords : (i : fork.Obj) → (x : (two.obj i).space.All) →
    PS.Point.Coords ((shut.app i).hom.app x.r x.pt) (v i x)
  | .src, x => leftChart.coords x.r (Additive.toMul x.pt : ℂˣ).val
  | .tgt true, x => leftChart.coords x.r x.pt
  | .tgt false, x => rightChart.coords x.r x.pt

theorem local_frame (i) (x : (two.obj i).space.All) :
    ∃ e : (H.obj i).fiber x ≃ₗ[ℂ] ℂ,
      ∀ n (a : ℂ), e ((frameAt n i).atPt x a) = (a : ℂ) * v i x n := by
  have rep : PS.Point.Rep _ _ _ := coords i x
  refine ⟨rep.equiv,fun n a => ?_⟩
  rw [VB.atPt_eq,map_smul]
  erw [show (frameAt n i).value x = _ from VB.ps_coord (shut.app i) x n,
    rep.equiv_coord]
  rfl

abbrev index : fork.Obj → Fin 2
  | .tgt true => 0
  | _ => 1

theorem v_ne : (i : fork.Obj) → (x : (two.obj i).space.All) → v i x (index i) ≠ 0
  | .src, x => (Additive.toMul x.pt : ℂˣ).ne_zero
  | .tgt true, _ => one_ne_zero
  | .tgt false, _ => one_ne_zero

instance iso_frame (i : fork.Obj) : IsIso (frameAt (index i) i) := by
  apply VB.isIso_of_bijective
  intro x
  obtain ⟨e,h⟩ := local_frame i x
  apply (e.bijective.of_comp_iff' _).mp
  rw [Function.comp_def]
  simp_rw [h]
  exact mulRight_bijective₀ _ (v_ne i x)


theorem geo :
    VB.gm.hom ≫ frameAt 0 fork.src = frameAt 1 fork.src := by
  apply VB.Hom.ext
  funext x
  obtain ⟨e,h⟩ := local_frame fork.src x
  apply LinearMap.ext
  intro a
  apply e.injective
  rw [VB.comp_atPt, LinearMap.comp_apply, VB.gm_atPt]
  erw [h, h]
  exact mul_one _

abbrev key {i j : fork.Obj} (f : i ⟶ j) : VB.one (two.obj i) ⟶ VB.one (two.obj i) :=
  guest.arrow f

theorem key_frame {i j : fork.Obj} (f : i ⟶ j) :
    key f ≫ frameAt (index j) i = frameAt (index i) i := by
  cases f with
  | plus => exact geo
  | minus => exact Category.id_comp _
  | id => exact Category.id_comp _

def matchLine : guest ≅ H :=
  VRep.ofArrows _ _ (fun i => asIso (frameAt (index i) i)) (fun {i j} f => by
    change key f ≫ (frameAt (index j) j).pull (two.map f) =
      frameAt (index i) i ≫ H.arrow f
    rw [cross, ← Category.assoc,key_frame])

abbrev lariat : M (run X) M.point :=
  rank.c spring.dia ≫ᵐ spring.coda.outro X

abbrev folded : M (run (fork.fold ⋙ X)) M.point :=
  (rank.pre fork.fold).c fork.dia ≫ᵐ fork.coda.outro _

theorem folded_eq :
    folded = (fork.close.map X).m ≫ᵐ lariat := by
  rw [lariat,(rank.c_nat fork.close).after,← Coda.fetch_outro,fetch_close]
  rfl

theorem scatter_folded :
    fork.dia.mStep scatter ≫ᵐ folded = (send shut).m ≫ᵐ slice 2 1 := by
  rw [folded,((rank.pre fork.fold).c_pull scatter fork.dia).after,
    fork.coda.step_outro]
  have e := ((rank.pre fork.fold).pull scatter).c_pow_outro
    fork.dia shut matchLine 1 fork.coda
  rw [pow_one] at e
  exact e

theorem pure_lariat : lariat.Pure 2 1 :=
  (rank.pure_c spring.dia).comp (spring.coda.pure_outro _)

abbrev gather : run two ⟶ᵈ run X :=
  fork.dia.nat scatter ≫ᵈ fork.close.map X

theorem gather_peek : (peek X).pre gather = peek two := by
  apply Hom.ext
  funext i
  cases i <;> rfl

open scoped BSD.Common.Analytic in
theorem detect :
    ((tossIn root).m ≫ᵐ lariat).eval = -(QP.gmMark archQ).winding ℚ := by
  let x := ((tossIn root).m ≫ᵐ lariat).eval
  have p : (peek X).BQ x = lariat.eval := by
    unfold x
    rw [M.eval_comp,M.pull_m]
    exact peek_toss root (QP.single_trivialBQ.vanishes (by decide)) pure_lariat.eval_deg
  have h : (peek two).BQ x = (send shut).BQ (hyper 2).eval := by
    erw [← gather_peek,Hom.BQ_pre,DG.Hom.composeLeft_apply,p,← M.pull_m,
      ← M.eval_comp,gather,Hom.m_post,M.assoc,← folded_eq]
    erw [scatter_folded]
    rw [M.eval_comp,M.pull_m,slice,pow_one,M.mult_comp_top]
  have d : (QP.gm ℚ).BQ.Deg 1 x :=
    ((tossIn root).pure_m.comp pure_lariat).eval_deg
  apply sub_eq_zero.mp
  by_contra n
  have k := ga_single.vanishes (by decide : (1:ℤ) ≠ 0)
  apply peek_bq_ne (F := two) k k (d.sub (QP.gmMark archQ).deg_winding.neg) n
  rw [map_sub,h,hyper_shut,sub_self]

open AlgebraicGeometry in
theorem connected : ConnectedSpace (QP.gm ℚ).space.scheme.left := by
  let e : Spec (CommRingCat.of (LaurentPolynomial ℚ)) ≅ (QP.gm ℚ).space.scheme.left :=
    (Over.forget _).mapIso
      (Sch.compareModel (GS.Gm.model ℚ) (QP.gm ℚ).space.model)
  let h := Scheme.homeoOfIso e
  exact h.surjective.connectedSpace h.continuous

theorem loop_wt [ConnectedSpace (QP.gm ℚ).space.scheme.left] :
    (hue (VB.K.loop VB.gm)).wt 1 = (tossIn root).m ≫ᵐ lariat := by
  let g := twirl_rank VB.gm (VB.one_rank _)
  rw [hue_loop _ (VB.one_rank _),VRep.Rank.stitch,
    (swing.pure_pin _).weight.wt_comp₀,(spring.coda.pure_outro _).weight.wt_pre₀,
    Split.chi_wt_one g]
  rw [tossIn,Hom.m_post,M.assoc]
  change _ = swing.pin _ ≫ᵐ spring.dia.mStep (toss root) ≫ᵐ lariat
  rw [lariat,(g.c_step rank _ isoTwirl _).after,spring.coda.step_outro]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Character.Lariat
