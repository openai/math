module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Reader
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Lens.Nerve

/-!
Absolute comparison map and properties, through low degrees. And a
second roof giving the same comparison over QP.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Lens

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Plate Sing

section Top

variable {X Y X' Y' : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace X'] [TopologicalSpace Y']
  {p : Y → X} {q : Y' → X'}
  (hp : Net.Full p) (hq : Net.Full q)
  (A : Type) [CommRing A]

/-- Čech-to-Betti comparison. -/
def absolute : (Net p A).H.Hom (Betti X A) :=
  read (embed p A) (resolves hp.cov hp.surj)

theorem absolute_linear : (absolute hp A).Linear A :=
  read_linear _ linear_embed ((nerve p).aug_linear (Sing A) A)

theorem absolute_coeff {A' : Type} [CommRing A'] (φ : A →+* A') (a) :
    absolute hp A' ((Net.coeff p φ).H a) = bCoeff _ φ.toAddMonoidHom (absolute hp A a) :=
  read_natural _ _ _ (coeff_embed φ) ((nerve p).switch_aug (tCoeff φ.toAddMonoidHom)) a

theorem absolute_cup (a b) :
    absolute hp A ((Net.cup p A).H a b) = bCup _ A (absolute hp A a) (absolute hp A b) :=
  read_pair _ _ pair_embed ((nerve p).pair_aug (tCup A)) a b

theorem absolute_pull (s : Boxed p q) (a) :
    absolute hp A ((Net.pull s A).H a) = bPull s.cf A (absolute hq A a) :=
  read_natural _ _ _ (pull_embed s) ((nerveMap s).pull_aug (Sing A)) a

theorem absolute_trace {f : X → X'} {g : Y → Y'} (sq : TopPB g p q f)
    (hf : IsFiniteCover f) (a) :
    absolute hq A ((Net.trace sq hf A).H a) = hf.bTransfer A (absolute hp A a) :=
  read_natural _ _ _ (relay_embed sq hf) (relay_aug sq hf) a

theorem absolute_eq {a b} :
    absolute hp A a = b ↔ (embed p A).H a = ((nerve p).aug (Sing A)).H b :=
  read_eq _

theorem absolute_zero {a} : absolute hp A a = 0 ↔ (embed p A).H a = 0 := by
  rw [absolute_eq,map_zero]

theorem inj_one (a) (da : (Net p A).H.Deg 1 a) (e : absolute hp A a = 0) : a = 0 :=
  bottom.low le_rfl da ((absolute_zero ..).mp e)

private theorem pull_homeo (e : X ≃ₜ Y) : (pull e.continuous A).QI := by
  have h (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
      Function.LeftInverse (bPull e.symm.continuous A) (bPull e.continuous A) := by
    intro
    rw [bPull_bPull, bPull_congr (e.continuous.comp e.symm.continuous)
      continuous_id A (fun _ => e.apply_symm_apply _), bPull_id]
    rfl
  exact Function.bijective_iff_has_inverse.mpr ⟨_, h _ _ e, h _ _ e.symm⟩

private theorem pt_qi :
    (pull (Tuple.continuous_pt hp.cov.continuous) A).QI :=
  pull_homeo A (Tuple.ptHomeo hp.cov.continuous)

private theorem first_test (b) :
    (sheets p A).first.H (((nerve p).aug (Sing A)).H b) = 0 ↔
    bPull hp.cov.continuous A b = 0 := by
  have t : (sheets p A).first.H (((nerve p).aug (Sing A)).H b) =
      bPull Arrayed.continuous_x A b := by
    have e : (sheets p A).first.comp ((nerve p).aug (Sing A)) =
        pull Arrayed.continuous_x A := DG.Hom.ext ((nerve p).first_aug (Sing A))
    have g := congrArg (fun f => f.H b) e
    rw [DG.Hom.H_comp] at g
    exact g
  rw [t, ← (pt_qi hp A).injective.eq_iff,map_zero,bPull_bPull]

theorem image_one (b) (db : (Betti X A).Deg 1 b) :
    (∃ a, (Net p A).H.Deg 1 a ∧ absolute hp A a = b) ↔
    bPull hp.cov.continuous A b = 0 := by
  rw [← first_test hp]
  simp_rw [absolute_eq]
  constructor
  · rintro ⟨a,d,e⟩
    rw [← e]
    exact bottom.vanishes (by decide) d
  · exact bottom.lift (((nerve p).aug (Sing A)).H.deg₀ db)

include hp in
theorem kill_two (s : Boxed p q)
    (h : ∀ b, (Betti Y' A).Deg 1 b → bPull s.cg A b = 0)
    (a) (da : (Net q A).H.Deg 2 a) (e : absolute hq A a = 0) :
    (Net.pull s A).H a = 0 := by
  obtain ⟨t,d,k⟩ := bottom.refine_two da ((absolute_zero ..).mp e)
  apply k bottom ((nerveMap s).pull (Sing A)) _ (pull_embed s)
  apply (pt_qi hp A).injective
  erw [map_zero,sheets_pull,bPull_bPull]
  let c := Tuple.continuous_pt hq.cov.continuous
  have commute (y) : s.map (Tuple.pt p y) = Tuple.pt q (s.g y) :=
    Arrayed.ext_v fun _ => rfl
  rw [bPull_congr (s.continuous_map.comp (Tuple.continuous_pt hp.cov.continuous))
        (c.comp s.cg) A commute, ← bPull_bPull s.cg c]
  exact h _ ((bPull c A).deg₀ d)

theorem at_zero (a) (ha : (Net p A).Cycle a) (da : (Net p A).Deg 0 a) (x : Tuple p 0) :
    bAtPt x.x (absolute hp A ((Net p A).cl a ha)) = Net.val a 0 x := by
  obtain ⟨b,hb,db,e⟩ := ((absolute hp A).deg₀ (da.cl ha)).exists_cl
  have diff := (read_classes (resolves hp.cov hp.surj) ha hb).mp e.symm
  have v := (positive_sheets.no_boundary le_rfl
    (((embed p A).deg₀ da).sub (((nerve p).aug (Sing A)).deg₀ db)) diff)
  rw [← e,bAtPt_cl,← atPt_embed,sub_eq_zero.mp v,Fan.aug_apply,Slices.get_atCol]
  exact (atPt_pull x Arrayed.continuous_x b).symm

theorem at_loop (a) (ha : (Net p A).Cycle a) (da : (Net p A).Deg 1 a)
    {y z : Y} {x : X} (γ : PathQ y z) (hy : p y = x) (hz : p z = x) :
    evalLoop ((γ.push hp.cov.continuous).cast hy.symm hz.symm)
      (absolute hp A ((Net p A).cl a ha)) = -Net.val a 1 (.pair y z (hy.trans hz.symm)) := by
  obtain ⟨b,hb,db,e⟩ := ((absolute hp A).deg₀ (da.cl ha)).exists_cl
  obtain ⟨r,_,base,hor⟩ :=
    Slices.witness bottom (resolves hp.cov hp.surj) da db e.symm
  rw [sheets_base] at base
  let c := Tuple.continuous_pt hp.cov.continuous
  have prim : (Co Y A).d (-(pull c A r)) = pull hp.cov.continuous A b := by
    rw [map_neg, DG.Hom.d_apply₀, ←map_neg]
    exact (congrArg _ base.symm).trans (pull_pull c Arrayed.continuous_x b)
  rw [← e, evalLoop_of_pull hp.cov.continuous hy hz γ hb prim,
    map_neg,map_neg,atPt_pull,atPt_pull,←atPt_embed,←hor,atPt_δ]
  let t := Tuple.pair y z (hy.trans hz.symm)
  have f : t.sub (Fin.succAbove 1) = Tuple.pt p y :=
    Arrayed.ext_v (by intro i; fin_cases i; rfl)
  have l : t.sub (Fin.succAbove 0) = Tuple.pt p z :=
    Arrayed.ext_v (by intro i; fin_cases i; rfl)
  rw [Net.delta, Fin.sum_univ_two]
  rw [f,l]
  simp [add_comm]

end Top

section Algebraic
open CategoryTheory Common
open scoped Analytic

variable {k : Type} [Field k] {B : Vista k} {X X' : QP k}
  (P : Canopy B X) (Q : Canopy B X')
  {a : X ⟶ X'} (b : P.Y ⟶ Q.Y)
  (A : Type) [CommRing A]

/-- Algebraic Čech nerve. -/
@[instance_reducible]
def flag : Fan X where
  atN n := P.flags (Fin (n+1))
  base _ := P.cov.flagsX _
  map := P.cov.flagsSub
  unit := P.cov.flagsSub_id
  comp _ _ := P.cov.flagsSub_comp _ _
  over _ := P.cov.flagsSub_x _

variable (w : b ≫ Q.p = P.p ≫ a)

@[instance_reducible]
def flagMap (w : b ≫ Q.p = P.p ≫ a) :
    (flag P).Lift (flag Q) a where
  arrow _ := P.cov.flagsMap Q.cov _ a b w
  natural _ := (P.cov.flagsMap_sub Q.cov _ _ _ w _).symm
  over _ := (P.cov.flagsMap_x Q.cov _ _ _ w).symm

abbrev bp (B : Vista k) (A : Type) [CommRing A] :=
  (Sing A).pre (QP.ptFunctor B.emb)

abbrev lens := (flag P).slices (bp B A)

theorem positive_lens : (lens P A).Positive :=
  fun _ => Co_GE ..

/-- Identification of complex points with the topological nerve. -/
def prism : ((flag P).via (QP.ptFunctor B.emb)).Lift (nerve P.map) (𝟙 _) where
  arrow _ := TopCat.ofHom ⟨_,(P.homeo _).continuous⟩
  natural _ := by rfl
  over _ := by rfl

def focus : (sheets P.map A).Hom (lens P A) :=
  (prism P).pull (Sing A)

theorem focus_app (n) :
    (focus P A).app n = pull (P.homeo _).continuous A := rfl

theorem focus_aug (x) :
    (focus P A).total ((nerve P.map).aug (Sing A) x) =
    (flag P).aug (bp B A) x := by
  refine ((prism P).pull_aug (Sing A) x).trans ?_
  erw [Theory.pull_id]
  rfl

theorem focus_qi : (focus P A).total.QI :=
  (focus P A).total_qi positive_sheets (positive_lens P A)
    (fun _ => pull_homeo A (P.homeo _))

theorem resolves_flag : ((flag P).aug (bp B A)).QI := by
  have e : ((flag P).aug (bp B A)) =
      (focus P A).total.comp ((nerve P.map).aug (Sing A)) :=
    DG.Hom.ext (fun x => (focus_aug P A x).symm)
  rw [e]
  exact (focus_qi P A).comp (resolves P.top P.surj)

def beam : (P.net A).Hom (lens P A).total :=
  (focus P A).total.comp (embed P.map A)

theorem beam_linear : (beam P A).Linear A :=
  DG.Hom.Semilinear.comp
    (show (focus P A).total.Linear A from (prism P).pull_linear (Sing A) A)
    linear_embed

theorem beam_ground (x) : (lens P A).Ground (beam P A x) :=
  (ground_embed x).total (focus P A)

theorem beam_get (n) (x) :
    (lens P A).get n (beam P A x) =
      co₀ (Net.val x n ∘ P.homeo _) := by
  erw [beam,DG.Hom.comp_apply,Slices.Hom.get_total,focus_app,get_embed,pull_co₀]

/-- Algebraic-roof characterization of the same comparison. -/
theorem absolute_beam (x) :
    read (beam P A) (resolves_flag P A) x = absolute P.full A x :=
  read_via _ _ (focus P A).total (fun _ => rfl) (focus_aug P A) x

theorem beam_pull (x) :
    ((flagMap P Q b w).pull (bp B A)).total (beam Q A x) =
      beam P A ((Canopy.Lift.alg b w).pull A x) := by
  refine Slices.ext _ fun n => ?_
  rw [beam_get,Slices.Hom.get_total,beam_get]
  change pull (((flagMap P Q b w).arrow n).hom.continuous_app B.emb) A (co₀ _) = co₀ _
  rw [pull_co₀]
  exact congrArg co₀ (funext fun t =>
    (congrArg (Net.val x n) (P.homeo_map _ b w t)).trans
      (Net.val_pull (Canopy.Lift.alg b w).box x n _).symm)

theorem beam_value (n x) (t : B.pt (P.flags (Fin (n+1)))) :
    bAtPt t ((beam_ground P A x).part n) = Net.val x n (P.homeo _ t) := by
  refine (bAtPt_cl t _ ((beam_ground P A x).cycle n)).trans ?_
  rw [beam_get,atPt_co₀]
  rfl

theorem beam_deg (n x) :
    ((lens P A).X n).H.Deg 0 ((beam_ground P A x).part n) :=
  ((beam_ground P A x).deg n).cl _

theorem beam_act [Finite A] (n x g) :
    B.act (P.flags (Fin (n+1))) A g ((beam_ground P A x).part n) =
    (beam_ground P A (P.act A g x)).part n :=
  bAtPt_ext ((B.act (P.flags (Fin (n+1))) A g).deg₀ (beam_deg P A n x))
    (beam_deg P A n (P.act A g x))
    (fun t => (P.flags_act n x _ (beam_value P A n x) g t).trans (beam_value ..).symm)

end Algebraic

/-! A panel induces an operator on flag totals for every theory. -/

open CategoryTheory Common
open scoped Analytic

variable {k : Type} [Field k] {B : Vista k} {X Y : QP k}
  {P : Canopy B X} {Q : Canopy B Y} {f : Dia.of X ⟶ᵈ Dia.of Y}
  (u : Panel P Q f) (T : Theory (QP k))

abbrev edges (i) := flagMap P Q (u.top i) (u.w i)

theorem weighted (x) :
    f.eval T x = ∑ i, u.weight i • T.pull (u.bot i) x := by
  conv_lhs => rw [u.total, Dia.Hom.eval_sum, DG.Hom.sum_apply]
  simp [Dia.eval_ofHom]
  rfl

def weave : ((flag Q).slices T).Hom ((flag P).slices T) where
  app n := ∑ i, u.weight i • ((edges u i).pull T).app n
  natural g x := by simp [map_sum,Slices.Hom.natural]

abbrev op := (weave u T).total

theorem op_apply (x) :
    op u T x = ∑ i, u.weight i • ((edges u i).pull T).total x := by
  apply Slices.ext
  intro n
  simp [op,map_sum,weave]

theorem op_aug (x) :
    op u T ((flag Q).aug T x) = (flag P).aug T (f.eval T x) := by
  simp [op_apply,Fan.Lift.pull_aug,weighted u,map_sum]

theorem op_linear (R : Type) [CommRing R] [∀ x, Module R (T.obj x)] [T.Linear R] :
    (op u T).Linear R := by
  intro r x
  rw [RingHom.id_apply,op_apply,op_apply,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_comm r]
  exact congrArg _ ((edges u i).pull_linear T R r x)

theorem op_switch {T U} (e : Theory.Hom T U) (x) :
    op u U (((flag Q).switch e).total x) =
    ((flag P).switch e).total (op u T x) := by
  simp [op_apply,map_sum,Fan.Lift.switch_pull]

theorem op_beam (A : Type) [CommRing A] (x) :
    op u (bp B A) (beam Q A x) = beam P A (u.pull A x) := by
  simp [op_apply,edges,beam_pull,u.pull_apply,map_sum,Panel.lift]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Lens
