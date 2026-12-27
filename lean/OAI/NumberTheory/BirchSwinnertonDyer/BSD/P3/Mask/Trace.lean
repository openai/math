module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask.RealImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Capacity

/-!
# Compatibility of integral and real operations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory P2 Probe Vol Real

variable {R : Realization} {X Y N D E F : R.Rect} {U V : R.sat.C}

variable {A : Finset ℝ}

/-- Traces onto box labels and realizes the operation. -/
def Traces (f : RealMove R U D E) (g : Op R A U X Y) : Prop :=
  ∀ ⦃V⦄ (a : V ⟶ U) ⦃x z⦄, through D x → forgetBox R D z = realize x →
    through E (run g a x) ∧ forgetBox R E (f.hom a z) = realize (run g a x)

variable {f : RealMove R U D E} {g : Op R A U X Y}

theorem Traces.comp {f' : RealMove R U E F} {g' : Op R A U Y N} (h : Traces f g) (k : Traces f' g') :
    Traces (f ≫ f') (g ≫ g') := by
  intro _ a _ _ hx e
  rw [run_comp]
  exact k a (h a hx e).1 (h a hx e).2

theorem Traces.res (h : Traces f g) (a : V ⟶ U) :
    Traces (f.res a) ((overMap a).map g) :=
  fun _ b _ _ hx e => h (b ≫ a) hx e

theorem Traces.add {f' g'} (h : Traces f g) (k : Traces f' g') :
    Traces (f+f') (g+g') := by
  intro _ a _ z hx e
  rw [run_add]
  refine ⟨(h a hx e).1.add (k a hx e).1,?_⟩
  change forgetBox R E (f.hom a z + f'.hom a z) = _
  rw [(forgetBox R E).app_add,(h a hx e).2,(k a hx e).2, realize.app_add]

theorem traces_zero : Traces (0 : RealMove R U D E) (0 : Op R A U X Y) := by
  intro _ a x z hx e
  rw [run_zero]
  exact ⟨(Z R E).part.zero, (forgetBox R E).app_zero.trans realize.app_zero.symm⟩

theorem traces_sum {ι : Type*} (s : Finset ι)
    {f : ι → RealMove R U D E} {g : ι → Op R A U X Y}
    (h : ∀ i, Traces (f i) (g i)) :
    Traces (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (traces_zero (U:=U) (A:=A))
  | @insert _ _ hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi]; exact (h _).add ih

theorem traces_cls (d : On A X D)
    (h : ∀ ⦃V⦄ (a : V ⟶ U) (y : L R V) ⦃z⦄, through D (cls y) →
      forgetBox R D z = realize (cls y) →
      through E (run g a (cls y)) ∧
        forgetBox R E (f.hom a z) = realize (run g a (cls y))) :
    Traces f g := by
  intro V a x z hx e
  have k : Loc fun b =>
      through E ((G R).res b (run g a x)) ∧
      (RB R).res b (forgetBox R E (f.hom a z)) = (RB R).res b (realize (run g a x)) := by
    refine (loc_cls x).mono fun b ⟨y,r⟩ => ?_
    rw [(forgetBox R E).natural,f.hom.natural,realize.natural,run_res _ _ _ (hx.area d),← r]
    exact h _ y (r.symm ▸ hx.res b) (by rw [r, ← realize.natural,← e,(forgetBox R D).natural])
  exact ⟨(Z R E).part.of_loc (k.mono fun _ p => p.1),
    (RB R).sheaf.sep (k.mono fun _ p => p.2)⟩

/-- Restriction to the lattice detects continuous sliced operations. -/
theorem of_incl_zero (h : ∀ ⦃V⦄ (a : V ⟶ U) x, f.hom a ((R.V D).incl x) = 0) :
    f = 0 := by
  refine ocost_sep _ (fun t => nonpos_iff_eq_zero.mp <|
    ge_of_tendsto (ocost_tendsto f) (Filter.Eventually.of_forall fun s => ?_))
  rw [BanSlice.ocost_scaled_le_iff (exp_pos (s-t)), ← exp_add, add_sub_cancel]
  intro V a x _
  have hx := R.V_round D (show (⊤ : (R.V D).arch.obj.Part) x from trivial)
  rw [RAb.Part.add_apply] at hx
  refine RAb.Part.cost_le_loc (hx.mono fun b ⟨y,z,hy,hz,e⟩ => ?_)
  rw [f.hom.natural,← e,f.hom.app_add]
  have k : f.hom (b ≫ a) y = 0 := by
    rw [RAb.Part.image_apply] at hy
    refine (R.V E).arch.obj.sheaf.sep (hy.mono fun c ⟨w,_,r⟩ => ?_)
    rw [f.hom.natural,← r,h,(R.V E).arch.obj.res_zero]
  rw [k,zero_add]
  exact BanSlice.cost_le_ocost f _ _ hz

theorem Traces.unique {f'} (h : Traces f g) (k : Traces f' g) : f = f' := by
  rw [← sub_eq_zero]
  refine of_incl_zero fun V a x => ?_
  change f.hom a ((R.V D).incl x) - f'.hom a ((R.V D).incl x) = 0
  have hx := (Z R D).arrow_part x
  rw [sub_eq_zero,← RAb.app_eq_iff (forgetBox R E),
    (h a hx (forget_incl x)).2,(k a hx (forget_incl x)).2]

theorem Traces.nom {f : RealOp R U} {t : Test R A U} (h : Traces f t.op) :
    (R.sat.over U).map R.W.incl ≫ f.hom = t.nom ≫ (R.sat.over U).map R.W.incl :=
  SliceR.hom_ext _ _ (fun a x => by
    change f.hom a (R.W.incl x) = R.W.incl (t.nom a x)
    have hx := (Z R .base).arrow_part x
    rw [← RAb.app_eq_iff (forgetBox R .base),forget_incl,
      (h a hx (forget_incl x)).2,← t.run_nom a hx,run_arrow])

variable {d : Desk}

theorem Based.traces_S (o : Based d D) (s : Scene R d A X) {I : Arc} {x : L R U}
    (p : On A X D) (l : X ≤ D)
    (hx : through (d.high X I.r) (cls x)) :
    Traces (o.S (I:=I) (hx.mono (d.high_mono l le_rfl))) (s.S I x) := by
  refine traces_cls p fun _ a y _ hy e => ?_
  rw [s.run_S (I:=I) hx a p hy]
  have hx' := hx.mono (d.high_mono l le_rfl)
  have k := ((o.home (I:=I) hx').pull a).mul hy
  refine ⟨s.project_fits p k I,?_⟩
  rw [realize_cls] at e
  change forgetBox R D (o.op (I:=I) hx' a _) = _
  have e' : liftR (pull a x) * liftR y = liftR (pull a x * y) := by
    ext; exact (Int.cast_mul ..).symm
  rw [o.app (I:=I) hx' a e,realize_pr I (s.fits p k), Based.out,e',realize_cls]

theorem Based.traces_H (o : Based d D) (s : Scene R d A X) {c : Contact} {x : L R U}
    (p : On A X D) (l : X ≤ D)
    (hx : through (d.arc X c.mult) (cls x)) :
    Traces (o.H c x) (s.H c x) := by
  rw [Based.H,_root_.dite_eq_left (hx.mono (d.arc_mono l le_rfl)),Scene.H]
  refine Traces.comp ?_ (o.traces_S s p l (Scene.separated hx))
  intro _ a _ _ hy e
  rw [s.run_P _ a p hy]
  exact ⟨s.project_fits p hy _,o.proj_nom _ hy e⟩

theorem Lens.Tint.traces_formula {l : Lens R X} (m : l.Tint U)
    (s : Scene R l.d A X) :
    Traces m.formula (s.H l.pair m.x) := by
  rw [Lens.pair,s.H_strict _ _ _ m.high_u]
  exact l.based.traces_S s (.refl _ _) le_rfl m.high_v

/-- Box inclusion on the real side. -/
abbrev rise (U : R.sat.C) (e : D ≤ E) : RealMove R U D E :=
  (Box.inc R.VDiagram e).arch.over U

theorem rise_cost (e : D ≤ E) : ocost (rise U e) 0 = 0 := by
  rw [rise,Ban.ocost_over,Box.inc,R.VDiagram_ocost]

theorem ocost_rise_pre (e : D ≤ E) (f : RealMove R U E F) (t : ℝ) :
    ocost (rise U e ≫ f) t ≤ ocost f t := by
  simpa only [zero_add,rise_cost] using ocost_comp (rise U e) f 0 t

theorem forget_rise (e : D ≤ E) (a : V ⟶ U) (x) :
    forgetBox R E ((rise U e).hom a x) = forgetBox R D x :=
  RAb.congr_apply (Subobject.ofLE_arrow ((spr R).mono e)) _

theorem ball_cost (t : ℝ) (x : (R.V D).arch.obj U) :
    ((R.V D).arch.ball t).cost x = (R.q.up.Rball t).cost (forgetBox R D x) := by
  rw [R.V_ball,RAb.Part.cost_preimage]
  rfl

theorem ocost_rise_post (e : E ≤ F) (f : RealMove R U D E) (t : ℝ) :
    ocost (f ≫ rise U e) t = ocost f t := by
  apply eq_of_forall_ge_iff
  intro c
  rw [BanSlice.ocost_le_iff,BanSlice.ocost_le_iff]
  apply forall_congr'
  intro V
  apply forall_congr'
  intro a
  apply forall_congr'
  intro x
  change (_ → ((R.V F).arch.ball _).cost ((rise U e).hom a _) ≤ _) ↔
    (_ → ((R.V E).arch.ball _).cost _ ≤ _)
  rw [ball_cost,ball_cost,forget_rise]

theorem Traces.rise_pre (h : Traces f g) (e : F ≤ D) :
    Traces (rise U e ≫ f) g := by
  intro V a x z hx hz
  exact h a (hx.mono e) ((forget_rise e a z).trans hz)

theorem Traces.rise_post (h : Traces f g) (e : E ≤ F) :
    Traces (f ≫ rise U e) g := by
  intro V a x z hx hz
  exact ⟨(h a hx hz).1.mono e,(forget_rise e a _).trans (h a hx hz).2⟩

theorem Traces.lower (h : Traces f g) (e : F ≤ E)
    (k : Sends g (Z R D) (Z R F)) :
    ∃ f' : RealMove R U D F, Traces f' g ∧ f' ≫ rise U e = f := by
  let b := (Box.back R.VDiagram e).arch.over U
  have eb : rise U e ≫ b = 𝟙 _ :=
    congrArg (fun w => w.arch.over U) (Box.inc_back R.VDiagram e)
  have j : Traces (f ≫ b) g := by
    intro V a x z hx hz
    have u : through F (run g a x) := k a hx
    obtain ⟨y,ey⟩ := ((rGroup R F).part_apply _).mp u.realize
    have v : (rise U e).hom a y = f.hom a z :=
      RAb.injective (forgetBox R E) <| ((forget_rise e a y).trans ey).trans (h a hx hz).2.symm
    refine ⟨u,?_⟩
    change forgetBox R F (b.hom a (f.hom a z)) = _
    rw [← v]
    change forgetBox R F ((rise U e ≫ b).hom a y) = _
    rw [eb]
    exact ey
  exact ⟨_,j,(j.rise_post e).unique h⟩

theorem Traces.natural {D' E'} {f' : RealMove R U D' E'}
    (h : Traces f g) (k : Traces f' g) (d : D ≤ D') (e : E ≤ E') :
    f ≫ rise U e = rise U d ≫ f' :=
  (h.rise_post e).unique (k.rise_pre d)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask
