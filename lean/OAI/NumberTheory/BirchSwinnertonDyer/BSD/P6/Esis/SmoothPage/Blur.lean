module
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.StageIntegral
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.SmoothPage.Bind

/-!
## Translation homotopy for fiber averaging

For smooth closed periodic forms: for each lattice period, adjust by d
of the averaged contraction with an affine (mean zero sawtooth) weight.
This averages in that coordinate; earlier translation invariances are
thus retained, and the adjustment vanishes
wherever the form was already fiber-constant.

-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Plate Matrix Module Function Set Metric Filter
open scoped Topology ContDiff

noncomputable section

namespace BSD.P6.Esis
namespace SmoothPage

open Pennant Edge

variable {D t : ℕ} {X : Type} [TopologicalSpace X] {B : Scene X}
variable (b : Book D t B) {α β : B.Form} {M N : Label D} {x : Plane t}
variable {f g : (flat t).Form} {z : ℂ}

open MeasureTheory

variable {v w : Fiber t}

def shift (v : Fiber t) (x : Plane t) := (x.1,x.2 + v)

lemma shift_eq (v : Fiber t) : shift v = fun x => x + (0,v) :=
  funext fun _ => Prod.ext (add_zero _).symm rfl

lemma shift_add (v w : Fiber t) (x) :
    shift (v+w) x = shift w (shift v x) :=
  Prod.ext rfl (add_assoc ..).symm

@[simp] lemma shift_zero (x : Plane t) : shift 0 x = x :=
  Prod.ext rfl (add_zero _)

def Period (f : (flat t).Form) (v : Fiber t) : Prop :=
  ∀ x, 0 < x.1.im → f (shift v x) = f x

lemma period_zero (f : (flat t).Form) : Period f 0 := fun _ _ => by rw [shift_zero]

lemma Period.add (hv : Period f v) (hw : Period f w) : Period f (v+w) := fun x hx => by
  rw [shift_add, hw (shift v x) hx, hv x hx]


def line (f : (flat t).Form) (v : Fiber t) (x : Plane t) (s : ℝ) : Blade (Plane t) :=
  f (shift (s • v) x)

lemma line_add (f : (flat t).Form) (v x) (a s : ℝ) :
    line f v x (a+s) = line f v (shift (a • v) x) s := by
  rw [line,add_smul,shift_add]; rfl

lemma period_line (hp : Period f w) (v) (hx : 0 < x.1.im) :
    line f v (shift w x) = line f v x := by
  funext s
  rw [line,← shift_add,add_comm,shift_add]
  exact hp (shift _ x) hx

lemma nice_line (hn : Nice f) (v) (hx : 0 < x.1.im) :
    Continuous (line f v x) := by
  refine continuous_iff_continuousAt.mpr fun s => ?_
  exact (hn (shift (s • v) x) hx).continuousAt.comp
    (f := fun s : ℝ => shift (s • v) x) (by unfold shift; fun_prop)

def haze (v : Fiber t) (f : (flat t).Form) : (flat t).Form := fun x =>
  ∫ s in (0:ℝ)..1, line f v x s

def blur (v : Fiber t) (f : (flat t).Form) : (flat t).Form := fun x =>
  ∫ s in (0:ℝ)..1, (1/2-s) • Blade.cut ((0:ℂ),v) (line f v x s)

lemma period_haze (hp : Period f w) (v) : Period (haze v f) w :=
  fun x hx => by simp only [haze,period_line hp v hx]

lemma period_blur (hp : Period f w) (v) : Period (blur v f) w :=
  fun x hx => by simp only [blur,period_line hp v hx]

open intervalIntegral in
lemma all_haze (hn : Nice f) (hp : Period f v) (a : ℝ) :
    Period (haze v f) (a • v) := by
  intro x hx
  unfold haze
  have L (s) : line f v x (1+s) = line f v x s := by
    rw [line_add,one_smul,period_line hp v hx]
  have shiftEq := integral_comp_add_left (a := 0) (b := a) (line f v x) 1
  simp only [L,add_zero,add_comm 1 a] at shiftEq
  simp_rw [← line_add]
  rw [integral_comp_add_left,add_zero]
  have c := nice_line hn v hx
  apply add_left_cancel (a := ∫ s in 0..a, line f v x s)
  rw [integral_add_adjacent_intervals (c.intervalIntegrable ..) (c.intervalIntegrable ..),
    shiftEq, add_comm (∫ s in 1..a+1, line f v x s),
    integral_add_adjacent_intervals (c.intervalIntegrable ..) (c.intervalIntegrable ..)]

private lemma zero_linch : (∫ s in (0:ℝ)..1, 1/2-s) = 0 := by
  have e := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1) (fun s => 1/2-s) 1
  simp only [sub_zero, sub_self,
    show ∀ s : ℝ, 1/2-(1-s) = -(1/2-s) by intros; ring,
    intervalIntegral.integral_neg] at e
  linarith

lemma rigid_blur (h : Rigid f x.1) (v) : blur v f x = 0 ∧ haze v f x = f x := by
  have e (s) : line f v x s = f x := h _ _
  constructor
  · simp_rw [blur,e]
    rw [intervalIntegral.integral_smul_const,zero_linch,zero_smul]
  · simp_rw [haze,e]
    rw [intervalIntegral.integral_const,sub_zero,one_smul]


/-! ## Iteration along lattice basis -/

def rib : Fin t ⊕ Fin t → FCoord t ℤ
  | .inl i => (Pi.single i 1,0)
  | .inr i => (0,Pi.single i 1)

lemma stiff_of_ribs (h : ∀ i (a : ℝ), Period f (a • latt (rib i))) : Stiff f := by
  have all (v : Fiber t) : Period f v := by
    let c := Sum.elim v.1 v.2
    have e : ∑ i, c i • latt (rib i) = v := by
      ext <;> simp [Fintype.sum_sum_type,c,rib,Prod.fst_sum,Prod.snd_sum,Finset.sum_apply,
        Pi.single_apply]
    rw [← e]
    generalize (Finset.univ : Finset (Fin t ⊕ Fin t)) = s
    induction s using Finset.induction with
    | empty => simpa using period_zero f
    | insert _ _ hn ih => rw [Finset.sum_insert hn]; exact (h _ _).add ih
  intro z hz v w
  have k := all (v-w) (z,w) hz
  rwa [shift,show w+(v-w) = v by abel] at k

lemma Period.mono (hp : Period f v)
    (he : ∀ x, 0 < x.1.im → f x = g x) : Period g v := by
  intro x hx
  rw [← he x hx,← he (shift v x) hx,hp x hx]

def BlurRule (t : ℕ) : Prop :=
  ∀ (f : (flat t).Form) v, Nice f → Closed f → Period f v →
    Nice (blur v f) ∧ ∀ x, 0 < x.1.im → f x + (flat t).d (blur v f) x = haze v f x

lemma local_freeze (rule : BlurRule t) : LocalFreeze t := by
  intro f nf cf pf
  have aux (s : Finset (Fin t ⊕ Fin t)) :
      ∃ g, Nice g ∧ Periodic g ∧ Periodic (f + (flat t).d g) ∧
        (∀ i ∈ s, ∀ a : ℝ, Period (f + (flat t).d g) (a • latt (rib i))) ∧
        ∀ x, 0 < x.1.im → Rigid f x.1 → g x = 0 ∧ (flat t).d g x = 0 := by
    induction s using Finset.induction with
    | empty =>
      refine ⟨0, fun _ _ => Stage.good_zero _, fun _ _ _ => rfl, ?_, by simp, by simp⟩
      rwa [map_zero, add_zero]
    | insert i s _ ih =>
      obtain ⟨g,ng,pg,p,hs,hg⟩ := ih
      let F := f + (flat t).d g
      have nF : Nice F := fun _ hx => (nf _ hx).add (ng _ hx).d
      have cF : Closed F := fun x hx => by
        rw [show F = f + (flat t).d g from rfl, map_add,Pi.add_apply,cf x hx,(ng _ hx).d_d,add_zero]
      let v := latt (rib i)
      have pv : Period F v := p _
      obtain ⟨nb,eb⟩ := rule F v nF cF pv
      have eq (x) (hx : 0 < x.1.im) :
          haze v F x = (f + (flat t).d (g + blur v F)) x := by
        rw [map_add,← add_assoc]; exact (eb x hx).symm
      refine ⟨g + blur v F, fun _ hx => (ng _ hx).add (nb _ hx), ?_, ?_, ?_, ?_⟩
      · intro n x hx
        have hp : Period F (latt n) := p n
        rw [Pi.add_apply,Pi.add_apply,pg n x hx]
        exact congrArg _ (period_blur hp v x hx)
      · intro n
        have hp : Period F (latt n) := p n
        exact (period_haze hp v).mono eq
      · intro j hj a
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact (all_haze nF pv a).mono eq
        · exact (period_haze (hs j hj a) v).mono eq
      · intro x hx hr
        have rF : Rigid F x.1 := hr.congr fun w => by
          rw [show F = f + (flat t).d g from rfl,Pi.add_apply,(hg (x.1,w) hx hr).2,add_zero]
        obtain ⟨z,e⟩ := rigid_blur (x := x) rF v
        have dz : (flat t).d (blur v F) x = 0 :=
          add_left_cancel ((eb x hx).trans (e.trans (add_zero _).symm))
        simp [hg x hx hr,z,dz]
  obtain ⟨g,ng,pg,_,p,hg⟩ := aux Finset.univ
  exact ⟨g,ng,pg,stiff_of_ribs (fun i => p i (Finset.mem_univ i)),hg⟩


/-! ## Cartan and integration by parts -/

lemma pull_shift (w : Fiber t) (g x) :
    (flat t).pull (flat t) (shift w) g x = g (shift w x) := by
  rw [Stage.pull_apply, shift_eq, Stage.D_translate]
  exact Blade.pull_id _

def stroke (v : Fiber t) (f : (flat t).Form) (s : ℝ) : (flat t).Form :=
  fun x => (1/2-s) • Blade.cut (0,v) (line f v x s)

lemma d_stroke (hn : Nice f) (v) (hx : 0 < x.1.im) (s) :
    (flat t).d (stroke v f s) x =
      (1/2-s) • (flat t).d (fun y => Blade.cut (0,v) (f y)) (shift (s • v) x) := by
  have e : stroke v f s = (1/2-s) • (flat t).pull (flat t) (shift (s • v))
      (fun y => Blade.cut (0,v) (f y)) := by
    funext y
    rw [Pi.smul_apply,pull_shift]; rfl
  have hs : (flat t).Smooth (flat t) (shift (s • v)) :=
    Stage.smooth_room_iff.mpr (by rw [shift_eq]; fun_prop)
  rw [e,LinearMap.map_smul_of_tower,Pi.smul_apply,
    ((hn (shift (s • v) x) hx).cut_const (0,v)).d_pull (hs x),pull_shift]

open intervalIntegral in
lemma cartan_stroke (hn : Nice f) (hc : Closed f) (hp : Period f v) (hx : 0 < x.1.im) :
    (∫ s in (0:ℝ)..1, ((flat t).d (stroke v f s) x : Blade (Plane t))) = haze v f x - f x := by
  let g : (flat t).Form := (flat t).d (fun y => Blade.cut (0,v) (f y))
  have hd (s) : HasDerivAt (line f v x) (line g v x s) s := by
    have hs : HasDerivAt (fun r : ℝ => shift (r • v) x) (0,v) s := by
      have e (r : ℝ) : shift (r • v) x = x + r • ((0,v) : Plane t) := by
        ext <;> simp [shift]
      simp_rw [e]
      simpa using (((hasDerivAt_id' s).smul_const ((0,v) : Plane t)).const_add x)
    have hy := hn (shift (s • v) x) hx
    have k := hy.differentiableAt.hasFDerivAt.comp_hasDerivAt s hs
    rw [← hy.cartan, hc (shift (s • v) x) hx, map_zero,zero_add] at k
    exact k
  have ng : Nice g := fun _ hy => ((hn _ hy).cut_const (0,v)).d
  have k := integral_smul_deriv_eq_deriv_smul
    (a := 0) (b := 1) (u := fun s : ℝ => 1/2-s) (u' := fun _ => -1)
    (fun s _ => (hasDerivAt_id' s).const_sub (1/2)) (fun s _ => hd s)
    intervalIntegrable_const ((nice_line ng v hx).intervalIntegrable ..)
  simp_rw [d_stroke hn _ hx]
  change (∫ s in (0:ℝ)..1, (1/2-s) • line g v x s) = _
  have e0 : line f v x 0 = f x := by rw [line,zero_smul,shift_zero]
  have e1 : line f v x 1 = f x := by rw [line,one_smul,hp x hx]
  rw [k,e0,e1,← sub_smul,show (1/2-1)-(1/2-0 : ℝ) = -1 by norm_num]
  simp only [neg_one_smul,intervalIntegral.integral_neg,haze]
  abel

private lemma d_integral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {F : ℝ × E → Blade E} {a b : ℝ} {x : E}
    (h : (Room E).PathAt (Room (Blade E)) F a b x) :
    (Room E).d (fun y => ∫ s in a..b, F (s,y)) x =
      ∫ s in a..b, ((Room E).d (fun y => F (s,y)) x : Blade E) := by
  let B := finBasis ℝ E
  let D : (E →L[ℝ] Blade E) →L[ℝ] Blade E :=
    LinearMap.toContinuousLinearMap
    { toFun := fun L => ∑ i, Blade.of (Blade.realDual B i) * L (B i)
      map_add' := by intros; simp [mul_add,Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.smul_sum] }
  have d {f : E → Blade E} (hf : (Room E).SmoothAt (Room (Blade E)) f x) :
      (Room E).d f x = D (fderiv ℝ f x) :=
    (Stage.good_room_iff.mpr hf).d_room B
  rw [d h.integral, h.hasFDerivAt_integral.fderiv]
  refine (D.intervalIntegral_comp_comm h.partial_fderiv.intervalIntegrable).symm.trans
    (intervalIntegral.integral_congr fun s hs => (d (h.slice hs)).symm)

lemma rule (t : ℕ) : BlurRule t := by
  intro f v hn hc hp
  let F (p : ℝ × Plane t) : Blade (Plane t) := stroke v f p.1 p.2
  have h (x) (hx : 0 < x.1.im) :
      (flat t).PathAt (Room (Blade (Plane t))) F 0 1 x := by
    intro s _
    let T (p : ℝ × Plane t) := shift (p.1 • v) p.2
    have ht : ((Room ℝ).prod (flat t)).Smooth (flat t) T := by
      rw [Stage.prod_room]
      exact Stage.smooth_room_iff.mpr (by unfold T shift; fun_prop)
    have h1 : ((Room ℝ).prod (flat t)).SmoothAt (Room ℝ)
        (fun p => 1/2-p.1) (s,x) :=
      (Stage.smoothAt_const _ _).sub (Stage.smoothAt_fst _ _)
    exact h1.smul ((ht (s,x)).trans ((hn (T (s,x)) hx).cut_const (0,v)).smooth)
  refine ⟨fun x hx => Stage.good_room_iff.mpr (h x hx).integral,fun x hx => ?_⟩
  have e : (flat t).d (blur v f) x = haze v f x - f x :=
    (d_integral (h x hx)).trans (cartan_stroke hn hc hp hx)
  rw [e,add_sub_cancel]

lemma localFreeze (t : ℕ) : LocalFreeze t := local_freeze (rule t)

end SmoothPage
end BSD.P6.Esis

end
end OAI.NumberTheory.BirchSwinnertonDyer
