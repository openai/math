module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Reads
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Archive.Plate

/-!
# G archive: optical renderer

Reading the optical equations, also on varying backgrounds.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Archive

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open ZoomCalc Ultra AxK
open scoped FastInstances Matrix
open scoped Matrix.Norms.Elementwise FastInstances.Elementwise
sb_fix_matrix

variable [Zoom] {s : Seed K} {u : Hy (Seed ℝ)} {t φ : Hy ℝ} {x : TS K} {y : Hy (TS ℝ)}

structure Shot (s : Seed K) (u : Hy (Seed ℝ)) (t φ : Hy ℝ)
    (x : TS K) (y : Hy (TS ℝ)) : Prop extends Strip s u t φ where
  reads : Reads x (y - dp u.toTicks t φ)

theorem Printed.shot (h : Printed s u) (hx : Reads x y) : Shot s u 0 0 x y :=
  ⟨h.strip,by simpa only [dp_zero,sub_zero] using hx⟩

namespace Strip

-- set the translation

variable (h : Strip s u t φ)
include h
local notation "δ" => dp u.toTicks t φ

section

-- h used here as a carrier of parameters

set_option linter.unusedSectionVars false

theorem timeCoord : Focus x δ Prod.fst (fun y => y.1 - t/u.m) :=
  Focus.ident.fst

theorem posCoord : Focus x δ (fun x => x.2.1) (fun y => y.2.1 - vec3 φ 0 0) :=
  Focus.ident.snd.fst

theorem angle : Angle x δ (fun x => x.2.1 0) (fun x => x.2.1 0) :=
  Angle.of_slide (h.posCoord.apply 0) h.turn
    (fun _ => .of_forall ((sub_add_cancel _ _).symm))

theorem radius : Focus x δ (fun x => x.2.1 1) (fun x => x.2.1 1) :=
  (h.posCoord.apply 1).congr fun _ _ => .of_forall (sub_zero _).symm

theorem lat : Focus x δ (fun x => x.2.1 2) (fun x => x.2.1 2) :=
  (h.posCoord.apply 2).congr fun _ _ => .of_forall (sub_zero _).symm

theorem mom : Focus x δ (fun x => x.2.2) (fun x => x.2.2) :=
  Focus.ident.snd.snd.congr fun _ _ => .of_forall (sub_zero _).symm

theorem pack {a : TS K → TS K} {b : Hy (TS ℝ → TS ℝ)}
    (ht : Focus x δ (fun x => (a x).1) (fun x => (b x).1 - t/u.m))
    (hr : Focus x δ (fun x => (a x).2.1) (fun x => (b x).2.1 - vec3 φ 0 0))
    (hm : Focus x δ (fun x => (a x).2.2) (fun x => (b x).2.2)) :
    Focus x δ a (fun y => b y - δ) :=
  ht.pair (hr.pair (hm.congr (g' := fun y => (b y).2.2 - 0)
    (fun _ _ => .of_forall (sub_zero _))))

end

theorem seat : Focus x δ s.seat (fun y => u.seatR y - dt t) := by
  have un := Focus.vec3 (x := x) (h.lat.cos.mul h.angle.cos)
    (h.lat.cos.mul h.angle.sin) h.lat.sin
  refine ((Focus.const h.dial.m).smul (h.timeCoord.finCons (h.radius.smul un))).congr ?_
  intro y _
  filter_upwards [h.dial.raw] with _ hb
  refine funext (Fin.cases ?_ ?_)
  · change u.m*y.1 - t = u.m*(y.1 - t/u.m)
    rw [mul_sub,mul_div_cancel₀ _ hb.m_pos.ne']
  · intro i
    simp only [dt,Ticks.seatR,Ax.polar,tx,Pi.sub_apply,Pi.smul_apply,
      Fin.cons_succ,Pi.zero_apply,sub_zero]
    rfl

theorem jac : Focus x δ (fun x => polarJac x.loc) (fun x => Ax.polarJac x.locR) :=
  let a := h.angle (x := x)
  let c := h.lat.cos (x := x)
  let s' := h.lat.sin (x := x)
  let r := h.radius (x := x)
  let d := r.neg.mul s'
  .ofMatrix (.vec4
    (.vec4 .one .zero .zero .zero)
    (.vec4 .zero ((r.neg.mul c).mul a.sin) (c.mul a.cos) (d.mul a.cos))
    (.vec4 .zero ((r.mul c).mul a.cos) (c.mul a.sin) (d.mul a.sin))
    (.vec4 .zero .zero s' (r.mul c)))

theorem foot : Focus x δ TS.foot (fun y => y.foot - δ) := by
  refine h.pack h.timeCoord ?_ (.vec3 (h.mom.apply 0) .zero (h.mom.apply 2))
  refine .pi fun i => ?_
  fin_cases i
  · exact h.posCoord.apply 0
  · exact Focus.const (by simpa only [sub_zero] using Reads.ofNat 3 :
      Reads (3 : K) ((3 : ℝ)-0))
  · exact h.posCoord.apply 2

theorem hom {f : TS K → K} {g : Hy (TS ℝ → ℝ)}
    (hf : ∀ z : TS K, Focus z δ f g) (hn : x.2.2 0 ≠ 0) :
    Focus x δ (rehom f) (rehomR g) := by
  have p := (h.mom (x := x) |>.apply 0).neg
  exact p.mul ((hf _).over (h.pack h.timeCoord h.posCoord ((p.inv (neg_ne_zero.mpr hn)).smul h.mom)))

theorem focus_a (hn : x.2.2 0 ≠ 0) : Focus x δ s.a u.aR :=
  h.hom (fun _ => focus_tile h.face h.opt (h.filed.mono (·.face))) hn

end Strip

theorem Focus.deriv2 [TransferTheory]
    {A B R S : Type}
    [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    [NormedAddCommGroup R] [NormedSpace ℝ R] [Reps A R] [RepsCart A R]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [Reps B S] [RepsCart B S]
    {x : A} {d : Hy R} {f : A → B} {g : Hy (R → S)}
    (h : Focus x d f g) (v : A) :
    Focus (v,x) (0,d) (fun y => difZ f y.2 y.1) (fun y => fderiv ℝ g y.2 y.1) := by
  have w : Focus (v,x) (0,d) Prod.fst Prod.fst := by
    simpa using (ident (x := (v,x)) (d := (0,d))).fst
  exact h.sndArg.right w

namespace Strip

variable (h : Strip s u t φ)
include h
local notation "δ" => dp u.toTicks t φ

theorem focus_hi [TransferTheory] (hn : x.2.2 0 ≠ 0) : Focus x δ s.hi u.hiR := by
  have loft := h.hom (fun _ => focus_tile h.loft h.opt (h.filed.mono (·.loft))) (x := x) hn
  have lf := h.hom (fun _ => focus_tile h.loft h.opt (h.filed.mono (·.loft))) (x := x.foot) hn
  refine (loft.sub (lf.over (g := TS.foot) h.foot)).sub ?_
  exact (lf.deriv2 _).over (f := fun y => (y-TS.foot y,y.foot)) (g := fun y => (y-TS.foot y,y.foot))
    (.pair ((Focus.ident.sub h.foot).congr (g' := fun y => (y-TS.foot y)-0)
      (fun _ _ => .of_forall (by intro; abel))) h.foot)

omit h in
theorem Ipos (hn : x.2.2 0 ≠ 0) (hc : K.cos (x.2.1 2) ≠ 0) : 0 < x.I :=
  K.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (div_ne_zero hn hc)) (sq_nonneg _))

theorem focus_I (hn : x.2.2 0 ≠ 0) (hc : K.cos (x.2.1 2) ≠ 0) : Focus x δ TS.I TS.IR :=
  ((((h.mom.apply 0).div h.lat.cos hc).pow 2).add ((h.mom.apply 2).pow 2)).sqrt
    (K.sqrt_pos.mp (Ipos hn hc))

theorem focus_c (hn : x.2.2 0 ≠ 0) (hc : K.cos (x.2.1 2) ≠ 0) : Focus x δ TS.c TS.cR :=
  (h.mom.apply 0).neg.div (h.focus_I hn hc) (Ipos hn hc).ne'

theorem target [TransferTheory] (hn : x.2.2 0 ≠ 0) (hc : K.cos (x.2.1 2) ≠ 0) :
    Focus x δ (s.target s.hi) (u.targetR u.hiR) := by
  have freq : Focus (x.1,x.c) (t/u.m,0) s.freq u.freq := by
    refine focus_tile h.freq ?_ (h.filed.mono (·.freq))
    exact h.toPlate.time.mono fun g => ⟨g,slide_zero _⟩
  refine ((h.focus_I hn hc).mul ?_).add (h.focus_hi hn)
  exact freq.over (f := fun x : TS K => (x.1,x.c)) (g := fun x : TS ℝ => (x.1,x.cR))
    (h.timeCoord.pair ((h.focus_c hn hc).congr (g' := fun y => y.cR - 0)
      (fun _ _ => .of_forall (sub_zero _))))

theorem metric : Focus x δ s.optMetric u.optMetricR :=
  (h.jac.transpose.mm (h.toPlate.gFocus.over (g := u.seatR) h.seat)).mm h.jac

end Strip

namespace Shot
variable (h : Shot s u t φ x y)
include h

theorem spot : Spot (s.seat x) t (u.seatR y) :=
  ⟨h.toStrip.seat.reads h.reads⟩

theorem mom : Reads x.2.2 y.2.2 :=
  h.toStrip.mom.reads h.reads

theorem lat : Reads (x.2.1 2) (y.2.1 2) :=
  h.toStrip.lat.reads h.reads

theorem radius : Reads (x.2.1 1) (y.2.1 1) :=
  h.toStrip.radius.reads h.reads

theorem metric : Reads (s.optMetric x) (u.optMetricR y) :=
  h.toStrip.metric.reads h.reads

variable [TransferTheory] (hn : x.2.2 0 ≠ 0)
include hn

theorem grad : Reads (gradTS s.a x) (gradTSR u.aR y) :=
  let p := h.toStrip.focus_a hn
  .pair ((p.deriv (.pair .one (.pair .zero .zero))).reads h.reads) (.pair
    (fun i => (p.deriv (.pair .zero (.pair (.basis i) .zero))).reads h.reads)
    (fun i => (p.deriv (.pair .zero (.pair .zero (.basis i)))).reads h.reads))

theorem cos : Reads (s.optCos x) (u.optCosR y) :=
  (h.lat.add ((h.grad hn).snd.snd.apply 2)).cos

end Shot

structure Regular (s : Seed K) (x : TS K) : Prop where
  mom : x.2.2 0 ≠ 0
  metric : (s.optMetric x).det ≠ 0
  inv : (s.optMetric x)⁻¹ 0 0 ≠ 0
  cos : s.optCos x ≠ 0

structure Clear (s : Seed K) (x : TS K) : Prop extends Regular s x where
  discr : 0 < s.discr x

def discrR (s : Seed ℝ) (x : TS ℝ) : ℝ :=
  let u := (s.optMetricR x)⁻¹
  let p := tx 0 (x.2.2 + (gradTSR s.aR x).2.1)
  (u *ᵥ p) 0 ^ 2 - u 0 0 * (p ⬝ᵥ (u *ᵥ p))

variable [TransferTheory]

namespace Shot
variable (h : Shot s u t φ x y) (r : Regular s x)
include h r

private theorem p :
    Reads (ktx 0 (x.2.2 + (gradTS s.a x).2.1)) (tx 0 (y.2.2 + (gradTSR u.aR y).2.1)) := by
  refine Fin.cases ?_ ?_
  · exact Reads.zero (A := K)
  · intro i
    simp only [ktx,tx,Fin.cons_succ]
    exact (h.mom.add (h.grad r.mom).snd.fst).apply i

theorem discr : Reads (s.discr x) (discrR u y) := by
  have g := h.metric.inv_mat r.metric
  have v := g.mulVec (h.p r)
  exact ((v.apply 0).pow 2).sub ((g.entry 0 0).mul
    (.sum fun i _ => ((h.p r).apply i).mul (v.apply i)))

theorem opt : Reads (s.opt x) (u.optR y) := by
  have g := h.metric.inv_mat r.metric
  have b := (g.mulVec (h.p r)).apply 0
  have d := h.grad r.mom
  refine (((b.sub (h.discr r).sqrt).div (g.entry 0 0) r.inv).add d.fst).sub ?_
  apply (h.toStrip.target (x := (x.1,x.2.1+(gradTS s.a x).2.2,x.2.2)) r.mom r.cos).reads
  refine h.reads.fst.pair (Reads.pair ?_ h.reads.snd.snd)
  exact (h.reads.snd.fst.add d.snd.snd).congr (.of_forall (add_sub_right_comm _ _ _).symm)

end Shot

/-! ## Variations -/

theorem Focus.grad {f : P → TS K → K} {g : Hy (Pr → TS ℝ → ℝ)} {d : Hy (TS ℝ)}
    (hf : Focus ((0 : P),x) (0,d) (fun p => f p.1 p.2) (fun p => g p.1 p.2))
    (hx : Reads x (y - d)) :
    Focus 0 0 (fun p => gradTS (f p) x) (fun p => gradTSR (g p) y) :=
  .pair ((hf.right (.pair .one (.pair .zero .zero))).fixRight hx)
    (.pair (.pi fun i => (hf.right (.pair .zero (.pair (.basis i) .zero))).fixRight hx)
      (.pi fun i => (hf.right (.pair .zero (.pair .zero (.basis i)))).fixRight hx))

namespace Shot
variable (h : Shot s u t φ x y) (r : Clear s x)
include h r

private theorem bend
    {m : P → Sq 4 K} {n : Hy (Pr → Sq 4 ℝ)}
    {d : P → TS K} {f : Hy (Pr → TS ℝ)}
    (hm : Focus 0 0 m n) (me : m 0 = s.g (s.seat x))
    (hd : Focus 0 0 d f) (de : d 0 = gradTS s.a x) :
    Focus (0:P) 0
      (fun p => s.klAlg (m p) s.hi x (d p)) (fun p => u.klAlgR (n p) u.hiR y (f p)) := by
  let j := Focus.const (x:=(0:P)) (d:=0) (h.toStrip.jac.reads h.reads)
  have g := ((j.transpose.mm hm).mm j).matrix_inv (by rw [me]; exact r.metric)
  have k := Focus.finCons .zero ((Focus.const h.mom).add hd.snd.fst)
  have v := g.mv k
  have a := g.entry 0 0
  have b := v.apply 0
  have root := ((b.pow 2).sub (a.mul (k.dot v))).sqrt
    (by rw [me,de]; exact r.discr)
  refine (((b.sub root).div a (by rw [me]; exact r.inv)).add hd.fst).sub ?_
  refine Focus.over (f := fun p => (x.1,x.2.1+(d p).2.2,x.2.2))
    (g := fun p => (y.1,y.2.1+(f p).2.2,y.2.2))
    (h.toStrip.target r.mom (by rw [de]; exact r.cos)) ?_
  refine Focus.pair (.const h.reads.fst) (Focus.pair ?_ (.const h.reads.snd.snd))
  exact ((Focus.const h.reads.snd.fst).add hd.snd.snd).congr fun _ _ =>
    .of_forall (add_sub_right_comm _ _ _)

theorem slice
    {v w : (KV 4 → Sq 4 K) × (TS K → K)}
    {v' w' : Hy ((V 4 → Sq 4 ℝ) × (TS ℝ → ℝ))}
    (vg : Focus (s.seat x) (dt t) v.1 v'.1)
    (va : Focus x (dp u.toTicks t φ) v.2 v'.2)
    (wg : Focus (s.seat x) (dt t) w.1 w'.1)
    (wa : Focus x (dp u.toTicks t φ) w.2 w'.2) :
    Slice (fun v => s.kl v.1 v.2 s.hi x) (fun v => u.klR v.1 v.2 u.hiR y)
      (s.g,s.a) (u.g,u.aR) v v' w w' := by
  have m := (h.toPlate.gFocus.push vg wg).fixRight h.spot.reads
  have d := Focus.grad (f := push s.a v.2 w.2) (g := push u.aR v'.2 w'.2)
    ((h.toStrip.focus_a r.mom).push va wa) h.reads
  exact h.bend r m (by rw [push_zero]) d (by rw [push_zero])

end Shot

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Archive
