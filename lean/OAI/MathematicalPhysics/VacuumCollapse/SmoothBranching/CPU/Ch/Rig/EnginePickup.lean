module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.EngineAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.PacketDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Rig.EngineDial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.EngineRetarded
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Local
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Rig.EngineBlock
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetOps

/-!
# Curve, slice and packet tests (Ch)

On a curve we listen at one frequency. The stationary test ties the
input momentum of the trip to this frequency, longitudinally.

Alternatively we broadcast from a continuous slice datum. If the
datum only has low frequencies, a surviving stationary test can only
give a low input frequency.

We also record the simple algebra to reduce through-pairings to scalar
weights. This lets us use dials to test packets. We lift surviving
pairings to the corresponding live dials (also near a retarded
diagonal, after slicing by the offset). We set up the associated
stationary tests, with estimates against the exact packet gradients.
Turning those into matches of frequency exponents and covectors
is the last part of the engine.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Rig

set_option autoImplicit false

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix DecArith FilterAll
section

open Ultra Param Filter Bichar MeasureTheory SpK Micro
open scoped FastInstances FastInstances.Normed
open scoped Matrix Matrix.Norms.Elementwise FastInstances.Elementwise
sb_fix_matrix
attribute [local instance] prod_haar

variable [Scale]

/-! ## Curve test -/

def longitudinal (s : ℝ) (y : ℝ → V 3) (q : ℝ) (μ : ℝ → ℝ) : Wing ℝ :=
  ⟨fun _ => s,y,fun u => ⟨q*u,μ u⟩⟩

namespace Longitudinal

variable {s q e u : Hy ℝ} {y : Hy (ℝ → V 3)} {μ : Hy (ℝ → ℝ)}

omit [Scale] in
theorem open_ink (v : OpenInk (longitudinal s y q μ) u) : Ev (μ u ≠ 0) :=
  v.mono fun v => Complex.ofReal_ne_zero.mp ((Note.nz_iff _).mp v)

variable [Sound] (h : OnCurve e y μ)
include h

theorem clear (s q : Hy ℝ) : ClearInk (longitudinal s y q μ) where
  ct := by
    refine ct_on_active fun u g => ?_
    have v := h.weight u (g.tsupp (fun _ => open_ink))
    exact (v.jet (.const 0)).cd.mono fun v =>
      (continuous_cis.continuousAt.comp (continuousAt_const.mul continuousAt_id)).smul
        (Complex.continuous_ofReal.continuousAt.comp v.continuousAt)
  spot u g := ((h.curve u (g.tsupp (fun _ => open_ink))).jet (.const 0)).cd.mono fun v =>
    ⟨continuousAt_const,v.continuousAt⟩
  small := .origin fun u g => (h.supp u (open_ink g.1)).abs
  modest u g := by
    have v : Quote 0 (μ u) := (h.weight u ((open_ink g.1).mono (fun g => subset_tsupport _ g))).val
    exact (v.modest (.const _)).le (.of_forall (by intro; simp [Wing.weight,longitudinal,
      Note.val,norm_cis]))

theorem fee (hp : Ev (0 < e)) (t : Hy ℝ) (x : Hy (V 3)) :
    FeeDial e (0.51*e) 0 ((longitudinal s y q μ).send t x) where
  std := .const _
  tracks u g := by
    have v := h.curve u (g.tsupp (fun _ => open_ink (s:=s) (y:=y)))
    exact ⟨hp.mono (fun h => by darith [h]),.const _,.const _,.const _,
      (v.sub (.const v.val)).congr_p (.of_forall (by intro; darith))⟩
  paid u g _ _ v := by
    have w := h.weight u (g.tsupp (fun _ => open_ink (s:=s) (y:=y)))
    exact ⟨NSPHinge.clm (q • ContinuousLinearMap.fst ℝ ℝ (V 3)),
      (Tracks.id.fst.outer (p:=0.51*e) (x:=(u,v)) ((w.map Complex.ofRealCLM).mono_p
        (hp.mono (fun h => by darith [h]))))⟩

omit [Sound] in
theorem shift {e' : Hy ℝ} (he : Ev (e=e')) : OnCurve e' y μ :=
  ⟨h.supp,
   fun u g => (h.curve u g).congr_p (he.mono (congrArg _)),
   fun u g => (h.weight u g).congr_p (he.mono (congrArg _))⟩

end Longitudinal

variable [Scene]

theorem Pitch.freq {E : Type} [NormedAddCommGroup E] {k : Hy E} {e : Hy ℝ}
    (h : Pitch e k) : Freq k e :=
  Freq.of_norm ok h.std (h.epos.mono le_of_lt) h.rate

namespace Longitudinal

variable {s q e t : Hy ℝ} {y : Hy (ℝ → V 3)} {μ : Hy (ℝ → ℝ)} {x : Hy (V 3)}
    {p : Hy Phase}

theorem pickup (h : OnCurve e y μ)
    (r : Recording e ((longitudinal s y q μ).send t x) p)
    (g : Probe e s t p) :
    ∃ u : Hy ℝ, Ev (μ u ≠ 0) ∧ Ev (film.χ (y u) ≠ 0) ∧
      Gap (0.49*e) (entry film s t p).1 (y u) ∧
      Quote (0.48*e-e) (q - deriv y u ⬝ᵥ p.2) := by
  have hp := g.pitch.epos
  obtain ⟨u,w,l,b⟩ := r (fee h hp ..)
  have m := open_ink (s:=s) (y:=y) l.lit
  have f : Fine (0.49*e) := ⟨g.pitch.std.map _,hp.mono (fun h => by darith [h])⟩
  refine ⟨u,m,l.χ,(g.couple l.probe f b).entry.x.trans
    (l.gap.shift (.of_forall (by intro; darith))), ?_⟩
  have z : Quote (-(0.51*e)) (q - deriv y u ⬝ᵥ w.2) := by
    refine (l.quiet 1).congr (.of_forall ?_)
    intro
    simp only [echoD,Wing.send,longitudinal,action,fderiv_const_apply,
      zero_apply, zero_mul, zero_dotProduct, zero_add]
    rw [← deriv,deriv_const_mul_field,deriv_id'',mul_one,← deriv]
    ring
  have dy : Quote (0-0.01*e+0) (deriv y u) :=
    Quote.apply (h.curve u (m.mono fun g => subset_tsupport _ g)).fderiv.val (.const 1)
  have err : Quote (0.48*e-e) (deriv y u ⬝ᵥ (p.2-w.2)) :=
    ((dy.map dotProductB).apply b.k.diff).shift (.of_forall (by intro; darith))
  exact ((z.weak (hp.mono fun h => by darith [h])).sub err).congr
    (.of_forall (by intro; rw [dotProduct_sub]; abel))

end Longitudinal

omit [Scale] [Scene] in
theorem Reel.next_orig (R : Reel) : R.next R.G.stop = R.G.time (R.G.lo+1) :=
  (congrArg Take.t (R.head_eq R.G.start R.G.stop)).symm.trans
    (congrArg (fun r : Reel => (r.take R.G.lo).t) R.ends_orig)

variable {R : Hy Reel}

theorem Runs.mixed (h : Runs R) {e q : Hy ℝ} {y : Hy (ℝ → V 3)}
    {μ : Hy (ℝ → ℝ)} {x : Hy (V 3)} (hc : OnCurve e y μ)
    (hf : FixedInput film R.M R.imp R.G e)
    (hv : Live ((R.chain film).mixed x y q μ)) :
    ∃ (u : Hy ℝ) (w : Hy Walk),
      Ev (μ u ≠ 0) ∧ Ev (PointPass air film R.M R.imp R.G x (y u) w) ∧
      (q - deriv y u ⬝ᵥ (w.first R.G).2) / ‖(w.first R.G).2‖ ≲[sub] hh ^ (0.45*e) := by
  let a : Hy (Wing ℝ) := longitudinal R.G.start y q μ
  have hx : ClearInk a := Longitudinal.clear hc ..
  have l : Loads (a.send R.G.stop x) R :=
    ⟨hx.send .., fun z _ => by simpa only [a,Wing.send,longitudinal,Reel.ends_orig]⟩
  have j : Loaded (a.send R.G.stop x) R := by
    refine ⟨l,hv.congr ?_⟩
    filter_upwards [l.reads.contained.integrable] with _ i
    rw [Dial.read,intV_eq i]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    simp only [Dial.line, Dial.weight, a, longitudinal, Wing.send, Dial.args, raw,
      Reel.feed, Reel.ends_orig, Note.val, smul_eq_mul, mul_smul, Complex.coe_smul]
  obtain ⟨u,w,e',z,_,m,g,r⟩ := j.route hx
  simp only [a,longitudinal,Reel.ends_orig] at m
  simp only [Reel.next_orig] at g r
  have fq : Freq (w R.G.lo).2 e := by
    apply hf (w R.G.lo).1
    simpa only [Passes,Reel.take,Take.gate,Grid.start,Grid.pulse,beq_self_eq_true,Bool.and_true]
      using m.path.pass h.lo
  have he := fq.unique ok g.pitch.freq
  obtain ⟨v,hv,χ,G,Q⟩ := Longitudinal.pickup (Longitudinal.shift hc he) r g
  have n : Trip R x (y v) w :=
    ⟨m.path,χ,g.pitch.to_tol (r:=0.49) (by darith) G.diff.norm,m.dest⟩
  refine ⟨v,_,hv,n.point h,?_⟩
  simp only [div_eq_mul_inv]
  exact ((Q.mul g.pitch.rate.norm.inv.weak).weak
    (filter_all _ => by darith [¡he,¡g.pitch.epos])).real

/-! ## Slice data -/

open EAlg

def broadcast (s : ℝ) (f : VecFld) (i : SymIx) : Wing (V 3) :=
  ⟨fun _ => s,id, fun y => ⟨0,f y i⟩⟩

omit [Scale] [Scene] in
theorem broadcast_weight (s : ℝ) (f : VecFld) (i : SymIx) (y : V 3) :
    (broadcast s f i).weight y = f y i := by
  simp [broadcast,Wing.weight,Note.val]

variable {s : Hy ℝ} {f : Hy VecFld} {i : SymIx}

omit [Scene] in
theorem broadcast_clear (s : Hy ℝ) (i : SymIx) (h : Audible f) :
    ClearInk (broadcast s f i) where
  ct := h.continuous.mono fun g =>
    ((continuous_apply _).comp g).congr (fun y => (broadcast_weight s f i y).symm)
  spot _ _ := .of_forall ⟨continuousAt_const,continuousAt_id⟩
  small := .origin fun _ t => .unit t.2
  modest y t :=
    ((show Modest (f y) from h.moderate _ t.2).map (ContinuousLinearMap.proj i)).congr
      (.of_forall (broadcast_weight ..).symm)

omit [Scene] in
theorem broadcast_live {y : Hy (V 3)} (h : Live ((broadcast s f i).weight y)) : Live (f y) :=
  (h.congr (.of_forall (broadcast_weight s f i y))).map (ContinuousLinearMap.proj i)

theorem broadcast_low {e t : Hy ℝ} {q : Hy Phase} {x : Hy (V 3)}
    (h : Recording e ((broadcast s f i).send t x) q) (hf : Fine e) :
    LowCheck f e := by
  intro p d hp hd _ g
  let a : Hy ℝ := max (0.501*e) p
  have ha : Ev (0.501*e ≤ a) := .of_forall (le_max_left ..)
  have hb : Ev (p ≤ a) := .of_forall (le_max_right ..)
  have hn : Ev (0 ≤ a-0.5*e) := filter_all _ => by darith [¡hf.pos,¡ha]
  have ff : FeeDial e a d ((broadcast s f i).send t x) :=
    ⟨hd,fun _ _ => ⟨ha,.const _,.const _,.const _,Tracks.id.mono hn⟩,
      fun y _ _ hy v => ⟨.const _,
        Tracks.id.fst.outer (x:=(y,v))
          (((g y hy).map (ContinuousLinearMap.proj i)).mono_p hb)⟩⟩
  obtain ⟨y,r,l,_⟩ := h ff
  have v : Quote (-a) r.2 := Quote.dot_all fun z => (l.quiet z).neg.congr
    (.of_forall (by intro; simp [echoD,broadcast,Wing.send,action]))
  have st : Std YY a := hf.std.map₂ hp (fun u v => max (0.501*u) v)
  have b := l.probe.pitch.rate.compare v l.probe.pitch.neg_std (st.map _)
  unfold a at b
  filter_upwards [hf.pos,b] with _ h g
  rcases le_max_iff.mp (neg_le_neg_iff.mp g) with v|v
  · darith [v,h]
  · exact v

/-! ## Scalarizing packet weights -/

section
omit [Scale] [Scene]

abbrev Index := SymIx × SymIx

def Collage (A : Hy ℂ) (g : Hy (Index → Mtx)) : Prop :=
  Ev (A = ∑ i : Index, g i i.1 i.2)

namespace Collage

theorem of_ket {A : Hy ℂ} {g : Hy (Index → Mtx)} {X Y : Hy (Ten ℂ)} {M : Hy Mtx}
    (h : Ev (A = star X ⬝ᵥ (M *ᵥ Y)))
    (k : ∀ i : Index, Ev (g i = (star (X i.1) * Y i.2) • M)) :
    Collage A g := by
  have e : Ev (∀ i, g i = (star (X i.1) * Y i.2) • M) := by
    exact Filter.eventually_all.mpr k
  filter_upwards [h,e] with _ h e
  rw [h, Fintype.sum_prod_type]
  simp only [e,dotProduct,Matrix.mulVec,Finset.mul_sum,Pi.star_apply, Matrix.smul_apply,
    smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem integral {E : Type} [MeasureSpace E] {a : Hy (E → ℂ)}
    {g : Hy (Index → E → Mtx)}
    (h : ∀ z : Hy E, Collage (a z) (fun i => g i z)) :
    Collage (intV a) (fun i => intV (g i)) := by
  have e : Ev (∀ z, a z = ∑ i : Index, g i z i.1 i.2) :=
    ev_forall.mpr h
  filter_upwards [e] with _ e
  rw [funext e,intV_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (map_intV (Matrix.entryLinearMap ℂ ℂ i.1 i.2) _).symm

theorem congr {A B : Hy ℂ} {g f : Hy (Index → Mtx)}
    (h : Collage A g) (e : Ev (A = B)) (k : ∀ i : Index, Ev (g i = f i)) :
    Collage B f := by
  have v : Ev (∀ i, g i = f i) := Filter.eventually_all.mpr k
  filter_upwards [e,h,v] with _ e h v
  rw [← e,h]
  simp only [v]

end Collage
end

omit [Scene] in
theorem Collage.choose {A : Hy ℂ} {g : Hy (Index → Mtx)} (h : Collage A g) (hv : Live A) :
    ∃ i : Index, Live (g i) := by
  obtain ⟨j,_,l⟩ := (hv.congr h).sum (.const _)
  have : ∃ i : Index, Ev (j=i) := by
    by_contra! k
    have bad : Ev (∀ i, j ≠ i) := Filter.eventually_all.mpr fun i => ev_not.mpr (k i)
    exact ev_not.mp (bad.mono (fun v => v j)) (.of_forall rfl)
  obtain ⟨i,e⟩ := this
  exact ⟨i,l.le (e.mono fun e => by rw [e]; exact Matrix.norm_entry_le_entrywise_sup_norm ..)⟩

omit [Scene] in
theorem Collage.bound {A : Hy ℂ} {g : Hy (Index → Mtx)} {M : Hy ℝ}
    (h : Collage A g) (b : ∀ i : Index, ‖g i‖ ≲[sub] M) :
    ‖A‖ ≲[sub] M := by
  refine (Budget.Bound.of_le (.of_forall (norm_nonneg _))
    (h.mono fun h => (le_of_eq (congrArg norm h)).trans
      (norm_sum_le_of_le _ (fun i _ => Matrix.norm_entry_le_entrywise_sup_norm ..)))).trans ?_
  classical
  induction (Finset.univ : Finset Index) using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | insert i s hi ih => simp only [Finset.sum_insert hi]; exact (b i).add ih

section

omit [Scene]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasureSpace F] [BorelSpace F] [Measure.IsAddHaarMeasure (volume : Measure F)]

omit [Scale] in
def rendered (X : E → Ten ℂ) (Y : F → Ten ℂ) (K : E → F → Mtx) : ℂ :=
  intV (fun u => star (X u) ⬝ᵥ intV (fun v => K u v *ᵥ Y v))

theorem collage_rendered {X : Hy (E → Ten ℂ)} {Y : Hy (F → Ten ℂ)} {K : Hy (E → F → Mtx)}
    {G : Hy (Index → E × F → Mtx)} (h : ∀ i : Index, Contained (G i))
    (e : ∀ i : Index, ∀ (u : Hy E) (v : Hy F),
      Ev (G i (u,v) = (star (X u i.1) * Y v i.2) • K u v)) :
    Collage (rendered X Y K) (fun i => intV (G i)) := by
  simp only [rendered,dot_intV]
  exact Collage.congr
    (.integral (g:=fun i u => intV (fun v => G i (u,v))) (fun u =>
      .integral (g:=fun i v => G i (u,v)) (fun v =>
        .of_ket (.of_forall rfl) (fun i => e i u v))))
    (.of_forall rfl)
    (fun i => (h i).integrable.mono (fun g => (intV_prod g).symm))

end

/-! ## Spacetime probes -/

structure Voice where
  ph : V 4 → ℝ
  amp : CFld

namespace Voice

def note (n : Voice) (i : SymIx) (z : V 4) : Note ℂ := ⟨n.ph z,n.amp z i⟩

def bar (n : Voice) (i : SymIx) (z : V 4) : Note ℂ :=
  ⟨-n.ph z,star (n.amp z i)⟩

def outWing (n : Voice) (i : SymIx) : Wing (V 4) :=
  ⟨fun z => z 0, sp, n.bar i⟩

def slice (n : Voice) (t : ℝ) (i : SymIx) : Wing (V 3) :=
  ⟨fun _ => t, id, fun x => n.bar i (tx t x)⟩

def inWing (n : Voice) (i : SymIx) : Wing (V 4) :=
  ⟨fun z => z 0, sp, n.note i⟩

end Voice

structure Vocal (σ : Hy ℝ) (A : Hy Beam) (X : Hy CFld) (n : Hy Voice) : Prop where
  γ : ∃ c : Hy Bend, Lim ‖c‖ ∧ Ev (n.ph = boxPhase c A)
  box : BoxAmp σ A.x n.amp
  eqn : Ev (∀ z, X z = cis (n.ph z) • n.amp z)

variable {σ r : Hy ℝ} {A : Hy Beam} {X : Hy CFld} {n : Hy Voice} {t : Hy ℝ}

omit [Scene] in
theorem vocal (h : BoxTest σ A X) : ∃ n : Hy Voice, Vocal σ A X n :=
  let ⟨c,hl,a,b,e⟩ := h
  ⟨⟨boxPhase c A,a⟩,⟨c,hl,.of_forall rfl⟩,b,e⟩

namespace Vocal

variable (h : Vocal σ A X n)
include h

section
omit [Scene]

theorem test : BoxTest σ A X := by
  obtain ⟨c,hl,e⟩ := h.γ
  refine ⟨c,hl,n.amp,h.box,?_⟩
  filter_upwards [h.eqn,e] with _ g e
  rw [← e]
  exact g

theorem note (i : SymIx) : Ev (∀ z, (n.note i z).val = X z i) :=
  h.eqn.mono fun g z => by rw [g]; rfl

theorem bar (i : SymIx) : Ev (∀ z, (n.bar i z).val = star (X z i)) :=
  h.eqn.mono fun g z => by rw [g]; simp [Voice.bar,Note.val,conj_cis]

theorem of_note {z : Hy (V 4)} (l : Ev ((n.note i z).val ≠ 0)) : Active X z :=
  filter_all _ => fun (g : X z = 0) => (¡l) (by rw [¡(h.note i),g]; rfl)

theorem of_bar {z : Hy (V 4)} (l : Ev ((n.bar i z).val ≠ 0)) : Active X z :=
  filter_all _ => fun (g : X z = 0) => (¡l) (by rw [¡(h.bar i),g,Pi.zero_apply,star_zero])

end

variable [TestAPI]

theorem phase {z : Hy (V 4)} (f : Freq A.k r) (g : Mic σ A.x z) :
    Typed 0 (-r) n.ph z :=
  let ⟨_,hl,e⟩ := h.γ
  (boxPhase_typed hl f g.zero).congr (e.mono fun e => e.eventuallyEq)

theorem gap_grad {z : Hy (V 4)} (f : Freq A.k r) (g : Mic σ A.x z) :
    Gap (σ-r) (grad n.ph z) A.k :=
  let ⟨_,hl,e⟩ := h.γ
  Gap.trans (.of_eq (e.mono (congrArg (grad · z)))) (grad_boxPhase hl f g)

omit [Scene] in
theorem small : SmallSet (Active X) :=
  ⟨A.x,fun _ l => ((h.test.supp l).1.bound).mono level_le_powb⟩

theorem component (z : Hy (V 4)) (i : SymIx) : Quote 0 (X z i) :=
  (Quote.of_one (h.test.value z)).map (ContinuousLinearMap.proj i)

theorem quote_note (z : Hy (V 4)) (i : SymIx) : Quote 0 (n.note i z).val :=
  (h.component z i).congr ((h.note i).mono fun g => (g z).symm)

theorem quote_bar (z : Hy (V 4)) (i : SymIx) : Quote 0 (n.bar i z).val :=
  (h.component z i).le ((h.bar i).mono fun g => by rw [g,norm_star])

omit [Scene] in
theorem bar_continuous (i : SymIx) : Ev (Continuous (fun z => (n.bar i z).val)) :=
  filter_all _ => (((continuous_apply i).comp (¡h.test.smooth).continuous).star).congr
    (fun z => ((¡(h.bar i)) z).symm)

omit [Scene] in
theorem note_continuous (i : SymIx) : Ev (Continuous (fun z => (n.note i z).val)) :=
  filter_all _ => ((continuous_apply i).comp (¡h.test.smooth).continuous).congr
    (fun z => ((¡(h.note i)) z).symm)

theorem clear_in (i : SymIx) : ClearInk (n.inWing i) :=
  ⟨h.note_continuous i,
    fun _ _ => .of_forall ⟨(continuous_apply 0).continuousAt,
      (txCLE 3).symm.continuous.snd.continuousAt⟩,
    h.small.subset (fun _ g => h.of_note g.1),
    fun _ _ => (h.quote_note ..).modest (.const _)⟩

theorem clear_out (i : SymIx) : ClearInk (n.outWing i) :=
  ⟨h.bar_continuous i,
    fun _ _ => .of_forall ⟨(continuous_apply 0).continuousAt,
      (txCLE 3).symm.continuous.snd.continuousAt⟩,
    h.small.subset (fun _ g => h.of_bar g.1),
    fun _ _ => (h.quote_bar ..).modest (.const _)⟩

theorem clear_slice (t : Hy ℝ) (i : SymIx) : ClearInk (n.slice t i) :=
  ⟨(h.bar_continuous i).mono fun g => g.comp
      ((txCLE 3).continuous.comp (continuous_const.prodMk continuous_id)),
   fun _ _ => .of_forall ⟨continuousAt_const,continuousAt_id⟩,
   .origin (fun _ g => .unit g.2),
   fun _ _ => (h.quote_bar ..).modest (.const _)⟩

end Vocal

structure Bandwidth (p σ r : Hy ℝ) : Prop where
  pos : Ev (0 ≤ σ)
  width : Ev (σ ≤ p)
  freq : Ev (r ≤ 2*p)

namespace Vocal

variable [TestAPI] (h : Vocal σ A X n)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Hy E} {z : Hy (E → V 4)} {p : Hy ℝ}
    (fq : Freq A.k r) (b : Bandwidth p σ r) (g : Mic σ A.x (z u))
    (l : Tracks 0 0 z u)
include h fq b g l

theorem paid_note : PaidInk p 0 (fun v => n.note i (z v)) u := by
  intro w
  have l' : Tracks 0 0 (fun v => z v.1) (u,w) := l.comp (z:=(u,w)) (f:=Prod.fst) (.fst .id)
  exact ⟨NSPHinge.of_typed ok (l'.outer (h.phase fq g)) (filter_all _ =>
      le_trans ¡b.pos ¡b.width) (filter_all _ => by darith [¡b.freq]),
    ((l'.diagonal b.pos).outer ((h.box.small _).map (ContinuousLinearMap.proj i))).mono_p
      b.width⟩

theorem paid_bar : PaidInk p 0 (fun v => n.bar i (z v)) u :=
  fun w => let t := h.paid_note (i:=i) fq b g l w
           ⟨t.phase.neg, t.amp.map Complex.conjCLE.toContinuousLinearMap⟩

end Vocal

/-! ## Receivers and senders -/

variable [TestAPI]

def Voice.tunedSlice (n : Voice) (t s : ℝ) (f : VecFld) (k : Index) : Dial (V 3 × V 3) :=
  (n.slice t k.1).joint (broadcast s f k.2)

theorem Runs.load_slice (h : Runs R) (hx : Vocal σ A X n) (g : Audible f)
    (hv : Live (testSlice X R.G.stop ((R.chain film).send f))) :
    ∃ k : Index, Loaded (n.tunedSlice R.G.stop R.G.start f k) R := by
  let D : Hy (Index → Dial (V 3 × V 3)) := n.tunedSlice R.G.stop R.G.start f
  have l (k : Index) : Loads (D k) R :=
    ⟨(hx.clear_slice ..).joint (broadcast_clear _ _ g),
     fun _ _ => by change Runs (R.ends R.G.start R.G.stop); simpa⟩
  have e (k : Index) (x y : Hy (V 3)) :
      Ev ((D k).line (R.feed film) (x,y) =
        (star (sliceAt X R.G.stop x k.1) * f y k.2) • R.chain film x y) := by
    filter_upwards [hx.bar k.1] with _ v
    unfold D Voice.tunedSlice
    rw [Wing.joint_line,broadcast_weight]
    simp only [Wing.weight,Voice.slice,broadcast,Reel.feed,v,Reel.ends_orig]
    rfl
  obtain ⟨k,t⟩ := (collage_rendered (fun k => (l k).reads.contained) e).choose hv
  exact ⟨k,l k,t⟩

def Voice.score (n m : Voice) (k : Index) : Dial (V 4 × V 4) :=
  (n.outWing k.1).joint (m.inWing k.2)

variable {τ : Hy ℝ} {B : Hy Beam} {Y : Hy CFld} {m : Hy Voice} {G : Hy Grid} {M : Hy Masks}

structure Session (σ τ : Hy ℝ) (A B : Hy Beam) (X Y : Hy CFld)
    (n m : Hy Voice) (G : Hy Grid) (M : Hy Masks) : Prop where
  left : Vocal σ A X n
  right : Vocal τ B Y m
  welcome : Grid.Welcomes G room X Y
  masks : Allows room M G

namespace Session

variable (h : Session σ τ A B X Y n m G M)
include h

omit [TestAPI] in
theorem active {k : Index} {z : Hy (V 4 × V 4)} (l : Lit (n.score m k) z) :
    Active X z.1 ∧ Active Y z.2 :=
  ⟨h.left.of_bar (lit_joint.mp l).1,h.right.of_note (lit_joint.mp l).2⟩

omit [TestAPI] in
theorem plays {k : Index} {z : Hy (V 4 × V 4)} (l : Lit (n.score m k) z) :
    Plays 0.41 ⟨M,true,G.ends (z.2 0) (z.1 0)⟩ :=
  let ⟨x,y⟩ := h.active l
  ⟨h.welcome _ _ (y.mono sliceActive) (x.mono sliceActive),h.masks⟩

theorem loads (k : Index) : Loads (n.score m k) ⟨M,true,G⟩ :=
  ⟨(h.left.clear_out _).joint (h.right.clear_in _),fun _ l => (h.plays l).runs⟩

theorem collage : Collage (pair X (film.act M G Y))
    (fun k => (n.score m k).read ((Reel.mk M true G).feed film)) := by
  simp only [pair_intV]
  change Collage (rendered X Y (film.bridge M G)) _
  refine collage_rendered (fun k => (h.loads k).reads.contained) (fun k u v => ?_)
  filter_upwards [h.left.bar k.1,h.right.note k.2] with _ l r
  rw [Voice.score,Wing.joint_line]
  simp only [Voice.outWing, Voice.inWing, Wing.weight,l,r]
  rfl

theorem loaded (hv : Live (pair X (film.act M G Y))) :
    ∃ k : Index, Loaded (n.score m k) ⟨M,true,G⟩ :=
  let ⟨k,t⟩ := h.collage.choose hv
  ⟨k,h.loads k,t⟩

end Session

omit [Scene] in
theorem foot {k : Hy ℕ} (h : BoxTest σ A X) : Ev (Ch.Foot k X) :=
  filter_all _ => ⟨(¡h.smooth).of_le (WithTop.coe_le_coe.mpr le_top), ¡h.hasCompactSupport⟩

theorem slices {k : Hy ℕ}
    (hx : BoxTest σ A X) (hy : BoxTest τ B Y) (hh : Ev (G.Hosts room X Y))
    (hm : Allows room M G) (hk : Std YY k) :
    Ev (film.Slices k room M G X Y) :=
  filter_all _ => ⟨¡(well hk hm), ¡(foot (k:=k) hx), ¡(foot (k:=k) hy), ¡hh⟩

/-! ## Tests near the diagonal -/

abbrev Concert := ℝ × V 3 × V 3

def rightLoc (d : ℝ) (z : Concert) : V 4 := tx (z.1-d) z.2.2
def leftLoc (z : Concert) : V 4 := tx z.1 z.2.1

def Voice.sync (n m : Voice) (d : ℝ) (k : Index) : Dial Concert :=
  ⟨fun z => z.1-d, Prod.fst, fun z => z.2.1, fun z => z.2.2,
    fun z => (n.score m k).ink (leftLoc z,rightLoc d z)⟩

omit [Scale] [Scene] [TestAPI] in
theorem pair_haar (k : ℕ) : Measure.IsAddHaarMeasure (volume : Measure (V k × V k)) :=
  prod_haar _ _

omit [Scale] [Scene] [TestAPI] in
theorem concert_haar : Measure.IsAddHaarMeasure (volume : Measure Concert) :=
  letI := pair_haar 3
  prod_haar _ _

attribute [local instance] concert_haar

omit [Scale] [Scene] [TestAPI] in
theorem loc_continuous (d : ℝ) :
    Continuous leftLoc ∧ Continuous (rightLoc d) :=
  ⟨(txCLE 3).continuous.comp (continuous_fst.prodMk continuous_snd.fst),
    (txCLE 3).continuous.comp
      ((continuous_fst.sub continuous_const).prodMk continuous_snd.snd)⟩

variable {d : Hy ℝ} {imp : Hy Bool} {j : Hy Band}

namespace Vocal

variable (hx : Vocal σ A X n) (hy : Vocal τ B Y m)
include hx hy

omit [Scene] [TestAPI] in
theorem sync_weight (k : Index) (z : Hy Concert) :
    Ev ((n.sync m d k).weight z =
      star (X (leftLoc z) k.1) * Y (rightLoc d z) k.2) := by
  filter_upwards [hx.bar k.1,hy.note k.2] with _ x y
  change (n.score m k).weight _ = _
  simp only [Voice.score, Wing.joint_weight, Wing.weight,Voice.outWing,Voice.inWing,x,y]

omit [Scene] [TestAPI] in
theorem sync_active {k : Index} {z : Hy Concert}
    (l : Lit (n.sync m d k) z) :
    Active X (leftLoc z) ∧ Active Y (rightLoc d z) :=
  let v : Lit (n.score m k) (leftLoc z,rightLoc d z) := l
  ⟨hx.of_bar (lit_joint.mp v).1,hy.of_note (lit_joint.mp v).2⟩

theorem sync_clear (d : Hy ℝ) (k : Index) :
    Clear (n.sync m d k) where
  ct := by
    have l := ((hx.clear_out k.1).joint (hy.clear_in k.2)).ct
    exact l.mono fun l => l.comp ((loc_continuous d).1.prodMk (loc_continuous d).2)
  spot _ _ := .of_forall (by intro; exact (continuousAt_fst.sub continuousAt_const |>.prodMk
    (continuousAt_fst.prodMk (continuousAt_snd.fst.prodMk continuousAt_snd.snd))))
  small := by
    refine ⟨(A.x 0,0,0),fun z p => ?_⟩
    have l := hx.test.supp (hx.sync_active hy p.lit).1
    exact (Modest.map (.of_lim l.1.bound) (ContinuousLinearMap.proj (R:=ℝ) 0)).pair
      (((Modest.unit p.left).sub (.const 0)).pair ((Modest.unit p.right).sub (.const 0)))
  modest z _ := by
    have v := ((hx.component (leftLoc z) k.1).map Complex.conjCLE.toContinuousLinearMap).mul
      (hy.component (rightLoc d z) k.2)
    exact (v.modest (.const _)).congr ((hx.sync_weight hy k z).mono Eq.symm)

variable (hr : Ev (room.Retards X Y))
include hr

theorem sync_solo (hd : Ev (0 ≤ d)) (k : Index) :
    Solo (n.sync m d k) :=
  ⟨hx.sync_clear hy d k, fun _ l =>
    let ⟨x,y⟩ := hx.sync_active hy l
    filter_all _ => (¡hr) _ _ (sub_le_self _ ¡hd) (sliceActive ¡y) (sliceActive ¡x)⟩

theorem took_sync (hm : Mask 0.41 j)
    (hv : Live (film.retarded j imp X Y)) :
    ∃ (d : Hy ℝ) (k : Index), Ev (0 ≤ d) ∧ Took (n.sync m d k) j imp := by
  have safe : Ev (film.Safe room j X Y) :=
    filter_all _ => ⟨¡(envelope (.const 0)),¡(foot (k:=0) hx.test),¡(foot (k:=0) hy.test),
        ¡hr, ¡(regular_all (.const 0) hm)⟩
  have small : volume.real (Set.Icc 0 room.step) ≲[powb] 1 := by
    simp only [Real.volume_real_Icc,sub_zero]
    exact (motor.valid.small.mono level_le_powb).max .zero
  obtain ⟨d,hd,v⟩ := (hv.congr (safe.mono fun g => g.retarded_diag imp)).integral
    (.of_forall isCompact_Icc.measure_lt_top) small
  have hp := hd.mono (·.1)
  let K : Hy Feed := film.kernel j imp
  let H : Hy (ℝ → ℂ) := fun t => (K (t-d) t).hit X Y (t-d) t
  have l : Live (intV H) :=
    v.congr (filter_all _ => (intV_eq ((¡safe).integrable_line imp ¡hp)).symm)
  have c (k : Index) : Contained ((n.sync m d k).line K) :=
    ((hx.sync_solo hy hr hp k).reads hm imp).contained
  have cl (t : Hy ℝ) :
      Collage (H t) (fun k => intV (fun w => (n.sync m d k).line K (t,w))) := by
    refine collage_rendered (fun k => (c k).slice t) ?_
    intro k x y
    exact (hx.sync_weight hy k (t,x,y)).mono fun g => congrArg (· • K (t-d) t x y) g
  obtain ⟨k,vk⟩ := (Collage.integral
    (g := fun k t => intV (fun w => (n.sync m d k).line K (t,w))) cl).choose l
  exact ⟨d,k,hp,hx.sync_solo hy hr hp k,
    vk.congr ((c k).integrable.mono fun g => (intV_prod g).symm)⟩

end Vocal

omit [TestAPI] in
theorem Took.playable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    {D : Hy (Dial E)} (h : Took D j imp) (hm : Mask 0.41 j) :
    ∃ (e : Hy ℝ) (q : Hy Phase), Pitch e q.2 ∧ Recording e D q := by
  have he : Ev (film.kernel j imp =
      ∑ i ∈ catalog 0.49, film.kernel (j * pane 0.49 i) imp) := by
    suffices g : Ev (∀ s t, film.kernel j imp s t =
        ∑ i ∈ catalog 0.49, film.kernel (j * pane 0.49 i) imp s t) from
      g.mono fun g => funext fun s => funext fun t => by simpa only [Finset.sum_apply] using g s t
    exact ev_forall.mpr fun s => ev_forall.mpr fun t =>
      tap_partition ⟨s,t,imp,j⟩ trace_pos
  obtain ⟨i,_,v⟩ := Live.sum (catalog_small 0.49) (h.2.congr
    (he.mono fun e => (congrArg D.read e).trans (Dial.read_sum ..)))
  have m : Mask 0.49 (j * pane 0.49 i) :=
    mask_mul (hm.mono ok (.of_forall (by intro; darith)))
      (Dye.tile trace_pos (.of_forall le_rfl) (mark i)).mask
  obtain ⟨z,l,_,w⟩ := (h.1.reads m imp).live v
  have r : Ready 0.49 ⟨D.s z,D.t z,imp,j*pane 0.49 i⟩ := ⟨h.1.slot z l.lit,m⟩
  obtain ⟨k,p⟩ := passes_of_tap (T:=⟨D.s z,D.t z,imp,j*pane 0.49 i⟩) w.nz
  obtain ⟨e,g⟩ := r.probe p
  exact ⟨e,(D.x z,k),g.pitch,Took.recording
    (T:=⟨D.s z,D.t z,imp,j*pane 0.49 i⟩) ⟨h.1,v⟩ r p g.pitch ⟨mark i,Stained.pin ..⟩⟩

/-! ## Stationarity: local covectors -/

variable {e p : Hy ℝ}

namespace Vocal

variable (hx : Vocal σ A X n) (freq : Freq A.k r)
    (bw : Bandwidth p σ r)
    (fee : Ev (0.501*e ≤ p)) (he : Ev (0 < e))
include hx freq bw fee he

omit he in
theorem outFee (s : Hy ℝ) (y : Hy (V 3)) :
    FeeDial e p 0 ((n.outWing i).receive s y) where
  std := .const _
  tracks z _ :=
    let w := (Tracks.id (p:=0) (x:=z)).map (txCLE 3).symm.toContinuousLinearMap
    ⟨fee,.const _,w.fst,w.snd,.const _⟩
  paid _  l _ _ :=
    hx.paid_bar (z:=id) freq bw (hx.test.tsupp (l.tsupp
      (fun _ v => hx.of_bar v))) .id

theorem inFee (t : Hy ℝ) (x : Hy (V 3)) :
    FeeDial e p 0 ((n.inWing i).send t x) where
  std := .const _
  tracks z _ :=
    let w := (Tracks.id (p:=0) (x:=z)).map (txCLE 3).symm.toContinuousLinearMap
    ⟨fee,w.fst,.const _,.const _,w.snd.mono (filter_all _ => by darith [¡fee,¡he])⟩
  paid _ l _ _ := hx.paid_note (z:=id) freq bw
    (hx.test.tsupp (l.tsupp (fun _ => hx.of_note))) .id

omit he in
theorem sliceFee (t s : Hy ℝ) (y : Hy (V 3)) :
    FeeDial e p 0 ((n.slice t i).receive s y) where
  std := .const _
  tracks _ _ := ⟨fee,.const _,.const _,.id,.const _⟩
  paid z l _ _ := by
    have a : Nearby (Active X) (tx t z) :=
      l.image (f:=tx t) (.of_forall (by intro; exact
        ((txCLE 3).continuous.comp (continuous_const.prodMk continuous_id)).continuousAt))
        (fun _ => hx.of_bar)
    exact hx.paid_bar (z:=tx t) freq bw (hx.test.tsupp (a.tsupp (fun _ => id)))
      (((Tracks.const _).prodMk .id).map (txCLE 3).toContinuousLinearMap)

theorem syncFee {k : Hy ℝ} (hy : Vocal τ B Y m) (fy : Freq B.k k) (by' : Bandwidth p τ k)
    (d : Hy ℝ) (a : Index) : FeeDial e p 0 (n.sync m d a) where
  std := .const _
  tracks z _ := by
    have w := Tracks.id (p:=0) (x:=z)
    refine ⟨fee,?_,w.fst,w.snd.fst,w.snd.snd.mono (filter_all _ => by darith [¡fee,¡he])⟩
    simp only [Voice.sync, sub_eq_add_neg]
    exact w.fst.add_const _
  paid z l _ _ v := by
    have lx : Nearby (Active X) (leftLoc z) :=
      l.image (f:=leftLoc) (.of_forall (by intro; exact (loc_continuous d).1.continuousAt))
        (fun _ q => (hx.sync_active hy q).1)
    have ly : Nearby (Active Y) (rightLoc d z) :=
      l.image (f:=rightLoc d) (.of_forall (by intro; exact (loc_continuous d).2.continuousAt))
        (fun _ q => (hx.sync_active hy q).2)
    have w := Tracks.id (p:=0) (x:=z)
    have t : Tracks 0 0 (rightLoc d) z := by
      unfold rightLoc
      simp only [sub_eq_add_neg]
      exact (((w.fst.add_const _).prodMk w.snd.snd).map (txCLE 3).toContinuousLinearMap)
    have x := hx.paid_bar (i:=a.1) (z:=leftLoc) freq bw
      (hx.test.tsupp (lx.tsupp (fun _ => id)))
      ((w.fst.prodMk w.snd.fst).map (txCLE 3).toContinuousLinearMap) v
    have y := hy.paid_note (z:=rightLoc d) (i:=a.2) fy by'
      (hy.test.tsupp (ly.tsupp (fun _ => id))) t v
    exact (x.combine (ContinuousLinearMap.mul ℝ ℂ) y).cost (.of_forall (zero_add _))

end Vocal

omit [Scale] [Scene] [TestAPI] in
theorem sp_cov (g : Met) (t : ℝ) (q : Phase) : sp (cov g t q) = q.2 := sp_tx ..

omit [Scale] [Scene] [TestAPI] in
theorem dot_time (t : ℝ) (x : V 3) (k : V 4) :
    tx t x ⬝ᵥ k = t*k 0 + x ⬝ᵥ sp k := by
  simp only [dotProduct, Fin.sum_univ_succ, tx_zero, tx_succ, sp_apply]

namespace Echo

omit [TestAPI]
variable {x y : Hy (V 3)} {q : Hy Phase}

omit [Scale] [Scene] in
theorem d_time (g : Met) (t : ℝ) (q : Phase) (z v : V 4) :
    fderiv ℝ (fun z => z 0) z v * cov g t q 0 + (fderiv ℝ sp z v) ⬝ᵥ q.2 =
    v ⬝ᵥ cov g t q := by
  have d := (txCLE 3).symm.hasFDerivAt (x:=z)
  have a : fderiv ℝ (fun z => z 0) z v = v 0 := DFunLike.congr_fun d.fst.fderiv v
  have b : fderiv ℝ sp z v = sp v := DFunLike.congr_fun d.snd.fderiv v
  rw [a,b,← sp_cov g t q,← dot_time,tx_sp]

theorem in_error {z : Hy (V 4)} (h : Echo e p ((n.inWing i).send t x) z q) :
    Gap (-p) (grad n.ph z) (cov air (z 0) (entry film (z 0) t q)) := by
  refine Quote.dot_all fun v => (h.quiet v).congr (.of_forall ?_)
  intro
  simp only [echoD, Wing.send, Voice.inWing, Voice.note, action,
    fderiv_const_apply, zero_apply, zero_mul, zero_dotProduct, zero_add,
    dotProduct_sub]
  rw [← d_time _ _ _ z,← grad_dot,dotProduct_comm _ v,zero_sub,← sub_eq_add_neg]
  rfl

theorem out_error {z : Hy (V 4)} (h : Echo e p ((n.outWing i).receive s y) z q) :
    Gap (-p) (grad n.ph z) (cov air (z 0) (exit film s (z 0) q)) := by
  refine Quote.dot_all fun v => (h.quiet v).neg.congr (.of_forall ?_)
  intro
  simp only [echoD,Wing.receive, Voice.outWing, Voice.bar, action, fderiv_const_apply,
    zero_apply,zero_mul,zero_dotProduct, zero_add, dotProduct_sub]
  rw [d_time, fderiv_fun_neg, neg_apply, ← grad_dot,dotProduct_comm _ v]
  abel

theorem slice_error {z : Hy (V 3)} (h : Echo e p ((n.slice t i).receive s y) z q)
    (hd : Ev (DifferentiableAt ℝ n.ph (tx t z))) :
    Gap (-p) (sp (grad n.ph (tx t z))) (exit film s t q).2 := by
  refine Quote.dot_all fun v => (h.quiet v).neg.congr ?_
  filter_upwards [hd] with _ hd
  have a := (txCLE 3).hasFDerivAt.comp _ ((hasFDerivAt_const t z).prodMk (hasFDerivAt_id z))
  have b : fderiv ℝ (fun w => -n.ph (tx t w)) z v =
      - fderiv ℝ n.ph (tx t z) (tx 0 v) :=
    DFunLike.congr_fun (hd.hasFDerivAt.comp _ a).neg.fderiv v
  simp only [echoD, Wing.receive, Voice.slice, Voice.bar, action, fderiv_const_apply,
    zero_apply, zero_mul, zero_dotProduct, zero_add, sub_zero,
    dotProduct_sub, fderiv_id, ContinuousLinearMap.id_apply]
  rw [b, ← grad_dot, dotProduct_comm _ (tx _ _), dot_time, zero_mul]
  abel

theorem sync_error {z : Hy Concert} {k : Index}
    (h : Echo e p (n.sync m d k) z q)
    (ha : Ev (DifferentiableAt ℝ n.ph (leftLoc z)))
    (hb : Ev (DifferentiableAt ℝ m.ph (rightLoc d z))) :
    let K : Hy (V 4) := grad n.ph (leftLoc z)
    let L : Hy (V 4) := grad m.ph (rightLoc d z)
    let U : Hy (V 4) := cov air z.1 (exit film (z.1-d) z.1 q)
    let V' : Hy (V 4) := cov air (z.1-d) (entry film (z.1-d) z.1 q)
    Gap (-p) (sp K) (sp U) ∧ Gap (-p) (sp L) (sp V') ∧
      Gap (-p) (K-L) (U-V') := by
  intro K L U V'
  have g (a : ℝ) (b c : V 3) :
      Quote (-p) (tx a b ⬝ᵥ (K-U) - tx a c ⬝ᵥ (L-V')) := by
    let v : Concert := (a,b,c)
    refine (h.quiet v).neg.congr ?_
    filter_upwards [ha,hb] with _ ha hb
    have i := hasFDerivAt_id (𝕜:=ℝ) z
    have j := i.fst.sub_const d
    have α := (txCLE 3).hasFDerivAt.comp _ (i.fst.prodMk i.snd.fst)
    have β := (txCLE 3).hasFDerivAt.comp _ (j.prodMk i.snd.snd)
    have e : fderiv ℝ (fun w => ((n.sync m d k).ink w).ph) z v =
        -(fderiv ℝ n.ph (leftLoc z) (tx a b)) + fderiv ℝ m.ph (rightLoc d z) (tx a c) :=
      DFunLike.congr_fun
        ((ha.hasFDerivAt.comp _ α).neg.add (hb.hasFDerivAt.comp _ β)).fderiv v
    have hs : fderiv ℝ (n.sync m d k).s z v = a := DFunLike.congr_fun j.fderiv v
    have ht : fderiv ℝ (n.sync m d k).t z v = a := DFunLike.congr_fun i.fst.fderiv v
    have hx : fderiv ℝ (n.sync m d k).x z v = b := DFunLike.congr_fun i.snd.fst.fderiv v
    have hy : fderiv ℝ (n.sync m d k).y z v = c := DFunLike.congr_fun i.snd.snd.fderiv v
    rw [echoD,e,hs,ht,hx,hy,← grad_dot,← grad_dot,dotProduct_comm _ (tx _ _),
      dotProduct_comm _ (tx _ c)]
    simp only [action,Voice.sync,dotProduct_sub,K,L,U,V',dot_time,sp_cov]
    abel
  refine ⟨Quote.dot_all (fun b => ?_),Quote.dot_all (fun c => ?_),Quote.dot_all (fun v => ?_)⟩
  · simpa [dotProduct_sub,dot_time] using g 0 b 0
  · simpa [dotProduct_sub,dot_time] using (g 0 0 c).neg
  · exact (g (v 0) (sp v) (sp v)).congr (.of_forall (by
      intro
      rw [tx_sp]
      simp only [dotProduct_sub]
      abel))

end Echo

end

/-!
# Reconciling packet recordings (Ch)

Test each recording at a derivative cost just below the largest frequency
exponent. The test admits both packet and dial inks; the width sets an upper
bound on the difference between test cost and largest exponent. Conversely,
a recording surviving this test reconciles all the actual exponents by
leading-order matching. We can then match full phase points up to the
declared precision.

This works also for the retarded diagonal, where we have no separate
access to temporal frequencies at entry and exit of the step. Instead
we use the difference between the packet gradients. If the packet on
one side is spatially high we recover the frequency matches on *both*
sides.

We conclude the engine result.
-/

open Ultra Param Filter Bichar MeasureTheory SpK Micro
open scoped FastInstances FastInstances.Normed
open scoped Matrix Matrix.Norms.Elementwise FastInstances.Elementwise
sb_fix_matrix

section

variable [Scale]

/-! ## Setting the stationarity test price

If `e` is the pitch of the ray and `r` that of the packet, let `c` be
the biggest exponent involved (`max e r` in a one-sided test). We listen
at cost exponent `c-a`, targeting precision `a`.
-/

structure Preset (σ r : Hy ℝ) (A : Hy Beam) (X : Hy CFld) (n : Hy Voice)
    (e c a : Hy ℝ) : Prop where
  vocal : Vocal σ A X n
  focus : Focused σ r A X
  ce : Ev (e ≤ c)
  cr : Ev (r ≤ c)
  cFine : Fine c
  fine : Fine a
  aim : Ev (a ≤ matchRate σ c)

/-- An ex post confirmation of the guess. -/
structure Unison (σ r : Hy ℝ) (A : Hy Beam) (X : Hy CFld) (n : Hy Voice)
    (e c a : Hy ℝ) : Prop extends Preset σ r A X n e c a where
  ray : Ev (e = c)
  packet : Ev (r = c)

variable {σ τ r k e c a : Hy ℝ} {A B : Hy Beam} {X Y : Hy CFld} {n m : Hy Voice}

namespace Preset

theorem make [Scene] {q : Hy (V 3)} (hp : Pitch e q)
    (v : Vocal σ A X n) (f : Focused σ r A X)
    (std : Std YY c) (ce : Ev (e ≤ c)) (cr : Ev (r ≤ c)) :
    Preset σ r A X n e c (matchRate σ c) := by
  have pc : Fine c := ⟨std,filter_all _ => lt_of_lt_of_le ¡hp.epos ¡ce⟩
  refine ⟨v,f,ce,cr,pc,⟨f.std.map₂ std _,?_⟩,.of_forall le_rfl⟩
  filter_upwards [f.pos, f.lt, hp.range.lo, ce, cr, pc.pos] with _ pos lt lo ce cr pc
  have h : σ < c := lt.elim (fun h => h.trans_le (lo.trans ce)) (·.trans_le cr)
  exact lt_min (lt_min pos (sub_pos.mpr h)) (by darith [pc])

theorem single [Scene] {q : Hy (V 3)} (hp : Pitch e q)
    (v : Vocal σ A X n) (f : Focused σ r A X) :
    ∃ c a : Hy ℝ, Preset σ r A X n e c a ∧ Ev (c = max e r) ∧ Ev (a = matchRate σ c) :=
  ⟨_,_,make hp v f (hp.std.map₂ f.freq.std max)
    (.of_forall (le_max_left ..)) (.of_forall (le_max_right ..)),
   .of_forall rfl,.of_forall rfl⟩

variable (h : Preset σ r A X n e c a)
include h

theorem lower {d : Hy ℝ} (hd : Fine d) (he : Ev (d ≤ a)) :
    Preset σ r A X n e c d :=
  { h with fine := hd, aim := filter_all _ => le_trans ¡he ¡h.aim }

theorem std : Std YY (c-a) := h.cFine.std.map₂ h.fine.std _

theorem lt : Ev (c-a < c) := h.fine.pos.mono fun g => sub_lt_self _ g

theorem width : Ev (a ≤ σ) :=
  h.aim.mono fun g => g.trans ((min_le_left ..).trans (min_le_left ..))

theorem half : Ev (a ≤ 0.45*c) := h.aim.mono fun g => g.trans (min_le_right ..)

theorem bandwidth : Bandwidth (c-a) σ r where
  pos := h.focus.pos.mono le_of_lt
  width := h.aim.mono fun g =>
    le_sub_comm.mp (g.trans ((min_le_left ..).trans (min_le_right ..)))
  freq := filter_all _ => by darith [¡h.half, ¡h.cr, ¡h.cFine.pos]

theorem fee : Ev (0.501*e ≤ c-a) :=
  filter_all _ => by darith [¡h.half, ¡h.ce, ¡h.cFine.pos]

variable [Scene]

/-- Exponent matching when `c` equals one of the two. -/
theorem confirm {E : Type} [NormedAddCommGroup E] {x y : Hy E}
    (hx : Freq x r) (hy : Pitch e y) (g : Gap (-(c-a)) x y)
    (top : Ev (c = max e r)) :
    Unison σ r A X n e c a := by
  have z : Ev (e = c ∨ r = c) := top.mono fun he => by
    rw [he]; exact (le_total r e).imp (fun g => (max_eq_left g).symm)
      (fun g => (max_eq_right g).symm)
  rcases ev_or.mp z with z|z
  · exact ⟨h,z,hx.unique ok ((hy.freq.congr z).perturb_of_bound ok h.std h.lt g)⟩
  · exact ⟨h,hy.freq.unique ok ((hx.congr z).perturb_of_bound ok h.std h.lt g.symm),z⟩

variable [TestAPI] {z : Hy (V 4)} (v : Active X z)
include v

theorem center : Gap a A.x z :=
  (show Gap σ z A.x from (h.focus.test.supp v).2).symm.weak h.width

theorem covector : Gap (-(c-a)) A.k (grad n.ph z) :=
  (h.vocal.gap_grad h.focus.freq (h.focus.test.supp v)).symm.weak
    (filter_all _ => by darith [¡h.width, ¡h.cr])

theorem diff : Ev (DifferentiableAt ℝ n.ph z) :=
  diff_of_jet 0 ((h.vocal.phase h.focus.freq (h.focus.test.supp v)).jet (.const 1))

end Preset
variable [Scene] {s t : Hy ℝ} {x y : Hy (V 3)} {p q : Hy Phase}

section
variable {u v : Hy (V 4)}

theorem Gap.time (h : Gap a u v) : Gap a (u 0) (v 0) :=
  h.map (ContinuousLinearMap.proj _)

theorem Gap.space (h : Gap a u v) : Gap a (sp u) (sp v) :=
  (h.map (txCLE 3).symm.toContinuousLinearMap).snd

theorem Gap.join (h : Gap a s t) (k : Gap a x y) : Gap a (tx s x) (tx t y) :=
  (h.pair k).map (txCLE 3).toContinuousLinearMap

end

namespace Unison

variable (h : Unison σ r A X n e c a)
include h

omit [Scene] in
theorem eq : Ev (e = r) := filter_all _ => (¡h.ray).trans (¡h.packet).symm

omit [Scene] in
theorem precision (he : Ev (a = matchRate σ c)) : Ev (a = matchRate σ r) := by
  filter_upwards [he,h.packet] with _ he hc
  rw [hc]; exact he

omit [Scene] in
theorem tighten : Ev (a ≤ 0.49*e) :=
  filter_all _ => by darith [¡h.ray, ¡h.half, ¡h.cFine.pos]

omit [Scene] in
theorem paid : Ev (a-e = -(c-a)) :=
  h.ray.mono fun g => by darith [g]

theorem rate : Rate (-c) A.freq :=
  (show Rate (-c) A.k from (h.focus.freq.congr h.packet).same_norm ok h.cFine.pos).norm

theorem relative {E : Type} [NormedAddCommGroup E] {x : Hy E}
    (g : Quote (-(c-a)) x) :
    ‖x‖ / A.freq ≲[sub] hh ^ a :=
  ((g.norm.div h.rate).shift (.of_forall (by intro; darith))).real

theorem spatial (hp : Pitch e p.2)
    (g : Gap (-(c-a)) A.k (cov air s p)) :
    Freq (sp A.k) r :=
  ((hp.freq.congr h.ray).perturb_of_bound ok h.std h.lt
    (g.space.trans (.of_eq (.of_forall (sp_cov ..))))).congr (h.packet.mono Eq.symm)

/-- Compare to the actual ray endpoint `(t,q)` via the echo ray `(s,p)`. -/
theorem endpoint (he : Ev (a = matchRate σ c))
    (hp : Pitch e p.2) (hq : Pitch e q.2) (hs : Near s) (ht : Near t)
    (dt : Gap a s t) (tie : Tie e a p q)
    (loc : Gap a A.x (tx s p.1))
    (err : Gap (-(c-a)) A.k (cov air s p)) :
    EndMatch room air σ r A t q := by
  have f := loc.trans (dt.join tie.x)
  have g := err.trans ((tie.cov hp hq.nz hs ht dt).shift h.paid)
  exact ⟨hq.shift h.eq, h.spatial hp err, (Quote.shift
    (.of_real (f.out.add (h.relative g))) (h.precision he)).real⟩

theorem entryLoc {x : Hy (V 3)} (loc : Gap a A.x (tx s x))
    (g : Gap (e-(c-a)) y x) : Gap a A.x (tx s y) :=
  loc.trans (Gap.self.join (g.symm.shift (h.ray.mono fun g => by darith [g])))

end Unison

variable [TestAPI] {i : EAlg.SymIx}

namespace Vocal

variable (v : Vocal σ A X n) {u : Hy (V 4)}
include v

theorem receive (f : Focused σ r A X)
    (g : Probe e s (u 0) q) (rX : Recording e ((n.outWing i).receive s y) q)
    (lu : Active X u) :
    EndMatch room air σ r A (u 0) (exit film s (u 0) q) := by
  obtain ⟨c,a,h,top,aim⟩ := Preset.single g.pitch v f
  obtain ⟨z,w,l,b⟩ := rX (v.outFee f.freq h.bandwidth h.fee ..)
  have lz := v.of_bar l.lit
  have j : Probe e s (z 0) w := l.probe
  have err := (h.covector lz).trans l.out_error
  have k := h.confirm f.freq (pitch_cov j.pitch_exit j.near') err top
  have cp : Couple e a s (z 0) (u 0) w q :=
    ⟨h.fine,j,g,((h.center lz).symm.trans (h.center lu)).time,b.symm.weak k.tighten⟩
  refine k.endpoint aim j.pitch_exit g.pitch_exit j.near' g.near'
    cp.time cp.exit ((h.center lz).trans (.of_eq ?_)) err
  have x : Ev (w.1 = sp z) := l.x
  exact x.mono fun g => by rw [exit]; dsimp; rw [g, tx_sp]

/-- In this direction even the time at the far end of the step may be
different. We use the launch tolerance of the trip. -/
theorem send {t' : Hy ℝ} (f : Focused σ r A X)
    (g : Probe e (u 0) t q) (rX : Recording e ((n.inWing i).send t' x) q)
    (lu : Active X u) (launch : Gap (0.488*e) (entry film (u 0) t q).1 (sp u)) :
    EndMatch room air σ r A (u 0) (entry film (u 0) t q) := by
  obtain ⟨c,a,h,top,aim⟩ := Preset.single g.pitch v f
  obtain ⟨z,w,l,b⟩ := rX (v.inFee f.freq h.bandwidth h.fee g.pitch.epos ..)
  have lz := v.of_note l.lit
  have j : Probe e (z 0) t' w := l.probe
  have err := (h.covector lz).trans l.in_error
  have k := h.confirm f.freq (pitch_cov j.pitch_entry j.near) err top
  have loc := k.entryLoc
    ((h.center lz).trans (.of_eq (.of_forall (tx_sp _).symm))) l.gap
  refine k.endpoint aim j.pitch_entry g.pitch_entry j.near g.near
    ((h.center lz).symm.trans (h.center lu)).time
    ⟨?_,(b.symm.weak k.tighten).k⟩ loc err
  refine Gap.trans ?_ (launch.symm.weak (filter_all _ => by
    darith [¡k.ray, ¡h.half, ¡h.cFine.pos]))
  simpa only [sp_tx] using! (loc.symm.trans (h.center lu)).space

theorem atSlice (f : FocusedHigh σ r A X)
    (g : Probe e s t q) (rX : Recording e ((n.slice t i).receive s y) q) :
    Pitch r (exit film s t q).2 ∧
    ‖sp A.k - (exit film s t q).2‖ / A.freq ≲[sub] hh ^ matchRate σ r := by
  obtain ⟨c,a,h,top,aim⟩ := Preset.single g.pitch v f.toFocused
  obtain ⟨z,w,l,b⟩ := rX (v.sliceFee f.freq h.bandwidth h.fee ..)
  have lz := v.of_bar l.lit
  have j : Probe e s t w := l.probe
  have err := (h.covector lz).space.trans (l.slice_error (h.diff lz))
  have k := h.confirm f.spatial j.pitch_exit err top
  have m := err.trans
    ((j.couple g h.fine (b.symm.weak k.tighten)).exit.k.shift k.paid)
  exact ⟨g.pitch_exit.shift k.eq,
    ((Quote.of_real (k.relative m)).shift (k.precision aim)).real⟩

end Vocal

/-! ## Through pairings -/

omit [TestAPI] in
theorem endpoint_move (h : EndMatch room air σ r A t p) (g : Ev (q = p)) :
    EndMatch room air σ r A t q :=
  ⟨Pitch.congr h.range (g.mono fun e => congrArg Prod.snd e.symm),
   h.spatial,.trans (.of_ev_eq (g.mono fun e => by rw [e])) h.diff⟩

attribute [local instance] prod_haar

variable {R : Hy Reel} {w : Hy Thread}

omit [TestAPI] in
theorem Trip.gapStart (h : Trip (R.ends s t) x y w) (hp : Pitch e (w R.G.lo).2) :
    Gap (0.488*e) (entry film s (R.next t) (w R.G.lo)).1 y :=
  (Gap.of_eq (Trip.start (R:=R) (w:=w) |>.mono (fun g => congrArg Prod.fst g.symm))).trans
    (h.gap hp)

variable {G : Hy Grid} {M : Hy Masks}

theorem trace_act (fx : Focused σ r A X) (fy : Focused τ k B Y)
    (hw : Grid.Welcomes G room X Y) (hm : Allows room M G)
    (hv : Live (pair X (film.act M G Y))) :
    ∃ (s t : Hy ℝ) (x y : Hy (V 3)) (w : Hy Walk),
      Ev (X (tx t x) ≠ 0) ∧ Ev (Y (tx s y) ≠ 0) ∧
      Grid.Good (G.ends s t) room ∧
      Ev (PointPass air film M true (G.ends s t) x y w) ∧
      EndMatch room air σ r A t (w.last air (G.ends s t)) ∧
      EndMatch room air τ k B s (w.first (G.ends s t)) := by
  obtain ⟨n,vx⟩ := vocal fx.test
  obtain ⟨m,vy⟩ := vocal fy.test
  have h : Session σ τ A B X Y n m G M := ⟨vx,vy,hw,hm⟩
  obtain ⟨i,l⟩ := h.loaded hv
  obtain ⟨u,v,w,lx,ly,g,⟨_,_,px,rx⟩,_,_,_,py,ry⟩ :=
    l.duet (vx.clear_out _) (vy.clear_in _)
  have a : Lit (n.score m i) (u,v) := lit_joint.mpr ⟨lx.nz, ly.nz⟩
  obtain ⟨x,y⟩ := h.active a
  have p := h.plays a
  exact ⟨v 0,u 0,sp u,sp v,_,
    by simpa only [tx_sp], by simpa only [tx_sp],
    p.good, g.point p,
    endpoint_move (vx.receive fx px rx x) (g.finish p.runs),
    endpoint_move (vy.send fy py ry y (g.gapStart py.pitch)) Trip.start⟩

theorem Runs.trace_slice (h : Runs R)
    (fx : FocusedHigh σ r A X) {f : Hy VecFld} (hf : Audible f)
    (hv : Live (testSlice X R.G.stop ((R.chain film).send f))) :
    ∃ (x y : Hy (V 3)) (w : Hy Walk) (e : Hy ℝ),
      Ev (X (tx R.G.stop x) ≠ 0) ∧
      Live (f y) ∧
      Ev (PointPass air film R.M R.imp R.G x y w) ∧
      Pitch e (w.first R.G).2 ∧ LowCheck f e ∧
      Pitch r (w.last air R.G).2 ∧
      ‖sp A.k - (w.last air R.G).2‖ / A.freq ≲[sub] hh ^ matchRate σ r := by
  obtain ⟨n,v⟩ := vocal fx.test
  obtain ⟨i,l⟩ := h.load_slice v hf hv
  obtain ⟨x,y,w,lx,ly,g,⟨_,_,px,rx⟩,_,_,_,py,ry⟩ :=
    l.duet (v.clear_slice ..) (broadcast_clear _ _ hf)
  change Trip (R.ends R.G.start R.G.stop) x y w at g
  have finish := g.finish (by simpa only [Reel.ends_orig])
  simp only [Reel.ends_orig] at g finish
  have j := v.atSlice fx px rx
  exact ⟨x,y,_,_,v.of_bar lx.nz,broadcast_live ly,g.point h,py.pitch,
    broadcast_low ry py.pitch.fine,j.1.congr (finish.mono fun e => congrArg Prod.snd e.symm),
    .trans (.of_ev_eq (finish.mono fun e => by rw [e]; rfl)) j.2⟩

/-! ## Reconciling at the diagonal -/

section
omit [TestAPI]

theorem Preset.both (hp : Pitch e q.2)
    (vx : Vocal σ A X n) (fx : Focused σ r A X)
    (vy : Vocal τ B Y m) (fy : Focused τ k B Y) :
    ∃ c a : Hy ℝ, Preset σ r A X n e c a ∧ Preset τ k B Y m e c a ∧
      Ev (c = max (max e r) k) ∧ Ev (a = min (matchRate σ c) (matchRate τ c)) := by
  have s := (hp.std.map₂ fx.freq.std max).map₂ fy.freq.std max
  have he : Ev (e ≤ max (max e r) k) := .of_forall ((le_max_left ..).trans (le_max_left ..))
  have hx := make hp vx fx s he (.of_forall ((le_max_right ..).trans (le_max_left ..)))
  have hy := make hp vy fy s he (.of_forall (le_max_right ..))
  have f := hx.fine.min hy.fine
  exact ⟨_,_,hx.lower f (.of_forall (min_le_left ..)),
    hy.lower f (.of_forall (min_le_right ..)), .of_forall rfl, .of_forall rfl⟩

namespace Preset

variable (hx : Preset σ r A X n e c a) (hy : Preset τ k B Y m e c a)
    (hp : Pitch e p.2) (hq : Pitch e q.2) (hs : Near s) (ht : Near t)
    (top : Ev (c = max (max e r) k))
    (diff : Gap (-(c-a)) (A.k - B.k) (cov air t q - cov air s p))
include hx hy hp hq hs ht top diff

/-- The largest exponent can't be attained just by the second packet,
by the full difference-of-covectors test. -/
theorem diag_top : Ev (c = max e r) := by
  let d : Hy ℝ := max (max e r) (c-a)
  have de : Ev (e ≤ d) := .of_forall ((le_max_left ..).trans (le_max_left ..))
  have dr : Ev (r ≤ d) := .of_forall ((le_max_right ..).trans (le_max_left ..))
  have g : Quote (-e) (cov air t q - cov air s p) :=
    (pitch_cov hq ht).rate.weak.sub (pitch_cov hp hs).rate.weak
  have b : Quote (-r) A.k := hx.focus.freq.bound
  have f : Quote (-d) B.k :=
    (((b.weak (dr.mono neg_le_neg)).sub (g.weak (de.mono neg_le_neg))).sub
      (diff.diff.weak (.of_forall (neg_le_neg (le_max_right ..))))).congr
        (.of_forall (by intro; abel))
  have dk := (hy.focus.freq.bound_iff ok
    ((hp.std.map₂ hx.focus.freq.std max).map₂ hx.std max)
    (filter_all _ => (¡hp.epos).le.trans ¡de)).mp f
  filter_upwards [top,hx.lt,dk] with _ t l k
  have w := le_trans (le_of_eq t) (max_le (le_max_left ..) k)
  exact le_antisymm ((le_max_iff.mp w).resolve_right l.not_ge)
    ((le_max_left ..).trans (ge_of_eq t))

theorem confirm_diag (fx : Freq (sp A.k) r)
    (ex : Gap (-(c-a)) (sp A.k) q.2) (ey : Gap (-(c-a)) (sp B.k) p.2) :
    Unison σ r A X n e c a ∧ Unison τ k B Y m e c a ∧ Freq (sp B.k) r := by
  have k := hx.confirm fx hq ex (hx.diag_top hy hp hq hs ht top diff)
  have spatial := (hp.freq.congr k.ray).perturb_of_bound ok hx.std hx.lt ey
  have g := hy.focus.freq
  have le := (spatial.bound_iff ok g.std (g.nonneg ok)).mp
    (Quote.snd (Quote.map g.bound (txCLE 3).symm.toContinuousLinearMap))
  exact ⟨k,⟨hy,k.ray,filter_all _ => le_antisymm ¡hy.cr ¡le⟩,
    spatial.congr (k.packet.mono Eq.symm)⟩

end Preset

/-- Comparing near diagonal: via short-step displacement. -/
theorem Unison.diagonal (h : Unison σ r A X n e c a)
    (hp : Pitch e p.2) (hq : Pitch e q.2)
    (hs : Near s) (ht : Near t) (hl : Lim (s-t))
    (ray : Ev (Bichar.ray air t q s = p))
    (x : Gap a A.x (tx t q.1)) (y : Gap a B.x (tx s p.1))
    (g : Gap (-(c-a)) (A.k - B.k) (cov air t q - cov air s p)) :
    A.diff B A.freq ≲[sub] hh ^ a + |A.time - B.time| := by
  let d : Hy ℝ := hh ^ a + |A.time - B.time|
  have ha := ok.pos.mono fun z => (Real.rpow_pos_of_pos z a).le
  have hd : hh ^ a ≲[sub] d := .of_le ha (.of_forall (le_add_of_nonneg_right (abs_nonneg _)))
  have dt : t - s ≲[sub] d := by
    have tx : t - A.time ≲[sub] d := x.time.symm.diff.real.trans hd
    have ty : B.time - s ≲[sub] d := y.time.diff.real.trans hd
    exact tx.gap_trans (.gap_trans ((Budget.SameOrder.abs_self _).2.trans
      (.of_le (.of_forall (abs_nonneg _)) (ha.mono le_add_of_nonneg_left))) ty)
  have err : phaseErr ‖q.2‖ q p ≲[sub] d := by
    refine .trans (.of_ev_eq ?_) (((motor.medium.disp ht hl hq.nz).mono level_le_sub).trans
      dt.gap_symm)
    filter_upwards [ray] with _ g
    rw [g,phaseErr,phaseErr,norm_sub_rev q.1,norm_sub_rev q.2]
  have pos : ‖tx t q.1 - tx s p.1‖ ≲[sub] d := by
    have l : ‖(t,q.1) - (s,p.1)‖ ≲[sub] d := dt.abs.max (.norm_of_le
      (.of_forall (le_add_of_nonneg_right (div_nonneg (norm_nonneg _) (norm_nonneg _)))) err)
    let T := (txCLE 3).toContinuousLinearMap
    refine .norm_of_le (.of_forall ?_) (.mul_left (.const ‖T‖) l)
    intro
    change ‖T (t,q.1) - T (s,p.1)‖ ≤ _
    rw [← map_sub]
    exact T.le_opNorm _
  have cov : ‖cov air t q - cov air s p‖ ≲[sub] d * A.freq := by
    have same : ‖q.2‖ ≐[sub] A.freq :=
      (hq.shift h.ray).rate.out.trans h.rate.real.symm
    exact ((((motor.medium.lip_cov ht hs hq.nz hp.nz).mono level_le_sub).trans
      (dt.abs.add err)).div_unscale (hq.pos.mono ne_of_gt)).trans (.mul .rfl same.1)
  refine .add ((x.out.trans hd).norm_gap_trans (pos.norm_gap_trans (y.symm.out.trans hd)))
    (Budget.Bound.div_scale ?_)
  simpa only [sub_add_cancel] using (((h.relative g).trans hd).div_unscale h.rate.nz).norm_add cov

omit [Scene] in
theorem Gap.sub {E : Type} [NormedAddCommGroup E] {x y z w : Hy E}
    (h : Gap a x y) (g : Gap a z w) :
    Gap a (x-z) (y-w) :=
  (h.diff.sub g.diff).congr (.of_forall (sub_sub_sub_comm ..))

end

attribute [local instance] concert_haar

theorem trace_retarded (fx : FocusedHigh σ r A X) (fy : Focused τ k B Y)
    (hr : Ev (room.Retards X Y)) {imp : Hy Bool} {j : Hy Band} (hm : Mask 0.41 j)
    (hv : Live (film.retarded j imp X Y)) :
    Ev (r = k) ∧ Freq (sp B.k) r ∧
    A.diff B A.freq ≲[sub]
      hh ^ (min (matchRate σ r) (matchRate τ k)) + |A.time - B.time| := by
  obtain ⟨n,vx⟩ := vocal fx.test
  obtain ⟨m,vy⟩ := vocal fy.test
  obtain ⟨d,i,_,v⟩ := vx.took_sync vy hr hm hv
  obtain ⟨e,q,hp,l⟩ := v.playable hm
  obtain ⟨c,a,hx,hy,top,aim⟩ := Preset.both hp vx fx.toFocused vy fy
  obtain ⟨z,w,o,_⟩ := l (vx.syncFee fx.freq hx.bandwidth hx.fee hp.epos
    vy fy.freq hy.bandwidth d i)
  obtain ⟨x,y⟩ := vx.sync_active vy o.lit
  have g : Probe e (z.1-d) z.1 w := o.probe
  obtain ⟨dx,dy,h⟩ := o.sync_error (hx.diff x) (hy.diff y)
  simp only [sp_cov] at dx dy
  have gx := hx.covector x
  have gy := hy.covector y
  have diff := (gx.sub gy).trans h
  obtain ⟨ux,uy,u⟩ := hx.confirm_diag hy g.pitch_entry g.pitch_exit
    g.near g.near' top diff fx.spatial (gx.space.trans dx) (gy.space.trans dy)
  have lx : Gap a A.x (tx z.1 (exit film (z.1-d) z.1 w).1) :=
    (hx.center x).trans (Gap.self.join (Gap.of_eq (o.x.mono Eq.symm)))
  have v := ux.diagonal g.pitch_entry g.pitch_exit g.near g.near'
    (by simpa only [neg_sub] using g.short.neg) g.back lx
    (uy.entryLoc (hy.center y) o.gap) diff
  refine ⟨filter_all _ => (¡ux.packet).trans (¡uy.packet).symm,
    u, v.trans (.of_ev_eq ?_)⟩
  filter_upwards [ux.packet, uy.packet, aim] with _ ex ey a
  rw [ex, ey, a]

/-! ## Paired costs -/

omit [Scene] in
theorem Vocal.within {u : Hy (V 4)} (v : Vocal σ A X n) (hu : Active X u) :
    Ev (‖u - A.x‖ ≤ 1) :=
  (v.test.supp hu).1.strict.lt.mono fun h =>
    le_trans (le_abs_self _) (by simpa only [abs_one] using h.le)

omit [Scene] in
theorem Vocal.time {u : Hy (V 4)} (v : Vocal σ A X n) (hu : Active X u) :
    Ev (|u 0 - A.time| ≤ 1) :=
  (v.within hu).mono fun h => (norm_le_pi_norm (u - A.x) 0).trans h

namespace Session

variable {z : Hy (V 4 × V 4)} {j : Index}
    (h : Session σ τ A B X Y n m G M)
    (g : Sharp room air film r)

include h

theorem light :
    ‖(n.score m j).weight z‖ ≲[sub] 1 := by
  simp only [Voice.score,Wing.joint_weight]
  have a := ((h.left.quote_bar z.1 j.1).mul (h.right.quote_note z.2 j.2)).out
  rw [zero_add] at a
  simpa only [Real.rpow_zero] using! a

theorem within (l : Lit (n.score m j) z) :
    Ev (z ∈ Metric.closedBall (A.x,B.x) 1) := by
  obtain ⟨x,y⟩ := h.active l
  simp only [Metric.mem_closedBall,dist_eq_norm]
  exact filter_all _ => max_le ¡(h.left.within x) ¡(h.right.within y)

include g

theorem fee (l : Lit (n.score m j) z) :
    Real.exp (r * (G.ends (z.2 0) (z.1 0)).span) ≲[sub]
      Real.exp (r * (A.time - B.time)) := by
  obtain ⟨x,y⟩ := h.active l
  have s := g.std.map (fun u => Real.exp (u*2))
  refine Budget.of_at _ (s.subpow_ok _) ?_
  filter_upwards [h.left.time x,h.right.time y,g.pos,(h.plays l).good.lt] with _ a b p e
  rw [Grid.span,Grid.ends_stop G _ _ e,Grid.ends_start,
    abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _),
    ← Real.exp_add, ← mul_add]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (by darith [(abs_le.mp a).2, (abs_le.mp b).1]) p.le)

theorem point_cost :
    ‖(n.score m j).line ((Reel.mk M true G).feed film) z‖ ≲[sub]
    Real.exp (r * (A.time-B.time)) * hh ^ (-10 * room.top) := by
  by_cases v : Ev ((n.score m j).line ((Reel.mk M true G).feed film) z = 0)
  · exact .trans (.norm_ev_eq v) .norm_zero_bound
  have l := (active_line (ev_not.mpr v)).1
  simp only [Dial.line,norm_smul]
  exact .mul_left h.light (((h.plays l).cost g (sp z.1) (sp z.2)).trans
    ((h.fee g l).mul .rfl))

attribute [local instance] pair_haar

theorem paired :
    ‖pair X (film.act M G Y)‖ ≲[sub]
      Real.exp (r * (A.time-B.time)) * hh ^ (-10 * room.top) := by
  refine h.collage.bound fun j => ?_
  let s : Hy (Set (V 4 × V 4)) := Metric.closedBall (A.x,B.x) 1
  let L : Hy (V 4 × V 4 → Mtx) := (n.score m j).line ((Reel.mk M true G).feed film)
  have e : Ev (∀ z ∉ s, L z = 0) := by
    refine ev_forall.mpr fun z => ev_imp.mpr fun hz => ?_
    by_contra u
    exact (ev_not.mp hz) (h.within (active_line (ev_not.mpr u)).1)
  have v : Ev (intV L = ∫ z in s, L z) :=
    filter_all _ => (intV_eq ¡(h.loads j).reads.contained.integrable).trans
      (setIntegral_eq_integral_of_forall_compl_eq_zero ¡e).symm
  refine .trans (.norm_ev_eq v) (pay (.of_forall (isCompact_closedBall .. |>.measure_lt_top))
    (d:=1) ?_ (fun z _ => ?_))
  · simp only [Measure.real, Measure.addHaar_closedBall _ _ zero_le_one]
    exact .const _
  · simp only [one_mul]
    exact h.point_cost g

end Session

theorem cost_act (g : Sharp room air film r)
    (hx : BoxTest σ A X) (hy : BoxTest τ B Y)
    (hw : Grid.Welcomes G room X Y) (hm : Allows room M G) :
    ‖pair X (film.act M G Y)‖ ≲[sub]
      Real.exp (r * (A.time-B.time)) * hh ^ (-10 * room.top) :=
  let ⟨_,vx⟩ := vocal hx
  let ⟨_,vy⟩ := vocal hy
  Session.paired ⟨vx,vy,hw,hm⟩ g

omit [TestAPI] in
theorem shootPlays (hg : Grid.Good G room) (hm : Allows room M G) (imp : Hy Bool) :
    Plays 0.41 ⟨M,imp,G⟩ :=
  ⟨hg,hm⟩

end

abbrev sceneOf [Scale] {C : Hy Studio} {g : Hy Met} {F : Hy Sym} (h : Engine C g F) :
    Scene :=
  ⟨C,g,F,h⟩

public theorem makeEngineTheory [TestAPI] : EngineTheory where
  add m o n := letI := Fact.mk o; mask_add m n
  subtract m o n := letI := Fact.mk o; mask_sub m n
  mul m o n := letI := Fact.mk o; mask_mul m n
  spectrum_band h _ k := letI := sceneOf h; pitch_spectrum k
  regular h _ _ _ m n := letI := sceneOf h; regular_all n m
  well h _ _ _ _ m n := letI := sceneOf h; well n m
  crude h _ _ g m i x y :=
    letI := sceneOf h
    (shootPlays g m i).runs.holds.modest x y
  crude_dy h _ _ g m i x y :=
    letI := sceneOf h
    (shootPlays g m i).runs.dy x y
  cost h _ s _ _ g m i x y :=
    letI := sceneOf h
    (shootPlays g m i).cost s x y
  cost_act h _ s _ _ _ _ _ _ x y _ _ g m :=
    letI := sceneOf h
    cost_act s x y g m
  slices h _ _ _ _ _ _ x y _ _ g m _ n :=
    letI := sceneOf h
    slices x y g m n
  trace_point h _ _ g m i x y v := by
    let := sceneOf h
    have p := shootPlays g m i
    obtain ⟨_,t⟩ := p.runs.trip (x:=x) (y:=y) v
    exact ⟨_, t.point p⟩
  trace_mixed h _ _ g m i _ f x _ q _ y v :=
    letI := sceneOf h
    (shootPlays g m i).runs.mixed (q:=q) (x:=x) y f v
  trace_slice h _ _ g m _ _ _ _ x i _ f v :=
    letI := sceneOf h
    (shootPlays g m i).runs.trace_slice x f v
  trace_act h _ _ _ _ x _ _ _ _ y _ _ g m v :=
    letI := sceneOf h
    trace_act x y g m v
  trace_retarded h _ _ _ _ x _ _ _ _ y g i _ m v :=
    letI := sceneOf h
    trace_retarded (imp:=i) x y g m v

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Ch.Rig.makeEngineTheory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Rig
