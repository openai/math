module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotUniform
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.Plot
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Est.CalcEstPower
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHSum
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewRegular
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra

/-!
# Plots of fields and coefficient commutations

* `pds_pcoeff`: commutation with derivatives.
* `Plot.pds`: analyticity passes to derivatives. Use the pointwise criterion:
  for a linear combination of fields from our curve, control derivative error
  by value error (renewal on the view).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
public section
noncomputable section

open scoped Est

attribute [est] Scale.pcoeff_bd

variable {K : Scale} {m : PlotKind} {E F G ι : Type}

namespace Scale

theorem pcoeff_dom {A : ℋ (Type*)} [∀ [Cur], SeminormedAddCommGroup A]
    [∀ [Cur], NormedSpace ℝ A] {f : ℋ (ℝ → A)} {s : ℋ ℝ}
    (h : ∀ t : ℋ ℝ, K.PlotDom m t → K.g.Dom (f t) s) (j : ℋ ℤ) :
    K.g.Dom (K.pcoeff m f j) s := by
  have hc := (Bd.zero_iff.mp K.plotNodes_card).mul_right s
  rw [show (fun [Cur] => 1 * s) = @s by simp] at hc
  refine (Gauge.Dom.hsum_card ?_).trans hc
  intro i hi
  simpa using (Bd.zero_iff.mp (K.plotWeight_bd m j i)).smul (h i (plotNodes_dom hi))

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : ℋ (ℝ → E → F)} {x : ℋ E} {k : ℕ∞}

theorem ucAt_pcoeff (h : ∀ t : ℋ ℝ, K.PlotDom m t → UCAt k (f t) x)
    (j : ℋ ℤ) : UCAt k (K.pcoeff m f j) x := by
  intro n hn
  have he : Ev (∀ t ∈ K.plotNodes, CAt n (f t) x) :=
    plotNodes_all (fun t ht => h t ht n hn)
  evt [he]
  rw [show K.pcoeff m f j = fun x => K.pcoeff m (fun t => f t x) j from
    funext fun x => K.pcoeff_apply ..]
  apply ContDiffAt.sum
  exact fun t ht => contDiffAt_const.smul (he t ht)

variable [Axes E ι]

private theorem pds_linear {I : Type} {S : Finset I} (r : I → ℝ) (w : List ι)
    {x : E} {f : I → E → F} (h : ∀ i ∈ S, CAt w.length (f i) x) :
    pds w (fun y => ∑ i ∈ S, r i • f i y) x = ∑ i ∈ S, r i • pds w (f i) x := by
  rw [pds_sum]
  · exact Finset.sum_congr rfl fun i hi => pds_clm (r i • ContinuousLinearMap.id ℝ F) w
      (h i hi)
  · exact fun i hi => contDiffAt_const.smul (h i hi)

theorem pds_pcoeff (h : ∀ t : ℋ ℝ, K.PlotDom m t → UCAt k (f t) x)
    (j : ℋ ℤ) (w : List ι) (hw : w.length ≤ k) :
    Ev (pds w (K.pcoeff m f j) x = K.pcoeff m (fun t => pds w (f t) x) j) := by
  have he : Ev (∀ t ∈ K.plotNodes, CAt w.length (f t) x) :=
    plotNodes_all (fun t ht => h t ht _ hw)
  evt [he]
  rw [show K.pcoeff m f j = fun x => K.pcoeff m (fun t => f t x) j from
    funext fun x => K.pcoeff_apply ..]
  exact pds_linear _ _ he

theorem pd_pcoeff (h : ∀ t : ℋ ℝ, K.PlotDom m t → UCAt 1 (f t) x)
    (j : ℋ ℤ) (i : ι) :
    Ev (pd i (K.pcoeff m f j) x = K.pcoeff m (fun t => pd i (f t) x) j) := by
  exact pds_pcoeff h j [i] (by simp)

theorem sym_pcoeff {c : ℋ (ι → ℝ)} {s : ℋ ℝ} {p : Mask ι}
    (h : ∀ t : ℋ ℝ, K.PlotDom m t → K.g.Sym k (f t) x c s p) (j : ℋ ℤ) :
    K.g.Sym k (K.pcoeff m f j) x c s p := by
  have hu := fun t ht => (h t ht).uc
  refine ⟨ucAt_pcoeff hu j, fun w hw hm => ?_⟩
  apply (pcoeff_dom (f := fun t => pds w (f t) x)
    (fun t ht => (h t ht).bound w hw hm) j).congr
  exact (pds_pcoeff hu j w hw).mono fun h => h.symm

end Scale

namespace View

attribute [estimate f, est_unfold] Plot

section

variable [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    [SeminormedAddCommGroup G] [NormedSpace ℝ G]
    {d d' : View K E} {f g : ℋ (ℝ → E → F)}

-- `est` handles view plots by pointwise reduction. It automatically unfolds
-- view plot hypotheses in the local context.

@[est 1] theorem plot_pointwise
    (h : ∀ x : ℋ E, d.has x → K.Plot m (fun t => f t x)) : d.Plot m f := h

theorem Plot.congr (hf : d.Plot m f)
    (he : ∀ t : ℋ ℝ, K.PlotDom m t → ∀ x : ℋ E, d.has x → Ev (f t x = g t x)) :
    d.Plot m g := by
  exact fun x hx => (hf x hx).congr fun t ht => he t ht x hx

theorem Plot.congr_negl (hf : d.Plot m f)
    (he : ∀ t : ℋ ℝ, K.PlotDom m t → ∀ x : ℋ E, d.has x → K.Negl (f t x - g t x)) :
    d.Plot m g := by
  exact fun x hx => (hf x hx).congr_negl fun t ht => he t ht x hx

theorem Plot.mono (hf : d.Plot m f) (h : ∀ x : ℋ E, d'.has x → d.has x) :
    d'.Plot m f := by
  exact fun x hx => hf x (h x hx)

@[est] theorem Plot.add (hf : d.Plot m f) (hg : d.Plot m g) :
    d.Plot m (fun t => f t + g t) := by
  exact fun x hx => (hf x hx).add (hg x hx)

@[est] theorem Plot.neg (hf : d.Plot m f) : d.Plot m (fun t => -f t) := by
  exact fun x hx => (hf x hx).neg

@[est] theorem Plot.sub (hf : d.Plot m f) (hg : d.Plot m g) :
    d.Plot m (fun t => f t - g t) := by
  exact fun x hx => (hf x hx).sub (hg x hx)

@[est] theorem Plot.zero : d.Plot m (fun _ => (0 : E → F)) := by
  exact fun _ _ => Scale.Plot.zero

@[est] theorem Plot.smul (hf : d.Plot m f) {a : ℋ (ℝ → ℝ)} (ha : K.Plot m a) :
    d.Plot m (fun t => a t • f t) := by
  exact fun x hx => ha.smul (hf x hx)

theorem Plot.prodMk (hf : d.Plot m f) {g : ℋ (ℝ → E → G)} (hg : d.Plot m g) :
    d.Plot m (fun t x => (f t x, g t x)) := by
  exact fun x hx => (hf x hx).prodMk (hg x hx)

theorem Plot.fst {f : ℋ (ℝ → E → F × G)} (hf : d.Plot m f) :
    d.Plot m (fun t x => (f t x).1) := by
  exact fun x hx => (hf x hx).fst

theorem Plot.snd {f : ℋ (ℝ → E → F × G)} (hf : d.Plot m f) :
    d.Plot m (fun t x => (f t x).2) := by
  exact fun x hx => (hf x hx).snd

theorem Bd.pcoeff {b : ℝ} (h : ∀ t : ℋ ℝ, K.PlotDom m t → d.Bd b (f t)) (j : ℋ ℤ) :
    d.Bd b (K.pcoeff m f j) := by
  intro x hx
  simp only [Scale.pcoeff_apply]
  exact Scale.pcoeff_dom (f := fun t => f t x) (fun t ht => h t ht x hx) j

end

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {d : View K E} {f : ℋ (ℝ → E → F)} {x b : ℝ} {n : ℕ}

theorem Low.pcoeff (h : ∀ t : ℋ ℝ, K.PlotDom m t → d.Low n b (f t)) (j : ℋ ℤ) :
    d.Low n b (K.pcoeff m f j) := by
  exact fun y hy => Scale.sym_pcoeff (fun t ht => h t ht y hy) j

theorem Band.pcoeff (h : ∀ t : ℋ ℝ, K.PlotDom m t → d.Band n x b (f t)) (j : ℋ ℤ) :
    d.Band n x b (K.pcoeff m f j) := by
  exact fun k => Low.pcoeff (fun t ht => h t ht k) j

theorem Null.pcoeff (h : ∀ t : ℋ ℝ, K.PlotDom m t → d.Null (f t)) (j : ℋ ℤ) :
    d.Null (K.pcoeff m f j) := by
  exact fun k b => Low.pcoeff (fun t ht => h t ht k b) j

variable [Finite ι]

theorem Plot.pds (hp : d.Plot m f)
    (h : ∀ t : ℋ ℝ, K.PlotDom m t → d.bare.Cap x (f t))
    (hs : Sat d.has) (hr : d.bare.Reg x) (w : List ι) :
    d.Plot m (fun t => pds w (f t)) := by
  intro y hy
  apply PowerBall.Plot.normed
  apply PowerBall.plot_of_control hs (fun z t => f t z) hp
  intro b
  refine ⟨b - w.length * max x 0, fun n t r ht hr' hb => ?_⟩
  let g : ℋ (E → F) := fun z => ∑ i, r i • f (t i) z
  have hc : d.bare.Cap x g := Cap.sum (a := fun i z => r i • f (t i) z) _
    fun i _ => (h _ (ht i)).const_smul (hr' i).modt
  have hd : d.bare.Bd (b - w.length * max x 0) g := bd_bare.mpr hb
  have he := ((hr.renew_bd hc hd).pds w).bd.bare_val y hy
  rw [sub_add_cancel] at he
  apply he.congr
  have hu : Ev (∀ i, CAt w.length (f (t i)) y) := by
    rw [Ev, Filter.eventually_all]
    exact fun i => (h _ (ht i)).uc y hy _ le_top
  evt [hu]
  exact Scale.pds_linear (f := fun i => f (t i)) r w (fun i _ => hu i)

theorem Plot.pd (hp : d.Plot m f)
    (h : ∀ t : ℋ ℝ, K.PlotDom m t → d.bare.Cap x (f t))
    (hs : Sat d.has) (hr : d.bare.Reg x) (i : ι) :
    d.Plot m (fun t => pd i (f t)) := by
  exact hp.pds h hs hr [i]

end View

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
