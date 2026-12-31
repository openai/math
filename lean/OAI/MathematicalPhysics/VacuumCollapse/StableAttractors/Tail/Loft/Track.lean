module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Run
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPartition

/-!
# Jets on one-parameter plots

For replaying linearizations. `Track` records a smooth plot and
its jet at parameter zero; via `Blend` we can re-price it using
bounds on pure derivatives of the jet. Only derivatives with at
most one parameter shift need pricing.

The parameter is in `X 1`, also viewed as a scalar via `thread`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Loft

set_option autoImplicit false

open Filter Topology
open scoped Accelerate FastAdditive

open Gauge

abbrev Pin := X 1
abbrev thread (r : ℝ) : Pin := fun _ => r

section
open CAt.Extensions
variable {E F J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup J] [NormedSpace ℝ J]

abbrev Smooth (f : ℋ (E → F)) (y : ℋ E) := UCAt ⊤ f y
abbrev Plot (f : ℋ (Pin → E → F)) (y : ℋ E) := Smooth (Function.uncurry f) (0, y)

/-- Joint `UCAt` and the value/slope germ in `x`: varying the
parameter as a scalar gives derivative `b x` at zero. -/
structure Track (f : ℋ (Pin → E → F)) (y : ℋ E) (a b : ℋ (E → F)) : Prop where
  plot : Plot f y
  jet : Ev (∀ᶠ x in 𝓝 y, Source.Run 0 (fun r => f (thread r) x) (a x) (b x))

lemma Smooth.near {f : ℋ (E → F)} {y : ℋ E} (hf : Smooth f y) (n : ℕ) :
    Ev (∀ᶠ v in 𝓝 y, CAt n f v) :=
  (hf n le_top).mono fun g => g.ev_nat

lemma Smooth.diff_near {f : ℋ (E → F)} {y : ℋ E} (hf : Smooth f y) :
    Ev (∀ᶠ v in 𝓝 y, DifferentiableAt ℝ f v) :=
  (hf.near 1).mono fun g => g.mono fun _ h => h.diff1

omit [NormedSpace ℝ E] in
lemma along {x : E} : Tendsto (fun y => ((0 : Pin), y)) (𝓝 x) (𝓝 (0, x)) :=
  tendsto_const_nhds.prodMk_nhds tendsto_id

lemma needle : Source.Run 0 thread 0 1 := by
  refine ⟨rfl, hasDerivAt_pi.mpr fun i => ?_⟩
  exact hasDerivAt_id' _

omit [NormedSpace ℝ E] in
lemma thread_lim (x : E) :
    Tendsto (fun r => (thread r, x)) (𝓝 0) (𝓝 (0, x)) :=
  needle.tend.prodMk_nhds tendsto_const_nhds

variable {y : ℋ E} {f : ℋ (Pin → E → F)} {a b : ℋ (E → F)}

lemma Plot.base (h : Plot f y) : Smooth (f 0) y :=
  fun n k => (h n k).mono fun g => g.right

lemma Plot.tracks (h : Plot f y) : ∃ b : ℋ (E → F), Track f y (f 0) b := by
  refine ⟨fun v => fderiv ℝ (Function.uncurry f) (0, v) (1, 0), h, ?_⟩
  evt [h.diff_near] with g
  filter_upwards [along.eventually g] with v hv
  exact (needle.pair (.const v)).map hv

lemma static_plot (ha : Smooth a y) : Plot (fun _ => a) y :=
  fun n k => (ha n k).mono fun g => (contDiffAt_snd (p := ((0 : Pin), y))).thenPost g

namespace Track
variable (h : Track f y a b)
include h

lemma zero : Ev (f 0 =ᶠ[𝓝 y] a) :=
  h.jet.mono fun g => g.mono fun _ e => e.eq

lemma base : Smooth a y := h.plot.base.congr (h.zero.mono fun g => g.symm)

lemma change {g : ℋ (Pin → E → F)} (e : Ev (Function.uncurry g =ᶠ[𝓝 (0, y)] Function.uncurry f)) :
    Track g y a b where
  plot := h.plot.congr e
  jet := by
    evt [e, h.jet] with e t
    filter_upwards [along.eventually e.eventually_nhds, t] with v ev tv
    exact tv.cong (EventuallyEq.symm ((thread_lim v).eventually ev))

lemma follows {a' b' : ℋ (E → F)} (ea : Ev (a =ᶠ[𝓝 y] a')) (eb : Ev (b =ᶠ[𝓝 y] b')) :
    Track f y a' b' where
  plot := h.plot
  jet := by
    evt [h.jet, ea, eb] with g e r
    filter_upwards [g, e, r] with _ t e r
    rwa [← e, ← r]

lemma add {g : ℋ (Pin → E → F)} {a' b' : ℋ (E → F)} (hg : Track g y a' b') :
    Track (f + g) y (a + a') (b + b') :=
  ⟨h.plot.add hg.plot, (h.jet.and hg.jet).mono fun p => (p.1.and p.2).mono fun _ e => e.1.add e.2⟩

lemma sub {g : ℋ (Pin → E → F)} {a' b' : ℋ (E → F)} (hg : Track g y a' b') :
    Track (f - g) y (a - a') (b - b') :=
  ⟨fun n k => ((h.plot n k).and (hg.plot n k)).mono (fun p => p.1.sub p.2),
    (h.jet.and hg.jet).mono fun p => (p.1.and p.2).mono fun _ e => e.1.sub e.2⟩

lemma pair {g : ℋ (Pin → E → J)} {a' b' : ℋ (E → J)} (hg : Track g y a' b') :
    Track (fun p v => (f p v, g p v)) y (fun v => (a v, a' v)) (fun v => (b v, b' v)) :=
  ⟨h.plot.prod hg.plot, (h.jet.and hg.jet).mono fun p => (p.1.and p.2).mono fun _ e => e.1.pair e.2⟩

lemma unique {a' b' : ℋ (E → F)} (hg : Track f y a' b') : Ev (b =ᶠ[𝓝 y] b') :=
  (h.jet.and hg.jet).mono fun p => (p.1.and p.2).mono fun _ e => e.1.der.unique e.2.der

end Track

lemma static_test (ha : Smooth a y) : Track (fun _ => a) y a 0 :=
  ⟨static_plot ha, Ev.all (Eventually.of_forall fun _ => Source.Run.const _)⟩

lemma line_test (ha : Smooth a y) (hb : Smooth b y) :
    Track (fun p => a + p 0 • b) y a b where
  jet := Ev.all (Eventually.of_forall fun _ => Source.Run.line _ _)
  plot n k := by
    evt [static_plot ha n k, static_plot hb n k] with g h
    have q : CAt n (fun z : Pin × E => z.1 0) (0, y) := by unfold CAt; fun_prop
    exact g.add (q.smul h)

lemma path_change {f : Pin → E → F} {x : E} {a : E → F} {b : F} {v : ℝ → E} {w : E}
    (h : Source.Run 0 v x w)
    (hf : Source.Run 0 (fun r => f (thread r) x) (a x) b)
    (hd : DifferentiableAt ℝ (Function.uncurry f) (0, x))
    (e : f 0 =ᶠ[𝓝 x] a) :
    Source.Run 0 (fun r => f (thread r) (v r)) (a x) (b + fderiv ℝ a x w) := by
  have g := (needle.pair h).map hd
  have z := (needle.pair (.const x)).map hd
  have eq : fderiv ℝ a x w = fderiv ℝ (Function.uncurry f) (0, x) (0, w) := by
    rw [← e.fderiv_eq]
    exact fderiv_right hd _
  rw [hf.der.unique z.der, eq, ← map_add, ← e.self_of_nhds]
  simpa using! g

lemma Plot.after (hf : Plot f y) {g : ℋ (Pin → F → J)} {x : ℋ F}
    (hg : Plot g x) (e : Ev (f 0 y = x)) :
    Plot (fun p v => g p (f p v)) y := by
  intro n k
  evt [hf n k, hg n k, e] with f g e
  exact (contDiffAt_fst.prodMk f).thenPost_eq g (Prod.ext rfl e)

/-- Composition, varying the parameter in both functions. -/
lemma Track.after (hf : Track f y a b) {g : ℋ (Pin → F → J)} {w v : ℋ (F → J)}
    (hg : Track g (a y) w v) :
    Track (fun p => g p ∘ f p) y (w ∘ a) (fun x => v (a x) + fderiv ℝ w (a x) (b x)) where
  plot := hf.plot.after hg.plot (hf.zero.mono fun e => e.self_of_nhds)
  jet := by
    evt [hf.jet, hg.jet, hg.plot.diff_near, hg.zero, hf.base.continuous] with f g d e t
    filter_upwards [f, t.eventually g, t.eventually (along.eventually d),
      t.eventually e.eventually_nhds] with x f g d e
    exact path_change f g d e

section
open scoped EvRW
variable {ι : Type} [Axes E ι]

lemma axis_needle : axis (Pin × E) (.inl 0) = (1, 0) := by
  rw [axis_inl, axis_pi]; congr
  funext i
  fin_cases i
  simp

namespace Track

variable (h : Track f y a b)
include h

lemma needle_pd :
    Ev ((fun x => pd (.inl 0) (Function.uncurry f) (0, x)) =ᶠ[𝓝 y] b) := by
  evt [h.plot.diff_near, h.jet] with d e
  filter_upwards [along.eventually d, e] with x d e
  rw [pd_of _ d.hasFDerivAt, axis_needle]
  exact ((needle.pair (.const x)).map d).der.unique e.der

include ι in
lemma slope : Smooth b y := fun n k =>
  ((h.plot.pd (.inl 0) le_top n k).and h.needle_pd).mono fun g => g.1.right.congr g.2.symm

lemma pure (w : List ι) :
    Ev ((fun x => pds (w.map Sum.inr) (Function.uncurry f) (0, x)) =ᶠ[𝓝 y] pds w a) := by
  evt [h.plot.near w.length, h.zero] with d e
  filter_upwards [along.eventually d, pds_congr_ev w e] with x d e
  exact (pds_right w d).symm.trans e

lemma mixed (w : List ι) :
    Ev ((fun x => pds (.inl 0 :: w.map Sum.inr) (Function.uncurry f) (0, x))
      =ᶠ[𝓝 y] pds w b) := by
  have hm : List.Perm ((.inl 0 : Fin 1 ⊕ ι) :: w.map Sum.inr)
      (w.map Sum.inr ++ [.inl 0]) := by
    simpa using (List.perm_middle (l₂ := [])).symm
  evt [h.plot.near (w.length + 1), h.needle_pd] with d e
  filter_upwards [along.eventually d, pds_congr_ev w e] with x d e
  rw [pds_perm hm (by simpa using d), pds_append]
  exact (pds_right w (d.pd (.inl 0) (by simp))).symm.trans e

/-- Spatial derivatives preserve the plot, their jet is the
spatial derivative of the jet. -/
lemma word (w : List ι) : Track (fun p => pds w (f p)) y (pds w a) (pds w b) := by
  let g := (fun p x => pds (w.map Sum.inr) (Function.uncurry f) (p, x) : ℋ (Pin → E → F))
  have hp : Plot g y := h.plot.pds _ le_top
  obtain ⟨_, hg⟩ := hp.tracks
  -- Slope for g found via joint derivative, so we can commute it.
  apply (hg.follows (h.pure w) ((hg.needle_pd.and (h.mixed w)).mono
    (fun e => e.1.symm.trans e.2))).change
  evt [h.plot.near w.length] with d
  filter_upwards [d] with x hx using pds_right w hx

end Track

variable {G : Gauge} {s pc : ℋ ℝ} {cap : ℋ (ι → ℝ)}

/-- Mixed-jet symbol: spatial cost `cap` and additional cost
`pc` for the slope (no estimate of second parameter derivatives). -/
abbrev Blend (G : Gauge) (f : ℋ (Pin → E → F)) (y : ℋ E) (pc : ℋ ℝ) (cap : ℋ (ι → ℝ)) (s : ℋ ℝ) :=
  G.Sym ⊤ (Function.uncurry f) (0, y) (Sum.elim (fun _ => pc) cap) s Mask.simple.left

/-- Recover slope price from mixed-jet symbol estimates. -/
lemma Track.sway (h : Track f y a b) (hg : Blend G f y pc cap s) : G.Sym ⊤ b y cap (s * pc) where
  uc := h.slope
  bound w _ _ := by
    have hm : ((.inl 0 : Fin 1 ⊕ ι) :: w.map Sum.inr) ∈ Mask.simple.left := by
      rw [Mask.left, Mask.mem_via, Mask.mem_simple]
      simp [List.filterMap_map]
    evrw [← (h.mixed w).mono fun e => e.self_of_nhds]
    simpa [Function.comp_def, mul_assoc] using hg.bound _ le_top hm

private lemma choices {ι : Type} (w : List (Fin 1 ⊕ ι)) (hw : w ∈ Mask.simple.left) :
    w.filterMap Sum.getLeft? = [] ∨ w.filterMap Sum.getLeft? = [0] := by
  have e : (Sum.elim some (fun _ => none) : Fin 1 ⊕ ι → _) = Sum.getLeft? := by
    funext x; cases x <;> rfl
  rw [Mask.left, Mask.mem_via, Mask.mem_simple, e] at hw
  generalize w.filterMap Sum.getLeft? = l at *
  match l with
  | [] => exact .inl rfl
  | [a] => exact .inr (by rw [Subsingleton.elim a 0])
  | a::b::_ => exact (hw.notMem (by rw [Subsingleton.elim a b]; exact List.mem_cons_self)).elim

/-- The base value and slope estimates suffice for mixed jets. -/
lemma Track.blend (h : Track f y a b)
    (ha : G.Sym ⊤ a y cap s) (hb : G.Sym ⊤ b y cap (s * pc)) :
    Blend G f y pc cap s where
  uc := h.plot
  bound w _ hw := by
    let v := w.filterMap Sum.getRight?
    have e : w.Perm (_ ++ v.map Sum.inr) := perm_join w
    evrw [(h.plot w.length le_top).mono fun g => pds_perm e g]
    evrw [Ev.all ((e.map (Sum.elim (fun _ => pc) cap)).prod_eq)]
    rcases choices w hw with d | d <;>
      simp only [d, List.map_nil, List.map_cons, List.cons_append, List.nil_append]
    · evrw [(h.pure v).mono fun g => g.self_of_nhds]
      simpa [Function.comp_def] using ha.bound v le_top
    · evrw [(h.mixed v).mono fun g => g.self_of_nhds]
      simpa [Function.comp_def, mul_assoc] using hb.bound v le_top

/-- Reorganize price: a cheaper zero section allows a larger
relative cost for the slope. -/
lemma Blend.recost {t qc : ℋ ℝ} (hf : Blend G f y pc cap s)
    (ha : G.Sym ⊤ (f 0) y cap t) (hs : G.Dom (s * pc) (t * qc)) : Blend G f y qc cap t := by
  obtain ⟨_, g⟩ := Plot.tracks hf.uc
  exact g.blend ha ((g.sway hf).mono hs)

end

lemma Track.pi {α : Type} [Fintype α] {f : ℋ (Pin → E → α → F)} {a b : ℋ (E → α → F)}
    (h : ∀ i, Track (fun p v => f p v i) y (fun v => a v i) (fun v => b v i)) :
    Track f y a b := by
  refine ⟨UCAt.pi fun i => (h i).plot, ?_⟩
  have he : Ev (∀ i, ∀ᶠ x in 𝓝 y, Source.Run 0 (fun r => f (thread r) x i) (a x i) (b x i)) :=
    eventually_all.mpr fun i => (h i).jet
  evt [he] with g
  filter_upwards [eventually_all.mpr g] with x e
  exact ⟨funext fun i => (e i).eq, hasDerivAt_pi.mpr fun i => (e i).der⟩

lemma Track.coord {α : Type} [Fintype α] {f : ℋ (Pin → E → α → F)} {a b : ℋ (E → α → F)}
    (h : Track f y a b) (i : α) :
    Track (fun p v => f p v i) y (fun v => a v i) (fun v => b v i) :=
  ⟨h.plot.clm (.proj i), h.jet.mono fun g => g.mono fun _ e => e.eval i⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Loft
