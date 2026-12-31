module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Correct.Packet
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBoundary
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcNorm2
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcReprice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Sym.CalcSymCompare
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEPeriodLimits
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondUniform
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeffAPI

/-!
# Analysis of a normalized correction pair

Price the secant equation in symbols on the sites of each slice.
Use a small drift (rather than full symbol) for through-top
forcing; use the low prefetch only on unswitched linearization.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
set_option synthInstance.maxSize 512
open scoped Accelerate

namespace Correct
open scoped Dominance
open Wave ER Cyl Filter Set MeasureTheory
open scoped Topology

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ### Symbols settled at a particular limit -/

structure Rest (n : ℕ) (u : ℋ (X 4 → E)) (x : ℋ (X 4)) (c : ℋ ℝ) (a : E)
    (m : Mask (Fin 4) := ⊤) : Prop where
  sym : Sym n u x c 1 m
  cv : Cv (u x) a

variable {n : ℕ} {x : ℋ (X 4)} {c : ℋ ℝ} {m : Mask (Fin 4)}

namespace Rest

variable {u v : ℋ (X 4 → E)} {a : E} {f : E → F}
variable (hu : Rest n u x c a m)
include hu

lemma pair {v : ℋ (X 4 → F)} {b : F} (hv : Rest n v x c b m) :
    Rest n (fun y => (u y, v y)) x c (a, b) m :=
  ⟨hu.sym.prodMk hv.sym, hu.cv.prodMk_nhds hv.cv⟩

lemma bump {r : ℋ ℝ} (he : Sym n (v-u) x c r m) (hr : Cv r 0) :
    Rest n v x c a m := by
  rw [cv_zero_iff] at hr
  have h' : ordinary.Dom (v x - u x) r := he.val
  have h : Cv (v x - u x) 0 := by rw [cv_zero_iff]; dominance only [h', hr]
  have := (he.mono (by dominance only [hr])).add hu.sym
  exact ⟨by simpa using! this, by simpa using h.add hu.cv⟩

variable [FiniteDimensional ℝ E]

lemma post (hf : CAt ⊤ f a) : Rest n (fun y => f (u y)) x c (f a) m := by
  exact ⟨hu.sym.smooth (S := {y | CAt n f y}) (fun _ => id)
      (hu.cv.safe (CAt.ev_nat (hf.lower le_top))),
    hu.cv.post hf.continuousAt⟩

variable [CompleteSpace F]

lemma diff (hf : CAt ⊤ f a) (hv : Rest n v x c a m)
    {r : ℋ ℝ} (he : Sym n (u-v) x c r m) :
    Sym n (fun y => f (u y) - f (v y)) x c r m := by
  obtain ⟨s, hs, ho, ha⟩ := mem_nhds_iff.mp (CAt.ev_nat (n := n+1) (hf.lower le_top))
  exact Gauge.Sym.compare_smooth he hu.sym hv.sym ho (fun _ h => hs h)
    (hu.cv.safe (ho.mem_nhds ha)) (hv.cv.safe (ho.mem_nhds ha))

end Rest

/- since moving from cost one. -/

lemma slow_sym {u : ℋ (X 4 → E)} (h : Drift n u x 1 1)
    (hc : ordinary.Dom (1 : ℋ ℝ) c) {r : ℋ ℝ} (hr : ordinary.Dom (1 : ℋ ℝ) (r*c)) :
    Drift n u x c r :=
  h.reprice (fun _ => hc) fun _ => by simpa

namespace Rig

variable {b : Rig} {S : Scale}

/-! ### Packets resting at a temporal limit -/

namespace Packet

variable {z : Packet} {f g : ℋ TenF}

structure Stable (b : Rig) (n : ℕ) (f : ℋ TenF) (x : ℋ (X 4)) (c : ℋ ℝ) (z : Packet)
    (m : Mask (Fin 4) := ⊤) : Prop where
  temp : Temp (z.2 none)
  packet : Rest n (b.Q f) x c z m

namespace Stable

variable (hf : Stable b n f x c z m) (hg : Stable b n g x c z m)
include hf

lemma move {c' : ℋ ℝ} (h : ordinary.Dom c c') : Stable b n f x c' z m :=
  ⟨hf.temp, hf.packet.sym.cost_iso h, hf.packet.cv⟩

lemma jet : Sym n (J f) x c 1 m := hf.packet.sym.snd

lemma field : Rest n f x c (z.2 none) m :=
  ⟨sym_J_none hf.jet, hf.packet.cv.post (f := fun p => p.2 none) (by fun_prop)⟩

lemma bump {r : ℋ ℝ} (he : Sym n (b.Q g - b.Q f) x c r m) (hr : Cv r 0) :
    Stable b n g x c z m := ⟨hf.temp, hf.packet.bump he hr⟩

lemma sym_X : Sym n (Xop ∘ f) x c 1 m :=
  (hf.field.post (Xop_reg hf.temp)).sym

lemma wp : Sym n (ER.wp ∘ f) x c 1 m :=
  (hf.field.post (wp_cAt hf.temp)).sym

lemma temporal : Ev (Temp (f x)) := hf.field.cv (temp_open.mem_nhds hf.temp)

include hg

lemma chord : Ev (∀ᶠ y in 𝓝 x, Chord (f y) (g y)) := by
  have he := hf.field.pair hg.field
  evt [he.sym.uc.continuous, he.cv (eventually_eventually_nhds.mpr (chord_near hf.temp))]
    with hc ht
  exact hc ht

lemma sym_DX : Sym n (DX f g) x c 1 m :=
  ((hf.field.pair hg.field).post (sec_reg (Xop_reg hf.temp))).sym

lemma sym_DY : Sym n (b.DY f g) x c 1 m :=
  ((hf.packet.pair hg.packet).post (sec_reg (Yop_reg hf.temp))).sym

variable {p : ℋ TenF} {r : ℋ ℝ}

lemma diff_DX (hp : Stable b n p x c z m)
    (h₁ : Sym n (f-p) x c r m) (h₂ : Sym n (g-p) x c r m) :
    Sym n (DX f g - DX p p) x c r m :=
  (hf.field.pair hg.field).diff (sec_reg (Xop_reg hf.temp))
    (hp.field.pair hp.field) (h₁.prodMk h₂)

lemma diff_DY (hp : Stable b n p x c z m)
    (h₁ : Sym n (b.Q f-b.Q p) x c r m) (h₂ : Sym n (b.Q g-b.Q p) x c r m) :
    Sym n (b.DY f g - b.DY p p) x c r m :=
  (hf.packet.pair hg.packet).diff (sec_reg (Yop_reg hf.temp))
    (hp.packet.pair hp.packet) (h₁.prodMk h₂)

lemma diff_wp (h : Sym n (b.Q f-b.Q g) x c r m) :
    Sym n (ER.wp ∘ f - ER.wp ∘ g) x c r m :=
  hf.field.diff (wp_cAt hf.temp) hg.field (h.snd.apply none)

omit hf hg in
def pdView (i : Fin 4) (z : Packet) : WP :=
  fderiv ℝ ER.wp (z.2 none) (z.2 (some i))

omit hg in
lemma pdView_reg (i : Fin 4) : CAt ⊤ (pdView i) z :=
  (((wp_cAt hf.temp).fderiv_right (WithTop.coe_le_coe.mpr le_top)).comp z
    (f := fun p => p.2 none) (by fun_prop)).clm_apply (by fun_prop)

omit hg in
lemma pdView_eq (hn : 1 ≤ n) (i : Fin 4) :
    Ev (pd i (ER.wp ∘ f) =ᶠ[𝓝 x] pdView i ∘ b.Q f) := by
  evt [hf.field.sym.uc.ev_one (by exact_mod_cast hn), hf.temporal] with hf ht
  filter_upwards [hf.eventually (by simp), hf.continuousAt (temp_open.mem_nhds ht)] with y hy ht
  have hg := fderiv_comp y ((wp_cAt ht).differentiableAt (by simp)) (hy.differentiableAt (by simp))
  have he := congrFun (J_some f i) y
  simp only [Function.comp_apply, pdView, Q, he]
  rw [pd, hg]
  rfl

lemma diff_pwp (hn : 1 ≤ n) (h : Sym n (b.Q f-b.Q g) x c r m) (i : Fin 4) :
    Sym n (pd i (ER.wp ∘ f) - pd i (ER.wp ∘ g)) x c r m := by
  refine (hf.packet.diff (hf.pdView_reg i) hg.packet h).congr ?_
  evt [hf.pdView_eq hn i, hg.pdView_eq hn i] with hf hg
  exact hf.sub hg

end Stable
end Packet

open Packet

/-! ### Symbol costs of the fixed background and the trial -/

lemma Packet.Stable.lower {z : Packet} {f : ℋ TenF} {l : ℕ}
    (h : Stable b n f x c z m) (hl : l ≤ n) : Stable b l f x c z m :=
  ⟨h.temp, h.packet.sym.lower (by exact_mod_cast hl), h.packet.cv⟩

lemma Packet.Stable.hess {z : Packet} {f : ℋ TenF}
    (h : Stable b (n+1) f x c z) : Sym n (Hess f) x c c := by
  simpa only [one_mul] using! sym_Hess h.jet le_rfl

lemma Sound.limit (hb : b.Sound) (hx : Ev (x ∈ b.bufferSet)) :
    ∃ z, Stable b (b.q+1) b.g x 1 z := by
  have hp : Periodic (b.Q b.g) b.L := by
    have h : slide (X.cons b.L 0) b.g = b.g := funext hb.cycle.periodic_g
    exact fun x => Prod.ext (hb.data_periodic x)
      (congrFun ((J_slide ..).symm.trans (congrArg J h)) x)
  have hh : COn (b.q+1) (b.Q b.g) b.bufferSet := fun _ hx =>
    ((hb.data_reg _ _ hx).lower (by norm_cast0; omega)).prodMk
      (cAt_J ((hb.reg _ hx).lower (by norm_cast0; omega)))
  obtain ⟨y, hy, h⟩ := (PeriodCompact.tube hb.cycle.period _).jet_limit (Ev.all hp)
    (fun _ _ _ hy => CvJet.fixed (hh _ hy)) hx
  exact ⟨_, hb.temporal y hy.1, h.sym, h.val⟩

lemma Sound.ref_sym (hb : b.Sound) (hx : Ev (x ∈ b.bufferSet)) (hn : n ≤ b.q) :
    Sym n b.ref x 1 1 :=
  hb.ref_periodic.sym_tube hb.cycle.period
    (fun _ h => (hb.ref_reg _ h).lower (by norm_cast0; omega)) hx

variable {a p : ℋ TenF} {D ε δ : ℋ ℝ}

namespace Jump

variable {f g : ℋ TenF} {r : ℋ ℝ} (h : b.Jump c r f g)
include h

lemma reg (hf : Ev (COn 1 f b.bufferSet)) : Ev (COn 1 g b.bufferSet) := by
  refine Ev.forall_iff.mpr fun y => Ev.imp_iff.mpr fun hy => ?_
  evt [hf, hy, ((h y hy).apply none).uc.ev_one (by norm_cast0; omega)] with hf hy hh
  change CAt 1 (g-f) y at hh
  simpa using! hh.add (hf y hy)

lemma gap (hb : b.Sound) (hc : ordinary.Dom (1 : ℋ ℝ) c)
    (hf : Ev (COn 1 f b.bufferSet)) (hx : Ev (x ∈ b.bufferSet)) :
    Sym (b.q+1) (b.Q g - b.Q f) x c r := by
  have he : b.box univ ⊆ b.bufferSet := fun _ => hb.buffer_of
  have hg := h.reg hf
  have hr : Ev (ContinuousOn (g-f) (b.box univ)) := by
    evt [hg, hf]; exact (hg.continuousOn.sub hf.continuousOn).mono he
  have hd : Sym (b.q+1) (b.response (g-f)) x c r :=
    (hb.response_bound hr (fun _ hy =>
      ((h _ (hy.mono fun h => he h)).apply none).val) x _).cost_iso hc
  refine (hd.prodMk (h x hx)).congr ?_
  evt [hf, hg, hx]
  exact hb.Q_sub (Or.inl rfl) trivial (hf.continuousOn.mono he)
    (hg.continuousOn.mono he) (hf _ hx) (hg _ hx)

end Jump

lemma Sound.lite (hb : b.Sound) : Ev (COn 1 b.g b.bufferSet) :=
  Ev.all (hb.reg.lower (by norm_cast0; omega))

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Sym.triangle {u v w : ℋ (X 4 → E)} {s : ℋ ℝ}
    (h : Sym n (u-v) x c s m) (g : Sym n (v-w) x c s m) : Sym n (u-w) x c s m := by
  simpa using! h.add g

variable {g u : ℋ TenF}

public section

/-- Local input to torus cutoff, on through buffer. -/
structure Aligned (b : Rig) (S : Scale) (g : ℋ TenF) (x : ℋ (X 4)) : Prop where
  sym : Sym 6 (b.vary g) x S.val 1
  common : ∃ v, Temp v ∧ Cv (b.g x) v ∧ Cv (g x) v
  wp : ¬ S.Lo 0 (ER.wp (g x) - ER.wp (b.g x))
  jac : ¬ S.Lo 0 (fderiv ℝ (ER.wp ∘ g) x - fderiv ℝ (ER.wp ∘ b.g) x)

lemma Aligned.temp (h : Aligned b S g x) : Ev (Temp (g x)) := by
  obtain ⟨_, ht, _, hv⟩ := h.common
  exact hv (temp_open.mem_nhds ht)

end

lemma Aligned.same (h : Aligned b S a x) (he : Ev (g =ᶠ[𝓝 x] a)) : Aligned b S g x := by
  refine ⟨h.sym.congr (he.mono fun he => he.mono fun y hy => by simp [vary, hy]), ?_,
    fun hl => h.wp (hl.congr ?_), fun hl => h.jac (hl.congr ?_)⟩
  · obtain ⟨_, ht, hv, ha⟩ := h.common
    exact ⟨_, ht, hv, ha.congr_ev (he.mono fun he => he.eq_of_nhds.symm)⟩
  · exact he.mono fun he => by rw [he.eq_of_nhds]
  · exact he.mono fun he => by rw [(he.fun_comp ER.wp).fderiv_eq]

lemma small_cv (h : ¬ S.Lo 0 δ) : Cv δ 0 := by rw [cv_zero_iff]; dominance only [h]

lemma Sound.aligned (hb : b.Sound) (hx : Ev (x ∈ b.bufferSet))
    (hs : ¬ S.Lo 0 δ) (hq : Sym 6 (b.Q g - b.Q b.g) x S.val δ) : Aligned b S g x := by
  have hn := hb.high
  obtain ⟨_, hz⟩ := hb.limit hx
  have hf := (hz.move S.one_dom).lower (l := 6) (by omega)
  have hg := hf.bump hq (small_cv hs)
  have hi := ((hb.ref_sym hx (n := 6) (by omega)).cost_iso S.one_dom).snd
  refine ⟨hg.wp.prodMk hi, ⟨_, hf.temp, hf.field.cv, hg.field.cv⟩, ?_, ?_⟩
  · have hd : ordinary.Dom (ER.wp (g x) - ER.wp (b.g x)) δ := (hg.diff_wp hf hq).val
    dominance only [hd, hs]
  · have hd : ordinary.Dom (fderiv ℝ (ER.wp ∘ g) x - fderiv ℝ (ER.wp ∘ b.g) x) δ :=
      .of_columns fun i => (hg.diff_pwp hf (by decide) hq i).val
    dominance only [hd, hs]

namespace Ready

variable (h : b.Ready S a D ε δ p) (hb : b.Sound) (hx : Ev (x ∈ b.bufferSet))
include h hb hx

lemma pivot : Sym (b.q+1) (b.Q p - b.Q b.g) x (S.val ^ (0.2 : ℝ)) δ :=
  h.slow.gap hb (by dominance only) hb.lite hx

lemma trial : Sym (b.q+1) (b.Q a - b.Q p) x S.val (S.val ^ (-1.8 : ℝ)) :=
  h.fast.gap hb S.one_dom (h.slow.reg hb.lite) hx

public lemma gap : Sym (b.q+1) (b.Q a - b.Q b.g) x S.val δ :=
  ((h.trial hb hx).mono (by dominance only [h.floor])).triangle
    ((h.pivot hb hx).cost_iso (by dominance only))

public lemma aligned : Aligned b S a x :=
  hb.aligned hx h.small ((h.gap hb hx).lower (by have := hb.high; norm_cast0; omega))

end Ready

/-! ### The board

One order `n` at one site `e`. A secant step from `f` to `g`, with
normalized increment `u`. Behind it is another step (or just the
trial), summarized by a *slip* to one extra order. This will be
used to charge the Hessian of `f`. Also keep:

* The update of the equation-input packet.
* The budget for residual, which is conditional: one must check
  regularity of the residual at the site (not its price!), and
  segment hyperbolicity nearby, to call it in.
* Bounds on `u` paid by spatial slice energy.

Here `c` is derivative cost. It may be S, but may also be larger
(this is essential to handle products at top order). `e.m` is
basic symbol size from slice energy; `height` the improved size
given a derivative to spare. `r` is a rate tending to zero even
times retarded loss `D`.
-/

variable {t : ℋ ℝ}

structure Slip (e : Site b.disk S t) (n : ℕ) (c : ℋ ℝ) (p g : ℋ TenF)
    (m : Mask (Fin 4) := ⊤) : Prop where
  q : Sym n (b.Q g - b.Q p) e.pt c (S.val ^ (-1.8 : ℝ) * e.m) m
  field : Sym n (g-p) e.pt c (S.val ^ (-1.2 : ℝ)) m

structure Board (e : Site b.disk S t) (n : ℕ) (c D : ℋ ℝ) (p g u : ℋ TenF) where
  hb : b.Sound
  δ : ℋ ℝ
  f : ℋ TenF
  M : ℋ ℝ
  r : ℋ ℝ
  z : Packet
  pos : 1 ≤ n
  max : n ≤ b.q
  dom : ordinary.Dom S.val c
  foundation : Stable b (n+1) b.g e.pt 1 z
  small : ¬ S.Lo 0 δ
  floor : Ev (S.val ^ (-0.15 : ℝ) ≤ δ)
  gap : Sym (n+1) (b.Q p - b.Q b.g) e.pt (S.val ^ (0.2 : ℝ)) δ
  rate : Ev (S.val ^ (-0.2 : ℝ) ≤ r)
  small_r : Cv r 0
  gain : Cv (D*r) 0
  size : ordinary.Dom M (S.val ^ (-2 : ℝ))
  behind : Slip e (n+1) S.val p f
  update : Ev (b.Q g - b.Q f =ᶠ[𝓝 e.pt] M • b.qjet u)
  law : Ev (∀ᶠ y in 𝓝 e.pt, Chord (f y) (g y)) →
    UCAt n (wave g u - b.Action f g u) e.pt →
    Sym n (wave g u - b.Action f g u) e.pt c (r * e.m)
  reg : UCAt (n+2) u e.pt
  seed : Sym n (J u) e.pt c e.m (TimeMask.mask 0)
  val : ordinary.Dom (u e.pt) e.height
  response : Sym n (b.response u) e.pt 1 1

variable {e : Site b.disk S t}

lemma Sound.buf (h : b.Sound) : Ev (e.pt ∈ b.bufferSet) :=
  e.mem.mono fun hx => le_trans (tube_mem_cons.mpr hx) h.width.le

namespace Board

variable (B : Board e n c D p g u)
include B

lemma buf : Ev (e.pt ∈ b.bufferSet) := B.hb.buf

lemma one : ordinary.Dom (1 : ℋ ℝ) c := S.one_dom.trans B.dom

lemma cv : Cv B.δ 0 := small_cv B.small

lemma reference : Stable b n b.g e.pt 1 B.z :=
  B.foundation.lower n.le_succ

lemma boost : ordinary.Dom (S.val ^ (0.2 : ℝ)) c := by dominance only [B.dom]

lemma pgap : Sym n (b.Q p - b.Q b.g) e.pt c B.δ :=
  (B.gap.cost_iso B.boost).lower (by norm_cast0; omega)

lemma pivot_full : Stable b (n+1) p e.pt (S.val ^ (0.2 : ℝ)) B.z :=
  (B.foundation.move (by dominance only)).bump B.gap B.cv

lemma pivot : Stable b n p e.pt c B.z :=
  (B.pivot_full.lower n.le_succ).move B.boost

lemma fee : ordinary.Dom (S.val ^ (-1.8 : ℝ) * e.m) B.δ := by
  dominance only [e.prices, B.floor]

lemma settle {g : ℋ TenF} (s : Slip e n c p g m) : Stable b n g e.pt c B.z m := by
  have hp := B.pivot
  exact Stable.bump ⟨hp.temp, hp.packet.sym.mask le_top, hp.packet.cv⟩
    (s.q.mono B.fee) B.cv

lemma fslip : Slip e n c p B.f m where
  q := ((B.behind.q.mask le_top).lower (by norm_cast0; omega)).cost_iso B.dom
  field := ((B.behind.field.mask le_top).lower (by norm_cast0; omega)).cost_iso B.dom

lemma preg : Ev (CAt 2 p e.pt) :=
  B.pivot_full.field.sym.uc 2 (by have := B.pos; norm_cast0; omega)

lemma Hess_p : Sym n (Hess p) e.pt c (S.val ^ (0.2 : ℝ)) :=
  B.pivot_full.hess.cost_iso B.boost

lemma Hess_f : Sym n (Hess B.f - Hess p) e.pt c (S.val ^ (-0.8 : ℝ) * e.m) := by
  have hr : Ev (∀ᶠ y in 𝓝 e.pt, CAt 2 B.f y ∧ CAt 2 p y) := by
    have hn := B.pos
    evt [B.behind.field.uc 2 (by norm_cast0; omega), B.preg] with hf hp
    exact (CAt.ev_nat (by simpa using! hf.add hp : CAt 2 B.f e.pt)).and (CAt.ev_nat hp)
  have hj : Sym (n+1) (J (B.f-p)) e.pt S.val (S.val ^ (-1.8 : ℝ) * e.m) :=
    B.behind.q.snd.congr (hr.mono fun h => h.mono fun _ ⟨hf, hp⟩ =>
      J_sub (hf.lower (by decide)) (hp.lower (by decide)))
  refine (((sym_Hess hj le_rfl).cost_iso B.dom).mono (by dominance only)).congr ?_
  exact hr.mono fun h => h.mono fun _ ⟨hf, hp⟩ => (Hess_sub hf hp).symm

/-! ### The calculation with some time derivatives already paid -/

section

variable (hj : Sym n (J u) e.pt c e.m m)
include hj

lemma packet : Sym n (b.qjet u) e.pt c e.m m :=
  (((B.response.cost_iso B.one).mono
    (by dominance only [e.prices])).mask le_top).prodMk hj

lemma slow : Drift n u e.pt c (e.m / S.val) m :=
  drift_J hj (by dominance only [B.dom])

lemma short : Sym n u e.pt c e.height m :=
  ((B.slow hj).mono (by dominance only [e.prices])).sym B.val

lemma gstep : Slip e n c p g m where
  q := by
    refine Gauge.Sym.triangle ?_ B.fslip.q
    exact (((Gauge.Sym.const B.size).smul (B.packet hj)).mono
      (by dominance only)).congr B.update
  field := by
    refine Gauge.Sym.triangle ?_ B.fslip.field
    refine (((Gauge.Sym.const B.size).smul (B.short hj)).mono
      (by dominance only [e.prices])).congr ?_
    exact B.update.mono fun h => h.mono fun _ he => congrArg (fun p => p.2 none) he

lemma stable : Stable b n g e.pt c B.z m := B.settle (B.gstep hj)

omit hj in
lemma base : Stable b n p e.pt c B.z m :=
  ⟨B.pivot.temp, B.pivot.packet.sym.mask le_top, B.pivot.packet.cv⟩

lemma action {H : ℋ ℝ} (h : Sym n (Hess p) e.pt c H)
    (hh : ordinary.Dom (1 : ℋ ℝ) H) :
    Sym n (b.Action p p u) e.pt c (e.m*H) m :=
  ((((B.base.sym_DX B.base).eval (sym_J_none hj)).eval (h.mask le_top)).mono
    (by dominance only)).add
    (((B.base.sym_DY B.base).eval (B.packet hj)).mono (by dominance only [hh]))

lemma action_coarse : Sym n (b.Action p p u) e.pt c (e.m*c) m :=
  B.action hj (B.Hess_p.mono (by dominance only [B.dom])) B.one

/-- The action differs little from the linear action at the pivot.
For the difference of Hessians we can spend smallness localized
to the site (budget proportional to `e.m`): we use `short` here. -/
lemma linearize :
    Sym n (b.Action B.f g u - b.Action p p u) e.pt c (B.r * e.m) m := by
  have hf := B.settle (B.fslip (m := m))
  have sg := B.gstep hj
  have hg := B.settle sg
  have hy := (hf.diff_DY hg B.base B.fslip.q sg.q).eval (B.packet hj)
  have hx := ((hf.diff_DX hg B.base B.fslip.field sg.field).eval
    (B.short hj)).eval (B.Hess_p.mask le_top)
  have he := ((hf.sym_DX hg).eval (B.short hj)).eval (B.Hess_f.mask le_top)
  refine (((hx.mono (by dominance only [e.prices, B.rate])).add
    (he.mono (by dominance only [e.prices, B.rate]))).add
      (hy.mono (by dominance only [e.prices, B.rate]))).congr ?_
  exact Ev.all (Eventually.of_forall (fun _ => by simp [Action]; abel))

/-- Key estimate: we can use the linear action at the pivot,
while keeping the non-perturbative wave part at `g`. -/
lemma model : Sym n (wave g u - b.Action p p u) e.pt c (B.r * e.m) m := by
  have hl := B.linearize hj
  have hg := B.stable hj
  refine Gauge.Sym.triangle ((B.law ((B.settle B.fslip).chord hg) ?_).mask le_top) hl
  have ha : UCAt n (b.Action B.f g u) e.pt := by
    simpa using! hl.uc.add (B.action_coarse hj).uc
  exact UCAt.of_ev (by
    evt [B.reg.ev_nat, hg.sym_X.uc.ev_nat, ha.ev_nat] with hu hx ha
    exact ((hu.pds _ (by simp)).sub (hx.clm_apply (cAt_Hess hu))).sub ha)

end

lemma reg2 : Ev (CAt 2 u e.pt) := B.reg 2 (by norm_cast0; omega)

/-- Fill in all time derivatives via solved-form wave identity. -/
lemma full : Sym n (J u) e.pt c e.m := by
  refine clocks_continue B.seed B.reg2 B.one (fun hn j hj => ?_)
  have hs := ((B.model hj).mono (by
    dominance only [cv_zero_iff.mp B.small_r, B.one])).add (B.action_coarse hj)
  have hl : ((n-1 : ℕ):ℕ∞) ≤ n := by norm_cast0; omega
  have hx := sym_Hess hj (l := n-1) (by omega) (fun i _ hw => clocks_space hw i)
  simpa only [Pi.sub_apply, wave, Function.comp_apply, sub_add_cancel] using!
    (hs.lower hl).add ((((B.stable hj).sym_X.lower hl).eval hx).mono (by dominance only))

lemma endStable : Stable b n g e.pt c B.z := B.stable B.full

lemma endGap : Sym n (b.Q g - b.Q b.g) e.pt c B.δ :=
  ((B.gstep B.full).q.mono B.fee).triangle B.pgap

/-! ### Top order

We now prove smallness of the clocks-complete *drift* required for
the lifted HF argument. This is where we use a cheaper derivative
cost for the pivot.
-/

lemma drift_X {f : ℋ TenF} (hf : Stable b (n+1) f e.pt (S.val ^ (0.2 : ℝ)) B.z) :
    Drift n (fun y => DX f f y (u y) (Hess f y)) e.pt c (B.δ * e.m) := by
  have hn := hf.lower n.le_succ
  have hx := hn.sym_DX hn
  have hh := hf.hess
  have hs := (hx.eval (Gauge.Sym.const B.val)).eval hh
  have ht := ((hx.cost_iso B.boost).eval (B.slow B.full).center).eval
    (hh.cost_iso B.boost)
  refine ((ht.drift.mono (by dominance only [B.floor])).add
    (hs.drift.reprice (fun _ => B.boost) (fun _ => ?_))).congr ?_
  · dominance only [B.dom, B.floor, e.prices]
  · exact Ev.all (Eventually.of_forall fun _ => by simp)

lemma drift_action : Drift n (b.Action p p u - b.Action b.g b.g u) e.pt c (B.δ * e.m) := by
  have hx := B.drift_X B.pivot_full
  have hy := B.drift_X (B.foundation.move (by dominance only))
  have h := B.pivot.diff_DY B.pivot (B.reference.move B.one) B.pgap B.pgap
  refine ((hx.sub hy).add (h.eval (B.packet B.full)).drift).congr ?_
  exact Ev.all (Eventually.of_forall (fun _ => by simp [Action, add_sub_add_comm]))

lemma drift_response :
    Drift n (fun y => b.DY b.g b.g y (b.response u y, 0)) e.pt c (B.δ * e.m) := by
  have hs := (B.reference.sym_DY B.reference).eval
    (B.response.prodMk (Gauge.Sym.zero (F := Option (Fin 4) → V)))
  simp only [one_mul] at hs
  exact slow_sym hs.drift B.one (by dominance only [B.dom, B.floor, e.prices])

lemma wp_partial (i : Fin 4) :
    Drift n (pd i (LinearEq.wp (b.vary g))) e.pt c B.δ := by
  have hd := B.endStable.diff_pwp (B.reference.move B.one) B.pos B.endGap i
  have hp := (B.reference.packet.post (B.reference.pdView_reg i)).sym
  have hs := slow_sym (hp.congr (B.reference.pdView_eq B.pos i)).drift B.one
    (r := B.δ) (by dominance only [B.dom, B.floor])
  simpa using! hd.drift.add hs

lemma armed : Armed n (b.vary g) u e.pt c e.m (B.δ+B.r) := by
  have hp : ordinary.Dom B.δ (B.δ+B.r) := by dominance only [B.floor, B.rate]
  refine ⟨B.reg, B.endStable.wp.uc, B.full, slow_sym (B.hb.ref_sym B.buf B.max).snd.drift B.one
    (by dominance only [B.dom, B.floor, hp]), fun i => (B.wp_partial _).mono hp, ?_⟩
  refine (((B.drift_action.add B.drift_response).mono (by dominance only [hp])).add
    ((B.model B.full).drift.mono (by dominance only [B.floor, B.rate]))).congr ?_
  evt [B.reg2, e.mem] with hu hx
  have he : rad e.pt < b.buffer :=
    lt_of_le_of_lt (tube_mem_cons.mpr hx) B.hb.width
  filter_upwards [CAt.ev_nat hu, continuous_rad.continuousAt (Iic_mem_nhds he)] with y hu hy
  rw [B.hb.err_vary hu hy]
  simp only [Pi.sub_apply]
  abel

end Board

/-! ### Low prefetch -/

namespace Board
variable (B : Board e n S.val D p g u)
include B

lemma prefetch :
    Sym (n-1) (wave p u - b.Action p p u) e.pt S.val (B.r * e.m) := by
  have hn := B.pos
  have hl : ((n-1 : ℕ):ℕ∞) ≤ n := by norm_cast0; omega
  have hx := B.endStable.field.diff (Xop_reg B.pivot.temp) B.pivot.field
    (B.gstep B.full).field
  refine Gauge.Sym.triangle ?_ ((B.model B.full).lower hl)
  refine (((hx.lower hl).eval (sym_Hess B.full (by omega))).mono
    (by dominance only [B.rate])).congr ?_
  exact Ev.all (Eventually.of_forall fun _ => by simp [wave])

lemma low : LowInput b S D p u e.pt e.w := by
  refine ⟨(B.full.lower (by exact_mod_cast B.pos)).mono (by dominance only [e.prices]),
    B.preg.and B.pivot.temporal, B.pivot.sym_X.lower (by simp),
    (B.pivot.sym_DY B.pivot).val, ?_⟩
  have hh : ordinary.Dom (b.law.linF p u e.pt) (B.r * e.m) := by
    refine B.prefetch.val.congr ?_
    evt [B.preg, B.pivot.temporal, B.reg2] with hr ht hu
    exact (B.hb.linF_eq hr hu ht).symm
  rw [cv_zero_iff]
  dominance only [hh, cv_zero_iff.mp B.gain, e.prices]

lemma core (he : @p = fun _ => b.g) :
    Sym (n-1) (wave b.g u) e.pt S.val e.m := by
  subst p
  have ha := B.action B.full (B.foundation.hess.cost_iso B.one) .refl
  simp only [mul_one] at ha
  simpa using! (B.prefetch.mono (by dominance only [cv_zero_iff.mp B.small_r])).add
    (ha.lower (by norm_cast0; omega))

end Board

end Rig

/-! ### Running the calculation -/

namespace Rig

public section

/-- Normalized correction from the trial. -/
structure Single (b : Rig) (k : ℕ) (s ε : ℝ) (I : Set ℝ) (a g u : TenF) : Prop where
  run : b.UnitRun k s I u
  update : g = a + ε • u
  exact_sol : ∀ y ∈ b.box I, b.law.F g y = 0

/-- Second normalized move (if M = 0, solution of the linearization). -/
structure Next (b : Rig) (k : ℕ) (s ε : ℝ) (I : Set ℝ) (a f g u : TenF) (M : ℝ) : Prop where
  room : k + 3 ≤ b.q
  past : ∃ v, b.Single (k+3) s ε I a f v
  run : b.UnitRun k s I u
  update : g = f + M • u
  size : 0 ≤ M ∧ M ≤ 2*ε
  equation :
    (M ≠ 0 ∧ ∀ y ∈ b.box I, b.law.F g y = 0) ∨
    (M = 0 ∧ ∀ y ∈ b.box I, b.law.linF f u y = 0)

@[expose] def Attempt (b : Rig) (k : ℕ) (s ε : ℝ) (I : Set ℝ) (a g u : TenF) :=
  b.Single k s ε I a g u ∨ ∃ f M, b.Next k s ε I a f g u M

end

variable {b : Rig} {k : ℕ}

section
variable {s ε : ℝ} {I : Set ℝ} {a f g u : TenF} {M : ℝ}

lemma UnitRun.clear (h : b.UnitRun k s I u) : b.Clear 2 I u :=
  fun _ hx => (h.reg _ hx.1).lower (by norm_cast0; omega)

public lemma Attempt.run (h : b.Attempt k s ε I a g u) : b.UnitRun k s I u := by
  rcases h with h | ⟨_, _, h⟩ <;> exact h.run

lemma Single.same (h : b.Single k s ε I a g u) {y : X 4} (hy : X.tail y ∉ b.disk) :
    g y = a y := by simp [h.update, h.run.supp _ hy]

lemma Attempt.same (h : b.Attempt k s ε I a g u) {y : X 4} (hy : X.tail y ∉ b.disk) :
    g y = a y := by
  rcases h with h | ⟨_, _, h⟩
  · exact h.same hy
  · obtain ⟨_, hv⟩ := h.past
    simp [h.update, h.run.supp _ hy, hv.same hy]

/-- Error source, extended by zero. -/
def source (b : Rig) (ε : ℝ) (a : TenF) : TenF :=
  (Cyl.tube b.R).indicator ((-ε⁻¹) • b.law.F a)

def LawOn (b : Rig) (I : Set ℝ) (f g u R : TenF) :=
  ∀ y ∈ b.box I, Chord (f y) (g y) → wave g u y - b.Action f g u y = R y

lemma Single.law (h : b.Single k s ε I a g u) (hb : b.Sound) (hi : Span I)
    (ha : b.Clear 2 I a) (he : ε ≠ 0) : b.LawOn I a g u (b.source ε a) := by
  intro y hy ht
  have hx := hb.F_sub hi hy ha h.run.clear h.update ht
  rw [h.exact_sol y hy, zero_sub] at hx
  have hr := congrArg (ε⁻¹ • ·) hx
  rw [inv_smul_smul₀ he, smul_neg] at hr
  rw [source, indicator_of_mem (show y ∈ Cyl.tube b.R from hy.2), Pi.smul_apply, neg_smul]
  exact hr.symm

lemma Next.clear (h : b.Next k s ε I a f g u M) (ha : b.Clear 2 I a) : b.Clear 2 I f := by
  obtain ⟨v, hv⟩ := h.past
  rw [hv.update]
  exact fun _ hx => (ha _ hx).add ((hv.run.clear _ hx).const_smul ε)

lemma Next.law (h : b.Next k s ε I a f g u M) (hb : b.Sound) (hi : Span I)
    (hf : b.Clear 2 I f) : b.LawOn I f g u 0 := by
  intro y hy ht
  rcases h.equation with ⟨hm, he⟩ | ⟨rfl, he⟩
  · have hx := hb.F_sub hi hy hf h.run.clear h.update ht
    obtain ⟨_, hv⟩ := h.past
    rw [he y hy, hv.exact_sol y hy, sub_self] at hx
    exact (smul_eq_zero.mp hx.symm).resolve_left hm
  · specialize he y hy
    rw [hb.linF_eq (hf _ hy) (h.run.clear _ hy) ht.left] at he
    rw [h.update, zero_smul, add_zero]; exact he

end

variable {S : Scale} {t ε D δ : ℋ ℝ} {I : ℋ (Set ℝ)} {a f g u p : ℋ TenF}

lemma Ready.temporal (h : b.Ready S a D ε δ p) (hb : b.Sound) :
    Ev (∀ y ∈ b.bufferSet, Temp (a y)) :=
  Ev.forall_iff.mpr fun _ => Ev.imp_iff.mpr fun hx => (h.aligned hb hx).temp

lemma Ready.F_clear (h : b.Ready S a D ε δ p) (hb : b.Sound) :
    Ev (COn b.q ((-ε⁻¹) • b.law.F a) (Cyl.tube b.R)) := by
  evt [h.smooth, h.temporal hb] with ha ht
  intro x hx
  have hx := hb.buffer_of (I := univ) (x := x) ⟨trivial, hx⟩
  exact (hb.F_reg (n := b.q) (by norm_cast0; omega) hx ((ha _ hx).lower (by norm_cast0; omega))
    (ht _ hx)).const_smul (-ε⁻¹)

lemma Ready.collared (h : b.Ready S a D ε δ p) (hb : b.Sound) :
    Ev (COn b.q (b.source ε a) univ ∧ Supported b.disk (b.source ε a)) := by
  evt [h.F_clear hb, h.collar] with ha hc
  refine ⟨?_, fun x hx => indicator_of_notMem (show x ∉ Cyl.tube b.R from hx) _⟩
  intro x _
  rcases lt_or_ge (rad x) b.R with hx | hx
  · refine (ha x hx.le).congr_of_eventuallyEq ?_
    filter_upwards [continuous_rad.continuousAt (Iic_mem_nhds hx)] with _ hy
    exact indicator_of_mem hy _
  · obtain ⟨r, hr, hc⟩ := hc
    refine (CAt.const (0 : V)).congr_of_eventuallyEq ?_
    filter_upwards [continuous_rad.continuousAt
      (Ici_mem_nhds ((hr.trans hb.room).trans_le hx))] with y hy
    by_cases hm : y ∈ Cyl.tube b.R
    · simp [source, hm, hc _ hm hy]
    · exact indicator_of_notMem hm _

lemma Ready.supply (h : b.Ready S a D ε δ p) (hb : b.Sound) (t : ℋ ℝ) :
    ∃ r : ℋ ℝ, Ev (0 < r) ∧ Cv (D*r) 0 ∧
      ∀ᶠ e in sites b.disk S t, ∀ {n : ℕ} {c : ℋ ℝ}, e.Buys b.q n c →
        Sym n (b.source ε a) e.pt c (r*e.m) := by
  have hn := hb.high
  apply allocate_small hb.shape (by omega)
    (h.loss.mono fun h => lt_of_lt_of_le zero_lt_one h.1) (h.collared hb)
  intro w hw
  refine Cv.congr_ev (h.resid w hw t) ?_
  evt [h.tiny, h.F_clear hb, h.collared hb] with he hf hc
  have heq : norm2 b.vol (slice (pds w (b.source ε a)) t) =
      norm2 b.vol (slice (pds w ((-ε⁻¹) • b.law.F a)) t) := by
    apply norm2_congr_ae
    filter_upwards [ae_restrict_mem hb.shape.compact.measurableSet] with y hy
    have hy : X.cons t y ∈ Cyl.tube b.R := tube_mem_cons.mpr hy
    refine pds_eq_boundary (tube_thick hb.cycle.radius.1 hy) ?_ w
      ((hc.1 _ trivial).lower (by exact_mod_cast hw))
      ((hf _ hy).lower (by exact_mod_cast hw))
    filter_upwards [self_mem_nhdsWithin] with _ hx using indicator_of_mem hx _
  rw [show volume.restrict b.disk = b.vol from rfl, heq]
  simp only [pds_const_real_smul, slice_smul, norm2_smul, norm_neg, norm_inv,
    Real.norm_of_nonneg he.1.le]
  ring

/-- Solve one-order site analysis with local existential data. -/
def Account (D : ℋ ℝ) (p : ℋ TenF) (k : ℕ) (g u : ℋ TenF) (e : Site b.disk S t) :=
  ∀ {n : ℕ} {c : ℋ ℝ}, 1 ≤ n → e.Buys k n c → Nonempty (Board e n c D p g u)

public structure Lab (b : Rig) (S : Scale) (a : ℋ TenF) (D ε δ : ℋ ℝ)
    (p : ℋ TenF) (k : ℕ) (I : ℋ (Set ℝ)) : Prop where
  sound : b.Sound
  ready : b.Ready S a D ε δ p
  span : Ev (Span I)
  min : 18 ≤ k
  max : k ≤ b.q

namespace Lab

variable (h : Lab b S a D ε δ p k I)
include h

lemma clear : Ev (b.Clear 2 I a) :=
  h.ready.smooth.mono fun ha _ hx =>
    (ha _ (h.sound.buffer_of hx)).lower (by norm_cast0; omega)

lemma charge (ht : Ev (t ∈ I)) (hu : Ev (b.UnitRun k S.val I u))
    {R : ℋ TenF} {M r : ℋ ℝ} (hf : Ev (b.Clear 2 I f))
    (hu' : Ev (g = f + M • u)) (hm : Ev (0 ≤ M ∧ M ≤ 2*ε))
    (he : Ev (b.LawOn I f g u R)) (hr' : Cv (D*r) 0)
    (hi : ∀ᶠ e in sites b.disk S t, ∀ {n : ℕ} {c : ℋ ℝ}, e.Buys k n c →
      Slip e (n+1) S.val p f ∧ Sym n R e.pt c (r*e.m)) :
    ∀ᶠ e in sites b.disk S t, Account D p k g u e := by
  have hk := h.min
  have hs := allocate_energy h.sound.shape (by omega)
    (ht.mp (hu.mono (fun hu ht => hu.atSlice ht)))
    (ht.mp (hu.mono (fun hu ht => hu.energy _ ht)))
  let rate : ℋ ℝ := S.val ^ (-0.2 : ℝ) + |r|
  obtain ⟨hl, hl'⟩ := Ev.and_iff.mp h.ready.loss
  have sm : Cv rate 0 := by
    rw [cv_zero_iff] at hr' ⊢
    dominance +zeta only [hl, hr']
  have gain : Cv (D*rate) 0 := by
    rw [cv_zero_iff] at hr' ⊢
    dominance +zeta only [hl, hl', hr']
  filter_upwards [hs, hi] with e hseed hi n c hn hc
  obtain ⟨hi, hR⟩ := hi hc
  have hx : Ev (e.pt ∈ b.box I) := by simpa [box, Robust.span, Site.pt] using ht.and e.mem
  have hl := hc.le.trans h.max
  obtain ⟨z, hz⟩ := h.sound.limit (hx.mono h.sound.buffer_of)
  have hrsp := h.sound.response_sym h.span (hx.mono (fun hx => hx.1))
    (hu.mono fun hu => hu.bounded h.sound) n
  refine ⟨{
    hb := h.sound
    δ := δ
    f := f
    M := M
    r := rate
    z := z
    pos := hn
    max := hl
    dom := hc.base
    foundation := hz.lower (by omega)
    small := h.ready.small
    floor := h.ready.floor
    gap := (h.ready.pivot h.sound h.sound.buf).lower (by norm_cast0; omega)
    rate := Ev.all (le_add_of_nonneg_right (abs_nonneg _))
    small_r := sm
    gain := gain
    size := ?_
    behind := hi
    update := ?_
    law := ?_
    reg := .of_ev ?_
    seed := hseed.sym hc
    val := hseed.val
    response := hrsp
  }⟩
  · obtain ⟨h1, h2⟩ := Ev.and_iff.mp hm
    obtain ⟨h3, h4⟩ := Ev.and_iff.mp h.ready.tiny
    dominance only [h1, h2, h3, h4]
  · evt [h.span, hx, hf, hu, hu'] with hi hx hf hu he
    exact h.sound.Q_affine hi hx (hf.lower (by decide)) (hu.clear.lower (by decide)) he
  · intro hc hr
    refine (hR.mono (by dominance +zeta only)).via_thick hr (u := b.box I) ?_ ?_
    · evt [h.span, hx] with hi hx
      exact h.sound.dense hi hx
    · evt [hc, he]
      exact hc.mono fun y ht hy => (he y hy ht).symm
  · evt [hu, hx]
    exact (hu.reg _ hx.1).lower (by exact_mod_cast Nat.add_le_add_right hc.le 2)

lemma single (ht : Ev (t ∈ I)) (hu : Ev (b.Single k S.val ε I a g u)) :
    ∀ᶠ e in sites b.disk S t, Account D p k g u e := by
  obtain ⟨r, _, hc, hs⟩ := h.ready.supply h.sound t
  have he := (Ev.and_iff.mp h.ready.tiny).1
  refine h.charge ht (hu.mono (·.run)) h.clear (hu.mono (·.update))
    (he.mono fun h => ⟨h.le, by linarith only [h]⟩) (R := b.source ε a) ?_ hc ?_
  · evt [hu, h.span, h.clear, he] with hu hi ha he
    exact hu.law h.sound hi ha he.ne'
  · filter_upwards [hs] with e hs n c hc
    have hx : Ev (e.pt ∈ b.bufferSet) := h.sound.buf
    have ha := (h.ready.trial h.sound hx).lower
      (l := n+1) (by exact_mod_cast Nat.add_le_add_right (hc.le.trans h.max) 1)
    exact ⟨⟨ha.mono (by dominance only [e.prices]), (ha.snd.apply none).mono (by dominance only)⟩,
      hs (hc.more h.max)⟩

lemma account (hu : Ev (b.Attempt k S.val ε I a g u)) (ht : Ev (t ∈ I)) :
    ∀ᶠ e in sites b.disk S t, Account D p k g u e := by
  rcases Ev.or_iff.mp hu with hu | hu
  · exact h.single ht hu
  obtain ⟨f, hf⟩ := Ev.exists_iff.mp hu
  obtain ⟨M, hM⟩ := Ev.exists_iff.mp hf
  obtain ⟨v, hv⟩ := Ev.exists_iff.mp (hM.mono (·.past))
  have hreg := h.clear.mp (hM.mono (·.clear))
  have hp : Lab b S a D ε δ p (k+3) I :=
    ⟨h.sound, h.ready, h.span, h.min.trans (by omega), (hM.mono (·.room)).exists.choose_spec⟩
  refine h.charge ht (hM.mono (·.run)) hreg (hM.mono (·.update))
    (hM.mono (·.size)) (R := 0) ?_ (r := 0) (by simp) ?_
  · evt [hM, h.span, hreg] with hM hi hf
    exact hM.law h.sound hi hf
  · filter_upwards [hp.single ht hv] with e he n c hc
    have hl := hc.le
    obtain ⟨B⟩ := he (n := n+1) (by omega) (e.low (by omega))
    exact ⟨B.gstep B.full, .zero⟩

variable (hu : Ev (b.Attempt k S.val ε I a g u))
include hu

public lemma aligned (x : ℋ (X 4)) (ht : Ev (x 0 ∈ I)) (hx : Ev (x ∈ b.bufferSet)) :
    Aligned b S g x := by
  by_cases hz : Ev (X.tail x ∈ b.disk)
  · obtain ⟨w, hw, he⟩ := at_site (h.account hu ht) hz
    have hk := h.min
    obtain ⟨B⟩ := he (n := 6) (by decide) (Site.low _ (by omega))
    have hq := B.hb.aligned B.buf B.small B.endGap
    simpa [Site.pt] using hq
  · apply (h.ready.aligned h.sound hx).same
    evt [hu, Ev.not_iff.mpr hz] with hu hz
    have hh : ContinuousAt X.tail x := by fun_prop
    filter_upwards [hh ((ball_compact _).isClosed.isOpen_compl.mem_nhds hz)] with y hy
    exact hu.same hy

public lemma forcing (d : ℕ) (hd : 1 ≤ d) (hk : d ≤ k) (ht : Ev (t ∈ I)) :
    Cv (billEq b.disk (b.vary g) u d t / S.val^d) 0 := by
  refine lifted_small h.sound.shape h.sound.ne ?_ _ hd hk
  filter_upwards [h.account hu ht] with e he c hc
  obtain ⟨B⟩ := he (by omega) hc
  exact ⟨_, by simpa using B.cv.add B.small_r, B.armed⟩

public lemma bounds {l : ℕ} (hl : 1 ≤ l) (hk : l + 2 ≤ k) (ht : Ev (t ∈ I)) :
    ∀ᶠ e in sites b.disk S t,
      Sym l (J u) e.pt S.val e.m ∧
      Sym l u e.pt S.val e.height ∧
      (@p = (fun _ => b.g) → Sym (l-1) (wave b.g u) e.pt S.val e.m) := by
  filter_upwards [h.account hu ht] with e he
  obtain ⟨B⟩ := he hl (e.low hk)
  exact ⟨B.full, B.short B.full, B.core⟩

end Lab

public lemma Lab.low {T : ℋ ℝ} (h : Lab b S a D ε δ p k (Icc 0 T))
    (hu : Ev (b.Attempt k S.val ε (Icc 0 T) a g u)) (ht : Ev (0 < T))
    (hs : Ev (ydata u 0 = 0 ∨ S.val ≤ T)) :
    Cv (bill u T []) 0 := by
  obtain ⟨h₁, h₂⟩ := Ev.and_iff.mp h.ready.loss
  refine retarded_low h.sound ht h.min (hu.mono (·.run)) hs
    (h₁.mono fun h => zero_lt_one.trans_le h) ?_ h.ready.retarded ?_
  · rw [cv_zero_iff]
    dominance only [h₁, h₂]
  · intro t ht
    filter_upwards [h.account hu ht] with e he
    have hk := h.min
    obtain ⟨B⟩ := he le_rfl (e.low (by omega))
    exact B.low

/-! ### Also for Carve: comparison in a bare collar

Given a disturbance of the reference paid in first jet,
compare its residual to the fixed principal wave applied
to that disturbance. -/

public lemma Sound.X_sym {x : ℋ (X 4)} (hb : b.Sound) (hx : Ev (x ∈ b.bufferSet)) :
    Sym b.q (Xop ∘ b.g) x 1 1 := by
  obtain ⟨_, h⟩ := hb.limit hx
  exact (h.lower (Nat.le_succ _)).sym_X

public lemma Sound.compare_wave {y : ℋ (X 4)} {r : ℋ ℝ} (hb : b.Sound)
    (hc : ordinary.Dom (r*S.val) (1 : ℋ ℝ))
    (hy : Ev (1 < rad y ∧ rad y < b.R))
    (hu : Sym (b.q+1) (J (u-b.g)) y S.val r) :
    Sym b.q (wave b.g (u-b.g) - b.law.F u) y S.val r := by
  have hy' : Ev (y ∈ b.bufferSet) := hy.mono fun h => (h.2.trans hb.width).le
  obtain ⟨z, hz⟩ := hb.limit hy'
  have ht := hz.temp
  have hg0 := hz.lower (Nat.le_succ _)
  have hg := hg0.move S.one_dom
  have hq := hb.high
  have hu' := hu.lower (show (b.q:ℕ∞) ≤ _ by norm_cast0; omega)
  have hv := sym_J_none hu'
  have h2 : Ev (CAt 2 u y ∧ CAt 2 b.g y) := by
    evt [hv.uc 2 (by norm_cast0; omega), hy'] with hv hy
    have hc := (hb.reg y hy).lower (show (2:ℕ∞) ≤ _ by norm_cast0; omega)
    exact ⟨by simpa using! hv.add hc, hc⟩
  have hdq : Sym b.q (b.Q u - b.Q b.g) y S.val r := by
    refine (Gauge.Sym.zero.prodMk hu').congr ?_
    evt [hy, h2] with hy hr
    filter_upwards [continuous_rad.continuousAt.eventually (lt_mem_nhds hy.1),
      CAt.ev_nat (n := 2) hr.1, CAt.ev_nat (n := 2) hr.2] with x hx hu hg
    rw [J_sub (hu.lower (by decide)) (hg.lower (by decide))]
    refine Prod.ext ?_ rfl
    simp [Rig.Q, hb.data_outer hx]
  have hf := hg.bump hdq (by rw [cv_zero_iff]; dominance only [hc])
  have hX := hf.field.diff (Xop_reg ht) hg.field hv
  have hY := hf.packet.diff (Yop_reg ht) hg.packet hdq
  have hh := ((sym_Hess hu le_rfl).mono hc).add
    (hz.hess.cost_iso S.one_dom)
  refine (((hX.eval hh).mono (by dominance)).add hY).congr ?_
  evt [hy, h2, hf.temporal] with hy hr ht
  filter_upwards [hr.1.continuousAt.eventually (temp_open.mem_nhds ht),
    continuous_rad.continuousAt.eventually (gt_mem_nhds hy.2),
    CAt.ev_nat (n := 2) hr.1, CAt.ev_nat (n := 2) hr.2] with x ht hx hu hg
  have he : b.law.F b.g x = 0 := hb.cycle.solves x hx.le
  rw [F_eq hg (hb.cycle.temporal x hx.le)] at he
  unfold wave at he
  simp only [Pi.sub_apply]
  rw [F_eq hu ht, wave, wave,
    show pds [0, 0] (u-b.g) x = _ from pds_sub [0, 0] hu hg, Hess_sub hu hg,
    sub_add_cancel, sub_apply, map_sub]
  rw [sub_eq_zero, sub_eq_iff_eq_add] at he
  rw [he]; abel

end Rig

end Correct

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
