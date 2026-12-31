module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Phys.Passage

/-!
# Viscous outputs, except for plots and final assembly

Reeling back through purification: curl estimates all the way
backwards, including weak moments. Even though we've changed impulse
several times, we can choose local histories and local analytic disks;
we needn't glue impulse bounds through gradient resets.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.RightDerivative
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
open Set
open scoped ContDiff FastVector FastVorticity

namespace VorticityPreparation.LayerGeneration.Phys

open Chamber LP Fall

variable {d : Rigging} {k : ℕ} {w : Tour d k}

namespace Tour

open Purify.Executive

/-- Each of the two analytic histories of potentials. Covers one
of the stages in the purification. -/
structure Reel (w : Tour d k) (t : ℝ) (I : Set ℝ)
    (m : Fam R3) (g : ℂ → VF ℂ) : Prop where
  mem : t ∈ I
  base (u : ℝ) : |u| ≤ 1 →
    Band true d.L I (tier k 269) (m u) (d.p.tierBudget 260700) ∧
    ∀ s ∈ I, curl (m u s) = w.pool.w u s
  disk (z) : z ∈ halo d.p → Band true d.L I (tier k 269) (g z) (d.p.tierBudget 260700)
  hol : Hol (halo d.p) I g
  trace (u : ℝ) : |u| ≤ 1 → Trace I (m u) (g u)
  impulse (z) : z ∈ halo d.p → ∀ x, ‖g z t x‖ ≤ d.p.E ^ (-18 : ℝ) / d.p.V

lemma Released.reel [KernelTheory] [Chamber.ViscousTheory] [Chamber.HolTheory] (h : w.Released)
    {t} (ht : t ∈ Icc start release) :
    ∃ I m g, Reel w t I m g := by
  rcases lt_or_ge t (split d.p) with l | l
  · have high (K : Type) [RCLike K] {z : K} (q : w.Harbor z) :
        (w.pre z).stack.total.Level d.L (Icc start (split d.p))
          (tier k 270 + 1) (d.p.tierBudget 260650) :=
      Stack.level (fun i => Harbor.cargo_level q.before i) (by payfund []) (by tierfee)
    obtain ⟨a, b, p⟩ := (w.pre_holo _ _).out Taper.isOpen_disk Taper.nonempty
      (fun _ hz => (h.disk hz).before)
    refine ⟨Icc start (split d.p), fun z => (w.pre z).stack.m, fun z => (w.pre z).stack.m,
      ⟨ht.1, l.le⟩, ?_,
      fun _ hz => (high _ (h.disk hz)).m.trim (by payfund []),
      fun _ hs x => ((a.m _ hs x).add (b.m _ hs x)).add (p.m _ hs x),
      ?_, fun _ hz => ((h.disk hz).first ⟨ht.1, l⟩).impulse⟩
    · intro u hu
      have c := h.chord hu
      exact ⟨(high _ c).m.trim (by payfund []),
        fun _ hs => ((high _ c).curl _ hs).trans ((c.old_w
          (hs.2.trans c.time.1)).trans (congrFun (w.pre u).w_eq _)).symm⟩
    · intro u hu
      obtain ⟨a, b, p⟩ := (w.pre_trace u _).eq (h.chord hu).before.toOpen
      exact (a.m.add b.m).add p.m
  · have sub := (h.chord (u := 0) (by norm_num)).clear.sub
    obtain ⟨a, b, p⟩ := h.holo
    refine ⟨Icc (split d.p) release, fun z => (w.post z).stack.m, fun z => (w.post z).stack.m,
      ⟨l, ht.2⟩, ?_,
      fun _ hz => (h.disk hz).total.m.trim (by payfund []),
      fun _ hs x => ((a.m _ hs x).add (b.m _ (sub hs) x)).add (p.m _ hs x),
      ?_, fun _ hz => ((h.disk hz).vault t ⟨l, ht.2⟩).impulse⟩
    · intro u hu
      have c := h.chord hu
      exact ⟨c.total.m.trim (by payfund []),
        fun _ hs => (c.total.curl _ hs).trans (c.tied_w hs.2).symm⟩
    · intro u hu
      obtain ⟨a, b, p⟩ := (h.chord hu).trace
      exact (a.m.add (fun _ hs => b.m _ (sub hs))).add p.m

variable {r b : ℝ}

lemma Reel.line {t I m g} (h : Reel w t I m g) (c : w.Cruise r b) :
    Line d.L (lensCourse d k r) I true m :=
  vect_line w (fun _ hu => (h.base _ ((hu.trans c.range).trans (by norm_num))).1.weaken
      (by payfund []))
    (fun _ hz => (h.disk _ (c.halo_sub hz)).weaken (by payfund []))
    (fun _ hs x => (h.hol _ hs x).mono c.halo_sub)
    (fun _ hu => (c.near _ hu).mono fun _ hy => h.trace _ hy.harbor.norm)

lemma Cruise.preface [KernelTheory] [Chamber.ViscousTheory] [Chamber.HolTheory] (c : w.Cruise r b) :
    Line d.L (lensCourse d k r) (Icc start release) true w.pool.w := by
  have disk := fun z hz => c.released.disk (z := z) (c.halo_sub hz)
  refine vect_line w ?_
    (fun z hz => (disk z hz).clear.fields.1.trim (by payfund []))
    ((w.holo_feed _ release).out cloud_open c.disk_nonempty
      (fun z hz => (disk z hz).clear.feed)).2.1 (fun _ hu =>
      (c.near _ hu).mono fun y hy _ ht => ?_)
  · intro u hu
    have i := (c.base hu).harbor
    exact (i.clear.fields.1.trim (by payfund [])).congr
      (fun _ ht => i.old_w ht.2)
  · rw [show w.pool.w y _ = _ from hy.harbor.old_w ht.2]
    exact ((w.match_feed y release).eq hy.harbor.clear.feed).2.1 _ ht

lemma alltime (w : Tour d k) :
    d.plan.I = Icc start release ∪ Icc release d.f :=
  (Icc_union_Icc_eq_Icc before w.ok.rf).symm

variable {u : ℝ}
variable [KernelTheory] [Chamber.ViscousTheory]

lemma Coast.cap (h : w.Coast u d.f) :
    ∀ t ∈ d.plan.I, ∀ x, ‖w.pool.w u t x‖ ≤ (d.p.tierBudget 120000)⁻¹ := by
  rw [w.alltime]
  rintro t (l | r) x
  · change ‖(w.sea u).w t x‖ ≤ _
    rw [h.harbor.old_w l.2]
    refine le_trans (b := Phys.tiny d.p) ?_ (by payfund [])
    rcases lt_or_ge t (split d.p) with lt | ge
    · exact (h.harbor.first ⟨l.1, lt⟩).tiny x
    · exact (h.harbor.vault _ ⟨ge, l.2⟩).tiny x
  · exact ((h.smooth t r).vort x).trans (by payfund [])

lemma Coast.kernel (h : w.Coast u d.f) {t} (ht : t ∈ d.plan.I) (x) :
    ‖biotSavart d.L (w.pool.w u t) x‖ ≤ 1 := by
  rw [biotSavart_eq_conv]
  have l := w.ok.length_pos
  refine (bsKernel_bound.norm_conv_le zero_lt_one l (.inl ⟨l, by linarith⟩)
    (fun _ _ => h.cap _ ht _)).trans ?_
  change chamberBSC * _ * _ ≤ _
  payfund [w.weight.bs, l, w.ok.lengthShort]

lemma Coast.uniform (h : w.Coast u d.f) :
    CxPer (↑k + 3) d.L (w.pool.w u) d.plan.I ∧
    VorticityEquation (fun _ => (w.feed u).ν) (w.pool.v u) 0 (w.pool.w u) d.plan.I := by
  have f : (w.feed u).Open .. := h.harbor.clear.feed
  have e : EqOn (w.pool.w u) (w.feed u).w (Icc start release) :=
    fun _ ht => h.harbor.old_w ht.2
  have c : CxPer (↑k + 3) d.L (w.pool.w u) d.plan.I :=
    ((f.regw.congr e).of_le (by tierfee)).join (h.regular.w.of_le (by tierfee))
  have v : VorticityEquation (fun _ => (w.feed u).ν)
    (w.pool.v u) 0 (w.pool.w u) (Icc start release) :=
    f.vorts.congr (fun _ _ => rfl) (fun t ht => by
      change (w.feed u).q t + biotSavart d.L (w.pool.w u t) = _
      rw [e ht]; rfl) (fun _ _ => rfl) e
  have r : VorticityEquation (fun _ => (w.feed u).ν) (w.pool.v u) 0 (w.pool.w u) (Icc release d.f) :=
    h.total.w
  exact ⟨c, HasDtR.join v r⟩

lemma Cruise.viscous [Chamber.HolTheory] [Stock d.p k ℂ] [Stock d.p k ℝ] [LP.TinyLaw d.p]
    (c : w.Cruise r d.f)
    (hr : 0.75 ≤ r) :
    w.pool.viscous.Good d.p d.plan k w.s where
  reg _ hu := (c.base (hu.trans hr)).uniform.1
  vort u hu := by
    change VorticityEquation _ (induced d.L (Pool.inc d w.s u) _) _ _ _
    rw [← w.q_real, ← w.ν_real]
    exact (c.base (hu.trans hr)).uniform.2
  initial u hu :=
    ((c.base (hu.trans hr)).harbor.old_w before).trans ((w.feed u).init.trans
      (congrArg curl (w.seed_real u)))
  ω_size := c.center.cap
  u_size _ ht := c.center.kernel ht
  joint u hu t ht x := by
    have s : Shot (lensCourse d k r) w.pool.w t univ := by
      rw [w.alltime] at ht
      exact ht.elim (c.preface.shot t) (c.book.w.shot t)
    exact ((s.joint _ rfl (hu.trans hr) x trivial).order
      (show k + 4 ≤ tier k 240 by tierfee)).weaken
      (show d.p.tierBudget 265500 ≤ _ by payfund [])

end Tour

/-!
## Early moments

Through Purify and during descent, use potential size and integrate
by parts. Only in Fast itself are the sharper spectator estimates needed.
-/

variable {t : ℝ}

lemma slowMoment {s σ r} {P : Pair} {B} (h : Reach d s σ r P B) (ht : t ∈ s.I)
    (ts : t ≤ d.s) (δ) :
    MomentSmall d.L (P.vortex δ t) (d.p.τ * d.R t ^ (-1.3 : ℝ)) := by
  have c : 1000 * d.L ^ 3 * d.R t ^ (-1.43 : ℝ) ≤ d.p.τ * d.R t ^ (-1.3 : ℝ) := by
    payfund [h.ok.r_at_s, h.ok.anti (h.times ht) ⟨h.ok.gs, h.ok.sf⟩ ts,
      h.ok.lengthShort, h.ok.length_pos]
  cases δ
  · rw [Pair.vortex, ← h.eqn.curl t ht]
    exact (MomentSmall.of_curl h.ok.length_pos ((h.pair.m.down 1).slice ht)
      (h.strong _ ht).m).mono c
  · rw [Pair.vortex, ← h.eqn.curl_g t ht]
    exact (MomentSmall.of_curl h.ok.length_pos ((h.gauge.down 1).slice ht)
      (h.strong _ ht).g).mono c

namespace Tour

variable [KernelTheory] [Chamber.ViscousTheory] [Chamber.HolTheory]

lemma Head.prior (h : Head w) (ht : t ∈ Icc start release) (δ) :
    MomentSmall d.L ((w.viewTan 0).total.vortex δ t) (d.p.V⁻¹ * d.p.T ^ (-20 : ℝ)) := by
  obtain ⟨I, m, g, q⟩ := h.cruise.released.reel ht
  have bound x : max ‖m 0 t x‖ ‖dParam m 0 t x‖ ≤
      d.p.D ^ (-1e-4 : ℝ) * (d.p.E ^ (-18 : ℝ) / d.p.V) :=
    have c : Fast.Mirror d (fun u => m u t x) (fun z => g z t x) :=
      ⟨q.hol _ q.mem x, fun _ hu => congrFun (q.trace _ hu _ q.mem) x⟩
    c.bound (by norm_num) (fun _ hz => q.impulse _ hz x)
  have l := q.line h.cruise
  have hu : (lensCourse d k 0.86).bend 0 :=
    ⟨by change |(0 : ℝ)| < 0.86; norm_num, by change |(0 : ℝ)| ≤ 0.86; norm_num, fun _ => rfl⟩
  have e (u : ℝ) (hu : (lensCourse d k 0.86).hits u) :=
    (q.base _ (le_trans (show |u| ≤ 0.86 from hu) (by norm_num))).2
  have k1 : 1 ≤ (lensCourse d k 0.86).k := by unfold lensCourse; tierfee
  cases δ
  · change MomentSmall _ (w.pool.w 0 t) _
    rw [← e _ hu.hits _ q.mem]
    exact (MomentSmall.of_curl w.ok.length_pos (((l.band _ hu.hits).down 1 k1).slice q.mem)
      (fun x => (max_le_iff.mp (bound x)).1)).mono (by payfund [w.ok.lengthShort, w.ok.length_pos])
  · change MomentSmall _ (dParam w.pool.w 0 t) _
    rw [← l.vary hu .curl k1 e q.mem]
    exact (MomentSmall.of_curl w.ok.length_pos (((l.tangent hu).down 1 k1).slice q.mem)
      (fun x => (max_le_iff.mp (bound x)).2)).mono (by payfund [w.ok.lengthShort, w.ok.length_pos])

lemma Full.moments [Fare d.p] (h : Full w) (δ) :
    EarlyMoments d.p d.plan ((w.viewTan 0).total.vortex δ) := by
  constructor
  · intro t ht
    rcases le_total t release with p | p
    · exact h.prior ⟨ht.1, p⟩ δ
    · have f := (h.fast 0 (by norm_num)).atTime ⟨p, ht.2⟩
      exact f.moment f.agree δ
  · intro t ht
    rcases le_total t d.b with p | p
    · exact slowMoment (h.early 0 (by norm_num)).run ⟨ht.1, p⟩ ht.2 δ
    · obtain ⟨_, r⟩ := h.replay 0 (by norm_num)
      exact slowMoment r.run ⟨p, ht.2.trans w.ok.sf⟩ ht.2 δ

end Tour

/-!
## Outputs on the physical gauge

Including the smoothed jets for the single cutoff, at the far end.
-/

variable {s : Segment}

section Tools
variable {K : Type} [RCLike K] {z : K} {n : ℕ}

lemma Tour.slab (w : Tour d k) (hg : s.Good)
    (len : (d.p.tierBudget 120000)⁻¹ ≤ s.b - s.a) (hs : s.I ⊆ d.plan.I)
    (hz : ‖z‖ ≤ 1) {f} (held : Held d.p (n + 8) d.L s f 1)
    (eqn : VorticityEquation (fun _ => (w.feed z).ν) (induced d.L (w.feed z).q f) 0 f s.I)
    (hi : n + 8 ≤ high k := by tierfee) :
    Slab d.p n d.L s (fun _ => (w.feed z).ν) (induced d.L (w.feed z).q f)
      (w.feed z).q f :=
  have a := ((w.draft hz).mono hs).wind (by payfund []) w.weight isCompact_Icc
  have b := a.1.down (n + 8) hi
  ⟨hg, len, ⟨(w.ok.arena s).lo, w.ok.length⟩,
    ⟨b.reg, a.2, fun _ ht => (b.bc ht).trans (by payfund [])⟩,
    fun _ _ => continuousWithinAt_const, fun _ _ => w.wet hz, fun _ _ => rfl, held, eqn⟩

lemma Band.held {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : TierBudgets} {L : ℝ} {f : LP.Field E} {A M}
    (h : Band true L s.I n f A) (le : A ≤ p.tierBudget 299000)
    (low : ∀ t ∈ s.I, ∀ x, ‖f t x‖ ≤ M)
    (hi : k ≤ n := by tierfee) :
    Held p k L s f M :=
  ⟨(h.down k).cont, fun _ ht => ((h.down k).bc ht).trans le, low⟩

end Tools

variable {u : ℝ} {B : LP.Field ℝ}

namespace Exposure

variable {x : Exposure d k}

lemma Replay.global {b} (h : Replay x b B) (ht : t ∈ (late d b).I) (y) :
    (x.pack B).active t y (d.p.tierBudget 175030) (d.R t) := by
  rcases le_total d.s t with g | m
  · exact ((h.gates _ ht).deep g).active y
  apply (((h.gates _ ht).middle m).active y).up <;>
    payfund [h.ok.r_slow (h.times ht)]

/-- Terminal jets at viscous length scale. -/
def endJet (d : Rigging) (k : ℕ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : LP.Field E) :=
  JetBoundOn (tier k 4) 1 d.p.V⁻¹ (f d.f) univ (d.p.tierBudget 176000)

variable [KernelTheory] [Chamber.ViscousTheory] [Chamber.HolTheory]
  [Fare d.p] [Stock d.p k ℝ] [Stock d.p k ℂ]

lemma Replay.terminal [SmoothingLaw d.p (tier k 4)]
    (h : Replay x d.f B) (day : x.Day d.f) :
    endJet d k x.total.m ∧ endJet d k x.total.w ∧ endJet d k B ∧ endJet d k (x.total.g B) := by
  let s := late d d.f
  have len : (d.p.tierBudget 120000)⁻¹ ≤ s.b - s.a :=
    le_trans (by payfund []) (h.ok.timing.late.trans (sub_le_sub_right h.ok.sf _))
  have i : s.I ⊆ Icc release d.f := Icc_subset_Icc_left h.ok.rb
  have j : s.I ⊆ d.plan.I := i.trans (Icc_subset_Icc_left before)
  have r t (ht : t ∈ s.I) := h.ok.r_slow (h.times ht)
  have b := day.combined.1.mono i
  have slab : Slab d.p (tier k 4) d.L s (fun _ => x.r.ν) x.r.v _ x.total.w :=
    x.w.slab h.runway.good len j day.coast.harbor.norm (b.w.held (by payfund []) (fun t ht y =>
      (h.global ht y).w.trans (by payfund [r t ht]))) h.eqn.w
  obtain ⟨a, e, draft⟩ := day.current
  have e' : EqOn x.r.v' (induced d.L a (fun t => curl (x.total.g B t))) s.I := by
    intro t ht
    rw [e (i ht)]
    funext y; simp [induced, h.eqn.curl_g t ht]
  have w := ((draft.mono j).band le_rfl).down (tier k 4 + 8)
  obtain ⟨v, m, g, z⟩ := SmoothingLaw.terminal slab
    ⟨w.reg, (draft.mono j).div, fun _ ht => (w.bc ht).trans (by pay [])⟩
    (fun _ _ => continuousWithinAt_const) (fun _ _ => day.wet'.trans (by payfund []))
    (b.m.held (by payfund []) (fun t ht y => (h.global ht y).m.trans (by payfund [r t ht])))
    ((b.g h.gauge_high (by tierfee)).held (by payfund [h.ok.length_pos, h.ok.lengthShort])
      (fun t ht y => (h.global ht y).g.trans (by payfund [r t ht])))
    (h.gauge_high.held (by payfund []) (fun t ht y => (h.global ht y).B.trans (by payfund [r t ht])))
    e' h.eqn.m h.eqn.impulse h.eqn.scalar
  have l : d.p.tierBudget 130000 ≤ d.p.tierBudget 176000 := by payfund []
  exact ⟨m.weaken l, v.weaken l, z.weaken l, g.weaken l⟩

end Exposure

namespace Tour
open Exposure

lemma Head.light (h : Head w) :
    w.pool.Light (head d.p k) d.L d.R (Icc d.g d.b) :=
  Pool.light (s := prelude d d.b) fun u hu => ⟨true, _, fun _ => rfl, (h.early u hu).run⟩

lemma Full.light (h : Full w) :
    w.pool.Light (complete d.p k) d.L d.R (Icc d.b d.f) :=
  Pool.light (s := late d d.f) fun u hu => (h.replay u hu).elim fun _ g =>
    ⟨true, _, fun _ => rfl, g.run⟩

variable [KernelTheory] [Chamber.ViscousTheory] [Chamber.HolTheory]
  [Fare d.p] [Stock d.p k ℝ] [Stock d.p k ℂ]

lemma Full.ends [SmoothingLaw d.p (tier k 4)] (h : Full w)
    (ht : t ∈ d.plan.deep) (hu : (complete d.p k).turns u) :
    ∃ b, w.pool.Ends d k u t b := by
  obtain ⟨B, r⟩ := h.replay u hu.1
  have time : t ∈ Icc d.b d.f := ⟨r.ok.b_s.trans ht.1, ht.2⟩
  have g := (r.gates t time).deep ht.1
  have p := r.ok.r_deep ht
  refine ⟨_, Stage.spool r.stage time, ?_, ?_, ?_⟩
  · intro y
    refine asPrices ?_
    apply (g.active y).up <;> payfund [p]
  · intro y hy
    refine asPrices ?_
    apply (g.exterior y hy).up <;> payfund [p]
  · rintro rfl
    obtain ⟨a, b, c, e⟩ := r.terminal (h.day hu.1)
    exact ⟨a, b, c, e⟩

end Tour

end VorticityPreparation.LayerGeneration.Phys

end

end OAI.MathematicalPhysics.NavierStokes
