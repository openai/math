module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabSeamUpper
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabSeamVenue
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.TransitionAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabRegAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.SeamLaw
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Waves.LiftSeating

/-!
# Window and protected-set estimates for the two-pulse model

We use a deliberately low diagnostic order (`Panel.M`), where the
small jets from the comparison argument are more than adequate.
This lets us handle the ordinary and tagged fields quite uniformly.
By pointwise smooth decoding on jets of cubes we pass from solution
to metric variables.

* Throughout the observation window, all required coefficients are
  polynomial; given comparison we obtain a tiny discrepancy there.
* On the protected set the models are quiet (exactly so in the
  window); the wave-model coefficients cost zero there in jets even
  when not quiet in the sense of germs on a neighborhood (the issue
  is at red). So after comparison we have quiet for the actual play
  (tiny jets), enough to cut/paste.
* We also need partial transfer before comparison to test whether a
  mixed coefficient is accounting for DAG detuning.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Waves.Seat

set_option autoImplicit false

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

section
open scoped Ultra.Grow

open Set Filter Ultra Stab Cal Wedge Packet Bichar
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise Weyl.Fast

sb_fix_matrix

open EAlg.Reduced

abbrev Raw := V 4 → EAlg.Ten ℝ

section
variable {A : Type} [AddCommGroup A] [Module ℝ A]
  [UIdx] (e l r f : A)

lemma root_blend : vertex ∅ (blend e l r f) = e := by
  simp [vertex, blend, mark]

lemma left_blend : coef {0} (blend e l r f) = l := by
  simp [coef_eq, cdif_singleton, vertex, blend, mark, inv_smul_smul₀ step_pos.ne']

lemma right_blend : coef {1} (blend e l r f) = r := by
  simp [coef_eq, cdif_singleton, vertex, blend, mark, inv_smul_smul₀ step_pos.ne']

lemma mixed_blend : coef two (blend e l r f) = f := by
  rw [two, coef_insert (by simp), coef_singleton]
  simp [delta, cshift, vertex, blend, mark]
  rw [← smul_sub, show _ - (e + step • r) - step • l = (step * step) • f by abel,
    mul_smul, inv_smul_smul₀ step_pos.ne', inv_smul_smul₀ step_pos.ne']

end

lemma cases_two {s : Finset ℕ} (h : s ⊆ two) (ne : s.Nonempty) :
    s = {0} ∨ s = {1} ∨ s = two := by
  have m : s ∈ ({∅, {0}, {1}, two} : Finset (Finset ℕ)) := by
    rw [show {∅, {0}, {1}, two} = two.powerset by decide]
    exact Finset.mem_powerset.mpr h
  simpa [ne.ne_empty] using m

lemma cd_decode : ContDiff ℝ ∞ decode :=
  contDiff_iff_contDiffAt.mpr fun _ => decode_cd contDiffAt_id

lemma cd_fd : ContDiff ℝ ∞ (fderiv ℝ decode) :=
  cd_decode.fderiv_right (by simp)

lemma symm_fd (x y : EAlg.Ten ℝ) : (fderiv ℝ decode x y).IsSymm := by
  rw [fderiv_decode]
  exact (EAlg.isSymm_mat _).smul _

variable (t : Seat)

/-- Raw field in the model. -/
abbrev paint : HC Raw := t.ink.u.uncurry
def met : HC Met := decode ∘ t.paint
abbrev raw : HC Raw := t.σ.u.uncurry

section
variable [Tracks]
abbrev tint (j : Fin t.c.n) (w : ℂ) : HC Raw := (t.vocalInk j w).u.uncurry

/-- Model tagged field, in metric variables. -/
def dye (j : Fin t.c.n) (w : ℂ) : HC Met :=
  fun x => fderiv ℝ decode (t.paint x) (t.tint j w x)

def wash : HC Met := ∑ j, t.dye j 1
end

/-- Comparison success. -/
public abbrev Pass := Mated t.τ t.M t.a t.b t.f t.σ t.change two

lemma root_paint [UIdx] : vertex ∅ t.paint = t.τ.u.uncurry :=
  root_blend t.τ.u.uncurry t.a.2.uncurry t.b.2.uncurry t.f.uncurry

namespace Live

variable [Cut] [Stadium] [Tracks] [Stage] [Cusp.Engine] [SiteCore] [SiteData] [Costumer] [Gear.Climate]
variable {t} (h : t.Live)
include h

lemma orders : t.h.M + 1 + 1 ≤ t.θ.sound ∧
    t.h.M + 1 + 1 ≤ t.θ.S * 97 / 100 ∧
    t.h.M ≤ t.θ.xt / 100 := by
  have hh := h.headroom
  unfold Turf.sound
  unfold Turf.xt at *
  omega

lemma base_cd : ContDiff ℝ t.h.M t.τ.u.uncurry :=
  contDiff_iff_contDiffAt.mpr fun _ =>
    (h.on.smooth.at trivial).of_le (Nat.cast_le.mpr (by have := h.headroom; change _ ≤ t.θ.xt / 10; omega))

lemma voice_cd [LawAPI] [MusicAPI] (j : Fin t.c.n) (w : ℂ) :
    ContDiff ℝ t.h.M ((t.c.voice j).song t.τ w).u.uncurry :=
  let tune := ((h.wind j).2.2 w).1.tune h.on.toBasic
  contDiff_iff_contDiffAt.mpr fun _ => (tune.smooth.at trivial).of_le (Nat.cast_le.mpr h.orders.2.2)

lemma background (x : Hy (V 4)) :
    JetAt poly (t.h.M + 1) 1 t.τ.u.uncurry x ∧ ∃ z, Near (𝓝 z) (t.τ.u.uncurry x) := by
  obtain ⟨B, b⟩ := h.on.sound
  have b' := Ground.Iso_of_le b h.orders.1
  refine ⟨JetAt.of_bound (.const B) (.of_forall ⟨(Ground.Iso_class b' isOpen_univ).at trivial,
    Ground.Iso_jnorm b' isOpen_univ trivial⟩), ?_⟩
  have he : Ev (t.τ.u.uncurry x ∈ Metric.closedBall 0 B) :=
    .of_forall (by intro; rw [Metric.mem_closedBall, dist_zero_right]; exact Ground.Iso_eval b (mem_univ (x 0)) (sp x))
  obtain ⟨z, -, e⟩ := near_of_isCompact (isCompact_closedBall ..) he
  exact ⟨z, e⟩

lemma near_paint (x : Hy (V 4)) : ∃ z, Near (𝓝 z) (vertex ∅ t.paint x) := by
  simp only [root_paint]
  exact (h.background x).2

/-! ## Model on U and S -/

section
variable {x : Hy (V 4)}

lemma placed (hx : Ev (x ∈ t.S ∪ t.U)) : Inside t.M x ∧ Ev (x ∈ t.M.cap 1) := by
  have e : Ev (t.M.f x < -1) := hx.mono fun hx => union_subset h.cap_s h.cap_u hx
  exact ⟨⟨0, by norm_num, e.mono fun ne => ne.trans (by norm_num)⟩, e.mono fun ne => ne.trans (by norm_num)⟩

lemma limited_s (hx : Ev (x ∈ t.S ∩ {x | x 0 ∈ Icc 0 t.τ.P})) : ∃ z, Near (𝓝 z) x := by
  have he : Ev (x ∈ Metric.closedBall 0 (max t.τ.P 0.112)) := by
    filter_upwards [hx] with _ hx
    rw [Metric.mem_closedBall, dist_zero_right, ←tx_sp x, norm_tx]
    exact max_le_max (by simpa only [Real.norm_of_nonneg hx.2.1] using hx.2.2)
      ((norm_le_rad _).trans (h.tight (h.cap_s hx.1)).le)
  obtain ⟨z, -, e⟩ := near_of_isCompact (isCompact_closedBall ..) he
  exact ⟨z, e⟩
end

end Live

structure Light (time : Hy ℝ → Prop) (f : Hy Raw) : Prop where
  germ : Ev (∀ y ∈ t.S ∩ t.U, f =ᶠ[𝓝 y] 0)
  jet {x : Hy (V 4)} : Ev (x ∈ t.S ∪ t.U) → time (x 0) →
    JAt (Ev (x ∈ t.S)) t.h.M f x

structure Dyed (adm : Hy (V 4) → Prop) (base : Raw) (f : HC Raw) : Prop where
  root [UIdx] : vertex ∅ f = base
  germ : Ev (OnCube two (∀ y ∈ t.S ∩ t.U, f =ᶠ[𝓝 y] base))
  regular {x : Hy (V 4)} : Ev (x ∈ t.S ∪ t.U) → adm x → JRegular two t.h.M f x
  plain {x : Hy (V 4)} : Ev (x ∈ t.S) → adm x → Plain two t.h.M f x

variable {t}

lemma dyeing {time : Hy ℝ → Prop} {adm : Hy (V 4) → Prop}
    {base : Raw} {l r f : Hy Raw}
    (hb : ∀ x, adm x → JAt False t.h.M base x ∧ time (x 0))
    (hl : t.Light time l) (hr : t.Light time r) (hf : t.Light time f) :
    t.Dyed adm base (blend base l r f) := by
  have small {x : Hy (V 4)} (hx : Ev (x ∈ t.S ∪ t.U)) (ax : adm x)
      (s : Finset ℕ) (hs : s ⊆ two) (ne : s.Nonempty) :
      JAt (Ev (x ∈ t.S)) t.h.M (coef s (blend base l r f)) x := by
    rcases cases_two hs ne with rfl|rfl|rfl
    · simpa only [left_blend] using hl.jet hx (hb x ax).2
    · simpa only [right_blend] using hr.jet hx (hb x ax).2
    · simpa only [mixed_blend] using hf.jet hx (hb x ax).2
  have reg {x : Hy (V 4)} (hx : Ev (x ∈ t.S ∪ t.U)) (ax : adm x) :
      JRegular two t.h.M (blend base l r f) x := by
    refine jBound_of_cost fun s hs => ?_
    rcases s.eq_empty_or_nonempty with rfl|ne
    · simpa only [coef_empty, root_blend] using (hb x ax).1
    exact (small hx ax s hs ne).weaken False.elim
  refine ⟨root_blend .., ?_, reg, ?_⟩
  · filter_upwards [hl.germ, hr.germ, hf.germ] with _ L R F
    intro _ _ y hy
    filter_upwards [L _ hy, R _ hy, F _ hy] with _ e d h
    simp [blend, e, d, h]
  · intro x hx ax
    have hx' : Ev (x ∈ t.S ∪ t.U) := hx.mono Or.inl
    exact plain_of (reg hx' ax) fun s hs ne => (small hx' ax s hs ne).weaken fun _ => hx

lemma finite_time {x : Hy (V 4)} (hx : ∃ y, Near (𝓝 y) x) : x 0 ≲ 1 := by
  obtain ⟨y, hy⟩ := hx
  obtain ⟨C, c, b⟩ := (hy.map_nhds (continuous_apply 0).continuousAt).bounded
  exact ⟨C, c, b.mono fun h => by rw [abs_one, mul_one]; exact h.le⟩

namespace Live
variable [Cut] [Stadium] [Tracks] [Stage] [Cusp.Engine] [SiteCore] [SiteData] [Costumer] [Gear.Climate]
variable (h : t.Live)
include h

lemma light {time : Hy ℝ → Prop} {C : Set (V 4)} {f : Hy Field}
    (st : StampOn t.s t.M C time f)
    (s : C ⊆ t.l.tube t.sh t.δ ∪ t.l'.tube t.sh t.δ) :
    t.Light time f.uncurry := by
  have out (x) (hx : x ∈ t.S) (ne : sp x ≠ (t.sh.red (x 0)).1) : x ∉ C :=
    fun hx' => (hx.resolve_right ne).2 (s hx')
  refine ⟨?_, ?_⟩
  · filter_upwards [st.support] with _ a
    rintro y ⟨ys, yu⟩
    have ne := fun e => (h.gap y yu).ne (h.red_gap e)
    have m : t.M.f y < -1 := h.cap_s ys
    exact a _ (m.trans (by norm_num)) ne (out y ys ne)
  intro x hx ax
  have m := (h.placed hx).2
  have j := st.jet m ax
  refine JAt.of_le ⟨j.cd, j.bound, fun xs => ?_⟩ h.precise
  refine (AtMost.of_le (p := True) AtMost.zero (.of_forall (jnorm_nonneg ..)) ?_).2 trivial
  filter_upwards [st.red, st.support, xs, m] with _ red sup ys m
  by_cases e : sp x = (t.sh.red (x 0)).1
  · exact (red _ m e).le
  rw [jnorm_congr (sup _ m e (out _ ys e)), jnorm_zero_fun]

lemma coat : t.Dyed (fun _ => True) t.τ.u.uncurry t.paint :=
  dyeing (fun x _ => ⟨(JAt.of_jet (h.background x).1).of_le (Nat.le_succ _), trivial⟩)
    (h.light h.left.stamp (fun _ x => .inl (h.left.tree x)))
    (h.light h.right.stamp (fun _ x => .inr (h.right.tree x)))
    (h.light h.link.stamp (fun _ x => .inl (h.left.tree x.1)))

lemma hue [LawAPI] [MusicAPI] (j : Fin t.c.n) (w : ℂ) :
    t.Dyed (fun x => ∃ y, Near (𝓝 y) x) ((t.c.voice j).song t.τ w).u.uncurry (t.tint j w) :=
  dyeing (fun _ hx => ⟨hx.elim fun _ => jat_near (h.voice_cd j w).contDiffAt, finite_time hx⟩)
    (h.light (h.left.backs.mode j w) (fun _ x => .inl (h.left.tree x)))
    (h.light (h.right.backs.mode j w) (fun _ x => .inr (h.right.tree x)))
    (h.light (h.link.backs.mode j w) (fun _ x => .inl (h.left.tree x.1)))

lemma dry {x : Hy (V 4)} (hx : Ev (x ∈ t.S)) :
    Plain two t.h.M t.paint x :=
  h.coat.plain hx trivial

end Live

/-! ## Transfer through comparison -/

lemma small_second {s u : Finset ℕ} {m : ℕ} {f g : HC Met} {x : Hy (V 4)}
    (e : Meld s m f g x) (p : Plain s m f x) (hu : u ⊆ s) (he : u.Nonempty) :
    jnorm m (coef u g) x ≺[poly] 1 := by
  have j : JSmall m (coef u g) x := by
    simpa only [coef_sub, sub_sub_cancel] using (p.small hu he).sub (e.err.tiny _ hu)
  exact j.small

def draw {θ : Turf} : Body θ →ₗ[ℝ] Raw where
  toFun b := b.u.uncurry
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

namespace Live
variable [Cut] [Stadium] [Tracks] [Stage] [Cusp.Engine] [SiteCore] [SiteData] [Costumer] [Gear.Climate]
variable (h : t.Live) {x : Hy (V 4)}
include h

lemma soft {time : Hy ℝ → Prop} {b : Hy (Body t.θ)}
    (hx : Ev (x ∈ t.S ∪ t.U)) (q : QuietOn t.M time b) (ax : time (x 0)) :
    JSmall t.h.M (draw b) x := by
  obtain ⟨cd, tiny⟩ := q.field (h.placed hx).1 ax
  exact JAt.of_le ⟨cd, tiny.bound, fun _ => tiny⟩ h.precise

lemma fine {time : Hy ℝ → Prop} {a b : HC (Body t.θ)} {s : Finset ℕ}
    (hx : Ev (x ∈ t.S ∪ t.U)) (q : QuietOn t.M time (coef s (a - b))) (ax : time (x 0)) :
    JSmall t.h.M (coef s (draw b - draw a)) x := by
  simpa only [coef_sub, coef_map, map_sub, neg_sub] using (h.soft hx q ax).neg

lemma raw_match (p : t.Pass) (hx : Ev (x ∈ t.S ∪ t.U)) :
    Meld two t.h.M t.paint t.raw x :=
  ⟨h.coat.regular hx trivial, jBound_of_cost fun s hs =>
    h.fine (a := t.σ.body) (b := t.ink) (time := fun _ => True) hx (p.2 s hs) trivial⟩

lemma met_match (p : t.Pass) (hx : Ev (x ∈ t.S ∪ t.U)) :
    Meld two t.h.M t.met t.σ.I x := by
  obtain ⟨_, z⟩ := h.near_paint x
  exact (h.raw_match p hx).smooth z cd_decode

lemma met_plain (hx : Ev (x ∈ t.S)) :
    Plain two t.h.M t.met x := by
  obtain ⟨_, z⟩ := h.near_paint x
  exact (h.dry hx).smooth z cd_decode

/-- After successful comparison, base models spoolable. -/
lemma spool [HeaderFace] [ScreenAPI] (p : t.Pass) :
    Spool t.h.j.P t.h.M duo t.τ.I t.S t.U t.σ.I t.met := by
  refine ⟨by rw [h.period]; exact h.periodic, ⟨?_, h.arena.tame h.page h.path, ?_⟩,
    ⟨?_, ?_⟩, .of_forall fun _ _ => decode_sym _, ?_⟩
  · exact h.cast.root.mono fun e => congrArg Take.I e
  · exact fun _ hs ne _ hx =>
      small_second (h.met_match p (hx.mono Or.inl)) (h.met_plain hx) hs ne
  · exact .of_forall (congrArg (decode ∘ ·) h.coat.root)
  · exact h.coat.germ.mono fun e _ hi _ hy => (e hi _ hy).mono fun _ => congrArg decode
  · exact fun _ hx => (h.met_match p (hx.mono Or.inr)).err

section Voices

variable [LawAPI] [MusicAPI]

lemma dye_match [CompareAPI] (p : t.Pass) (hx : Ev (x ∈ t.S ∪ t.U))
    (ax : ∃ y, Near (𝓝 y) x) (j : Fin t.c.n) (w : ℂ) :
    Meld two t.h.M (t.dye j w) ((t.c.voice j).metric t.σ w) x := by
  have q := CompareAPI.mode h.rendered h.stable h.built h.link.joined h.cast
    (h.link.linked j) (h.windCube j) p w
  have m : Meld two t.h.M (t.tint j w) ((t.c.voice j).song t.σ w).u.uncurry x :=
    ⟨(h.hue j w).regular hx ax, jBound_of_cost fun s hs =>
      h.fine (a := ((t.c.voice j).song t.σ w).body) (b := t.vocalInk j w)
        hx (q s hs) (finite_time ax)⟩
  obtain ⟨_, z⟩ := h.near_paint x
  exact ((h.raw_match p hx).smooth z cd_fd).app m

lemma dye_plain (hx : Ev (x ∈ t.S))
    (ax : ∃ y, Near (𝓝 y) x) (j : Fin t.c.n) (w : ℂ) :
    Plain two t.h.M (t.dye j w) x := by
  obtain ⟨_, z⟩ := h.near_paint x
  exact ((h.dry hx).smooth z cd_fd).app ((h.hue j w).plain hx ax)

lemma dye_germ (j : Fin t.c.n) :
    Tube two ((t.c.voice j).metric t.τ 1) (t.S ∩ t.U) (t.dye j 1) := by
  let run (f g : Raw) : Met := fun x => fderiv ℝ decode (f x) (g x)
  refine ⟨.of_forall (congrArg₂ run h.coat.root (h.hue j 1).root), ?_⟩
  filter_upwards [h.coat.germ, (h.hue j 1).germ] with _ c g
  intro _ hi y hy
  exact ((c hi _ hy).and (g hi _ hy)).mono fun _ e =>
    congrArg₂ (fun p d => fderiv ℝ decode p d) e.1 e.2

lemma wash_germ : Tube two (wrap t.mode) (t.S ∩ t.U) (wrap t.wash) := by
  unfold Seat.mode
  rw [Choir.metric_eq_sum]
  constructor
  · have rt : Ev (∀ j, vertex ∅ (t.dye j 1) = (t.c.voice j).metric t.τ 1) :=
      eventually_all.mpr fun j => (h.dye_germ j).root
    exact rt.mono fun e => congrArg wrap (Finset.sum_congr rfl fun j _ => e j)
  · have g : Ev (∀ j, OnCube two (∀ y ∈ t.S ∩ t.U,
        t.dye j 1 =ᶠ[𝓝 y] ((t.c.voice j).metric t.τ 1))) :=
      eventually_all.mpr fun j => (h.dye_germ j).agrees
    filter_upwards [g] with _ g
    intro _ hi y hy
    filter_upwards [eventually_all.mpr (fun j => g j hi y hy)] with _ e
    simp only [wrap_apply, wash, Finset.sum_apply, e]

/-- After successful comparison, mode models spoolable. -/
lemma music_spool [CompareAPI] [HeaderFace] [Audio] (p : t.Pass) :
    Spool 0 t.h.M duo (wrap t.mode) t.S t.U (wrap (t.c.metric t.σ)) (wrap t.wash) := by
  refine ⟨?_, (Audio.audible h.arena h.page h.choir).dim h.path h.periodic ?_, h.wash_germ,
    .of_forall ?_, ?_⟩
  · simp [show (tx 0 0 : V 4) = 0 by ext i; cases i using Fin.cases <;> simp]
  · intro j w s hs ne y hy
    have m : Ev (y ∈ t.S) := hy.mono (fun e => e.1)
    have a := h.limited_s hy
    exact small_second (h.dye_match p (m.mono Or.inl) a j w) (h.dye_plain m a j w) hs ne
  · intro _ _ _ y
    rw [wrap_apply, wash, Finset.sum_apply]
    apply Matrix.IsSymm.smul
    rw [Matrix.IsSymm, Matrix.transpose_sum]
    exact Finset.sum_congr rfl fun _ _ => symm_fd _ _
  · intro y hy
    obtain ⟨z, -, hz⟩ := near_of_isCompact (isCompact_closedBall ..)
      (hy.mono fun e => Metric.ball_subset_closedBall e)
    have m : Meld two t.h.M t.wash (t.c.metric t.σ) y := by
      simp only [Choir.metric_eq_sum]
      exact Meld.sum (fun j _ => h.dye_match p (hy.mono Or.inr) ⟨z, hz⟩ j 1)
    have g := m.err.wrapped
    simp only [map_sub] at g
    exact g

end Voices

end Live

/-! ## Comparison challenge, partial transfer -/

/-- Situation in the detection test (for comparing to actual waves):
up through smaller cubes we have quiet discrepancies; on this top
coefficient we still allow for a linear response. We will prove the
corresponding column coefficients negligible. -/
structure Test [Tracks] (t : Seat) (s : Finset ℕ) (y : Hy (V t.arena.n))
    (z : Hy (Song t.θ)) : Prop where
  axes : s.Nonempty
  sub : s ⊆ two
  lower : ∀ u, u ⊂ s → Mated t.τ t.M t.a t.b t.f t.σ t.change u
  loop : Ev (t.τ.Loop (Pure.wind t.cols y) z)
  volume : z.body ≲g[poly, Body.volume t.θ univ] 1
  top : Quiet t.M (diff t.τ t.a t.b t.f t.σ s - z.body)

namespace Live
variable [Cut] [Stadium] [Tracks] [Stage] [Cusp.Engine] [SiteCore] [SiteData] [Costumer] [Gear.Climate]
variable (h : t.Live) {s : Finset ℕ} {y : Hy (V t.arena.n)} {z : Hy (Song t.θ)}
  (a : t.Test s y z)

include h a

lemma zjet (x : Hy (V 4)) : JAt False (t.h.M+1) z.u.uncurry x := by
  obtain ⟨_, e, b⟩ := a.volume
  refine .of_jet (JetAt.of_bound b (e.mono fun e => ?_))
  have j := Ground.Iso_of_le e.1 h.orders.2.1
  exact ⟨(Ground.Iso_class j isOpen_univ).at trivial, Ground.Iso_jnorm j isOpen_univ trivial⟩

lemma response : Tame t.h.j.P (t.h.M+1) (t.τ.dI z.u) := by
  have jet (x : Hy (V 4)) : JAt False (t.h.M+1) (t.τ.dI z.u) x := by
    obtain ⟨j, _, n⟩ := h.background x
    have c := cd_fd.of_le (show (↑(t.h.M+1) : WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)
    exact (((jat_near c.contDiffAt n).comp j).app (h.zjet a x)).weaken Or.inl
  refine ⟨?_, ?_, fun x => (jet x).bound.1⟩
  · rw [h.period]
    filter_upwards [a.loop] with _ hz
    refine ⟨fun _ => symm_fd .., funext fun x => ?_⟩
    have e : z.u (x 0 + (1:ℤ)*t.τ.P) = z.u (x 0) :=
      congrArg (fun k : Song t.θ => k.u (x 0)) hz.2.1
    simp only [Int.cast_one, one_mul] at e
    change fderiv ℝ decode (t.τ.u.uncurry (x + tx t.τ.P 0)) (z.u.uncurry _) =
      fderiv ℝ decode (t.τ.u.uncurry x) (z.u.uncurry x)
    simp only [Ground.uncurry, Pi.add_apply, tx_zero, sp_add, sp_tx, add_zero, e, h.on.period (x 0)]
  · simp only [contDiff_iff_contDiffAt]
    exact ev_forall.mpr fun x => (jet x).cd

lemma bias {x : Hy (V 4)} (hx : Ev (x ∈ t.S)) :
    Bias s t.h.M t.raw z.u.uncurry x := by
  have m : Ev (x ∈ t.S ∪ t.U) := hx.mono Or.inl
  have p := h.dry hx
  have low (u : Finset ℕ) (hu : u ⊂ s) : JSmall t.h.M (coef u t.paint - coef u t.raw) x := by
    have j : JSmall t.h.M (coef u (t.paint - t.raw)) x :=
      h.fine (a := t.σ.body) (b := t.ink) m ((a.lower u hu).2 u (by rfl)) trivial
    simpa only [coef_sub] using j
  have top : JSmall t.h.M (coef s t.raw - z.u.uncurry) x := by
    have d : JSmall t.h.M ((coef s t.raw - z.u.uncurry) - coef s t.paint) x := by
      have v := h.soft m a.top trivial
      simp only [diff, map_sub, coef_sub, ←coef_map] at v
      exact v.congr (.of_forall (EventuallyEq.of_eq (sub_right_comm ..)))
    simpa only [sub_add_cancel] using d.add (p.small a.sub a.axes)
  refine ⟨jBound_of_cost fun u hu => ?_, fun u hu ne => ?_, top⟩
  · rcases hu.eq_or_ssubset with rfl|e
    · simpa only [sub_add_cancel] using
        (top.weaken False.elim).add ((h.zjet a x).of_le (Nat.le_succ _))
    simpa only [sub_sub_cancel] using (p.left.cost u (hu.trans a.sub)).sub
      ((low u e).weaken False.elim)
  · simpa only [sub_sub_cancel] using (p.small (hu.1.trans a.sub) ne).sub (low u hu)

lemma bias_decode {x : Hy (V 4)} (hx : Ev (x ∈ t.S)) :
    Bias s t.h.M t.σ.I (t.τ.dI z.u) x := by
  obtain ⟨_, n⟩ := (h.background x).2
  have r : Ev (vertex ∅ t.raw = t.τ.u.uncurry) :=
    h.cast.root.mono fun e => congrArg (fun τ => τ.u.uncurry) e
  have b := (h.bias a hx).smooth a.axes (n.congr (r.mono fun e => congrFun e.symm _)) cd_decode
  exact b.congr (r.mono fun e => EventuallyEq.of_eq (by rw [e]; rfl))

/-- Before full comparison the metric trial is muffled except for a
prescribed top term from the loop response. -/
lemma muffled [ScreenAPI] :
    Muffled t.h.j.P t.h.M s t.τ.I t.S t.σ.I (t.τ.dI z.u) :=
  ⟨a.axes, h.cast.root.mono (fun e => congrArg Take.I e),
    fun u hu => h.arena.tame h.page h.path u (hu.trans a.sub),
    h.response a, fun u hu ne _ hx => ((h.bias_decode a hx).lower u hu ne).small,
    fun _ hx => (h.bias_decode a hx).top.small⟩

end Live

/-! ## Detection

Full comparison requires one DAG detuning test. On a rectangular
square-free cube where only the top discrepancy may be appreciable,
with a loop on adjustable columns, we must show all corresponding
column coefficients tiny.

`Muffled.mute` tests a nonlinear residual that vanishes on the actual
play; it must give tiny differential on this top coefficient, provided
it also vanishes for all sufficiently close fields with exact quiet in
the protected set. For our test use the bridge detuning functions:
privacy along each DAG bridge gives just such vanishing. We conclude
using the square column condition.
-/

variable (t)

abbrev center := t.arena.G (t.p, 0)

/-- One detuning test. -/
def test (n : t.h.j.c.nodes) (g : Met) :=
  t.h.kit.detune t.h.j g n

/-- Its derivative in a metric direction (only used on `Tensor`
representatives). -/
def tune (w : Met) : t.h.Det := fun n =>
  deriv (fun u : ℝ => t.test n (t.τ.I + u • w)) 0

/-- Linear readout. -/
def pickup : t.h.Fields →ₗ[ℝ] t.h.Det :=
  LinearMap.pi fun n => (fderiv ℝ (fun v => t.test n v.met) t.center.1).toLinearMap

/-- Looping parties meeting the tests' regularity requirement. -/
def players [Tracks] [StateAPI] :
    Submodule ℝ (V t.arena.n × Song t.θ × t.h.Fields) where
  carrier := {p | t.τ.Loop (Pure.wind t.cols p.1) p.2.1 ∧ p.2.2.met = t.τ.dI p.2.1.u}
  zero_mem' := by simp [Take.Loop.zero]
  add_mem' := by
    rintro ⟨_, _, _⟩ ⟨_, _, _⟩ ⟨l, e⟩ ⟨l', e'⟩
    exact ⟨by rw [Prod.fst_add, map_add]; exact l.add l', by simp [e, e']⟩
  smul_mem' := by
    rintro c ⟨_, _, _⟩ ⟨l, e⟩
    exact ⟨by rw [Prod.smul_fst, map_smul]; exact l.smul c, by simp [e]⟩

namespace Live

variable [Cut] [Stadium] [Tracks] [Stage] [Cusp.Engine] [SiteCore] [SiteData] [Costumer] [Gear.Climate] [ScreenAPI]
variable {t} (h : t.Live)
include h

lemma screen : t.h.Screen t.arena.G t.p keyhole t.s.site.program :=
  h.arena.screen h.page

lemma center : t.h.metric t.center = t.τ.I :=
  h.arena.starMetric h.page

lemma dv (n : t.h.j.c.nodes) : Ev (OnCube two (t.test n t.σ.I = 0)) := by
  filter_upwards [h.path.eventually h.screen.pin, h.letter.mem] with _ d m
  intro _ hi
  have e : t.h.metric (t.arena.G t.q) = t.σ.I := h.arena.metric (m hi)
  rw [←e]
  exact congrFun (d hi) n

lemma privacy [SiteAssets] [Hb.TransitionAPI] (n : t.h.j.c.nodes) :
    ∀ᶠ v in 𝓝 t.center.1, (∀ x ∈ t.S, v.met =ᶠ[𝓝 x] t.τ.I) → t.test n v.met = 0 := by
  let S := {v : t.h.Fields | ∀ x ∈ t.S, v.met =ᶠ[𝓝 x] t.τ.I}
  have c : t.h.Base t.center keyhole t.s.site.program := h.screen.toBase
  have g := c.tendsMetric ((tendsto_id.mono_left (nhdsWithin_le_nhds (s := S))).prodMk_nhds
    (tendsto_const_nhds (x := t.center.2)))
  have d := Hb.TransitionAPI.privacy_detune c.works c.mounted
    ((g.of_le (by unfold Panel.M; omega)).mono interior_subset)
  rw [h.center] at d
  exact eventually_nhdsWithin_iff.mp ((d (mem_of_superset self_mem_nhdsWithin
    (fun _ e _ hn _ hu => (e _ (h.bridge hn hu)).symm))).mono fun _ a => (a n n.property).1)

variable [Hb.MarkAPI]

lemma test_cd (n : t.h.j.c.nodes) :
    ContDiffAt ℝ 3 (fun v => t.test n v.met) t.center.1 := by
  have c : ContDiffAt ℝ 3 t.h.d t.center := h.screen.toBase.d_cd.of_le (by norm_cast; omega)
  exact (contDiffAt_pi.mp c n).comp (f := fun v => (v, t.center.2)) t.center.1
    (contDiffAt_id.prodMk contDiffAt_const)

lemma tune_eq (v : t.h.Fields) : t.tune v.met = t.pickup v := by
  ext n
  let f (v : t.h.Fields) := t.test n v.met
  change deriv (fun u : ℝ => t.test n (t.τ.I + u • v.met)) 0 = fderiv ℝ f t.center.1 v
  have d := (h.test_cd n).differentiableAt (by decide)
  have a := ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add t.center.1
  rw [one_smul] at a
  have c : HasDerivAt (f ∘ (fun u : ℝ => t.center.1 + u • v)) (fderiv ℝ f t.center.1 v) 0 :=
    HasFDerivAt.comp_hasDerivAt 0 (by simpa using d.hasFDerivAt) a
  rw [←h.center]
  simpa only [f, Function.comp_def, Panel.metric, Tensor.met_add, Tensor.met_smul] using c.deriv

omit [ScreenAPI] [Hb.MarkAPI] in
lemma injective {y : V t.arena.n} {z : Song t.θ} (l : t.τ.Loop (Pure.wind t.cols y) z)
    (e : t.tune (t.τ.dI z.u) = 0) : y = 0 := by
  have sq : Pure.Square t.τ t.shot.cmd.rack t.cols Fin.elim0 := h.dress.square h.page
  refine (sq.inj _ _ l ?_ (Subsingleton.elim ..)).1
  unfold tune test Panel.Det at e
  rw [h.kit, h.job] at e
  exact e

variable [StateAPI]

/-- Recovery of loop column coefficients from the detuning readings
by one fixed finite-dimensional map. -/
lemma recover :
    ∃ L : t.h.Det →L[ℝ] V t.arena.n, ∀ (y : V t.arena.n) (z : Song t.θ),
      t.τ.Loop (Pure.wind t.cols y) z →
      (∃ v : t.h.Fields, v.met = t.τ.dI z.u) → L (t.tune (t.τ.dI z.u)) = y := by
  let R := (V t.arena.n × Song t.θ × t.h.Fields)
  let f : R →ₗ[ℝ] t.h.Det := t.pickup ∘ₗ LinearMap.snd .. ∘ₗ LinearMap.snd ..
  let g : R →ₗ[ℝ] V t.arena.n := LinearMap.fst ..
  have inj (p : R) (hp : p ∈ t.players) (hz : f p = 0) : g p = 0 :=
    h.injective hp.1 (by rw [←hp.2, h.tune_eq]; exact hz)
  refine ⟨(Green.factorOn (· ∈ t.players) f g).toContinuousLinearMap, ?_⟩
  rintro y z l ⟨v, e⟩
  rw [←e, h.tune_eq]
  exact Green.factorOn_apply t.players f g inj (x := (y, z, v)) ⟨l, e⟩

end Live

lemma tiny_pi {ι : Type} [Fintype ι] {f : Hy (ι → ℝ)} (h : ∀ i, f i ≺[poly] 1) :
    Close f 0 := by
  refine close_zero.mpr fun bad => ?_
  have pos : Ev (0 < ‖f‖) := by ugrow [bad]
  have s : Ev (∀ i, ‖f i‖ ≤ ‖f‖/2) := eventually_all.mpr fun i =>
    show Ev (‖f i‖ ≤ ‖f‖/2) from by ugrow [bad, h i]
  obtain ⟨_, p, m⟩ := (pos.and s).exists_point
  exact ((pi_norm_le_iff_of_nonneg (half_pos p).le).mpr m).not_gt (half_lt_self p)

namespace Live

variable [Cut] [Stadium] [Tracks] [Stage] [Cusp.Engine] [SiteCore] [SiteData] [Costumer] [Gear.Climate]
variable [ScreenAPI] [Hb.MarkAPI] [Hb.TransitionAPI] [SiteAssets] [StateAPI]
variable {t} (h : t.Live)
include h

lemma tested {s : Finset ℕ} {y : Hy (V t.arena.n)} {z : Hy (Song t.θ)}
    (a : t.Test s y z) : Close y 0 := by
  have m := h.muffled a
  have card : s.card ≤ 2 := Finset.card_le_card a.sub
  have c : Close (t.tune (t.τ.dI z.u)) 0 := tiny_pi fun n =>
    m.mute (t.test n) ((h.test_cd n).of_le (by norm_cast; omega)) (h.privacy n)
      ((h.dv n).mono fun e => e.subset a.sub)
  obtain ⟨L, r⟩ := h.recover
  have d := Close.app_right (.const L) c
  simp only [map_zero] at d
  refine Close.trans (.of_ev ?_) d
  filter_upwards [a.loop, (m.change.of_le (Nat.le_succ _)).capture.1] with _ l e
  exact (r _ _ l ⟨_, e⟩).symm

public lemma pass [CompareAPI] : t.Pass := by
  refine CompareAPI.compare h.rendered h.stable h.built h.link.joined h.cast ?_
  intro s hs ne lower y z loop volume _ top
  exact h.tested ⟨ne, hs, lower, loop, volume, top⟩

end Live

/-! ## Exact signals on the window

This uses first joint differentiability in the unscaled sample
arguments (so we really can use `fderiv`). We carry the scaled slow
derivative `K^r D₁`; the companion wave fields use that scale.
-/

variable {t}

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

structure Echo (k : ℝ) (x : V 4) (f : Sample → E) (u du : E) : Prop where
  diff : DifferentiableAt ℝ f (0, x)
  value : f (0, x) = u
  slow : k • fderiv ℝ f (0, x) (1, 0) = du

variable {k : ℝ} {x : V 4} {f g : Sample → E} {u v du dv : E}

lemma Echo.add (h : Echo k x f u du) (h' : Echo k x g v dv) :
    Echo k x (f+g) (u+v) (du+dv) :=
  ⟨h.diff.add h'.diff, by simp [h.value, h'.value], by
    rw [fderiv_add h.diff h'.diff, add_apply, smul_add, h.slow, h'.slow]⟩

lemma Echo.smul (h : Echo k x f u du) (a : ℝ) :
    Echo k x (a • f) (a • u) (a • du) :=
  ⟨h.diff.const_smul a, congrArg (a • ·) h.value, by
    rw [fderiv_const_smul h.diff, smul_apply, smul_comm, h.slow]⟩

lemma Echo.map (h : Echo k x f u du) {φ : E → F} (d : DifferentiableAt ℝ φ u) :
    Echo k x (φ ∘ f) (φ u) (fderiv ℝ φ u du) := by
  obtain ⟨_, rfl, rfl⟩ := h
  rename_i diff
  exact ⟨d.comp _ diff, rfl, by rw [fderiv_comp _ d diff, ContinuousLinearMap.comp_apply, map_smul]⟩

lemma echo_line {a b : V 4 → E} (da : DifferentiableAt ℝ a x)
    (db : DifferentiableAt ℝ b x) (hk : k ≠ 0) :
    Echo k x (fun z => a z.2 + (z.1/k) • b z.2) (a x) (b x) := by
  simp only [div_eq_mul_inv]
  have d := (da.hasFDerivAt.comp (f := Prod.snd) ((0:ℝ), x) (hasFDerivAt_snd ..)).add
    ((hasFDerivAt_fst.mul_const k⁻¹).smul
      (db.hasFDerivAt.comp (f := Prod.snd) ((0:ℝ), x) (hasFDerivAt_snd ..)))
  refine ⟨d.differentiableAt, by simp, ?_⟩
  refine (congrArg (k • ·) (DFunLike.congr_fun d.fderiv (1, 0))).trans ?_
  simp [smul_inv_smul₀ hk]

end

lemma diff_decode (u) : DifferentiableAt ℝ decode u :=
  cd_decode.differentiable (by simp) u

lemma echo_bg {a b : Raw} {k : ℝ} {x : V 4}
    (da : DifferentiableAt ℝ a x) (db : DifferentiableAt ℝ b x) (hk : k ≠ 0) :
    Echo k x
      (fun z => encode (decode (a z.2) + (z.1/k) • fderiv ℝ decode (a z.2) (b z.2)))
      (a x) (b x) := by
  have d := echo_line ((diff_decode _).comp x da)
    (((cd_fd.differentiable (by simp) _).comp x da).clm_apply db) hk
  have de : DifferentiableAt ℝ encode (decode (a x)) :=
    (encode_cd contDiffAt_id (decode_pos (a x)).ne').differentiableAt_one
  have fd : fderiv ℝ encode (decode (a x)) (fderiv ℝ decode (a x) (b x)) = b x := by
    have e := congrArg (fun f => fderiv ℝ f (a x))
      (show encode ∘ decode = id from funext encode_decode)
    rw [fderiv_comp _ de (diff_decode _), fderiv_id] at e
    exact DFunLike.congr_fun e _
  have m := d.map de
  simp only [Function.comp_apply, encode_decode, fd] at m
  exact m

section
variable {x : Hy (V 4)} {y : V 4}
lemma diff_wave {φ : Sample → ℝ} {a : Hy (Sample → EAlg.Ten ℂ)}
    (n : Near (𝓝 y) x) (r : ℕ)
    (h : ∀ᶠ z in 𝓝 ((0:ℝ), y), ContDiffAt ℝ ∞ φ z) (p : ActiveAmp a y) :
    Ev (DifferentiableAt ℝ (realWave r φ a) (0, x)) := by
  have q := (Near.const (0:ℝ)).prodMk n
  obtain ⟨_, m, b⟩ := p
  filter_upwards [q.mem h, (b _ (q.mem m) 1).cd] with _ hp ha
  have g : DifferentiableAt ℝ φ (resize r (0, x)) := by
    rw [show resize r (0, x) = (0, x) by simp [resize]]
    exact hp.differentiableAt (by simp)
  have d : DifferentiableAt ℝ (φ ∘ resize r) (0, x) :=
    g.comp (0, x) (by unfold resize; fun_prop)
  have e := differentiableAt_pi.mp (ha.differentiableAt (by simp))
  refine differentiableAt_pi.mpr fun i =>
    Complex.reCLM.differentiableAt.comp _ (f := oscillate K (φ ∘ resize r) (fun z => a z i))
      (((Complex.ofRealCLM.differentiableAt.comp _ d).const_mul _).cexp.mul (e i))

lemma diff_single {c : Carrier} (n : Near (𝓝 y) x) (r : ℕ)
    (hc : c.Active y) (i : Fin 2) :
    Ev (DifferentiableAt ℝ (c.signal r i) (0, x)) :=
  diff_wave n r hc.phase (hc.amp i)

lemma diff_pair {c d : Carrier} {s : PairSignal} (n : Near (𝓝 y) x) (r : ℕ)
    (hc : c.Active y) (hd : d.Active y) (hs : s.Active y) (i j : Fin 2) :
    Ev (DifferentiableAt ℝ (s.signal r c d i j) (0, x)) := by
  have h := hc.phase.and hd.phase
  filter_upwards [diff_wave (φ := c.phase - d.phase) n r
    (h.mono fun _ p => p.1.sub p.2) (hs i j).2,
    diff_wave (φ := c.phase + d.phase) n r (h.mono fun _ p => p.1.add p.2) (hs i j).1] with _ a b
  exact (a.add b).const_smul _

lemma echo_backs {S : Set (V 4)} {sig : Hy (Sample → EAlg.Ten ℝ)}
    {f : Hy Field} {df : Variations t.c}
    (h : Backs t.s t.M t.c S t.U sig f df) (hx : Ev (x ∈ t.U))
    (d : Ev (DifferentiableAt ℝ sig (0, x))) :
    Ev (Echo (K^t.c.r) x sig (f.uncurry x) (∑ j, (df j 1).uncurry x)) := by
  filter_upwards [h.agrees, hx, d] with _ e hx d
  exact ⟨d, (e _ hx).1.symm, (e _ hx).2.symm⟩
end

variable [Tracks]

abbrev sound (t : Seat) : Raw :=
  ∑ j, ((t.c.voice j).song t.τ 1).u.uncurry

lemma mode_sound :
    t.mode = fun x => fderiv ℝ decode (t.τ.u.uncurry x) (t.sound x) := by
  unfold mode
  rw [Choir.metric_eq_sum]
  funext x
  simp only [sound, Finset.sum_apply, map_sum]
  rfl

lemma wash_mix [UIdx] [CIdx] (x : V 4) :
    t.wash x = fderiv ℝ decode (t.paint x) (t.sound x +
      mark 0 • (∑ j, (t.da j 1).uncurry x) +
      mark 1 • (∑ j, (t.db j 1).uncurry x) +
      (mark 0 * mark 1) • (∑ j, (t.df j 1).uncurry x)) := by
  simp only [wash, sound, Finset.sum_apply, Finset.smul_sum, ←Finset.sum_add_distrib, map_sum]
  rfl

namespace Live
variable [Cut] [Stadium] [Stage] [Cusp.Engine] [SiteCore] [SiteData] [Costumer] [Gear.Climate]
variable [LawAPI] [MusicAPI] (h : t.Live)
include h

lemma backing [UIdx] (x : V 4) :
    Echo (K^t.c.r) x (Waves.background t.τ.I t.mode ∘ resize t.c.r)
      (t.τ.u.uncurry x) (t.sound x) := by
  have hk : 0 < K := lt_of_lt_of_le (by norm_num) (le_max_left (2:ℝ) _)
  have order : (t.h.M : WithTop ℕ∞) ≠ 0 := by unfold Panel.M; norm_cast
  have d : ContDiff ℝ t.h.M t.sound := by
    unfold sound
    rw [Finset.sum_fn]
    exact ContDiff.sum (fun j _ => h.voice_cd j 1)
  rw [mode_sound]
  exact echo_bg (h.base_cd.differentiable order x) (d.differentiable order x) (by positivity)

/-- Exact sample signals throughout the observation window; slow
derivative scaled to original units. -/
lemma signals :
    Ev (OnCube two (∀ x ∈ t.Ω,
      t.met x = t.synth (0, x) ∧
      t.wash x = K ^ t.c.r • fderiv ℝ t.synth (0, x) (1, 0))) := by
  have all : Ev (∀ x ∈ t.Ω, OnCube two (Echo (K ^ t.c.r) x t.synth (t.met x) (t.wash x))) := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    have c : IsCompact (closure t.Ω) := (isCompact_closedBall ..).of_isClosed_subset
      isClosed_closure Metric.closure_ball_subset_closedBall
    obtain ⟨y, hy, n⟩ := near_of_isCompact c (hx.mono fun hy => subset_closure hy)
    have m := h.closure_Ω hy
    have u : Ev (x ∈ t.U) := hx.mono fun hx => h.Ω_sub hx
    have b := h.left.active _ m
    have b' := h.right.active _ m
    filter_upwards [echo_backs h.left.backs u (diff_single n _ b _),
      echo_backs h.right.backs u (diff_single n _ b' _),
      echo_backs h.link.backs u (diff_pair n _ b b' (h.active _ m) _ _)] with _ l r f
    intro _ _
    rw [wash_mix]
    have g := (((h.backing x).add (l.smul (mark 0))).add (r.smul (mark 1))).add
      (f.smul (mark 0 * mark 1))
    exact g.map (diff_decode _)
  exact all.mono fun e _ hi _ hx => ⟨(e _ hx hi).value.symm, (e _ hx hi).slow.symm⟩

variable [ScreenAPI] [HeaderFace] [Audio] [CompareAPI]

public lemma realized (p : t.Pass) (change : Panel.Change t.q) : t.Realized := by
  have g := h.spool p
  have r := h.music_spool p
  obtain ⟨w, m, d, c, e⟩ := g.splice (.inr (by rw [h.period]; exact h.diam)) h.pos
  obtain ⟨v, m', d', c', e'⟩ := r.splice (.inl rfl) h.pos
  refine ⟨h.path, ((w, (t.arena.G t.q).2), v),
    ⟨⟨m.pair .rfl, d.pair (h.path.regular h.screen.fine).snd, ?_, change⟩, m', d', ?_⟩,
    h.fixed, c, c'.unmasked, ?_⟩
  · filter_upwards [c.root, h.path.root] with _ a b
    exact Prod.ext (Tensor.ext (a.trans h.center.symm)) (congrArg (fun x => (t.arena.G x).2) b)
  · filter_upwards [c'.root] with _ a
    change (vertex ∅ v).met = _ at a
    change vertex ∅ v = capture 0 t.h.M (wrap t.mode)
    rw [←a, capture_met]
  · filter_upwards [h.signals, e, e'] with _ sig b b'
    intro _ hi x hx
    obtain ⟨i, j⟩ := sig hi x hx
    refine ⟨(b hi hx).trans i, Eq.trans ?_ j⟩
    rw [unmask, unwrap_apply, b' hi hx, ←unwrap_apply, unwrap_wrap]

end Live

end

/-! ## Extension smallness

Successful comparison and exit profiles give the two seeds for the
extension test. See Xp2. -/

open Set Filter Ultra Stab Cal Wedge Packet
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise Weyl.Fast

sb_fix_matrix

public structure Settings (t : Seat) (s : Console t.θ) : Prop where
  period : t.shot.P = s.P
  cap : t.shot.cap = s.cap
  scene : t.shot.scene = s.scene
  east : t.shot.east = s.east
  device : t.shot.cmd.device = s.cmd.device
  xi : t.shot.xi = s.xi

namespace Live
open scoped Ultra.UPar

variable [Cut] [Stadium] [Tracks] [Stage] [Cusp.Engine] [SiteCore] [SiteData] [Costumer] [Gear.Climate]
variable {t : Seat} (h : t.Live)
include h

public lemma settings : Ev (OnCube two (t.Settings t.play.toConsole)) := by
  filter_upwards [h.letter.mem, h.fixed] with _ m e
  intro _ hi
  have a := h.dress.chart.cast _ h.page
  have b := h.dress.chart.cast _ (m hi)
  refine ⟨a.period.trans b.period.symm, a.cap.trans b.cap.symm, a.scene.trans b.scene.symm,
    a.east.trans b.east.symm, a.device.trans b.device.symm, a.xi.trans (Eq.trans ?_ b.xi.symm)⟩
  exact congrArg (fun z => (t.arena.a.recipe.blend z).2.1) (e hi).symm

public lemma read : Ev (OnCube two (t.play.read = t.q.2)) :=
  h.letter.mem.mono fun m _ hi => h.dress.chart.toBasic.read (m hi)

public lemma root_play : Ev (vertex ∅ t.play = t.shot) :=
  h.letter.root.mono fun e => congrArg t.arena.a.play e

lemma actual : Extension.Actual t.shot.toShow t.play.u t.play.v := by
  have b := h.letter.played
  refine ⟨h.root_play.mono (fun e => congrArg (fun k => k.u) e),
    h.root_play.mono (fun e => congrArg (fun k => k.v) e), ?_, b.u, b.v⟩
  filter_upwards [h.settings, h.letter.mem] with _ c m
  intro _ hi
  have air : t.play.OnAir := h.dress.chart.air (m hi)
  have off : t.play.k = 0 := (h.dress.chart.play_cold (m hi)).1
  have g := c hi
  constructor
  · rw [g.period]; exact air.on.period
  · rw [g.period]; exact air.union.period
  · rw [g.scene]
    intro u
    have e := air.on.eqn u
    simp only [Take.F, off, He.Damp.op_off, add_zero] at e
    exact e
  · rw [g.east, g.xi, g.cap]
    exact air.union.pairing

variable (p : t.Pass)
include p

lemma err {s : Finset ℕ} (hs : s ⊆ two) {g : Hy Raw}
    (hg : Ev (EqOn (coef s t.ink.u).uncurry g (stripe t.M))) :
    Extension.error t.M ((coef s t.play.u).uncurry - g) := by
  intro x hx
  have u : IsOpen (stripe t.M) := isOpen_Ioo.preimage h.built.smooth.continuous
  have inside : Inside t.M x := ⟨0, by norm_num, hx.mono fun hx => hx.2⟩
  obtain ⟨c, j⟩ := (p.2 s hs).field inside trivial
  have b : JSmall (precision t.θ) ((Body.u (diff t.τ t.a t.b t.f t.σ s)).uncurry) x :=
    ⟨c, j.bound, fun _ => j⟩
  have order : 1000000000 ≤ precision t.θ := by unfold precision; upar at h.turf.tower
  refine ((b.of_le order).congr ?_).small
  filter_upwards [hg, hx] with _ e hx
  rw [diff, ←coef_map]
  have m : ((coef s t.play.u).uncurry - g) =ᶠ[𝓝 x]
      (coef s t.play.u).uncurry - (coef s t.ink.u).uncurry :=
    EventuallyEq.rfl.sub (e.eventuallyEq_of_mem (u.mem_nhds hx)).symm
  simp only [map_sub, coef_sub]
  exact m

lemma seed {s : Finset ℕ} (hs : s ⊆ two) {l : Pose} {d : Deployment}
    {f : Hy Field} (ef : ∀ [UIdx], coef s t.ink.u = f) (a : Exit t.s t.M l d t.α f) :
    Extension.Seed t.τ.P t.M l d t.α (coef s t.play.u) := by
  obtain ⟨A, per, j, b⟩ := a
  refine ⟨A, per, j, b.mono (fun b _ hx => (b _ hx).1), h.err p hs ?_⟩
  exact b.mono fun b => by rw [ef]; exact fun _ hx => (b _ hx).2

public lemma small [Extension.API] : Extension.Small t.env t.s t.play.v := by
  refine Extension.API.small h.rendered h.built h.narrow h.left.valid h.right.valid
    h.separate h.actual ?_ ?_ ?_
  · exact h.seed p (by simp [two]) (fun [_] => left_blend t.τ.u t.a.2 t.b.2 t.f) h.left.exit
  · exact h.seed p (by simp [two]) (fun [_] => right_blend t.τ.u t.a.2 t.b.2 t.f) h.right.exit
  · have e : Ev (EqOn (coef two t.ink.u).uncurry 0 (stripe t.M)) :=
      h.link.exit.mono fun m => by
        rw [show coef two t.ink.u = t.f from mixed_blend t.τ.u t.a.2 t.b.2 t.f]
        exact m
    have j := h.err p (by rfl) e
    simp only [sub_zero] at j
    exact j

end Live

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Waves.Seat
