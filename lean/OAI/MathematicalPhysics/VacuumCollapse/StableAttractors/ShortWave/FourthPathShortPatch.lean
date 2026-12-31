module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ShortWave.FourthPathShortDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyLinear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Cone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EnergyQuad
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveCoeffAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Wrap
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EnergyBoundary
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCutoff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Short box: existence and uniqueness

Extend to a torus, solve smoothly and use finite propagation speed.
Our extension of coefficients uses composition with a map fixing the box
and taking values in a slightly enlarged region, without estimates. The
only propagation-speed work is `vanishing`, which draws a small cone back
to the initial slice, around a point in the spatial nine-tenths box.
Thus waves with support room remain supported there. Multiply by a cutoff
in this margin to go from the torus to a compactly supported solution;
jets at slab boundary points work by thickness. Keys: `existence`,
`Solves.full` (automatic support upgrade), `retarded` for zero initial data.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ShortWave

open scoped Accelerate FastAdditive

set_option autoImplicit false

open scoped Price
open Wave Set Filter
open scoped ContDiff Topology

variable {ι : Type} [Fintype ι]
variable {b : Box} {M : ℝ} {a : LinearEq ι} {t : ℝ} {g : Data ι} {f u v : Field ι}

namespace Box

@[simp] theorem cons_slab (y : X 3) : X.cons t y ∈ b.slab ↔ t ∈ b.I := Iff.rfl

@[simp] theorem cons_zone (y : X 3) :
    X.cons t y ∈ b.zone ↔ t ∈ b.I ∧ dist y b.x ≤ b.r := by
  simp [zone]

lemma compact (b : Box) : IsCompact b.zone := by
  let s := b.I ×ˢ Metric.closedBall b.x b.r
  have hs : IsCompact s := isCompact_Icc.prod (isCompact_closedBall ..)
  have e : (fun y => X.cons y.1 y.2) '' s = b.zone := by
    apply Subset.antisymm
    · rintro _ ⟨y, hy, rfl⟩
      exact (cons_zone _).mpr hy
    · exact fun p hp => ⟨(p 0, p.tail), hp, X.cons_tail p⟩
  rw [← e]
  exact hs.image X.continuous_cons

theorem convex (b : Box) : Convex ℝ b.zone := by
  intro x hx y hy a c ha hc he
  exact ⟨convex_Icc _ _ hx.1 hy.1 ha hc he,
    convex_closedBall _ _ hx.2 hy.2 ha hc he⟩

theorem dense (l : b.lo < b.hi) : b.slab ⊆ closure (interior b.slab) :=
  slab_Icc_thick l

/-- Values relative to the slab determine all jets. -/
theorem jets (l : b.lo < b.hi) {p : X 4} (hp : p ∈ b.slab)
    (w : List (Fin 4)) (hu : CAt w.length u p) (hv : CAt w.length v p)
    (e : ∀ᶠ y in 𝓝 p, y ∈ b.slab → u y = v y) :
    pds w u p = pds w v p :=
  pds_eq_boundary (dense l hp) (eventuallyEq_nhdsWithin_iff.mpr e) w hu hv

end Box

namespace Extension

open Real Torus Metric

/-- Fold space periodically, preserving the identity in the unit box. -/
private theorem fold (x : X 3) :
    ∃ F : X 3 → X 3, ContDiff ℝ ∞ F ∧ Per F ∧ EqOn F id (closedBall x 1) := by
  obtain ⟨w, clamp, per⟩ := Energy.Wrap.wave (d := 3) zero_lt_two two_le_pi
  exact ⟨_, clamp.c_smooth x, Energy.Wrap.center_per per x, fun _ hy =>
    clamp.c_eq ((mem_closedBall.mp hy).trans (by norm_num))⟩

/-- Map periodically into a safe neighborhood. -/
private theorem retract (le : b.r ≤ 1) (hne : b.zone.Nonempty)
    {w} (hw : IsOpen w) (hs : b.zone ⊆ w) :
    ∃ T : X 4 → X 4, ContDiff ℝ ∞ T ∧ (∀ t, Per (slice T t)) ∧
      EqOn T id b.zone ∧ ∀ p, T p ∈ w := by
  obtain ⟨δ, hδ, hw⟩ := b.compact.exists_thickening_subset_open hw hs
  have sub := self_subset_thickening hδ b.zone
  obtain ⟨c, rc, sc, ec, hc⟩ := cutoff_closed b.compact.isClosed isOpen_thickening sub
  obtain ⟨z, hz⟩ := hne
  obtain ⟨F, rF, pF, eF⟩ := fold b.x
  let g (p : X 4) := X.cons (p 0) (F p.tail)
  let f p := c p • p + (1 - c p) • z
  refine ⟨f ∘ g, by unfold f g; fun_prop, ?_, ?_, ?_⟩
  · intro t y k
    simp [slice, g, pF y k]
  · intro p hp
    have : g p = p := by simp [g, eF (hp.2.trans le)]
    simp [this, f, (ec _ hp).self_of_nhds]
  · intro p
    apply hw
    change f (g p) ∈ _
    generalize g p = q
    by_cases h : c q = 0
    · simpa [f, h] using sub hz
    exact b.convex.thickening δ (sc (subset_tsupport _ h)) (sub hz)
      (hc q).1 (sub_nonneg.mpr (hc q).2) (add_sub_cancel ..)

/-- Extend to a torus and solve smoothly. -/
theorem torus (h : Good b M a)
    (hg : ContDiff ℝ ∞ g)
    (hf : ∃ s, IsOpen s ∧ b.zone ⊆ s ∧ COn ⊤ f s) (ht : t ∈ b.I) :
    ∃ u : Field ι, ContDiff ℝ ∞ u ∧
      EqOn (traces u t) g (closedBall b.x b.r) ∧ EqOn (P a u) f b.zone := by
  obtain ⟨s, hso, hbs, rs⟩ := h.localSmooth
  obtain ⟨w, hwo, hbw, rw⟩ := hf
  -- Symmetrize the principal coefficients (they might not be symmetric outside).
  let sym (c : Coeff ι) : Coeff ι :=
    ((fun i j => (c.1.1 i j + c.1.1 j i) / 2, c.1.2), c.2)
  let a' := sym ∘ a
  have ea : EqOn a' a b.zone := by
    intro p hp
    refine Prod.ext (Prod.ext (funext fun i => funext fun j => ?_) rfl) rfl
    change ((a p).p.c i j + (a p).p.c j i) / 2 = (a p).p.c i j
    rw [(h.hyp p hp).1 i j]
    ring
  have rsym : ContDiff ℝ ∞ sym := by unfold sym; fun_prop
  have ra : COn ⊤ a' s := fun p hp => rsym.contDiffAt.comp p (rs p hp)
  have cp : ContinuousOn (fun p => (a' p).p) s :=
    fun p hp => (ra p hp).continuousAt.fst.continuousWithinAt
  have op := (cp.isOpen_inter_preimage hso WP.quad_open).inter hwo

  obtain ⟨T, rT, pT, eT, hT⟩ := retract h.small
    ⟨X.cons t b.x, (Box.cons_zone _).mpr ⟨ht, by simp [h.rpos.le]⟩⟩ op (by
      intro p hp
      refine ⟨⟨hbs hp, ?_⟩, hbw hp⟩
      have hy := h.hyp p hp
      rw [← ea hp] at hy
      exact hy.2)
  have rA : ContDiff ℝ ∞ (a' ∘ T) := contDiff_iff_contDiffAt.mpr
    fun p => (ra _ (hT p).1.1).comp p rT.contDiffAt
  have rF : ContDiff ℝ ∞ (f ∘ T) := contDiff_iff_contDiffAt.mpr
    fun p => (rw _ (hT p).2).comp p rT.contDiffAt
  have hy p : ((a' ∘ T) p).p.Good := by
    refine ⟨fun i j => ?_, (hT p).1.2⟩
    simp only [a', sym, Function.comp_apply, Coeff.p, WP.c]
    rw [add_comm]
  obtain ⟨F, rFold, pF, eF⟩ := fold b.x
  obtain ⟨u, ru, _, eu, ed, ev⟩ := LinearEq.exists_smooth_global rA
    (fun t => (pT t).comp a') hy rF (fun t => (pT t).comp f)
    (hg.fst.comp rFold) (hg.snd.comp rFold)
    (pF.comp fun x => (g x).1) (pF.comp fun x => (g x).2) t

  refine ⟨u, ru, ?_, ?_⟩
  · intro x hx
    simp [traces, ed, ev, eF (closedBall_subset_closedBall h.small hx)]
  · intro p hp
    simp [P, eu, eT hp, ea hp]

end Extension

section Propagation

open Wave.Energy

theorem Good.cOn {n : ℕ∞} (h : Good b M a n) : COn n a b.zone := by
  obtain ⟨_, _, hs, r⟩ := h.localSmooth
  exact fun p hp => r p (hs hp)

private theorem travel (h : Good b M a) (ht : t ∈ b.I) {s : ℝ} (hs : s ∈ b.I) :
    3 * M * |s - t| ≤ b.r / 100 := by
  have le : |s - t| ≤ b.dt := by unfold Box.dt; price only [ht.1, ht.2, hs.1, hs.2]
  have hm : 1 ≤ M := by price only [h.big]
  have hp := pow_le_pow_right₀ hm (by decide : 4 ≤ 1000)
  have hp' : 300 * M ≤ M ^ (1000 : ℕ) := by
    exact le_trans (by price only [h.big]) hp
  rw [le_div_iff₀ (by norm_num), show 3*M*|s-t| * 100 = |s-t| * (300*M) by ring]
  exact (mul_le_mul le hp' (by positivity) ((abs_nonneg _).trans le)).trans h.short

/-- Vanishing test in terms of a small cylinder around the target point. -/
private theorem vanishing (h : Good b M a) (ht : t ∈ b.I)
    (ru : COn ⊤ u b.slab) {p : X 4} (hp : p ∈ b.slab)
    (hx : dist p.tail b.x ≤ 9 * b.r / 10)
    (data : ∀ x, dist x p.tail ≤ b.r/100 → traces u t x = 0)
    (eqn : ∀ y ∈ b.zone, y 0 ∈ uIcc t (p 0) → dist y.tail p.tail ≤ b.r/100 →
      P a u y = 0) : u p = 0 := by
  have rp := h.rpos
  have mp : 1 ≤ M := le_trans (by norm_num) h.big
  let s := closure (cone t (p 0) p.tail (b.r/100) (3*M))
  have es := closure_cone (show 0 < b.r/100 by positivity)
    (a := t) (b := p 0) (z := p.tail) (c := 3*M)
  have mem : p ∈ s := by
    unfold s
    rw [es]
    exact ⟨right_mem_uIcc, by simpa using travel h ht hp⟩
  have info {y} (hy : y ∈ s) : y 0 ∈ uIcc t (p 0) ∧ dist y.tail p.tail ≤ b.r/100 := by
    rw [dist_eq_norm]
    rw [show s = _ from es] at hy
    exact ⟨hy.1, le_trans (le_add_of_nonneg_right (by positivity)) hy.2⟩

  have sub : s ⊆ b.zone := by
    intro y hy
    obtain ⟨ht', hx'⟩ := info hy
    exact ⟨uIcc_subset_Icc ht hp ht',
      (dist_triangle _ p.tail _).trans (by price only [hx, hx', rp])⟩
  have quiet : Quiet a.prin u (pd 0 u) s := by
    refine Quiet.of_linear
      ⟨fun y hy => ((h.cOn y (sub hy)).lower le_top).fst, fun y hy => h.hyp y (sub hy)⟩
      (fun y hy => (h.cOn y (sub hy)).snd.continuousAt.continuousWithinAt)
      (fun y hy => (ru y (sub hy).1).lower le_top)
      (fun y hy => sub_eq_zero.mp (eqn y (sub hy) (info hy).1 (info hy).2))
  refine congrFun (quiet.cone_zero ?_ ?_ mem) none
  · intro y hy w hw
    exact speed_timelike (h.hyp y (sub hy)) mp ((le_max_left ..).trans (h.low y (sub hy))) hw
  · intro y hy
    have e := data y (by rw [dist_eq_norm]; exact hy.le)
    exact ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩

theorem P_sub {p} (hu : CAt 2 u p) (hv : CAt 2 v p) :
    P a (u-v) p = P a u p - P a v p := by
  have e : pds [0, 0] (u-v) p = _ := pds_sub [0, 0] hu hv
  unfold P
  rw [e, Coeff.acc_sub _ hu hv]
  abel

theorem traces_sub {x} (hu : CAt 1 u (X.cons t x)) (hv : CAt 1 v (X.cons t x)) :
    traces (u-v) t x = traces u t x - traces v t x :=
  Prod.ext rfl (pds_sub [0] hu hv)

theorem unique (hu : Solves b a t g f u)
    (hv : Solves b a t g f v) (h : Good b M a) (ht : t ∈ b.I) :
    Set.EqOn u v b.slab := by
  intro p hp
  by_cases hx : dist p.tail b.x ≤ 9 * b.r / 10
  · refine sub_eq_zero.mp (vanishing (u := u-v) h ht
      (fun y hy => (hu.smooth y hy).sub (hv.smooth y hy)) hp hx ?_ ?_)
    · intro x _
      rw [traces_sub ((hu.smooth _ ht).lower le_top) ((hv.smooth _ ht).lower le_top),
        hu.data, hv.data, sub_self]
    · intro y hy _ _
      rw [P_sub ((hu.smooth y hy.1).lower le_top) ((hv.smooth y hy.1).lower le_top),
        hu.pde hy, hv.pde hy, sub_self]
  · rw [hu.tight p hp (not_le.mp hx), hv.tight p hp (not_le.mp hx)]

theorem retarded (hu : Solves b a b.lo 0 f u)
    (h : Good b M a) (t' : ℝ)
    (hf : ∀ y ∈ b.zone, y 0 < t' → f y = 0) :
    ∀ y ∈ b.slab, y 0 < t' → u y = 0 := by
  intro p hp lt
  rcases lt_or_ge (9*b.r/10) (dist p.tail b.x) with hx | hx
  · exact hu.tight p hp hx
  refine vanishing h (left_mem_Icc.mpr h.len.le) hu.smooth hp hx
    (fun x _ => congrFun hu.data x) ?_
  intro y hy ht _
  rw [uIcc_of_le hp.1] at ht
  exact (hu.pde hy).trans (hf y hy (ht.2.trans_lt lt))

open Metric

/-- Inner support bound applies even to an unswitched torus solution. -/
theorem inner_support (h : Good b M a) (ht : t ∈ b.I)
    (ru : COn ⊤ u b.slab)
    (data : EqOn (traces u t) g (closedBall b.x b.r))
    (eqn : EqOn (P a u) f b.zone)
    {q} (hg : TightAt b q g) (hf : Tight b q f)
    {p : X 4} (hp : p ∈ b.slab) (hx : dist p.tail b.x ≤ 9 * b.r / 10)
    (far : q + b.r/100 < dist p.tail b.x) : u p = 0 := by
  have d {x} (h : dist x p.tail ≤ b.r/100) : q < dist x b.x := by
    price only [far, h, dist_triangle p.tail x b.x, dist_comm p.tail x]
  exact vanishing h ht ru hp hx
    (fun x he => (data ((dist_triangle x p.tail b.x).trans (by price only [he, hx, h.rpos]))).trans
      (hg x (d he)))
    (fun y hy _ he => (eqn hy).trans (hf y hy.1 (d he)))

end Propagation

theorem Tight.zero_pds {q} (h : Tight b q u) (l : b.lo < b.hi)
    {p : X 4} (hp : p ∈ b.slab) (hx : q < dist p.tail b.x)
    (w : List (Fin 4)) (hu : CAt w.length u p) :
    pds w u p = 0 := by
  refine (Box.jets l hp w hu contDiffAt_const ?_).trans (pds_zero w)
  exact ((X.continuous_tail.dist continuous_const).continuousAt.eventually
    (lt_mem_nhds hx)).mono (fun y hy hys => h y hys hy)

theorem P_zero {p} (h : ∀ w : List (Fin 4), w.length ≤ 2 → pds w u p = 0) :
    P a u p = 0 := by
  have e : jet u (pd 0 u) p = 0 := by
    funext k
    cases k with
    | none => exact h [] (by decide)
    | some i => rw [jet_pd]; exact h [i] (by simp)
  have e' (i) : pd i (pd 0 u) p = 0 := h [i, 0] (by simp)
  simp [P, Coeff.acc, Coeff.vel, WP.vel, h, e, e']

theorem Tight.zero_P {q} (h : Tight b q u) (l : b.lo < b.hi)
    {p : X 4} (hp : p ∈ b.slab) (hx : q < dist p.tail b.x)
    (hu : CAt 2 u p) :
    P a u p = 0 :=
  P_zero (fun w hw => h.zero_pds l hp hx w (hu.lower (by exact_mod_cast hw)))

theorem Solves.full (hu : Solves b a t g f u)
    (h : Good b M a) (ht : t ∈ b.I)
    {q} (hq : q ≤ 4 * b.r/5)
    (hg : TightAt b q g) (hf : Tight b q f) :
    Tight b (q+b.r/100) u ∧ EqOn (P a u) f b.slab := by
  constructor
  · intro p hp hx
    rcases lt_or_ge (9*b.r/10) (dist p.tail b.x) with far | near
    · exact hu.tight p hp far
    exact inner_support h ht hu.smooth (by rw [hu.data]; exact eqOn_refl ..)
      hu.pde hg hf hp near hx
  · intro p hp
    rcases lt_or_ge b.r (dist p.tail b.x) with far | near
    · rw [hu.tight.zero_P h.len hp (by price only [far, h.rpos]) ((hu.smooth p hp).lower le_top),
        hf p hp (by price only [far, hq, h.rpos])]
    · exact hu.pde ⟨hp, near⟩

private theorem switch (hr : 0 < b.r) :
    ∃ c : X 4 → ℝ, ContDiff ℝ ∞ c ∧ HasCompactSupport c ∧
      (∀ p, c p ≠ 0 → dist p.tail b.x ≤ 9*b.r/10) ∧
      ∀ p ∈ b.slab, dist p.tail b.x ≤ 0.85*b.r → c =ᶠ[𝓝 p] 1 := by
  let src : Box := { b with r := 0.85*b.r }
  have ho : IsOpen {p : X 4 | dist p.tail b.x < 9*b.r/10} :=
    isOpen_lt (X.continuous_tail.dist continuous_const) continuous_const
  obtain ⟨c, rc, cc, sc, ec, _⟩ := cutoff_compact src.compact ho (by
    intro p hp
    exact hp.2.trans_lt (by simp only [src]; price only [hr]))
  exact ⟨c, rc, cc, fun _ h => (sc (subset_tsupport _ h)).le, fun _ ht hx => ec _ ⟨ht, hx⟩⟩

theorem P_congr {p} (he : u =ᶠ[𝓝 p] v) : P a u p = P a v p :=
  congrArg₂ (· - ·) (pds_congr [0, 0] he) ((a p).acc_congr he)

theorem existence (h : Good b M a) (ht : t ∈ b.I)
    (hg : ContDiff ℝ ∞ g)
    (hf : ∃ s, IsOpen s ∧ b.zone ⊆ s ∧ COn ⊤ f s)
    {q : ℝ} (hq : q ≤ 4 * b.r / 5)
    (hgs : TightAt b q g) (hfs : Tight b q f) :
    ∃ u, Solves b a t g f u ∧ ContDiff ℝ ∞ u ∧ HasCompactSupport u := by
  obtain ⟨u, ru, data, eqn⟩ := Extension.torus h hg hf ht
  have hr := h.rpos
  obtain ⟨c, rc, hc, sc, ec⟩ := switch hr
  let v p := c p • u p
  have rv : ContDiff ℝ ∞ v := rc.smul ru
  have ev {p} (hp : p ∈ b.slab) (hx : dist p.tail b.x ≤ 0.85*b.r) :
      v =ᶠ[𝓝 p] u := (ec p hp hx).mono fun _ hy => by simp [v, hy]
  have sv : Tight b (0.85*b.r) v := by
    intro p hp hx
    by_cases he : c p = 0
    · simp [v, he]
    have := inner_support h ht (fun _ _ => ru.contDiffAt) data eqn hgs hfs hp
      (sc p he) (by price only [hr, hq, hx])
    simp [v, this]
  refine ⟨v, ⟨fun _ _ => rv.contDiffAt, fun p hp hx => sv p hp (by price only [hr, hx]), ?_, ?_⟩,
    rv, hc.smul_right⟩

  · funext x
    let p := X.cons t x
    have hp : p ∈ b.slab := ht
    rw [show traces v t x = (v p, pd 0 v p) from rfl]
    rcases lt_or_ge (0.85*b.r) (dist x b.x) with far | near
    · have hx : 0.85*b.r < dist p.tail b.x := by simpa [p] using far
      rw [hgs x (by price only [hr, hq, far])]
      exact Prod.ext (sv p hp hx)
        (sv.zero_pds h.len hp hx [0] (CAt.lower rv.contDiffAt le_top))
    · have he := ev hp (by simpa [p] using near)
      rw [he.eq_of_nhds, pd_congr 0 he]
      exact data (near.trans (by price only [hr]))
  · intro p hp
    rcases lt_or_ge (0.85*b.r) (dist p.tail b.x) with far | near
    · rw [sv.zero_P h.len hp.1 far (CAt.lower rv.contDiffAt le_top),
          hfs p hp.1 (by price only [hr, hq, far])]
    · exact (P_congr (ev hp.1 near)).trans (eqn hp)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ShortWave
