module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.LawBridgeMove
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Transit.BridgeSeams
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.VIOpticsArrivalChord
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJac

/-!
# Sliding across the pulse

For a successful signal, shift its passage through the pulse. This
is the ingredient that lets us get a sharp threshold in the parameter:
we can transmit to a slightly decreased deck-seam depth, provided
that's still positive.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Transit.Trunk

set_option autoImplicit false
noncomputable section

open SmoothBranching SmoothBranching.Ultra.Extensions

open Filter Set Physical Pulse SmoothBranching.Ultra Transport Transport.Opening
open scoped Topology Matrix.Norms.Elementwise

/-! ## Region up to and through the faces -/

structure Room (f : Ferry) (z : V 4) : Prop where
  strip : z ∈ Ferry.strip
  up : Up (f.hP.cone z)
  lag : ContinuousAt f.lag z
  barrier : f.toF z 0 = 0 → ∀ v, f.hP.time z v → 0 < fderiv ℝ (fun x => f.toF x 0) z v

variable {a : Hearth} {L : Beacon} {F : ℝ → Ferry}
  {I : Set ℝ} {u : ∀ x, Setup a L (F x)} (h : Trunk I u)
  {c : ℝ} {b : Hy ℝ}

include h

section
variable {p : Pair} (hp : p ∈ axis I (channel ∘ F)) (i : I ∈ 𝓝 p.1)

include hp i

lemma up_near : ∀ᶠ z : Pair in 𝓝 p, Up (cone (channel ∘ F) z) := by
  obtain ⟨j, ch⟩ := new_axis.mp hp
  filter_upwards [h.series.inward_near j ch, continuousAt_fst i] with z k j
  exact ⟨(k j).1, (k j).2.2⟩

lemma cone_cont : ContinuousAt (cone (channel ∘ F)) p :=
  (h.up_near hp i).self_of_nhds.tendsto (h.up_near hp i)
    (h.new_regular.regular hp).mat.continuousAt

lemma room {z : Hy (V 4)} (n : Near (𝓝 p) (b, z)) : Ev (Room (F b) z) := by
  obtain ⟨j, ch⟩ := new_axis.mp hp
  have s := (h.shape j).ch_strip ch
  let t (x : V 4) := (F p.1).toF x 0
  have ct : ContDiffAt ℝ 1 t p.2 := h.top_cd j s
  have m : Ev (t z = 0 → ∀ v, (F b).hP.time z v → 0 < fderiv ℝ t z v) := by
    refine ev_imp.mpr fun e => ?_
    have e₀ : t p.2 = 0 :=
      tendsto_nhds_unique_of_eventuallyEq (n.snd.map_nhds ct.continuousAt) tendsto_const_nhds e
    refine time_test (h.up_near hp i).self_of_nhds.1
      (n.map_nhds (h.cone_cont hp i)) (fun w => 0 < fderiv ℝ t z w)
      (.of_forall ?_) ?_
    · intro _ r pos v g
      rw [map_smul]
      exact mul_pos pos g
    · intro v unit causal _ nw _
      exact ((n.snd.map_nhds (ct.continuousAt_fderiv one_ne_zero)).clm_apply nw).ev_pos
        ((h.shape j).t_advance ch e₀ v causal (ne_zero_of_norm_one unit))
  filter_upwards [n.fst.mem i, n.snd.mem (strip_near s), n.ev (h.up_near hp i),
    n.ev ((h.series.lag_cd j ch).eventually (by decide)), m] with _ k s g l m
  refine ⟨s, g, l.continuousAt.comp (continuousAt_const.prodMk continuousAt_id), ?_⟩
  rw [(h.series.stationary k j).2.2.1]
  exact m

end

section
variable [Lor.PathTheory] {x y : V 4}

/-- A timelike passage ending in positive depth cannot have
left the slab through the null face. -/
lemma admit_path (j : c ∈ I)
    (m : (F c).hP.Chron {z | Room (F c) z} x y)
    (bot : x 0 = (F c).v0) (top : (F c).toF y 0 = 0)
    (end_pos : 0 < (F c).lag y) :
    (u c).scene.h.Chron (u c).scene.D ((u c).foot.pp x) ((u c).foot.pp y) := by
  let U := {z | Room (F c) z}
  have lower {z} (g : (F c).hP.Chron U x z) : (F c).v0 ≤ z 0 := by
    let P : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
    refine (sub_pos.mp (g.strict_barrier (f := fun z => P z - (F c).v0)
      (P.continuous.sub continuous_const).continuousOn
      ?_ (sub_nonneg.mpr bot.ge))).le
    intro z hz _ v t
    rw [fderiv_sub_const, P.fderiv]
    exact hz.up.pos t
  have higher {z} (g : (F c).hP.Chron U z y) : (F c).toF z 0 ≤ 0 := by
    exact le_of_not_gt fun l => top.not_gt (g.strict_barrier
      (fun _ hz => (h.top_cd j hz.strip).continuousAt.continuousWithinAt)
      (fun _ hz => hz.barrier) l.le)
  let S := {z ∈ U | (F c).v0 ≤ z 0 ∧ (F c).toF z 0 ≤ 0}
  have g : (F c).hP.Chron S x y :=
    m.restrict_diamond ⟨m.left_mem, bot.ge, higher m⟩ ⟨m.right_mem, lower m, top.le⟩
      (fun _ l r => ⟨l.right_mem, lower l, higher r⟩)
  have slab {z} (k : z ∈ S) (l : 0 ≤ (F c).lag z) : z ∈ (F c).earlyP :=
    (new_cell k.1.strip).mpr ⟨k.2.1, l, k.2.2⟩
  have depth {z} (r : (F c).hP.Chron S z y) : 0 < (F c).lag z := by
    refine lt_of_not_ge fun l => (neg_neg_of_pos end_pos).not_gt (r.strict_barrier
      (fun _ k => k.1.lag.neg.continuousWithinAt) ?_ (neg_nonneg.mpr l))
    intro w k e v t
    have e := neg_eq_zero.mp e
    obtain ⟨pos, _, _, n⟩ := h.channel_directed j ⟨slab k e.ge, e⟩
    have s := k.1.up.1
    rw [fderiv_neg, neg_apply, neg_pos]
    apply ((channel (F c)).bil_normal s.toLorentz v).symm.trans_lt
    exact s.bil_causal_time n t (fun e => pos.ne' (congrFun e 0))
  have pass : (F c).hP.Chron {z ∈ S | 0 < (F c).lag z} x y :=
    g.restrict_diamond ⟨g.left_mem, depth g⟩ ⟨g.right_mem, end_pos⟩
      (fun _ _ r => ⟨r.left_mem, depth r⟩)
  obtain ⟨_, _, r⟩ := h.ready j
  refine ((r.pp_portal.mono ?_).chron_fwd pass).mono ?_
  · exact fun _ k => slab k.1 k.2.le
  · rintro _ ⟨z, k, rfl⟩
    exact (u c).scene.E0D
      ((r.incidence.pulse (slab k.1 k.2.le) k.1.1.strip.1).mpr k.2)

end

/-! ## Endpoint variations -/

lemma seam_v (i : c ∈ I) : (F c).v0 = a.b.v :=
  let ⟨_, _, r⟩ := h.ready i
  r.seam

omit h in
lemma fixed {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × E → ℝ} {x}
    (df : DifferentiableAt ℝ f (c, x)) {k} (e : ∀ᶠ r in 𝓝 c, f (r, x) = k)
    (d : ℝ) : fderiv ℝ f (c, x) (d, 0) = 0 := by
  have g := df.hasFDerivAt.comp (f := fun e => (e, x)) c (hasFDerivAt_prodMk_left c x)
  exact DFunLike.congr_fun (g.unique
    ((hasFDerivAt_const k c).congr_of_eventuallyEq e)) d

lemma input (i : I ∈ 𝓝 c) {s} (k : s ∈ (F c).ch) (bot : s 0 = a.b.v) (d : ℝ) :
    fderiv ℝ (Q (channel ∘ F)) (c, s) (d, 0) = 0 := by
  have j : c ∈ I := mem_of_mem_nhds i
  have lt := ((h.shape j).ch_strip k).2.trans (by norm_num : (0.6 : ℝ) < 2)
  exact fixed ((h.series.lag_cd j k).differentiableAt (by decide))
    ((eventually_mem_set.mpr i).mono fun _ m => h.lag_bottom m bot lt) d

lemma output (i : I ∈ 𝓝 c) {m : V 3} (k : rad m = 1)
    (d : ℝ) {ε : ℝ} (pos : 0 < ε) :
    let p := (c, m, (0 : ℝ))
    fderiv ℝ (Q (channel ∘ F)) (c, proxy F c p)
      (d, fderiv ℝ (proxy F c) p (d, 0, -ε)) < 0 := by
  have j : c ∈ I := mem_of_mem_nhds i
  intro p
  let P (x) := (x.1, proxy F c x)
  let f := Q (channel ∘ F) ∘ P
  have e (r) (j' : r ∈ I) : proxy F c (r, m, 0) ∈ (F r).ch := by
    rw [h.proxy_zero j j' k]
    exact h.ray_end j' k
  have df : HasFDerivAt f _ p :=
    ((h.series.lag_cd j (e c j)).differentiableAt (by decide)).hasFDerivAt.comp
      (f := P) p (hasFDerivAt_fst.prodMk
        ((h.proxy_cd j k).differentiableAt one_ne_zero).hasFDerivAt)
  suffices fderiv ℝ f p (d, 0, -ε) < 0 by rw [df.fderiv] at this; exact this
  have z := fixed df.differentiableAt
    ((eventually_mem_set.mpr i).mono fun r j' => (e r j').2) d
  have v : (d, 0, -ε) = (d, 0) + (-ε) • ((0, 0, 1) : ℝ × V 3 × ℝ) := by simp
  rw [v, map_add, z, zero_add, map_smul]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos pos) (h.proxy_deriv j k)

/-- A successful near-axis transmission through the pulse. -/
@[expose] public def Ride (I : Set ℝ) (F : ℝ → Ferry) (b : Hy ℝ)
    (x : Hy (V 4)) (n : Hy (V 3)) (q : Hy ℝ) : Prop :=
  ∃ U : Hy (Set (V 4)),
    Ev (x ∈ U ∧
      (x = exitP (F b) n q ∨ (F b).hP.Chron U x (exitP (F b) n q))) ∧
    ∀ z : Hy (V 4), Ev (z ∈ U) → Start I (channel ∘ F) b z

variable [Lor.PathTheory]
  {x : Hy (V 4)} {n : Hy (V 3)} {q q' b' σ : Hy ℝ}

/-- Shift a timelike passage to parameter `b'`, losing only a small amount
of depth (arbitrarily small percentage of parameter change). -/
public theorem slide (i : I ∈ 𝓝 c)
    (nb : Near (𝓝 c) b) (nb' : Near (𝓝 c) b')
    (ride : Ride I F b x n q)
    (bot : Ev (x 0 = a.b.v)) (unit : Ev (rad n = 1)) (small : Near (𝓝 0) q)
    (tiny : Near (𝓝 0) σ) (pos : Ev (0 < σ))
    {d : ℝ} (step : Ev (b' - b = σ * d))
    {ε : ℝ} (pe : 0 < ε) (loss : Ev (q' = q - σ * ε)) (pq : Ev (0 < q')) :
    Ev (Landing (u b') n q' ∧ (u b').scene.h.Chron (u b').scene.D
      ((u b').foot.pp x) ((u b').foot.ff (exitY (F b') n q'))) := by
  obtain ⟨U, through, safe⟩ := ride
  have j : c ∈ I := mem_of_mem_nhds i
  obtain ⟨⟨r, s⟩, hs, ns⟩ := (safe x through.left).1.2
  have e : r = c := ns.fst.unique nb
  subst r
  have bot₀ : s 0 = a.b.v := tendsto_nhds_unique_of_eventuallyEq
    (ns.snd.map_nhds (continuous_apply 0).continuousAt) tendsto_const_nhds bot
  obtain ⟨m, k, nn⟩ := (isCompact_rad_eq 1).exists_near unit
  let t := proxy F c (c, m, 0)
  have e : t = (F c).ray m 1 := h.proxy_zero j j k
  have mt : t ∈ (F c).ch := e.symm ▸ h.ray_end j k
  have lt : s 0 < t 0 := by
    rw [bot₀, ← h.seam_v j]
    apply h.top_apart j mt
    rw [e, (h.shape j).ray_one k]; rfl
  have nq : Near (𝓝 0) q' := by
    simpa using (small.sub (tiny.mul (.const ε))).congr (loss.mono Eq.symm)
  let y : Hy (V 4) := proxy F c (b, n, q)
  have cp := h.proxy_cd j k
  have nj := nb.prodMk (nn.prodMk small)
  have ny : Near (𝓝 t) y := nj.map_nhds cp.continuousAt
  have change : Ev ((b', n, q') - (b, n, q) = σ • (d, 0, -ε)) := by
    filter_upwards [step, loss] with _ k l
    simp [k, l]
  obtain ⟨δ, nd, target⟩ := secant cp (nb'.prodMk (nn.prodMk nq)) nj (.const _) change
  have i₀ {p : Pair} (e : p.1 = c) : I ∈ 𝓝 p.1 := e.symm ▸ i
  obtain ⟨f, hit, shift⟩ := move h.new_regular i (fun _ m e => h.cone_cont m (i₀ e))
    hs (new_axis.mpr ⟨j, mt⟩) lt
    (fun _ hp _ => (bot₀.trans (h.seam_v hp.1.1).symm).trans_le hp.1.2.1)
    (h.input i (new_axis.mp hs).2 bot₀ d) (h.output i k d pe)
    tiny pos step nb ns.snd ny nd
  have ok : Ev (∀ z ∈ U,
      ShiftAt (channel ∘ F) b b' f z ∧ Room (F b') (f z)) := by
    refine ev_forall.mpr fun z => ev_imp.mpr fun hz => ?_
    obtain ⟨p, hp, np⟩ := (safe z hz).1.2
    obtain ⟨res, atz⟩ := shift p hp z np
    exact atz.and (h.room hp (i₀ (np.fst.unique nb)) res)
  have land := (h.land (nb'.mem i) unit nq (pq.mono Or.inl)).1
  have ne := ns.snd.ev_ne ny (fun e => lt.ne (congrFun e 0))
  filter_upwards [nb.mem i, nb'.mem i, unit, through.right, bot, target, ne, hit, ok, land]
    with _ k k' n0 tr bot tar ne hit ok l
  rw [← h.proxy_eq j k n0] at tr
  rw [h.proxy_eq j k' n0] at tar
  have pass : (F b').hP.Chron {z | Room (F b') z} (f x) (f y) := by
    refine (tr.resolve_left ne).map (fun _ m => (ok _ m).2)
      (fun _ m => cdAt_flat_iff.mpr (ok _ m).1.1) ?_
    intro z m v g
    rw [jac_flat_mulVec]
    exact (ok _ m).1.2 v g
  have ey : exitP (F b') n q' = y + σ • δ := sub_eq_iff_eq_add'.mp tar
  rw [hit.1, hit.2, ← ey] at pass
  rw [← l.eq]
  exact ⟨l, h.admit_path k' pass (bot.trans (h.seam_v k').symm) l.top l.lag⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Transit.Trunk
