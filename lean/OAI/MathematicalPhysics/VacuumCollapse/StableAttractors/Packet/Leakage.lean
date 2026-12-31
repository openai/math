module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Tint
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Frame
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Frozen.FifthNilLocal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone

/-!
# Constraint and gauge tests; triangular leakage

[EPacket.Symbol, Slice.3] Through physical representatives we access
the real linearized system. The differential intertwining estimates
drive the (approximate) autonomy of the constraint row and of the
pure gauge column. We localize these statements to one branch using
WKB tests.

Here also the exact amplitude identity: the tester `Y` kills pure
gauge, even on general backgrounds. Variation and chart correction
in the sequel (`BackLeakage`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet

set_option autoImplicit false
open scoped Accelerate FastAdditive FastComplex

@[expose] public section
noncomputable section

open scoped Est Price

open ER PS Pad Packet.Frame
open scoped Matrix Matrix.Norms.Elementwise

variable {S : Scope} {P : Patch S} {a m d : ℝ} {x : ℋ (X 4)} {ι κ : Type}

/-! ## Frame identities on amplitudes -/

theorem Frame.sel_mulVec (i : ι → BIndex) (v : BIndex → ℂ) :
    Frame.sel i *ᵥ v = v ∘ i :=
  funext fun j => congrFun (Matrix.one_mulVec v) (i j)

theorem Frame.grab_has [Fintype ι] {u : P.Av BIndex} {v : ℋ (CF BIndex)}
    (i : ι → BIndex) (hu : u.Has v) :
    (grab[i] ▶ u).Has (fun x j => v x (i j)) := by
  rw [const_play]
  apply Q.Has.congr (by est)
  exact fun _ _ => Ev.all (sel_mulVec ..)

theorem Frame.play_part (u : P.Av BIndex) :
    plant[BIndex.c] ▶ grab[BIndex.c] ▶ u +
    plant[BIndex.y] ▶ grab[BIndex.y] ▶ u +
    plant[BIndex.x] ▶ grab[BIndex.x] ▶ u = u := by
  simp only [← star_play, Coin.const_left, ← Pairing.add_left]
  rw [part, unit_play]

local infixl:70 " ⊚ " => Coin.star (P := P) 1

/-- Rewrite any first-order readout off graph as on-graph plus the discrepancy.
We use this for Y, linear constraint, gauge, and for time derivative after
reading in new coordinates. -/
theorem Node.fold_miss [Fintype ι] [Fintype κ] [DecidableEq κ]
    (N : Node P) (W : Rule κ) (p : Pitch P)
    (a b : P.pad.Q (Mx ι κ)) (u : P.Av κ) :
    a ▶ u + b ▶ p.diff 0 u =
    (a + b ⊚ N.vel W 1) ▶ u + b ▶ N.miss W p u := by
  rw [Pairing.add_left, star_play, miss, Pairing.sub_right, add_assoc, add_sub_cancel]

theorem Body.send_miss [Fintype ι] [Fintype κ] [DecidableEq κ]
    (L : Body ι κ) (N : Node P) (p : Pitch P) (W : Rule κ) (u : P.Av κ) :
    L.send N p u = (L.onGraph W).q N 1 ▶ u + L.d1.q N 1 ▶ N.miss W p u := by
  rw [send, onGraph_q, N.fold_miss W]

namespace Node

variable (N : Node P) (p : Pitch P)
variable {u : P.Av IdS}

/-- Physical test on an arbitrary packet. -/
def Y (u : P.Av IdS) :=
  test0.q N 1 ▶ u + test1.q N 1 ▶ p.diff 0 u

@[est]
theorem Y_bd (hu : u.Bd m) : (N.Y p u).Bd (m + P.ℓ / 2) := by
  unfold Y
  est; price

theorem Y_add (u v : P.Av IdS) : N.Y p (u + v) = N.Y p u + N.Y p v := by
  simp only [Y, Pairing.add_right, Arr.add]
  rw [add_add_add_comm]

theorem Y_sub (u v : P.Av IdS) : N.Y p (u - v) = N.Y p u - N.Y p v := by
  simp only [Y, Arr.sub, Pairing.sub_right, add_sub_add_comm]

theorem Y_push {t : ℋ ℝ} (ht : S.K.Bd m t) :
    N.Y p (push ht u) = push ht (N.Y p u) := by
  simp only [Y, Arr.push, Pairing.push_right, Arr.add]

theorem Y_miss (u : P.Av IdS) :
    N.Y p u = (grab[.y] ▶ reading.q N 1 ▶ u) + test1.q N 1 ▶ N.miss .e p u := by
  rw [← star_play, Y_row, Y, N.fold_miss .e]

theorem C_miss (u : P.Av IdS) :
    grab[.c] ▶ reading.q N 1 ▶ u =
    normalizeC.q N 1 ▶
      (Body.C.send N p u - Body.C.d1.q N 1 ▶ N.miss .e p u) := by
  rw [← star_play, C_row, star_play, Body.send_miss _ _ _ .e, add_sub_cancel_right]

section Gauge

open Tester

/-- Auxiliary gauge detector. -/
def probe (u : P.Av IdS) :=
  probe0.q N 1 ▶ u + probeDt.q N 1 ▶ p.diff 0 u

theorem Y_eq (u : P.Av IdS) :
    N.Y p u = Tester.top.q N.scrub 1 ▶ u - cancel.q N.scrub 1 ▶ N.scrub.probe p u := by
  simp only [Y, test0, test1, Pen.scrub_q, y0, y1, Pen.sub_q, Pen.neg_q, Pen.prod_q,
    Pairing.sub_left, Pairing.neg_left, star_play, probe, Pairing.add_right]
  abel

theorem probe_J (v : P.Av (Fin 4)) :
    N.probe p (Body.J.send N p v) = Tester.response.q N 1 ▶ v := by
  have hz : probeDt.q N 1 ▶ p.diff 0 (Body.J.d1.q N 1 ▶ p.diff 0 v) = 0 := by
    rw [temporal, star_play, p.diff_play, Q.D_const, Pairing.zero_left, zero_add, ← star_play,
      probeDt_inc, Pairing.zero_left]
  rw [probe, Body.send, Arr.add, Pairing.add_right, Pairing.add_right, hz, add_zero,
    p.diff_play, Pairing.add_right]
  -- The remaining velocity terms cancel.
  simp only [Tester.response, Pen.add_q, Pen.prod_q, Pen.dt_q, Coin.push_one, ← star_play,
    probe0_time, Pairing.add_left, Pairing.neg_left]
  abel

-- The Lie operator only reads g and z.

theorem J_scrub (v : P.Av (Fin 4)) :
    Body.J.send N.scrub p v = Body.J.send N p v := by
  obtain ⟨_, hv⟩ := Pitch.Phys.exists_phys p v
  exact (hv.J N.scrub).eq (hv.J N)

/-- The tester kills pure gauges. Velocity is not constrained. -/
theorem Y_J (v : P.Av (Fin 4)) :
    N.Y p (Body.J.send N p v) = 0 := by
  rw [Y_eq, ← J_scrub, probe_J, ← star_play, cancel_response,
    Body.send, Pairing.add_right, temporal, star_play, star_play]
  rw [← star_play (b := Q.const _ (cx inc)), top_inc, Pairing.zero_left, add_zero, sub_self]

end Gauge

theorem gen_miss (u : P.Av IdS) :
    p.diff 0 (reading.q N 1 ▶ u) =
    gen.q N 1 ▶ reading.q N 1 ▶ u + reading.q N 1 ▶ N.miss .e p u := by
  rw [p.diff_play, ← star_play, ← evolution, Coin.push_one, N.fold_miss .e]

theorem graph_write (f : P.Av BIndex) (hf : p.diff 0 f = gen.q N 1 ▶ f) :
    N.Graph .e p (writing.q N 1 ▶ f) := by
  unfold Graph
  rw [p.diff_play, hf]
  rw [← star_play, ← star_play, ← evolution', Coin.push_one, Pairing.add_left]

namespace Graph

variable {N p}

theorem Y (h : N.Graph .e p u) :
    grab[.y] ▶ reading.q N 1 ▶ u = N.Y p u := by
  rw [N.Y_miss, h.miss_zero, Pairing.zero_right, add_zero]

theorem C_eq (h : N.Graph .e p u) :
    grab[.c] ▶ reading.q N 1 ▶ u = normalizeC.q N 1 ▶ Body.C.send N p u := by
  rw [N.C_miss p, h.miss_zero, Pairing.zero_right, sub_zero]

theorem gen_eq (h : N.Graph .e p u) :
    p.diff 0 (reading.q N 1 ▶ u) = gen.q N 1 ▶ reading.q N 1 ▶ u := by
  rw [gen_miss, h.miss_zero, Pairing.zero_right, add_zero]

end Graph
end Node

theorem Node.Graph.response {N : Node P} {p : Pitch P} {v : P.Av (Fin 4)}
    (hv : N.Graph .x p v) :
    grab[.x] ▶ reading.q N 1 ▶ Body.J.send N p v = response.q N 1 ▶ v := by
  rw [← star_play, X_row, Frame.response, Pen.prod_q, star_play,
    Body.send_miss _ _ _ .x, hv.miss_zero, Pairing.zero_right, add_zero]

/-! ## Passing to a neat real system

`Clean m` bounds residuals of the low background. Interpolate;
the real `Neat` hypotheses then hold on the spot (the amplitude
cell). Differential intertwining estimates for approximate vacuum
then apply.
-/

namespace Node
open scoped ER.PolyRel.Tactic

variable (N : Node P)

theorem ok_F : P.mat.OK (2 * P.ℓ) (N.g.fr.F N.g.g) := by
  refine (N.geo.graded (f := fun j => j.F j.u j.r) 2 ?_ ?_).okMat.mono (by cash P)
  · intro j hj
    polysmooth
    · exact Inp.smooth_u (Inp.good_of_temporal hj).1
    · exact Inp.smooth_r (Inp.good_of_temporal hj)
  · intro s j
    unfold Inp.u Inp.r
    rw [Inp.scale_g, Inp.F_scale]

theorem ok_C : P.mat.OK P.ℓ (N.g.fr.C N.g.g) := by
  refine (N.geo.graded (f := fun j => j.C j.u) 1 ?_ ?_).okMat.mono (by cash P)
  · intro j hj
    polysmooth
    exact Inp.smooth_u (Inp.good_of_temporal hj).1
  · intro s j
    unfold Inp.u
    rw [Inp.scale_g, Inp.C_scale, pow_one]

theorem nondegenerate (hx : P.amp.cell x) :
    S.K.Lo 0 (tensor N.g.g x).det ∧ S.K.Lo 0 ((tensor N.g.g x).inv 0 0) := by
  obtain ⟨s, hc, hs⟩ := (N.fits.atBox (ball_box hx)).valid
  let g : Mat 4 := unpack s.1.1
  have ht : Temporal g := hs.metric
  have hu : Continuous (fun x : Ten ℝ => unpack x) :=
    continuous_pi fun _ => continuous_pi fun _ => continuous_apply _
  have hg : Cv (tensor N.g.g x) g :=
    hu.continuousAt.tendsto.comp hc.fst_nhds.fst_nhds
  have hd := ht.lorentz.det
  refine ⟨(Scale.Mag.of_tendsto (Mat.continuous_det.continuousAt.tendsto.comp hg) hd).lo, ?_⟩
  have hp : Continuous (fun A : Mat 4 => A 0 0) :=
    (continuous_apply 0).comp (continuous_apply 0)
  exact (Scale.Mag.of_tendsto
    (hp.continuousAt.tendsto.comp ((Mat.continuousAt_inv hd).tendsto.comp hg))
    (show g.inv 0 0 ≠ 0 from by
      simpa [Mat.bil, Mat.mv, dtCov, Pi.single_apply, mul_ite, ite_mul] using ht.neg.ne)).lo

end Node

section
open scoped Dominance
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {f : ℋ (X 4 → A)}

theorem Pad.OK.spot (h : P.mat.OK a f) : P.amp.OK a f := by
  intro x hx
  exact (h x (ball_box hx).1).cost (fun _ =>
    show S.K.g.Dom (S.K.val ^ P.d) (S.K.val ^ (0.63 * S.r)) from by dominance [P.small, P.pos])

theorem Pad.OK.spot_sym (h : P.amp.OK a f) (hx : P.amp.cell x) :
    S.K.Sym P.ℓ a f x :=
  (h x hx).cost (fun _ => show S.K.g.Dom (S.K.val ^ (0.63 * S.r)) _ from
    by dominance [P.lower, P.pos])

theorem Pad.OK.renew_spot (h : P.mat.OK a f) (ha : 0 ≤ a) (hc : P.mat.Cost m f)
    (hx : P.amp.cell x) :
    S.K.Sym P.ℓ (min m 0 + a) f x := by
  apply spot_sym _ hx
  apply Cost.renew _ (P.ball_round _) h.spot.modt
  intro y hy
  rcases le_total m 0 with hm | hm
  · exact (hc _ (ball_box hy).1).mono (by price)
  · exact (h.spot.cost _ hy).mono (by price)

end

theorem Node.neat (N : Node P) (hc : P.Clean m N.g) (hx : P.amp.cell x) :
    Frozen.Neat S.K P.ℓ (min m 0) N.g.fr N.g.g x where
  tolerance := min_le_right ..
  metric := N.geo.metric.okMat.spot.spot_sym hx
  aux := (N.geo.film.snd.fst.okMat.mono (by cash P)).spot.spot_sym hx
  lam := (N.geo.film.snd.snd.fst.okMat.mono (by cash P)).renew_spot (by cash P)
    (fun y hy => Scale.Bd.zero.congr ((hc.lam y hy).mono Eq.symm)) hx
  f := (N.geo.film.snd.snd.snd.okMat.mono (by cash P)).renew_spot (by cash P) hc.stress hx
  det := (N.nondegenerate hx).1
  time := (N.nondegenerate hx).2
  closed w := by
    have h := Pad.nhds hx (p := fun y => N.g.fr.curlZ y = 0) fun y hy => by
      evt [hc.closed y (ball_box hy).1] with he
      funext i j
      exact sub_eq_zero.mpr (he i j)
    exact Scale.Negl.zero.congr (h.mono fun he =>
      ((pds_congr (g := fun _ => 0) w he).trans (pds_zero _)).symm)
  equation := N.ok_F.renew_spot (by cash P) hc.residual hx
  constraint := N.ok_C.renew_spot (by cash P) hc.constraint hx

/-! ## Intertwining on one branch -/

variable {N : Node P} {p : Pitch P} {u : P.Av IdS} {v : P.Av (Fin 4)}

namespace Node.Graph

theorem c_wave (h : N.Graph Rule.e p u) (hu : u.Bd a) (hp : N.tuned p)
    (hc : P.Clean m N.g) :
    (N.miss Rule.c p (Body.C.send N p u)).Bd (a + m + 2 * P.ℓ) := by
  obtain ⟨w, ht⟩ := Pitch.Phys.exists_phys p u
  have hs := ((ht.linC N).cF N).rp_bd fun r _ hx => by
    simp only [rp_cpx]
    refine (N.neat hc hx).c_wave (ht.rp_sym hu r hx) ?_
    simpa only [rp_cpx] using (ht.linF N).rp_sym (by rw [h.sound_zero]; exact Q.bd_zero) r hx
  exact (N.miss_sound _ _ hp hs).mono (by price)

theorem x_wave (h : N.Graph Rule.x p v) (hv : v.Bd a) (hp : N.tuned p)
    (hc : P.Clean m N.g) :
    (N.miss Rule.e p (Body.J.send N p v)).Bd (a + m + 2 * P.ℓ) ∧
    (Body.C.send N p (Body.J.send N p v)).Bd (a + m + 2 * P.ℓ) := by
  obtain ⟨w, ht⟩ := Pitch.Phys.exists_phys p v
  have hxw r x hx := (N.neat (x := x) hc hx).x_wave (ht.rp_sym hv r hx)
    (by simpa only [rp_cpx] using
      (ht.xF N).rp_sym (by rw [h.sound_zero]; exact Q.bd_zero) r hx)
  have hs := ((ht.J N).linF N).rp_bd fun r x hx => by
    simp only [rp_cpx]
    exact (hxw r x hx).1
  have hs' := ((ht.J N).linC N).rp_bd fun r x hx => by
    simp only [rp_cpx]
    exact (hxw r x hx).2
  exact ⟨(N.miss_sound _ _ hp hs).mono (by price), hs'.mono (by price)⟩

end Node.Graph

/-! ## The constraint row

`cGen` would govern a solution's c-coordinates if their
unnormalized version — linear constraint — evolved by its own
wave velocity rule without error. Thus on any pure-branch solution
`cRow` applied to read-coordinates is small. Infer the bound on
symbol itself by `Node.test` (WKB realization). The new columns
of `gen` in c from non-c are thus small (`c_leak`).
-/

variable [Fintype ι] [Fintype κ]

theorem Pitch.diff_grab (p : Pitch P) (i : ι → BIndex) (u : P.Av BIndex) :
    p.diff 0 (grab[i] ▶ u) = grab[i] ▶ p.diff 0 u := by
  rw [diff_play, Q.D_const, Pairing.zero_left, zero_add]

namespace Node
open scoped Pad.Q

def cGen (N : Node P) :=
  (Q.D (.inl 0) (normalizeC.q N 1) + normalizeC.q N 1 ⊚ N.vel .c 1) ⊚
    normalPair.inv.q N 1

def cRow (N : Node P) :=
  grab[.c] ⊚ gen.q N 1 - N.cGen ⊚ grab[.c]

theorem Graph.cRow_eq (h : N.Graph .e p u) :
    N.cRow ▶ reading.q N 1 ▶ u =
      normalizeC.q N 1 ▶ N.miss .c p (Body.C.send N p u) := by
  rw [cRow, Pairing.sub_left, star_play, star_play,
    ← h.gen_eq, ← p.diff_grab, h.C_eq, p.diff_play]
  rw [← star_play, cGen, star_assoc, normalPair.inv_prod, star_unit, N.fold_miss .c,
    add_sub_cancel_left]

theorem Graph.cRow_bd (h : N.Graph .e p u) (hu : u.Bd a) (hp : N.tuned p)
    (hc : P.Clean m N.g) :
    (N.cRow ▶ reading.q N 1 ▶ u).Bd (a + m + 3 / 2 * P.ℓ) := by
  rw [h.cRow_eq]
  est [h.c_wave hu hp hc]; price

theorem has_gen_part (N : Node P) (i : ι → BIndex) (j : κ → BIndex) :
    (grab[i] ⊚ gen.q N 1 ⊚ plant[j]).Has
      (fun z => (gen.fn (S := S) N.g 1 z).submatrix i j) := by
  rw [Coin.const_right, Coin.const_left]
  refine Q.Has.congr (by est) fun z _ => Ev.all ?_
  intro
  change sel i * gen.fn (S := S) N.g 1 z * put j = _
  rw [sel_mul, mul_put]
  rfl

/-- Small leakage from the nonconstraint columns into c. -/
theorem c_leak (N : Node P) (hc : P.Clean m N.g)
    (j : ι → BIndex) (hj : ∀ i k, BIndex.c i ≠ j k) :
    S.K.Bd (m + P.ℓ) ((gen.fn (S := S) N.g 1 P.z).submatrix BIndex.c j) := by
  refine N.test .e (N.cRow ⊚ reading.q N 1) (writing.q N 1 ⊚ plant[j]) (by est) ?_
    (f := fun z => (gen.fn (S := S) N.g 1 z).submatrix BIndex.c j) ?_
  · intro u hu h
    rw [star_play]
    exact (h.cRow_bd hu N.tuned_pitch hc).mono (by price)
  · have he : grab[.c] ⊚ plant[j] = 0 := by
      rw [Coin.const_left]
      leafwise
      change sel BIndex.c * put j = 0
      rw [sel_mul]
      ext i k : 2
      exact Matrix.one_apply_ne (hj i k)
    rw [star_assoc, ← star_assoc (a := reading.q N 1), read_write, unit_star, cRow,
      Pairing.sub_left, star_assoc (a := N.cGen), he, Pairing.zero_right, sub_zero]
    exact N.has_gen_part _ j

/-! ## The gauge column

Start with graph solution of gauge-field equation. Then
* J sends it to approximate graph solution with small linear
  constraint. Thus c read small.
* The tester kills J. Thus y read small.
* Thus read concentrated on pure x part, which we know via
  `Frame.response` (elliptic).
* Reading evolves by `gen` up to small error. So small y part
  persists in derivative; `gen` thus leaks little x → y.

Again `Node.test` makes the inference at symbol level rigorous.
-/

namespace Graph

variable (h : N.Graph .x p v) (hv : v.Bd a) (hp : N.tuned p) (hc : P.Clean m N.g)
include h hv hp hc

theorem read_y :
    (grab[.y] ▶ reading.q N 1 ▶ Body.J.send N p v).Bd (a + m + 3 / 2 * P.ℓ) := by
  have he := N.Y_miss p (Body.J.send N p v)
  rw [Y_J] at he
  rw [eq_neg_of_add_eq_zero_left he.symm]
  est [(h.x_wave hv hp hc).1]; price

theorem read_c :
    (grab[.c] ▶ reading.q N 1 ▶ Body.J.send N p v).Bd (a + m + 3 / 2 * P.ℓ) := by
  rw [N.C_miss p]
  obtain ⟨hm, hs⟩ := h.x_wave hv hp hc
  est; price

theorem only_x :
    (plant[.x] ▶ Frame.response.q N 1 ▶ v - reading.q N 1 ▶ Body.J.send N p v).Bd
      (a + m + 3 / 2 * P.ℓ) := by
  rw [← play_part (reading.q N 1 ▶ _), ← h.response, sub_add_eq_sub_sub_swap, sub_self, zero_sub]
  est [h.read_c hv hp hc, h.read_y hv hp hc]; price

theorem gen_y :
    (grab[.y] ▶ gen.q N 1 ▶ reading.q N 1 ▶ Body.J.send N p v).Bd (a + m + 5 / 2 * P.ℓ) := by
  rw [eq_sub_of_add_eq (N.gen_miss p (Body.J.send N p v)).symm]
  rw [Pairing.sub_right, ← p.diff_grab]
  est [h.read_y hv hp hc, (h.x_wave hv hp hc).1]; price

end Graph

/-- Gauge-column leakage criterion. -/
theorem x_leak (N : Node P) (hc : P.Clean m N.g)
    {t : P.pad.Q (Mx ι BIndex)} (ht : t.Bd d)
    (he : ∀ v : P.Av (Fin 4), v.Bd (-(3 / 2) * P.ℓ) → N.Graph .x N.pitch v →
      (t ▶ reading.q N 1 ▶ Body.J.send N N.pitch v).Bd (m + d))
    {f : ℋ (Symbol ι (Fin 4))} (hf : (t ⊚ plant[.x]).Has f) :
    S.K.Bd (m + d) (f P.z) := by
  refine N.test .x (t ⊚ plant[.x] ⊚ response.q N 1) (responsePair.inv.q N 1)
    (by est) ?_ (f := f) ?_
  · intro v hv h
    rw [star_play, star_play,
      ← sub_add_cancel (plant[.x] ▶ _) (reading.q N 1 ▶ Body.J.send N N.pitch v), Pairing.add_right]
    est [he v hv h, h.only_x hv N.tuned_pitch hc]; price
  · rwa [star_assoc, responsePair.prod_inv, star_unit]

theorem yx_leak (N : Node P) (hc : P.Clean m N.g) :
    S.K.Bd (m + P.ℓ) ((gen.fn (S := S) N.g 1 P.z).submatrix BIndex.y BIndex.x) := by
  refine N.x_leak hc (f := fun z => (gen.fn (S := S) N.g 1 z).submatrix BIndex.y BIndex.x)
    ?_ ?_ (N.has_gen_part _ _)
  · est; price
  · intro v hv h
    rw [star_play]
    exact (h.gen_y hv N.tuned_pitch hc).mono (by price)

end Node

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet
