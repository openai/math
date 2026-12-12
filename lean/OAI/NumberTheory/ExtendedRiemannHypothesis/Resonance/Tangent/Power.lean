module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Multiply
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Action
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Circuit
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Derived
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Geometry.Support
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Geometry.Tactic

/-!
# Recovering the power

We apply filtered multiplication to each pair of bins, linearity across
the fans, and controller compatibility across the two branches. Then
cancel the lower packet in the graded quotient: we can even do this
locally, at each stage independently, because the product we compare
to is already made of two upward factors.

Thus in the quotient the pulse computes an ordinary power: the power
of a single representative.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
open OAI.NumberTheory.Transcendence.Tensor (Plane)

open Probes (Depth)

variable {q : ℕ} {p : Params q} {l : Tangent p p.psi} {E : Type} {D : Depth q E}
  {n : ℕ} {V : View Plane E} {s : Setup p V n (ZMod q)}

/-- Held vectors get their cell support; derived vectors at the relevant
degrees and heights are ready. -/
structure Context (s : Setup p V n (ZMod q)) (D : Depth q E) : Prop where
  cell : ∀ {U : Cell} {x : Sig n E (ZMod q)}, Held V U x → Deep p (lift D x) U.support
  ready : ∀ {i h : ℕ} {x}, Derived s i h x → i ≤ p.k → h ≤ 4 * p.k → Ready p D i x

variable {i h : ℕ} {x y : Sig n E (ZMod q)} {U : Cell}

namespace Context

variable (t : Context s D)

include t

theorem permWall : PermWall p D s.ctrl := by
  intro j
  let z := fun a => permEntry (ZMod q) s.ctrl a j
  have hz : Held V p.S z := fun a =>
    s.hctrl.map fun π => if j = π.symm a then 1 else 0
  exact (t.cell hz).mono p.S_lower

theorem wall_off {b : p.Bin} (hx : Held V (U ⊔ s.walls.poly b) x) :
    High p (lift D x) (off b) :=
  (t.cell (hx.mono le_sup_right)).high fun P h => h.2.trans (s.walls.wall b P h.1)

private theorem slope_tight (l : Tangent p p.psi) (hx : Ready p D i x)
    (hw : Held V U x) {S : Set Plane}
    (h : ∀ {P : Plane}, p.eta ≤ P 0 → U.support P ≤ p.B ^ 4 → P ∈ S) :
    l.Tight i (l.rep D i x) S := by
  refine (hx.tighten l ?_).enlarge Set.inter_subset_right
  refine (t.cell hw).high fun P hp => le_of_not_ge fun hs => hp.2 (h ?_ hs)
  exact le_trans (by pulse_bound p) (zone_one hx.pos hp.1)

theorem slope_up (l : Tangent p p.psi) (hx : Ready p D i x) (hw : Held V p.Kup x) :
    l.Tight i (l.rep D i x) (up p) :=
  t.slope_tight l hx hw fun h hs => (p.Kup_slope h hs).le

theorem slope_down (l : Tangent p p.psi) (hx : Ready p D i x) (hU : U = p.Kin ∨ U = p.Kdown)
    (hw : Held V U x) : l.Tight i (l.rep D i x) (down p) := by
  refine t.slope_tight l hx hw ?_
  rcases hU with rfl | rfl
  · exact fun h hs => (p.Kin_slope h hs).le
  · exact fun h hs => (p.Kdown_slope h hs).le

theorem upper (l : Tangent p p.psi) (hx : Ready p D i x) (hw : Held V p.Kup x) :
    l.Tight i (l.rep D i x) {P | 0 ≤ P 1} := by
  refine ((hx.tight l).inter (t.slope_up l hx hw)).enlarge ?_
  rintro P ⟨hz, hs⟩
  have := (le_div_iff₀ (zone_pos hx.pos hz)).mp
    (show 0 ≤ slope P from le_trans (by linarith [p.g_pos]) hs)
  rwa [zero_mul] at this

theorem lower (l : Tangent p p.psi) (hx : Ready p D i x) (hw : Held V p.Kdown x) :
    l.Tight i (l.rep D i x) {P | P 1 < 0} := by
  refine ((hx.tight l).inter (t.slope_down l hx (.inr rfl) hw)).enlarge ?_
  rintro P ⟨hz, hs⟩
  have hn : slope P < 0 := lt_of_le_of_lt hs (by linarith [p.g_pos])
  have := (div_lt_iff₀ (zone_pos hx.pos hz)).mp hn
  rwa [zero_mul] at this

/-- Branch output represents the product. -/
theorem branch (l : Tangent p p.psi) (hik : i + 1 ≤ p.k) (hh : h + 1 ≤ 4 * p.k)
    (hU : U = p.Kin ∨ U = p.Kdown) {g : Branch p n E (ZMod q)}
    (hg : g.Valid V s.walls U x y) (dx : Derived s 1 h x) (dy : Derived s i h y) :
    l.Cong (i + 1) (l.rep D (i + 1) (g.out (i + 1))) (l.rep D 1 x * l.rep D i y) := by
  have hcom : p.Kcom ≤ U := by
    rcases hU with rfl | rfl
    · exact p.Kcom_le_Kin
    · exact p.Kcom_le_Kdown
  have rx := t.ready dx (by omega) (by omega)
  have ry := t.ready dy (by omega) (by omega)
  have rout := t.ready (hg.derived_out hcom dx dy) hik hh
  have rb b := t.ready (hg.derived_x hcom dx b) rx.le (by omega)
  have rc c := t.ready (hg.derived_y dy c) ry.le (by omega)
  have rw' b c w (hw : w ∈ retained (i + 1) b c) :=
    t.ready (hg.derived_w hcom dx dy (mem_retained.mp hw)) hik hh
  -- Expand both factors into packet representatives.
  have mx : l.Cong 1 (l.rep D 1 x) (∑ b, l.rep D 1 (g.x b)) := by
    apply rx.cong
    rw [← hg.sum_x]
    exact Models.sum fun b _ => (rb b).models l
  have my : l.Cong i (l.rep D i y) (∑ c, l.rep D i (g.y c)) := by
    apply ry.cong
    rw [← hg.sum_y]
    exact Models.sum fun c _ => (rc c).models l
  -- Expand the output similarly, and compare at each pair of bins.
  refine (rout.cong (Models.sum fun b _ =>
    Models.sum fun c _ => Models.sum fun w hw => (rw' b c w hw).models l)).trans ?_
  have hm := mx.mul my
  rw [add_comm 1 i] at hm
  simp_rw [Finset.sum_mul, Finset.mul_sum] at hm
  refine (Cong.sum fun b _ => Cong.sum fun c _ => ?_).trans hm.symm
  exact multiply hik (rb b) (rc c)
    (t.wall_off (hg.held_x b)) (t.wall_off (hg.held_y c))
    (t.slope_down l (rb b) hU ((hg.held_x b).mono le_sup_left))
    (t.slope_up l (rc c) ((hg.held_y c).mono le_sup_left))
    (fun _ => mem_retained) (rw' b c)
    (fun w => t.wall_off (hg.held_w b c w)) (hg.sum_w b c)

variable {u a v : Sig n E (ZMod q)} {f : Fork p n E (ZMod q)}

theorem ready_u (hr : Run s u a i v) : Ready p D 1 u :=
  t.ready hr.derived_u p.k_pos (by have := p.k_pos; omega)

theorem ready_v (hr : Run s u a i v) (hik : i ≤ p.k) : Ready p D i v :=
  t.ready hr.derived hik (by omega)

/-- The two branches combine to one multiplication. -/
theorem fork (l : Tangent p p.psi) (hr : Run s u a i v)
    (hf : f.Valid s a v) (hik : i + 1 ≤ p.k) :
    l.Cong (i + 1) (l.rep D (i + 1) (f.raw s.ctrl (i + 1))) (l.rep D 1 u * l.rep D i v) := by
  -- Branch inputs, at height 3i+1.
  have dY : Derived s 1 (3 * i + 1) s.Y := Derived.input.mono (by omega)
  have dinv := hr.derived.perm s.hctrl_inv
  have da := hr.derived_a.mono (show 1 ≤ 3 * i + 1 by omega)
  have dv := hr.derived.mono (Nat.le_succ _)
  have rY := t.ready dY p.k_pos (by omega)
  have rb := t.ready s.derived_b p.k_pos (by omega)
  have ra := t.ready da p.k_pos (by omega)
  have rv := t.ready_v hr (by omega)
  have rinv := t.ready dinv rv.le (by omega)
  -- First branch, after permutation, represents b times v.
  have df := hf.fst.derived_out p.Kcom_le_Kin dY dinv
  have rf := t.ready df hik (by omega)
  have rp := t.ready (df.perm s.hctrl) hik (by omega)
  have first : l.Cong (i + 1) (l.rep D (i + 1) (scramble s.ctrl (f.fst.out (i + 1))))
      (l.rep D 1 s.b * l.rep D i v) := by
    refine (rf.action l rp t.permWall).trans ?_
    have br := t.branch l hik (by omega) (.inl rfl) hf.fst dY dinv
    refine (br.action t.permWall).trans ?_
    rw [map_mul, add_comm i 1]
    refine (rY.action l rb t.permWall).symm.mul ?_
    simpa only [act_inv, RingEquiv.apply_symm_apply] using
      (rv.action l rinv t.permWall.inv).action t.permWall
  -- Second branch represents a times v. Combine.
  have rs := t.ready (hf.snd.derived_out p.Kcom_le_Kdown da dv) hik (by omega)
  have second := t.branch l hik (by omega) (.inr rfl) hf.snd da dv
  have rr := t.ready (hr.derived_raw hf) hik (by omega)
  refine (rr.cong ((rp.models l).sub (rs.models l))).trans ((first.sub second).trans ?_)
  rw [← sub_mul, add_comm i 1]
  refine Cong.mul ?_ (rv.tight l).reflCong
  apply Cong.symm
  apply (t.ready_u hr).cong
  rw [← show s.b - a = u by rw [← hr.initial.add_eq, add_sub_cancel_right]]
  exact (rb.models l).sub (ra.models l)

/-- The gap split of an already upper-localized result preserves it
modulo the ideal: possible shallowness of the difference would have to
be simultaneously upstairs and downstairs. -/
theorem gap {z : Sig n E (ZMod q)}
    (hz : Ready p D i z) (hx : Ready p D i x) (hy : Ready p D i y)
    (sp : Gap p V z x y) (h : l.Tight i (l.rep D i z) {P | 0 ≤ P 1}) :
    l.Cong i (l.rep D i x) (l.rep D i z) := by
  have hc : l.Cong i (l.rep D i y) (l.rep D i z - l.rep D i x) := by
    apply hy.cong
    rw [← show z - x = y by rw [← sp.add_eq, add_sub_cancel_left]]
    exact (hz.models l).sub (hx.models l)
  apply Cong.symm
  refine ⟨h.univ, ?_⟩
  exact ((hc.tight (t.lower l hy sp.held_down)).inter (h.sub (t.upper l hx sp.held_up))).enlarge
    (fun P hp => not_lt_of_ge (show 0 ≤ P 1 from hp.2) hp.1)

theorem step (l : Tangent p p.psi) (hr : Run s u a i v)
    (hf : f.Valid s a v) (hik : i + 1 ≤ p.k)
    (sp : Gap p V (f.raw s.ctrl (i + 1)) x y) :
    l.Cong (i + 1) (l.rep D (i + 1) x) (l.rep D 1 u * l.rep D i v) := by
  have dz := hr.derived_raw hf
  have rz := t.ready dz hik (by omega)
  have rx := t.ready (dz.gap sp) hik (by omega)
  have ry := t.ready (dz.gap_down sp) hik (by omega)
  have hf' := t.fork l hr hf hik
  refine (t.gap rz rx ry sp (hf'.symm.tight ?_)).trans hf'
  rw [add_comm i 1]
  exact (t.upper l (t.ready_u hr) hr.initial.held_up).mul
    (t.upper l (t.ready_v hr (by omega)) hr.held) fun P hp Q hq =>
      show 0 ≤ P 1 + Q 1 from add_nonneg hp hq

theorem run (l : Tangent p p.psi) (hr : Run s u a i v) (hik : i ≤ p.k) :
    l.Cong i (l.rep D i v) ((l.rep D 1 u) ^ i) := by
  induction hr with
  | start sp =>
    rw [pow_one]
    exact ((t.ready_u (.start sp)).tight l).reflCong
  | step prev hf sp ih =>
    refine (t.step l prev hf hik sp).trans ?_
    rw [pow_succ', Nat.add_comm _ 1]
    exact ((t.ready_u prev).tight l).reflCong.mul (ih (by omega))

theorem raw (l : Tangent p p.psi) (hr : Run s u a i v)
    (hf : f.Valid s a v) (hik : i + 1 ≤ p.k) :
    l.Cong (i + 1) (l.rep D (i + 1) (f.raw s.ctrl (i + 1))) ((l.rep D 1 u) ^ (i + 1)) := by
  refine (t.fork l hr hf hik).trans ?_
  rw [pow_succ', Nat.add_comm i 1]
  exact ((t.ready_u hr).tight l).reflCong.mul (t.run l hr (by omega))

/-- **Power in the graded quotient** (t:power, final degree). -/
theorem power (l : Tangent p p.psi) {o : Sig n E (ZMod q)} (ho : Pulse s o) :
    Ready p D p.k o ∧ ∃ u a, Gap p V s.b u a ∧ Ready p D 1 u ∧
      l.Cong p.k (l.rep D p.k o) ((l.rep D 1 u) ^ p.k) := by
  refine ⟨t.ready ho.derived le_rfl (by omega), ?_⟩
  rcases ho with ⟨_, ⟨u, a, _, hr, hf⟩, rfl⟩
  refine ⟨u, a, hr.initial, t.ready_u hr, ?_⟩
  have e := Nat.sub_add_cancel p.k_pos
  simpa only [e] using t.raw l hr hf e.le

end Context

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
