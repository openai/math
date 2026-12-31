module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Tape
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailUpgrade
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMist
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.ChartAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobPeriodicPhys
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.ProfileAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.OrbitBound
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsUniform
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.SecondRobustPolyBase
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.WorldImpl
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Step
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobCBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Realizing playback from pinned targeting [V M2.1]

For a real history (a `Script`), tile the future with the actuator
variations induced by its free trajectories, and together with its
acceleration make a target. Pinned targeting gives a response;
subtract off the free trajectories and apply the seam dual. This
produces a `Replayable` sequence. Thus `Playback` holds, as required for
`Playback.shade` in `Tape`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned

set_option autoImplicit false
noncomputable section

open Focus Aug Set Filter Pencil
open Aug renaming work_working → wk

variable {c : Source.Config} {j : Job c} {v : j.Venue}
  {K : Scale} {p : ℋ (Play c)} {w : ℋ ℂ} {ℓ : ℋ (Covector c)}

namespace Replay
open scoped Accelerate FastAdditive
open Pinned.Tape

/-! ## Real arcs

Represent full evolution on a physical block. We use these relations
without regularity or bounds on their accelerations; only the error
accelerations have to be admissible feeds.
-/

def block (q : Play c) (n : ℕ) := Icc (seam q n) (seam q (n+1))

/-- Like `Holds` for the acceleration-only linear snap, but without
projector normalization. -/
structure Sign (q : Play c) (x : Run c ℝ) (t : ℝ) (y : State c) : Prop where
  has : y.Has (work c)
  agrees : Snap.Agree (q.slice t) (q.linSnap 0 x t).ofReal y.decode

def Arc (q : Play c) (n : ℕ) (f : ER.TenF) (y z : State c) : Prop :=
  ∃ x : Run c ℝ, q.Lin (block q n) (.ofForce f) x ∧
    Sign q x (seam q n) y ∧ Sign q x (seam q (n+1)) z

theorem step {q : Play c} (hq : q.Host) (n : ℕ) : seam q n < seam q (n+1) := by
  rw [seam_step]
  exact lt_add_of_pos_right _ hq.stage.pos

theorem can_read {q : Play c} (hq : q.Host) (n : ℕ) : q.CanRead false (block q n) := by
  simpa only [Int.cast_natCast] using!
    Play.canRead_left (free := false) hq.stage.pos n (seam q (n+1))

local macro "to_leaves" : tactic =>
  `(tactic| repeat' first | apply Prod.ext | apply funext | intro)

theorem snap_sub (a b : Snap c ℝ) : Snap.ofReal (a-b) = a.ofReal - b.ofReal := by
  to_leaves <;> exact Complex.ofReal_sub ..

theorem snap_smul (a : Snap c ℝ) (r : ℝ) :
    Snap.ofReal (r • a) = (r : ℂ) • a.ofReal := by
  to_leaves <;> exact Complex.ofReal_mul ..

section
variable [c.Ready] {q : Play c} {n : ℕ} {f f' : ER.TenF} {y y' z z' : State c}
    {I : Set ℝ} {x x' : Run c ℝ} {t : ℝ}
    (hq : q.Host)
include hq

theorem Sign.sub (h : Sign q x t y) (h' : Sign q x' t y')
    (hx : q.Reg I c.W x) (hx' : q.Reg I c.W x') (ht : t ∈ I) :
    Sign q (x - x') t (y - y') := by
  refine ⟨h.has.sub h'.has, ?_⟩
  rw [State.decode_sub five_work h.has h'.has]
  refine Snap.Agree.trans ?_ (h.agrees.sub h'.agrees)
  rw [← snap_sub]
  apply Snap.agree_real.mpr
  simpa using hq.linSnap_sub (u := 0) (v := 0) .zero hx ht .zero hx'

theorem Sign.smul (h : Sign q x t y) (hx : q.Reg I c.W x) (ht : t ∈ I) (r : ℝ) :
    Sign q (r • x) t ((r : ℂ) • y) := by
  refine ⟨h.has.smul _, ?_⟩
  rw [State.decode_smul five_work h.has]
  refine Snap.Agree.trans ?_ (h.agrees.smul _)
  rw [← snap_smul]
  apply Snap.agree_real.mpr
  simpa using hq.linSnap_smul (u := 0) .zero hx ht r

theorem Arc.sub (h : Arc q n f y z) (h' : Arc q n f' y' z') :
    Arc q n (f - f') (y - y') (z - z') := by
  obtain ⟨x, hx, hy, hz⟩ := h
  obtain ⟨x', hx', hy', hz'⟩ := h'
  refine ⟨_, ?_, hy.sub hq hy' hx.reg hx'.reg (left_mem_Icc.mpr (step hq _).le),
    hz.sub hq hz' hx.reg hx'.reg (right_mem_Icc.mpr (step hq _).le)⟩
  have e : Feed.ofForce f - Feed.ofForce f' = Feed.ofForce (f-f') :=
    Prod.ext (sub_self _) (Prod.ext (sub_self _) rfl)
  rw [← e]
  exact hx.sub hx' hq (can_read hq n)

theorem Arc.smul (h : Arc q n f y z) (r : ℝ) :
    Arc q n (r • f) ((r : ℂ) • y) ((r : ℂ) • z) := by
  obtain ⟨x, hx, hy, hz⟩ := h
  refine ⟨_, ?_, hy.smul hq hx.reg (left_mem_Icc.mpr (step hq _).le) r,
    hz.smul hq hx.reg (right_mem_Icc.mpr (step hq _).le) r⟩
  have e : r • Feed.ofForce f = Feed.ofForce (r • f) :=
    Prod.ext (smul_zero _) (Prod.ext (smul_zero _) rfl)
  rw [← e]
  exact hx.smul hq (can_read hq n) _

theorem Arc.end_cost (h : Arc q n f y z) (hf : q.Admits (work c) (.ofForce f))
    (l : Covector c) (hl : ∀ u v : State c, u.Has (work c) → v.Has (work c) →
      Snap.Agree (q.slice 0) u.decode v.decode → l u = l v) :
    l z = l (q.propR false 0 q.L ((Feed.ofForce f).shift (seam q n)) 0) + l (q.mon y) := by
  obtain ⟨x, hx, hy, hz⟩ := h
  have s (k : ℕ) : q.slice (seam q k) = q.slice 0 := by
    simpa only [nsmul_eq_mul, zero_add, seam] using hq.stage.echo.nsmul k 0
  have t : q.slice q.L = q.slice 0 := by simpa using hq.stage.echo 0
  have he : ((n : ℤ) : ℝ)*q.L = seam q n := by simp [seam]
  have hu := hx.shift (J := q.block) hq n fun a ha => by
    rw [he, add_comm]
    exact ⟨le_add_of_nonneg_right ha.1, by rw [seam_step]; exact add_le_add_right ha.2 _⟩
  have hr := hq.holds wk .step hq.stage.pos (hf.shift _) hy.has hu
    (by rw [hq.linSnap_shift, zero_add, he, ← s n]; exact hy.agrees)
    (right_mem_Icc.mpr hq.stage.pos.le)
  rw [hq.linSnap_shift, he, add_comm, ← seam_step] at hr
  rw [hl _ _ hz.has hr.has]
  · unfold Play.propR
    rw [hq.prop_split wk .step hq.stage.pos.le (hf.shift _).ofReal hy.has, map_add]
    rfl
  · have r := hr.agree
    rw [t, ← s (n+1)] at r
    rw [← s (n+1)]
    exact hz.agrees.symm.trans r

end

theorem admits {f : ER.TenF} {r : ℝ} (q : Play c) (hf : CBd (work c + 500) f r) :
    q.Admits (work c) (.ofForce f) := ⟨⟨.zero, _, hf⟩, .inl rfl⟩

theorem force_bound_real {f : ER.TenF} {r : ℝ} (hf : CBd (work c + 500) f r) :
    Feed.Bound c ∅ (work c + 500) r (.ofForce f) :=
  ⟨norm_zero.trans_le hf.nonneg,
   show tsupport (0 : Prof ℝ) ⊆ ∅ by simp, CBd.zero.mono hf.nonneg, hf⟩

/-- The summed-up Floquet step: with negligible forcing, the dual
action on the end state (weighted) agrees with that on the start
state, up to negligible error. -/
theorem capture [c.Ready] (d : Seed v K p w ℓ)
    {n : ℋ ℕ} {f : ℋ ER.TenF} {y z : ℋ (State c)}
    (hy : Test K (work c) y) (hf : Tail.CNeg K (work c + 500) f)
    (h : Ev (Arc p n f y z)) : K.Negl (w * ℓ z - ℓ y) := by
  obtain ⟨r, hr, hf⟩ := hf
  have he : K.Negl (ℓ (p.propR false 0 p.L ((Feed.ofForce f).shift (seam p n)) 0)) := by
    obtain ⟨M, hM, charge⟩ := d.charge_lab wk
    apply ((K.const_bd 2).modt.mul_negl (hM.mul_negl hr)).mono_norm
    evt [hf, charge, d.host, d.ball] with hf hc hp hb
    have g := ((force_bound_real hf).shift (seam p n)).ofReal
    have eq := hc false _ _ .step hp.stage.pos.le _ 0 _ g.force
      (.mono (HScale.bd_zero _ _) hf.nonneg)
    exact (hb _ eq.has).trans (mul_le_mul_of_nonneg_left eq.norm_le (by norm_num))
  apply ((d.weight.mul_negl he).add (d.defect hy).symm).congr
  evt [h, d.host, hf, d.agree] with h hp hf a
  rw [h.end_cost hp (admits p hf) _ a, mul_add, add_sub_assoc]

/-! ## Actual response sequence -/

theorem initial [c.Ready] {q : Play c} (hq : q.Host) {x : Run c ℝ}
    (hx : q.Reg univ c.W x)
    (past : (∀ t ≤ 0, x.slots t = 0) ∧ ∀ y : X 4, y 0 ≤ 0 → x.g y = 0) :
    Sign q x 0 0 := by
  have e : q.Same (Icc (-1) 0) x 0 :=
    ⟨fun _ ht => past.1 _ ht.2, by rintro _ ⟨_, hy, rfl⟩; exact past.2 _ hy.2.2⟩
  have w := hq.linSnap_congr (u := 0) (v := 0) (by norm_num) .zero rfl rfl
    (hx.mono (subset_univ _)) .zero e (right_mem_Icc.mpr (by norm_num))
  refine ⟨(HScale.bd_zero _ _).has, ?_⟩
  rw [State.decode_zero]
  exact Snap.agree_real.mpr (w.trans (hq.linSnap_zero _))

/-- Seam data from pinned targeting, tracing actual arcs with
negligible error in the acceleration. -/
theorem response [c.Ready] (g : World v K p) {r : ℋ Target} (hr : Admissible j K r) :
    ∃ (z : ℋ (ℕ → State c)) (e : ℋ ER.TenF),
      Ev (z 0 = 0) ∧ Tail.CNeg K (work c + 500) e ∧
      ∀ n : ℋ ℕ, Test K (work c) (z n) ∧
        Ev (Arc p n (r.force p + e) (z n) (z (n+1))) := by
  obtain ⟨x, hx⟩ := g.pins _ hr
  obtain ⟨e, ⟨_, he, he'⟩, sol⟩ := hx.lin
  obtain ⟨a, ha, slot⟩ := hx.slots 0
  obtain ⟨b, hb, tail⟩ := hx.tail
  obtain ⟨M, hM, snap⟩ := snap_estimate c _ five_work
  have : Ev (∃ z : ℕ → State c, z 0 = 0 ∧ ∀ n : ℕ, Sign p x (seam p n) (z n) ∧
      (z n).Bd (work c) (M * (a+b))) := by
    evt [slot, tail, sol, hx.past, g.host] with slot tail sol past hp
    have tail' := tail.lower (show work c ≤ c.r + 18000 by unfold work; omega)
    choose z hz using fun n => snap (seam p n) _ _ (a+b)
      (tail'.mono (le_add_of_nonneg_left slot.nonneg))
      ((slot.le _).trans (le_add_of_nonneg_right tail.nonneg))
    refine ⟨fun n => if n = 0 then 0 else z n, rfl, fun n => ?_⟩
    dsimp only
    split
    · subst n
      rw [show seam p 0 = 0 by simp [seam]]
      exact ⟨initial hp sol.1.reg past, (HScale.bd_zero _ _).mono (hz 0).1.nonneg⟩
    · exact ⟨⟨(hz n).1.has, (hz n).2.mono fun _ hy => hp.stage.small hy⟩, (hz n).1⟩
  obtain ⟨z, hz⟩ := Ev.exists_iff.mp this
  refine ⟨z, e, hz.mono And.left, ⟨_, he, he'.mono fun h => h.lower (by unfold work; omega)⟩,
    fun n => ⟨.of_bd ((K.const_bd M).modt.mul (ha.add hb)) (hz.mono fun h => (h.2 n).2), ?_⟩⟩
  evt [sol, hz]
  exact ⟨x, sol.1.mono (subset_univ _), (hz.2 _).1, (hz.2 _).1⟩

/-- All we need for playback: the readings of arcs responding to
the same (scaled) force. -/
theorem play [c.Ready] (d : Seed v K p w ℓ) {y z : ℋ (ℕ → State c)}
    (hy : ∀ n : ℋ ℕ, Test K (work c) (y n))
    {r : ℋ Target} (hr : Admissible j K r) {a : ℋ ℝ} (ha : K.Modt a)
    (h : ∀ n : ℋ ℕ, Ev (Arc p n (a • r.force p) (y n) (z n))) :
    Replayable K w (fun n => w * ℓ (z n) - ℓ (y n)) := by
  obtain ⟨x, e, h0, he, hx⟩ := response d.toWorld hr
  let b : ℋ (ℕ → State c) := fun n => (a : ℂ) • x n
  have hb (n : ℋ ℕ) : Test K (work c) (b n) :=
    (hx n).1.smul (ha.norm.mono_norm (Ev.all (by intro; simp)))
  refine ⟨fun n => ℓ (b n), ?_, ?_, ?_⟩
  · evt [h0]; simp [b, h0]
  · intro n
    exact d.ell (hb n)
  · intro n
    have arc : Ev (Arc p n (a • e) (b n - y n) (b (n+1) - z n)) := by
      evt [(hx n).2, d.host, h n] with hx hp h
      simpa using! (hx.smul hp a).sub hp h
    obtain ⟨_, he, bd⟩ := he
    apply (capture d ((hb n).sub (hy n))
      ⟨_, ha.norm.mul_negl he, bd.mono fun f => f.const_smul a⟩ arc).congr
    evt []
    rw [map_sub, map_sub, mul_sub]
    abel

/-! ## Reduction to real history -/

structure Script (j : Job c) (K : Scale) (f : ℋ ER.TenF)
    (y : ℋ (ℕ → State c)) : Prop where
  clear : Clear j f
  quiet : Quiet K f
  test (n : ℋ ℕ) : Test K (work c) (y n)
  real (n : ℋ ℕ) : Ev (y n).Real

open Complex (I)

theorem split_state {E : Type} [AddCommGroup E] [Module ℂ E] (S : HScale E) (u : E) :
    S.re u + I • S.re (-I • u) = u := by
  rw [HScale.re, HScale.re, HScale.bar_smul, smul_comm I, smul_add I, smul_smul I,
    smul_smul I, ← smul_add]
  rw [mul_neg, Complex.I_mul_I, neg_neg, one_smul, map_neg, Complex.conj_I, neg_neg,
    Complex.I_mul_I, neg_one_smul]
  rw [add_add_add_comm, add_neg_cancel, add_zero, ← two_smul ℂ, inv_smul_smul₀ (by norm_num)]

theorem script_re {f : ℋ Field} (hc : Clear j f) (hf : Quiet K f)
    (L : ℂ →L[ℝ] ℝ) {y : ℋ (ℕ → State c)}
    (hy : ∀ n : ℋ ℕ, Test K (work c) (y n)) :
    Script j K (fun x => Desk.piMap L (f x)) (fun n => (level c).re (y n)) :=
  ⟨hc.map (Ev.all fun _ he => by rw [he, map_zero]), hf.clm _,
    fun n => .of_bd (hy n).norm ((hy n).has.mono fun h => h.bd.re),
    fun _ => Ev.all ((level c).bar_re _)⟩

abbrev complex (f : ER.TenF) : Field := fun x => Complex.ofReal ∘ f x

theorem of_real [c.Ready] (hp : Ev p.Host)
    (real : ∀ {f : ℋ ER.TenF} {y : ℋ (ℕ → State c)},
      Script j K f y → Replayable K w (read p w ℓ (complex f) y)) :
    Playback j K p w ℓ := by
  intro f y hc hf hy
  have R := script_re hc hf Complex.reCLM hy
  have S := script_re hc hf Complex.imCLM (y := fun n => -I • y n)
    (fun n => (hy n).smul (K.const_bd _).modt)
  refine ((real R).add ((real S).mul (K.const_bd I).modt)).congr (fun n => ?_)
  evt [hp, hf.admits p, (R.test n).has, (S.test n).has] with hp hu hr hs
  let u := Feed.ofForce f
  have t := short hp.stage.pos n
  unfold Tape.read
  have e := hp.prop_add wk t.window t.1 hu.1.ofReal hr (hu.2.ofReal.smul I) (hs.smul I)
  have id : u.re.ofReal + I • u.im.ofReal = u := Feed.join_parts u
  rw [id, split_state, hp.prop_smul wk t.window t.1 hu.2.ofReal hs] at e
  rw [e, map_add, map_smul]
  rw [← congrArg ℓ (split_state (level c) (y n)), map_add, map_smul, smul_eq_mul, smul_eq_mul,
    mul_add, mul_left_comm w I, mul_sub I, sub_add_sub_comm]
  rfl

/-! ## Free trajectories -/

def out (q : Play c) (f : ER.TenF) (y : ℕ → State c) (n : ℕ) :=
  q.propR true (seam q n) (seam q (n+1)) (.ofForce f) (y n)

def run (q : Play c) (f : ER.TenF) (y : ℕ → State c) (n : ℕ) :=
  q.responseR true (seam q n) (seam q (n+1)) (.ofForce f) (y n)

variable {f : ℋ ER.TenF} {y : ℋ (ℕ → State c)}

theorem free [c.Ready] (g : World v K p) (h : Script j K f y) (n : ℋ ℕ) :
    Ev (p.Free (block p n) (.ofForce f) (run p f y n) ∧
      Sign p (run p f y n) (seam p n) (y n) ∧
      Sign p (run p f y n) (seam p (n+1)) (out p f y n)) := by
  evt [g.host, (h.test n).has, h.real n, h.quiet.limit (work c+500)] with hp hy hr hf
  have hf := admits p hf
  have hw := (short hp.stage.pos n).window
  obtain ⟨hx, e, _⟩ := hp.responseR wk hw (step hp n) hf hy hr
  have z := hp.holds wk hw (step hp n) hf hy hx e (right_mem_Icc.mpr (step hp n).le)
  exact ⟨hx, ⟨hy, e⟩, z.has, z.agree⟩

/-- First-derivative control by block cost, in subpower form at any
larger scale, for later actuator estimates. -/
theorem free_sym [c.Ready] (g : World v K p) (h : Script j K f y)
    (n : ℋ ℕ) {L : Scale} (hL : L.Bd 0 K.val) {x : ℋ (X 4)}
    (hx : Ev (x ∈ p.lab (block p n))) : L.g.Sym 1 (run p f y n).g x 1 1 := by
  have hw : 1 ≤ (c.W : ℕ∞) := by exact_mod_cast Nat.le_trans (by decide) (PolyBase.large c).1
  refine ⟨?_, fun t ht _ => ?_⟩
  · exact UCAt.of_ev (((free g h n).and hx).mono fun h => (h.1.1.reg.g _ h.2).lower hw)
  · obtain ⟨M, hM, charge⟩ := g.fleet.blockCost Box.empty wk
    have cap : (t.map (1 : Fin 4 → ℝ)).prod = 1 := List.prod_eq_one (by simp)
    simp only [cap, mul_one]
    suffices K.Modt (pds t (run p f y n).g x) by simpa using (this.boost hL).dom
    apply (hM.mul (K.val_mag.bd.modt.add (h.test n).norm)).mono_norm
    evt [g.host, free g h n, h.real n, hx, charge, h.quiet.limit (work c+500)]
      with hp run hr hx charge hf
    have hy := run.2.1.has.bd
    exact (charge.2 _ _ _ (short hp.stage.pos n).window (step hp n) _ _ _ _
      run.1 .zero rfl ((force_bound_real hf).mono (le_add_of_nonneg_right hy.nonneg))
      run.2.1.agrees (hy.mono (le_add_of_nonneg_left K.pos.le)) hr).g t
      (by exact_mod_cast ht.trans hw) _ hx

open ER Topology

/-! ## Target algebra

A playback target has two parts: the same direct acceleration as the
free arcs, and the actuator variation produced by the arcs themselves.
We permit an overall normalization by a positive factor.
-/

def decode (D : X 4 → Data ℝ) : Frozen :=
  ⟨fun x => (D x).a, fun x => (D x).lam, fun x => (D x).f⟩

def parts : Data ℝ →L[ℝ] Aux ℝ × ℝ × Ten ℝ :=
  (.prod (.pi fun i => .proj (.a i)) (.prod (.proj .lam) (.pi fun i => .proj (.f i))))

/-- We sew the full data, including gradient. Local agreement
ensures that the gradient can equally be computed after decoding. -/
theorem coherent {ds : Frozen} {a : ℝ} {D : X 4 → Data ℝ} {x : X 4}
    (h : ds.data =ᶠ[𝓝 x] a • D) :
    ds.data x = a • (decode D).data x := by
  have ha : ds.a =ᶠ[𝓝 x] a • (decode D).a := h.mono fun _ e => congrArg Data.a e
  have hd : grad4 ds.a x = a • grad4 (decode D).a x := by
    rw [← Pi.smul_apply, ← grad4_smul]
    unfold grad4 pd
    rw [ha.fderiv_eq]
  have hl : ds.lam x = a • (decode D).lam x := congrArg Data.lam h.self_of_nhds
  have hf : ds.f x = a • (decode D).f x := congrArg Data.f h.self_of_nhds
  unfold Frozen.data
  rw [ha.self_of_nhds, hd, hl, hf]
  funext i; cases i <;> rfl

theorem split_var (s ds ts : Frozen) (g v : TenF) (x : X 4) (a : ℝ)
    (he : ds.data x = a • ts.data x) :
    s.varF g ds v x = s.linF g v x + a • s.varF g ts 0 x := by
  have i : ds.input v x = (0 : Frozen).input v x + a • ts.input 0 x := by
    unfold Frozen.input
    rw [he, Frozen.data_zero, grad4_zero, hes4_zero]
    funext i
    cases i <;> simp [Inp.mk]
  unfold Frozen.linF Frozen.varF
  dsimp only
  rw [i, (Inp.linF_linear ..).map_add, (Inp.linF_linear ..).map_smul]

def target (a : ℝ) (f : TenF) (D : X 4 → Data ℝ) : Target :=
  ⟨a⁻¹ • f, decode D⟩

def actuator (q : Play c) (x : Run c ℝ) : X 4 → Data ℝ :=
  (q.law.varFreeze q.g x.g).data

/-- Exchange free evolution for full, matching actuator variation. -/
theorem convert_free {q : Play c} {f : TenF} {x : Run c ℝ} {I : Set ℝ}
    (hx : q.Free I (.ofForce f) x) {a : ℝ} (ha : a ≠ 0)
    {D : X 4 → Data ℝ} (he : ∀ z : X 4, z 0 ∈ I → actuator q x =ᶠ[𝓝 z] a • D) :
    q.Lin I (.ofForce (a • (target a f D).force q)) x := by
  refine ⟨hx.reg, fun z hz => ?_, hx.slots⟩
  have ht : z 0 ∈ I := by obtain ⟨_, h, rfl⟩ := hz; exact h.2
  have h := split_var q.frozen _ _ q.g x.g z a (coherent (he z ht))
  have w : q.frozen.linF q.g x.g z = f z := hx.wave hz
  rw [w] at h
  refine h.trans ?_
  change _ = a • (a⁻¹ • f z + _)
  rw [smul_add, smul_inv_smul₀ ha]
  rfl

theorem shrink {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℋ (X 4 → E)} {x : ℋ (X 4)} {r a : ℋ ℝ}
    (hf : K.g.Sym ⊤ f x 1 r) (ha : Ev (1 ≤ a)) (hr : Ev (‖r‖ ≤ a)) :
    K.g.Sym ⊤ (a⁻¹ • f) x 1 1 := by
  refine ((Gauge.Sym.const (a := a⁻¹) .refl).smul hf).mono (.of_le ?_)
  evt [ha, hr]
  have ha := lt_of_lt_of_le zero_lt_one ha
  simpa [abs_of_pos ha, inv_mul_le_iff₀ ha]

theorem target_valid (h : Script j K f y) {a : ℋ ℝ} (ha : Ev (1 ≤ a))
    {D : ℋ (X 4 → Data ℝ)} (hc : Clear j D) (hq : Quiet K D) :
    Admissible j K (target a f D) := by
  have hf : Quiet K (a⁻¹ • f) :=
    ⟨h.quiet.smooth.mono fun h x hx => (h x hx).const_smul a⁻¹, fun x =>
      shrink (h.quiet.cost x) ha (ha.mono fun h => by simpa)⟩
  have q : Quiet K (target a f D).fields := hf.prod (hq.clm parts)
  have c : Clear j (a⁻¹ • f) := h.clear.map (Ev.all fun _ he => by simp [he])
  have c : Clear j (target a f D).fields :=
    c.prod (hc.map (g := fun x => parts (D x)) (Ev.all fun _ he => by rw [he, map_zero]))
  exact ⟨q.smooth, q.cost, c.past, c.clear⟩

/-! ## Sewing criterion -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pieces suitable for sewing (vanishing near seams and within a
source gap, symbol bounds with moderate size). -/
structure Tiles (j : Job c) (K : Scale) (L : ℋ ℝ) (G : ℋ (ℕ → X 4 → E)) : Prop where
  hem : Ev (Hemmed L G)
  gap : ∃ d > 0, Ev (∀ n (x : X 4), dist x (j.base.ray (x 0)) ≤ d → G n x = 0)
  cost : ∃ r : ℋ (ℕ → ℝ), ∀ n : ℋ ℕ, K.Modt (r n) ∧
    ∀ x : ℋ (X 4), Ev (x 0 ∈ tile L n) → ordinary.Sym ⊤ (G n) x 1 (r n)

/-- Stitch and scale to make an admissible field. -/
theorem Tiles.sew {L : ℋ ℝ} {G : ℋ (ℕ → X 4 → E)} (h : Tiles j K L G) :
    ∃ (a : ℋ ℝ) (D : ℋ (X 4 → E)), K.Modt a ∧ Ev (1 ≤ a) ∧
      Clear j D ∧ Quiet K D ∧
      Ev (∀ n (x : X 4), x 0 ∈ tile L n → G n =ᶠ[𝓝 x] a • D) := by
  obtain ⟨r, hr⟩ := h.cost
  obtain ⟨b, hb⟩ := Scale.Modt.uniform (f := r) (Sat.ev fun _ : ℕ => True)
    (fun n _ => (hr n).1)
  let a : ℋ ℝ := 1 + K.val ^ b
  have ha : Ev (1 ≤ a) := Ev.all (le_add_of_nonneg_right (Real.rpow_nonneg K.pos.le _))
  have c : Clear j (stitch L G) := by
    obtain ⟨d, hd, hg⟩ := h.gap
    refine ⟨h.hem.mono fun h _ hx => (h.past hx).self_of_nhds, d, hd, ?_⟩
    evt [hg]
    intro x hx
    unfold stitch
    split
    · exact hg _ _ hx
    · rfl
  refine ⟨a, a⁻¹ • stitch L G, (K.const_bd _).modt.add (K.pow_mag _).bd.modt,
    ha, c.map (Ev.all fun _ e => by simp [e]),
    ⟨h.hem.mono fun h x hx => (h.smooth x hx).const_smul a⁻¹, ?_⟩, ?_⟩
  · intro x
    apply shrink (r := K.val ^ b) (stitch_sym h.hem x ?_) ha
    · exact Ev.all (by
        intro; rw [Real.norm_of_nonneg (Real.rpow_nonneg K.pos.le _)]
        exact le_add_of_nonneg_left zero_le_one)
    · intro n hx
      exact (Gauge.Sym.of_ordinary ((hr n).2 _ hx)).mono (.of_le
        ((hb n (Ev.all trivial)).mono fun h => h.trans (le_abs_self _)))
  · evt [ha, h.hem] with ha h
    intro n x hx
    rw [smul_inv_smul₀ (zero_lt_one.trans_le ha).ne']
    exact (h.matching hx).symm

end

variable [c.Ready]

theorem by_tiles (d : Seed v K p w ℓ) (h : Script j K f y)
    (ht : Tiles j K p.L (fun n => actuator p (run p f y n))) :
    Replayable K w (read p w ℓ (complex f) y) := by
  obtain ⟨a, D, hm, ha, hc, hq, hD⟩ := ht.sew
  refine play d (z := out p f y) h.test (target_valid h ha hc hq) hm (fun n => ?_)
  evt [free d.toWorld h n, ha, hD] with hr ha hD
  refine ⟨_, convert_free hr.1 (zero_lt_one.trans_le ha).ne' ?_, hr.2⟩
  intro z hz
  exact hD _ _ (by simpa only [block, seam, tile, Nat.cast_add, Nat.cast_one] using hz)

theorem gap (g : World v K p) :
    ∃ d > 0, Ev (∀ (x : Run c ℝ) (z : X 4),
      dist z (j.base.ray (z 0)) ≤ d → actuator p x z = 0) := by
  have hp : j.base.Host := g.deck.host
  obtain ⟨d, hd, hc⟩ := hp.settings.guard hp.solves
  refine ⟨d, hd, ?_⟩
  evt [g.stage] with h
  intro x z hz
  have : p.law.Mist z := by
    rw [h]
    apply hc.mist_repeated hp.settings.noScale
    intro n hn
    have hi : j.base.ray (z 0 + n*j.base.L) ∈ j.base.inside :=
      hn (by
        rw [Metric.mem_closedBall, hp.solves.charts.ray_shift, dist_add_right, dist_comm]
        exact hz)
    exact hi.2 ⟨_, ((Play.Charts.lab _).mp (interior_subset hi.1)).2, rfl⟩
  rw [actuator, this.var, Frozen.data_zero]
  rfl

/-- Channels give the needed tiles. In particular their amplitude is
moderate (`amp_dom` at any larger scale), controlling all derivatives
(`amp_sym`). -/
theorem arrange (g : World v K p) (h : Script j K f y) :
    Tiles j K p.L (fun n => actuator p (run p f y n)) := by
  obtain ⟨d, _, hp⟩ := g.fleet.panel
  obtain ⟨a, ha, hz⟩ := gap g
  refine ⟨?_, ⟨a, ha, hz.mono fun hz _ => hz _⟩,
    fun n => p.par.amp 0 p.L p.g (run p f y n).g n, fun n => ⟨?_, ?_⟩⟩
  · evt [hp.setup] with s
    refine ⟨s.pos, fun n x hx => s.varFreeze_off (.inr ?_) _ _,
      fun _ _ _ => (s.varFreeze_cd ..).contDiffAt⟩
    rcases hx with h | h
    · exact ⟨n, by simpa using h⟩
    · exact ⟨n+1, by simpa using h⟩
  · refine Scale.modt_iff.mpr fun L hL => ?_
    simp only [Scale.bd_iff_dom, Real.rpow_zero]
    apply hp.amp_dom
    · intro x hx
      have hi := hx.mono And.left
      exact ⟨(g.fleet.g_sym hL hi).lower (PolyBase.one_le_watch c),
        g.fleet.temporal hi, (g.fleet.size hi).of_ordinary⟩
    · intro x hx
      apply free_sym g h n hL
      evt [hx]
      rw [Play.Charts.lab]
      refine ⟨hx.1, ?_⟩
      have t := hx.2
      rw [Int.cast_natCast] at t
      simp only [block, mem_Icc, seam, Nat.cast_add, Nat.cast_one]
      constructor <;> linarith only [t.1, t.2]
  · intro x hx
    apply hp.amp_sym
    evt [hx]
    rw [Int.cast_natCast]
    constructor <;> linarith only [hx.1, hx.2]

end Replay

public theorem Seed.playback [c.Ready] (d : Seed v K p w ℓ) : Playback j K p w ℓ :=
  Replay.of_real d.host fun h => Replay.by_tiles d h (Replay.arrange d.toWorld h)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned
