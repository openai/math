module

public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Fork.Lift
public import OAI.NumberTheory.RankCircuits.DeskTheory.Probing

@[expose] public section
noncomputable section

/-! ## Source: RC DeskTheory.Stable -/

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof

open XCfg Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

open Spectrum

variable {v : FinPlace K}

variable [Finite Ω] [Nonempty Ω]
variable {x : Clock → XSession S v Ω} {R : XArena C v.2}
variable {h : ℝ} {a : Ω → α} {w : World S v.1 α}

namespace XSees

lemma stable (hx : XSees R x h a w) {z : Word S (Cp v.1) α} {F : Frame S} {U g}
    (window : F.Window U) (cont : Continuous g)
    (m : Meets w.N z F U g) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ s in horizon, Meets ((x s).signal R h a) z F U (fun r => g r - ε) := by
  filter_upwards [hx.exposed, hx.lim.eventually (R.stable window cont m ε he)] with s o t
  exact t (o.realizable R)

variable {l : WLabel S} {f : α → Ainf v.1} {j : ℤ} {e d ε : ℝ}

lemma accepts (hx : XSees R x h a w) {n : ℕ} (m : l.Accepts w.N f j e d n) (he : 0 < ε) :
    ∀ᶠ s in horizon, l.Accepts ((x s).signal R h a) f j (e-ε) d n := by
  let z := (v.1.val : ℝ)^j
  let t := l.test f j 0 e d n
  have zm : Meets w.N t.word t.F t.U (fun r => z*e+d*r) := m
  have hp : 0 < z*ε := mul_pos (Model.scale_pos _ _) he
  filter_upwards [hx.stable t.window (by fun_prop) zm hp] with s g
  change Meets _ t.word t.F t.U (fun r => z*(e-ε)+d*r)
  simpa only [mul_sub, sub_add_eq_add_sub] using g

section
variable [World.Rules S v.1]

lemma to_hit (hx : XSees R x h a w)
    (ev : ∀ᶠ s in horizon, (x s).Has R h l e d (f ∘ a)) :
    w.Hit l e d f :=
  (pass_world w).mp (pass_lim hx.lim (ev.mono fun _ t => XSession.has_comp.mp t))

lemma exact (hx : XSees R x h a w)
    (ev : ∀ᶠ s in horizon, (x s).c.Holds (S.core d) (f ∘ a)) :
    w.Hit l 0 (d-h) f := by
  apply hx.to_hit
  filter_upwards [hx.exposed,ev] with s o t
  exact (o.comp f).has_exact ⟨o.valid,t⟩

lemma of_hit (hx : XSees R x h a w) (hit : w.Hit l e d f) (he : 0 < ε) :
    ∀ᶠ s in horizon, (x s).Has R h l (e-ε) d (f ∘ a) := by
  obtain ⟨j,j₀,j₁⟩ :=
    ((l.eventually_ready v.1 e d).and (l.eventually_ready v.1 (e-ε) d)).exists
  have ev : ∀ᶠ s in horizon, ∀ n ∈ Set.Iio l.k,
      l.Accepts ((x s).signal R h a) f j (e-ε) d n :=
    (eventually_all_finite (Set.finite_Iio _)).mpr
      (fun n hn => hx.accepts ((pass_world w).mpr hit j j₀ n hn) he)
  filter_upwards [hx.exposed,ev] with s o t
  rw [(o.comp f).has_iff j₁]
  exact fun n hn => (accepts_map ..).mp (t n hn)

end

variable {y : Clock → XSession S v Ω}

def Spectator (x y : Clock → XSession S v Ω) :=
  ∀ᶠ s in horizon, (x s).Sub (y s) ∧ (y s).valid

lemma scan_le [World.Rules S v.1] (hx : XSees R x h a w) (hy : Spectator x y)
    (r : l.Ready v.1 j 0 d) {b c : ℝ} (sl : Slack l b c) {m : ℕ} (hm : m ≤ l.k)
    (low : w.Hit {l with k := m} 0 d f)
    (full : w.Hit l (-b) (d-c) f)
    {z : ℝ} (lim : Tendsto (fun s =>
      ((y s).ask (l.compile (f ∘ a) j h 0 d)).cost R - (y s).cost R) horizon (𝓝 z)) :
    z ≤ ((l.k-m:ℕ):ℝ) * scanFee l b c := by
  let fee (ε : ℝ) :=
    m * scanFee l ε 0 + ((l.k-m:ℕ):ℝ) * scanFee l (b+ε) c
  have cont : Continuous fee := by unfold fee scanFee; fun_prop
  suffices z ≤ fee 0 by simpa [fee, scanFee] using this
  apply ge_of_tendsto (cont.continuousWithinAt (s := Set.Ioi 0) (x := 0))
  filter_upwards [self_mem_nhdsWithin] with ε he
  change 0 < ε at he
  apply le_of_tendsto lim
  filter_upwards [hy,hx.exposed,hx.of_hit low he,hx.of_hit full he] with s sy o vl vf
  unfold fee
  rw [sub_le_iff_le_add', ← add_assoc]
  refine ((o.comp f).sub sy.1 sy.2).partial_scan r ?_ ?_ hm ?_ ?_
  · intro q hq
    linarith only [sl q hq, he]
  · rw [show 0-(b+ε) = -b-ε by ring]
    exact vf.subsession (o.comp f) sy.1 sy.2
  · intro q hq
    simpa using he.le
  · rw [sub_zero]
    exact vl.subsession (o.comp f) sy.1 sy.2

lemma bit_le (hx : XSees R x h a w) (hy : Spectator x y)
    (F : Frame S) (hd : h ≤ d) (g : α → Bool)
    (bit : ∀ b : Band, w.N ((Word.leaf (fun j => if g j then 1 else 0)).cut F
      (F.slab b) (F.slab_cell b)) ≤ Real.exp (-((d-h)*b.a)))
    {z : ℝ} (lim : Tendsto (fun s =>
      ((y s).put (sendX d (g ∘ a))).cost R - (y s).cost R) horizon (𝓝 z)) :
    z ≤ 0 := by
  rcases hd.eq_or_lt with rfl|lt
  · apply le_of_tendsto lim
    filter_upwards [hy,hx.exposed] with s sy o
    exact sub_nonpos.mpr (R.free sy.2 (((o.sub sy.1 sy.2).comp g).held)).le
  refine le_of_forall_gt_imp_ge_of_dense ?_
  intro ε he
  obtain ⟨bs,copy⟩ := R.copy_bit F (d-h) ε (by linarith) he
  let t (b : Band) : Word S (Cp v.1) α :=
    (Word.leaf (fun j => if g j then 1 else 0)).cut F (F.slab b) (F.slab_cell b)
  have ev : ∀ᶠ s in horizon, ∀ b ∈ (↑bs : Set Band),
      (x s).signal R h a (t b) ≤ Real.exp (ε-(d-h)*b.a) := by
    refine (eventually_all_finite bs.finite_toSet).mpr fun b _ =>
      (hx.atWord (t b)).eventually (ge_mem_nhds ((bit b).trans_lt ?_))
    exact Real.exp_lt_exp.mpr (by linarith)
  apply le_of_tendsto lim
  filter_upwards [hy,hx.exposed,ev] with s sy o r
  rw [sub_le_iff_le_add', show d = h + (d-h) by ring]
  refine copy sy.2 ((o.sub sy.1 sy.2).comp g).held ?_
  exact fun i hi => (o.sub_signal R sy.1 sy.2 (t i)).trans (r i hi)

end XSees

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof

/-! ## Source: RC DeskTheory.Panel -/

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof.XPanel
export OAI.NumberTheory.RankCircuits.DeskTheory.Proof.Panel (shell_eq)
end OAI.NumberTheory.RankCircuits.DeskTheory.Proof.XPanel

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof

open XCfg Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

open Spectrum

variable {v : FinPlace K}

open Flow (Test Read Ctx)
open XTranslator

structure XPanel (S : Scene) (K : Type) [Field K] (Ω α : Type) where
  base : Clock → XCfg S K Ω
  a : Ω → α
  h : ℝ

namespace XPanel

section

variable (p : XPanel S K Ω α) (t : Test (Hot S v) α)

def run (r : Clock) : XSession S v Ω :=
  (wick p.h).run (stageX (p.base r) p.a t) (Tape.pull p.a (tape t))

def Valid := ∀ᶠ r in horizon, XPlug p.h (p.base r) p.a

def Prices [Finite Ω] [Nonempty Ω] (R : XArena C v.2) (Q : Test (Hot S v) α → ℝ) : Prop :=
  ∀ t u : Test (Hot S v) α,
    Tendsto (fun r => (p.run t r).cost R - (p.run u r).cost R) horizon (𝓝 (Q t - Q u))

omit [NumberField K]

lemma run_light (g : Light p.base) : Light (p.run t) :=
  g.map fun b => (wick p.h).run (stageX b p.a t) (Tape.pull p.a (tape t))

lemma run_zero (r : Clock) : p.run (v := v) 0 r = ⟨p.base r,0⟩ := by
  simp [run,XTranslator.run]

lemma run_exact (d : ℝ) (f : α → β) (r : Clock) :
    p.run (t + Test.exact d f) r = (p.run t r).put (sendX d (f ∘ p.a)) := by
  simp [run,XTranslator.run,stage_addX,stage_exactX,XSession.put]

def dial (p : XPanel S K Ω α) (v : FinPlace K) (l : WLabel S) (d : ℝ) :=
  (wick (v := v) p.h).dial l d

lemma ready (p : XPanel S K Ω α) (v : FinPlace K) (l : WLabel S) (d : ℝ) :
    l.Ready v.1 (p.dial v l d) 0 (d-p.h) :=
  (l.eventually_ready _ _ _).exists.choose_spec

lemma run_probe (d : ℝ) (l : WLabel S) (f : α → Ainf v.1) (r : Clock) :
    p.run (t + Test.probe d l f) r =
      (p.run t r).ask (l.compile (f ∘ p.a) (p.dial v l d) p.h 0 (d-p.h)) := by
  simp only [run,XTranslator.run,stage_addX,stage_probeX,map_add,tape_probe,
    Tape.pull_read]
  rw [XTranslator.read]
  rfl

lemma sub (u) (r : Clock) : (p.run t r).Sub (p.run (t+u) r) := by
  rw [run,run,stage_addX,map_add,map_add]
  simp only [XSession.Sub, XTranslator.run, map_add]
  exact ⟨⟨_,rfl⟩,_,rfl⟩

variable {p}

lemma Valid.open (g : p.Valid) : ∀ᶠ r in horizon, (p.run t r).Open p.h p.a := by
  filter_upwards [g] with r u
  exact ⟨(wick p.h).valid ((u.stageX t).legit _), (u.stageX t).port⟩

lemma Valid.spectator (g : p.Valid) (u) : XSees.Spectator (p.run t) (p.run (t+u)) :=
  (g.open (t+u)).mono fun r h => ⟨p.sub t u r,h.valid⟩

end

variable [Finite Ω] [Nonempty Ω] [World.Rules S v.1]
variable {P : Setup K S} [Flow.Laws P.flow] {c : Ctx P.flow}
variable {s : c.I → ℝ} {t : Test (Hot S v) c.Ω}
variable {p : XPanel S K Ω c.Ω} {w : World S v.1 c.Ω} {R : XArena C v.2}

lemma Prices.digit_cap (q : p.Prices R (c.Q (some v) s)) (g : p.Valid)
    (sw : XSees R (p.run t) p.h p.a w) (fw : w.Forward)
    (d : ℝ) (F : Frame S) (b : Band) (n : ℕ) (f : c.Ω → ℤ)
    (e : b.a * v.1.val = b.b) (le : p.h ≤ d)
    (hit : w.Hit (bandLabel F b n) 0 (d-p.h) (fun i => (f i : Ainf v.1))) :
    Cap c (some v) s t (Test.exact d (fun i => (f i : ZMod (v.1.val^n)))) 0 := by
  rw [← shell_eq v.1 F b e] at hit
  have digit := World.Rules.digit fw f b.pos n F (sub_nonneg.mpr le) hit
  apply Cap.via_bits
  intro z u
  let bit := z ∘ (fun i => (f i : ZMod (v.1.val^n)))
  rw [← sub_le_iff_le_add']
  refine sw.bit_le (g.spectator t u) F le bit (digit bit ?_) ?_
  · intro i j h
    exact congrArg z ((ZMod.intCast_eq_intCast_iff ..).mpr (by rwa [Nat.cast_pow]))
  · refine (q (t+u+Test.exact d bit) (t+u)).congr' (Eventually.of_forall fun r => ?_)
    rw [p.run_exact (t+u) d bit r]

lemma Prices.sound (q : p.Prices R (c.Q (some v) s)) (g : p.Valid)
    (sw : XSees R (p.run t) p.h p.a w) (fw : w.Forward)
    (carry : ∀ i, ((c.desk i).2.world v).Carries id w (c.sym i))
    (starts : ∀ i, ∀ᶠ r in horizon, (p.base r).Holds (S.core (s i)) (c.sym i ∘ p.a)) :
    Sound c v s t p.h w where
  forward := fw
  carry := carry
  exact := by
    intro d A f hf k l
    have ev : ∀ᶠ r in horizon, (p.run t r).c.Holds (S.core d) (f ∘ p.a) := by
      rcases Test.mem_add.mp hf with h|h
      · exact Eventually.of_forall fun _ => stage_holdsX h
      · obtain ⟨i,-,e⟩ := Test.mem_sum.mp h
        cases Test.mem_exact.mp e
        exact (starts i).mono fun _ u => u.add
    exact sw.exact (ev.mono fun _ u => u.comp k)
  probe := by
    intro d l f hf
    apply sw.to_hit
    filter_upwards [g] with r plug
    exact (wick p.h).installed R (wick_ready _ _) ((plug.stageX t).legit _)
      (XLab.tape_has p.a hf)
  add_probe := by
    intro u d l f b c m hm sl low high
    rw [← sub_le_iff_le_add']
    refine sw.scan_le (g.spectator t u) (p.ready v l d) sl hm low high ?_
    refine (q (t+u+Test.probe d l f) (t+u)).congr' (Eventually.of_forall fun r => ?_)
    rw [p.run_probe (t+u) d l f r]
  add_digit := by
    intro u d F b n f e le hit
    simpa only [add_zero] using q.digit_cap g sw fw d F b n f e le hit u

end XPanel

namespace XReel

variable [Finite Ω] [Nonempty Ω]
variable {x : XReel C Ω α} {h : ℝ}

lemma prices [World.Rules S v.1] (R : XArena C v.2) (hx : x.Run)
    (a : x.Anchor h) {base : Clock → XCfg S K Ω}
    (g : XPanel.Valid ⟨base,x.port,h⟩)
    (m : ∀ᶠ r in horizon, XMatch (base r) ((x.shot r).cfg + sendX h x.port)) :
    XPanel.Prices ⟨base,x.port,h⟩ R ((hotLabX R).pay x) := by
  intro t u
  rw [(hotLabX R).pay_eq hx a t, (hotLabX R).pay_eq hx a u, sub_sub_sub_cancel_right]
  refine (((hotLabX R).tendsto_mount hx.toRoll h t).sub
    ((hotLabX R).tendsto_mount hx.toRoll h u)).congr' ?_
  filter_upwards [g,m,eventually_ge 0] with r plug i hr
  rw [(hotLabX R).raw_eq_meter plug i (hx.valid hr) t,
    (hotLabX R).raw_eq_meter plug i (hx.valid hr) u,
    sub_sub_sub_cancel_right]
  rfl

def panel (x : XReel C Ω α) (h : ℝ) : XPanel S K Ω α :=
  ⟨fun r => (x.shot r).cfg + sendX h x.port, x.port, h⟩

lemma Pulse.panel (hx : x.Pulse) (h) : (x.panel h).Valid :=
  (eventually_ge 0).mono fun _ hr => XLab.mount_plug (hx.valid hr) _ _

lemma Pulse.panel_light (hx : x.Pulse) (h) : Light (x.panel h).base :=
  hx.light.map fun z => z.cfg + sendX h x.port

omit [Finite Ω] [Nonempty Ω] in
lemma panel_run_add (x : XReel C Ω α) (h) (t : Test (Hot S v) α) (r) :
    ∃ d, ((x.panel h).run t r).c = (x.shot r).cfg + d :=
  ⟨_, add_assoc ..⟩

lemma Run.panel_prices [World.Rules S v.1] (R : XArena C v.2)
    (hx : x.Run) (a : x.Anchor h) :
    (x.panel h).Prices R ((hotLabX R).pay x) :=
  prices R hx a (hx.panel _) (Eventually.of_forall fun _ => XMatch.refl _)

def console (x : XReel C Ω α) : XPanel S K Ω α :=
  ⟨fun r => (x.shot r).cfg, x.port, 0⟩

lemma Ready.console (hx : x.Ready) : x.console.Valid :=
  (eventually_ge 0).mono fun _ hr => ⟨hx.valid hr,hx.ported hr⟩

lemma Ready.console_prices [World.Rules S v.1] (R : XArena C v.2)
    (hx : x.Ready) :
    x.console.Prices R ((hotLabX R).pay x) :=
  prices R hx.run (hx.anchor le_rfl) hx.console
    ((eventually_ge 0).mono fun _ hr => (XRD.holds (hx.ported hr)).cert)

end XReel

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof

/-! ## Source: RC DeskTheory.Probing -/

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof

open XCfg Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

open Spectrum

variable {v : FinPlace K}

open Flow (Test Ctx)

open XKit

namespace XEstate

variable [WAPI] {k : XKit C} (E : XEstate k)
include E

lemma single (d : Desk k.setup α) (v : FinPlace K) :
    Sound d.ctx v 0 0 0 (d.world v) := by
  let : Flow.Laws k.setup.flow := k.flow_laws
  let p := (st d).reel.console
  have q : p.Prices (E.arena v) (d.ctx.Q (some v) 0) := by
    rw [funext (Q_single d (some v)), E.lab v]
    exact (st d).ready.console_prices (E.arena v)
  apply q.sound (c := d.ctx) (p := p) (st d).ready.console _ (E.forward d v)
  · exact fun _ => World.Carries.refl _ id
  · intro i
    exact (eventually_ge 0).mono fun _ hr => (st d).ready.ported hr
  · have e : p.run (v := v) 0 = (st d).reel.bare := funext p.run_zero
    rw [e]
    exact E.see d v

lemma sound (c : Ctx k.setup.flow) (v : FinPlace K) (s) (t) (h)
    (hh : ∀ i, h ≤ s i) :
    ∃ w, Sound c v s t h w := by
  let : Flow.Laws k.setup.flow := k.flow_laws
  let x := rig c s
  have run := rig_run c s
  let p := x.panel h
  have g : p.Valid := run.panel h
  have q : p.Prices (E.arena v) (c.Q (some v) s) := by
    rw [funext (Q_eq c (some v) s), E.lab v]
    exact run.panel_prices (E.arena v) (rig_anchor c hh)
  obtain ⟨w,sw⟩ := XSees.exists_world (E.arena v)
    (p.run_light t (run.panel_light h)) (g.open t)
  have add := Eventually.of_forall (f := horizon) (x.panel_run_add h t)
  refine ⟨w,q.sound g sw (sw.forward (rig_behind c s) add) ?_ ?_⟩
  · intro i
    exact (E.see (c.desk i).2 v).sees sw add (rig_inlet c s i)
  · intro i
    filter_upwards [eventually_ge 0] with r hr
    exact (rig_start c s i hr).add

theorem probing : Probing k.setup where
  single := E.single
  sound := E.sound
  quiet d v :=
    let : Flow.Laws k.setup.flow := k.flow_laws
    quiet_of_sound d (E.single d v)
  cold := cold_limit
  scale := cold_scale

end XEstate

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
