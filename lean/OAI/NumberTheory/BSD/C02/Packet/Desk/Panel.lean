module

public import OAI.NumberTheory.BSD.C02.Packet.Desk.Sees
public import OAI.NumberTheory.BSD.C02.Packet.Desk.Session
public import OAI.NumberTheory.BSD.C02.Packet.Desk.Blend
public import OAI.NumberTheory.RankCircuits.DeskTheory.Cap
public import OAI.NumberTheory.RankCircuits.DeskTheory.Transmit

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Mill.BuildDesk

open RankCircuits hiding Config
open DeskTheory
open DeskTheory.Proof

variable {O : Objects}

section


open BSD.C02.Mill.Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs O S K}
variable {Ω Ω' α β : Type}

open Spectrum hiding Arena Arenas

variable {v : FinPlace K}

open Flow (Test Read Ctx)
open Translator

structure Panel (O : Objects) (S : Scene) (K : Type) [Field K] (Ω α : Type) where
  base : Clock → Config O S K Ω
  a : Ω → α
  h : ℝ

namespace Panel

section

variable (p : Panel O S K Ω α) (t : Test (Hot S v) α)

def run (r : Clock) : Session O S v Ω :=
  (wick p.h).run (stage (p.base r) p.a t) (Tape.pull p.a (tape t))

def Valid := ∀ᶠ r in horizon, Plug p.h (p.base r) p.a

def Prices [Finite Ω] [Nonempty Ω] (R : Arena C v.2) (Q : Test (Hot S v) α → ℝ) : Prop :=
  ∀ t u : Test (Hot S v) α,
    Tendsto (fun r => (p.run t r).cost R - (p.run u r).cost R) horizon (𝓝 (Q t - Q u))

omit [NumberField K]

lemma run_light (g : Light p.base) : Light (p.run t) :=
  g.map fun b => (wick p.h).run (stage b p.a t) (Tape.pull p.a (tape t))

lemma run_zero (r : Clock) : p.run (v := v) 0 r = ⟨p.base r,0⟩ := by
  simp [run,Translator.run]

lemma run_exact (d : ℝ) (f : α → β) (r : Clock) :
    p.run (t + Test.exact d f) r = (p.run t r).put (send d (f ∘ p.a)) := by
  simp [run,Translator.run,stage_add,stage_exact,Session.put]

def dial (p : Panel O S K Ω α) (v : FinPlace K) (l : WLabel S) (d : ℝ) :=
  (wick (v := v) p.h).dial l d

lemma ready (p : Panel O S K Ω α) (v : FinPlace K) (l : WLabel S) (d : ℝ) :
    l.Ready v.1 (p.dial v l d) 0 (d-p.h) :=
  (l.eventually_ready _ _ _).exists.choose_spec

lemma run_probe (d : ℝ) (l : WLabel S) (f : α → Ainf v.1) (r : Clock) :
    p.run (t + Test.probe d l f) r =
      (p.run t r).ask (l.compile (f ∘ p.a) (p.dial v l d) p.h 0 (d-p.h)) := by
  simp only [run,Translator.run,stage_add,stage_probe,map_add,tape_probe,
    Tape.pull_read]
  rw [Translator.read]
  rfl

lemma sub (u) (r : Clock) : (p.run t r).Sub (p.run (t+u) r) := by
  rw [run,run,stage_add,map_add,map_add]
  simp only [Session.Sub, Translator.run, map_add]
  exact ⟨⟨_,rfl⟩,_,rfl⟩

variable {p}

lemma Valid.open (g : p.Valid) : ∀ᶠ r in horizon, (p.run t r).Open p.h p.a := by
  filter_upwards [g] with r u
  exact ⟨(wick p.h).valid ((u.stage t).legit _), (u.stage t).port⟩

lemma Valid.spectator (g : p.Valid) (u) : Sees.Spectator (p.run t) (p.run (t+u)) :=
  (g.open (t+u)).mono fun r h => ⟨p.sub t u r,h.valid⟩

end

lemma shell_eq (p : Nat.Primes) (F : Frame S) (b : Band)
    (e : b.a * p.val = b.b) (n : ℕ) :
    WLabel.shell p F b.a b.pos n = bandLabel F b n := by
  rcases b with ⟨a,b,h,g⟩
  have : (p.val:ℝ)*a = b := (mul_comm _ _).trans e
  subst b
  rfl

variable [Finite Ω] [Nonempty Ω] [World.Rules S v.1]
variable {P : Setup K S} [Flow.Laws P.flow] {c : Ctx P.flow}
variable {s : c.I → ℝ} {t : Test (Hot S v) c.Ω}
variable {p : Panel O S K Ω c.Ω} {w : World S v.1 c.Ω} {R : Arena C v.2}

lemma Prices.digit_cap (q : p.Prices R (c.Q (some v) s)) (g : p.Valid)
    (sw : Sees R (p.run t) p.h p.a w) (fw : w.Forward)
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
    (sw : Sees R (p.run t) p.h p.a w) (fw : w.Forward)
    (carry : ∀ i, ((c.desk i).2.world v).Carries id w (c.sym i))
    (starts : ∀ i, ∀ᶠ r in horizon, (p.base r).Holds (S.core (s i)) (c.sym i ∘ p.a)) :
    Sound c v s t p.h w where
  forward := fw
  carry := carry
  exact := by
    intro d A f hf k l
    have ev : ∀ᶠ r in horizon, (p.run t r).c.Holds (S.core d) (f ∘ p.a) := by
      rcases Test.mem_add.mp hf with h|h
      · exact Eventually.of_forall fun _ => stage_holds h
      · obtain ⟨i,-,e⟩ := Test.mem_sum.mp h
        cases Test.mem_exact.mp e
        exact (starts i).mono fun _ u => u.add
    exact sw.exact (ev.mono fun _ u => u.comp k)
  probe := by
    intro d l f hf
    apply sw.to_hit
    filter_upwards [g] with r plug
    exact (wick p.h).installed R (wick_ready _ _) ((plug.stage t).legit _)
      (Lab.tape_has p.a hf)
  add_probe := by
    intro u d l f b c m hm sl low high
    rw [← sub_le_iff_le_add']
    refine sw.scan_le (g.spectator t u) (p.ready v l d) sl hm low high ?_
    refine (q (t+u+Test.probe d l f) (t+u)).congr' (Eventually.of_forall fun r => ?_)
    rw [p.run_probe (t+u) d l f r]
  add_digit := by
    intro u d F b n f e le hit
    simpa only [add_zero] using q.digit_cap g sw fw d F b n f e le hit u

end Panel

namespace Reel

variable [Finite Ω] [Nonempty Ω]
variable {x : Reel C Ω α} {h : ℝ}

lemma prices [World.Rules S v.1] (R : Arena C v.2) (hx : x.Run)
    (a : x.Anchor h) {base : Clock → Config O S K Ω}
    (g : Panel.Valid ⟨base,x.port,h⟩)
    (m : ∀ᶠ r in horizon, Match (base r) ((x.shot r).cfg + send h x.port)) :
    Panel.Prices ⟨base,x.port,h⟩ R ((hotLab R).pay x) := by
  intro t u
  rw [(hotLab R).pay_eq hx a t, (hotLab R).pay_eq hx a u, sub_sub_sub_cancel_right]
  refine (((hotLab R).tendsto_mount hx.toRoll h t).sub
    ((hotLab R).tendsto_mount hx.toRoll h u)).congr' ?_
  filter_upwards [g,m,eventually_ge 0] with r plug i hr
  rw [(hotLab R).raw_eq_meter plug i (hx.valid hr) t,
    (hotLab R).raw_eq_meter plug i (hx.valid hr) u,
    sub_sub_sub_cancel_right]
  rfl

def panel (x : Reel C Ω α) (h : ℝ) : Panel O S K Ω α :=
  ⟨fun r => (x.shot r).cfg + send h x.port, x.port, h⟩

lemma Pulse.panel (hx : x.Pulse) (h) : (x.panel h).Valid :=
  (eventually_ge 0).mono fun _ hr => Lab.mount_plug (hx.valid hr) _ _

lemma Pulse.panel_light (hx : x.Pulse) (h) : Light (x.panel h).base :=
  hx.light.map fun z => z.cfg + send h x.port

omit [Finite Ω] [Nonempty Ω] in
lemma panel_run_add (x : Reel C Ω α) (h) (t : Test (Hot S v) α) (r) :
    ∃ d, ((x.panel h).run t r).c = (x.shot r).cfg + d :=
  ⟨_, add_assoc ..⟩

lemma Run.panel_prices [World.Rules S v.1] (R : Arena C v.2)
    (hx : x.Run) (a : x.Anchor h) :
    (x.panel h).Prices R ((hotLab R).pay x) :=
  prices R hx a (hx.panel _) (Eventually.of_forall fun _ => Match.refl _)

def console (x : Reel C Ω α) : Panel O S K Ω α :=
  ⟨fun r => (x.shot r).cfg, x.port, 0⟩

lemma Ready.console (hx : x.Ready) : x.console.Valid :=
  (eventually_ge 0).mono fun _ hr => ⟨hx.valid hr,hx.ported hr⟩

lemma Ready.console_prices [World.Rules S v.1] (R : Arena C v.2)
    (hx : x.Ready) :
    x.console.Prices R ((hotLab R).pay x) :=
  prices R hx.run (hx.anchor le_rfl) hx.console
    ((eventually_ge 0).mono fun _ hr => (RD.holds (hx.ported hr)).cert)

end Reel


end

section


open BSD.C02.Mill.Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs O S K}
variable {Ω Ω' α β : Type}

open Spectrum hiding Arena Arenas

variable {v : FinPlace K}

open Flow (Test Ctx)

section
variable {P : Setup K S} [Flow.Laws P.flow]

lemma Q_injective (x : Desk P α) (v) {d : ℝ} (hd : 0 ≤ d)
    {f : α → β} (inj : Function.Injective f) :
    x.ctx.Q v 0 (.exact d f) = d * x.e := by
  change _ = d * x.ctx.ent id
  rw [x.ctx.ent_inj Function.injective_id,Finset.mul_sum,
    x.ctx.Q_exact_inj v 0 (fun _ => hd) inj]
  simp

lemma quiet_of_sound [World.Rules S v.1] (x : Desk P α)
    (s : Sound x.ctx v 0 0 0 (x.world v)) (q : (x.world v).Quiet id) :
    x.e = 0 := by
  have := x.finite
  let := Fintype.ofFinite α
  let n := Fintype.card α
  let σ : α ≃ Fin n := Fintype.equivFin α
  let f : α → ℤ := fun i => (σ i).val
  have inj : Function.Injective (fun i => (f i : ZMod (v.1.val^n))) := by
    have val (i) : (f i : ZMod (v.1.val^n)).val = (σ i).val := by
      rw [show (f i : ZMod (v.1.val^n)) = ((σ i).val : ℕ) by simp [f]]
      exact ZMod.val_natCast_of_lt ((σ i).isLt.trans (Nat.lt_pow_self v.1.property.one_lt))
    intro i j e
    exact σ.injective (Fin.ext (by rw [← val, ← val]; exact congrArg ZMod.val e))
  let F := Classical.ofNonempty (α := Frame S)
  let b : Band := ⟨1,v.1.val,one_pos,by exact_mod_cast v.1.property.one_lt⟩
  obtain ⟨d,hd,h⟩ := World.Rules.quiet_hit (fun i => (f i : Ainf v.1))
    (bandLabel F b n) (q (fun i => (f i : Ainf v.1)) n)
  have cost := s.add_digit 0 d F b n f (one_mul _) hd.le (by rw [sub_zero]; exact h)
  rw [add_zero, zero_add, Flow.Ctx.Q_zero,Q_injective x _ hd.le inj] at cost
  exact le_antisymm (nonpos_of_mul_nonpos_right cost hd) x.e_nonneg

end

open Kit

namespace Estate

variable [WAPI] {k : Kit C} (E : Estate k)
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
  obtain ⟨w,sw⟩ := Sees.exists_world (E.arena v)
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
    letI : Flow.Laws k.setup.flow := k.flow_laws
    quiet_of_sound d (E.single d v)
  cold := cold_limit
  scale := cold_scale

end Estate


end

section


open Spectrum hiding Arena Arenas
open Filter
open scoped Topology NumberField
open Flow (Test Read Ctx)

variable {K : Type} [Field K] [NumberField K] {S : Scene}
variable {P : Setup K S} {v : FinPlace K} {α β : Type}


namespace SpreadCap

variable {f : α → 𝓞 K} {z : α → ZMod v.1.val}

open scoped Pointwise in
lemma hit_tag [Finite α] {w : World S v.1 α} {F : Frame S} {b : Band}
    (hz : ∀ i, ‖v.2 (f i) - (z i).val‖ < 1)
    (tag : w.Tag F (F.slab b) v.2 1 f) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), w.Hit (bandLabel F b 1) 0 d (fun i => (z i).val) := by
  have t : Tendsto (b.b * ·) (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using ((show Tendsto id (𝓝 (0:ℝ)) (𝓝 0) from tendsto_id).const_mul b.b)
  have e : Tendsto (fun d => Real.exp (-(b.b*d))) (𝓝[>] 0) (𝓝 1) := by
    simpa using t.neg.rexp
  filter_upwards [t.eventually (gt_mem_nhds (Real.log_pos
      (show 1 < (v.1.val:ℝ) by exact_mod_cast v.1.property.one_lt))),
    self_mem_nhdsWithin,
    eventually_all.mpr (fun i => e.eventually (lt_mem_nhds (hz i)))]
    with d hd pos h
  apply World.hit_of_deep (b := b.b*d) _
    (fun q m => by rw [zero_add]; exact mul_le_mul_of_nonneg_right m.2.le (le_of_lt pos))
  change W.Deep 1 _ (w.M.wact.e F (F.slab b) (w.x.wval (fun i => (z i).val)))
  rw [W.deep_ghost (j := 0) (by simpa using hd.le)]
  intro i hi
  obtain rfl : i = 0 := by omega
  rw [Function.iterate_zero_apply, w.M.ghost_e _ (F.slab_cell b),
    Model.Symbol.ghost_wval, zpow_zero, one_smul, one_mul]
  simp only [map_natCast]
  rw [← sub_zero (w.M.act.e _ _ _),
    ← (w.tag_one _ (F.slab_cell b) v.2 f).mp tag,
    ← map_sub, ← map_sub]
  refine (w.M.contraction _ (F.slab_cell b) _).trans (w.x.bound _ (Real.exp_pos _).le ?_)
  intro i
  rw [Pi.sub_apply,norm_sub_rev]
  exact (h i).le

lemma shrink (b : Band) (r : ℝ) (h : r < b.ell) :
    ∃ j : Band, j.Inside b ∧ r < j.ell := by
  have l : Tendsto (b.a + ·) (𝓝[>] (0:ℝ)) (𝓝 b.a) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using ((show Tendsto id (𝓝 (0:ℝ)) (𝓝 0) from tendsto_id).const_add b.a)
  have u : Tendsto (b.b - ·) (𝓝[>] (0:ℝ)) (𝓝 b.b) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using ((show Tendsto id (𝓝 (0:ℝ)) (𝓝 0) from tendsto_id).const_sub b.b)
  obtain ⟨t,h,tlt,pos⟩ := ((((u.div l b.pos.ne').log (div_pos b.pos' b.pos).ne').eventually
    (lt_mem_nhds h)).and ((l.eventually_lt u b.lt).and self_mem_nhdsWithin)).exists
  change 0 < t at pos
  exact ⟨⟨_,_, add_pos b.pos pos, tlt⟩, ⟨lt_add_of_pos_right _ pos, sub_lt_self _ pos⟩, h⟩

def Saving (x : Desk P α) (v : FinPlace K) (f : α → 𝓞 K) (r : ℝ) :=
  r ≤ 0 ∨ ∃ b : Band, b.b ≤ b.a * (v.1.val:ℝ) ∧ x.Tag b f ∧ r ≤ b.ell

lemma economize [Probing P] [Flow.Laws P.flow] {x : Desk P α}
    (hz : ∀ i, ‖v.2 (f i) - (z i).val‖ < 1)
    {r r' : ℝ} (save : Saving x v f r) (lt : r' < r) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), Cap x.ctx (some v) 0 0 (.exact d z)
      ((Real.log v.1.val - r') * d) := by
  have s := Probing.single x v
  have := x.finite
  rcases save with r0 | ⟨b,bp,tag,le⟩
  · filter_upwards [self_mem_nhdsWithin] with d (pos : 0 < d)
    have c := digit_full (k := 1) s pos.le fun i => (z i).val
    rw [pow_one] at c
    simp only [Int.cast_natCast,ZMod.natCast_zmod_val,Nat.cast_one,one_mul] at c
    exact c.enlarge (mul_le_mul_of_nonneg_right (show Real.log v.1.val ≤ _ - r' from by linarith) pos.le)
  obtain ⟨j,hj,ej⟩ := shrink b _ (lt.trans_le le)
  have jp := hj.2.trans_le (bp.trans (mul_le_mul_of_nonneg_right hj.1.le (by positivity)))
  let F : Frame S := Classical.ofNonempty
  filter_upwards [self_mem_nhdsWithin, hit_tag hz (tag v F j hj)] with d (pos : 0 < d) h
  have c := digit_save (F := F) (k := 1) s pos.le jp (f := fun i => (z i).val) (by simpa only [Int.cast_natCast] using h)
  rw [pow_one] at c
  simp only [Int.cast_natCast,ZMod.natCast_zmod_val,Nat.cast_one,one_mul] at c
  exact c.enlarge (mul_le_mul_of_nonneg_right (by gcongr) pos.le)

lemma viaFiber [Finite β] [Flow.Laws P.flow] {x : Desk P α} {d r : ℝ} (hd : 0 < d)
    (z : α → β) (bal : ∀ a b, Nat.card {i // z i = a} = Nat.card {i // z i = b})
    (cap : Cap x.ctx (some v) 0 0 (.exact d z) (r * d)) :
    x.e ≤ Real.log (Nat.card α) - Real.log (Nat.card β) + r := by
  have := x.finite
  obtain ⟨i⟩ := x.nonempty
  have : Nonempty α := ⟨i⟩
  have : Nonempty β := ⟨z i⟩
  let G := {j // z j = z i}
  have : Nonempty G := ⟨⟨i,rfl⟩⟩
  let e : α ≃ β × G := (Equiv.sigmaFiberEquiv z).symm.trans <|
    (Equiv.sigmaCongrRight fun a => (Finite.card_eq.mp (bal a (z i))).some).trans
      (Equiv.sigmaEquivProd β G)
  let y := Prod.snd ∘ e
  rw [Nat.card_congr e, Nat.card_prod, Nat.cast_mul,
    Real.log_mul (by exact_mod_cast Nat.card_pos.ne') (by exact_mod_cast Nat.card_pos.ne'), add_sub_cancel_left]
  apply le_of_mul_le_mul_left _ hd
  rw [mul_add,mul_comm d r, ← Q_injective x (some v) hd.le e.injective]
  have bill := cap (.exact d y)
  rw [zero_add] at bill
  refine (x.ctx.Q_mono _ _ ?_).trans (bill.trans (add_le_add_left ?_ _))
  · rw [Test.exact_le]
    intro j k h
    exact Prod.ext (show z j = z k from h le_rfl (by simp)) (show y j = y k from h le_rfl (by simp))
  · refine (Flow.Laws.aligned _ _ _ hd.le _).trans (mul_le_mul_of_nonneg_left ?_ hd.le)
    refine (Flow.Laws.size _ _).trans ?_
    apply Real.log_le_log (by exact_mod_cast Nat.card_pos)
    exact_mod_cast Nat.card_le_card_of_injective _ Subtype.val_injective

variable [Probing P] [Flow.Laws P.flow] {I : Type} [Fintype I] {f : I → α → 𝓞 K}

lemma bound (x : Desk P α) {r : I → ℝ} (spread : Spread v f)
    (save : ∀ i, Saving x v (f i) (r i)) :
    x.e ≤ Real.log (Nat.card α) - ∑ i, r i := by
  obtain ⟨z,hz,bal⟩ := spread
  have tend : Tendsto (fun ε : ℝ => ∑ i, (r i - ε)) (𝓝[>] 0) (𝓝 (∑ i, r i)) := by
    apply tendsto_finsetSum
    intro i _
    simpa using ((show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0)
      from tendsto_id'.mpr nhdsWithin_le_nhds).const_sub (r i))
  apply ge_of_tendsto (tend.const_sub _)
  filter_upwards [self_mem_nhdsWithin] with ε (pos : 0 < ε)
  obtain ⟨d,hd,c⟩ := ((eventually_mem_nhdsWithin).and (eventually_all.mpr fun i =>
    economize (hz i) (save i) (sub_lt_self _ pos))).exists
  refine (viaFiber (v := v) (r := ∑ i, (Real.log v.1.val - (r i - ε))) hd z bal ?_).trans ?_
  · rw [Finset.sum_mul]
    exact Cap.of_sep _ _ c fun _ _ h => funext h
  · have : NeZero v.1.val := ⟨v.1.property.ne_zero⟩
    rw [Nat.card_fun, Nat.card_eq_fintype_card (α := I), Nat.card_eq_fintype_card
      (α := ZMod _), ZMod.card, Nat.cast_pow, Real.log_pow, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linarith

lemma ceiling (x : Desk P α) (v : FinPlace K) (b : I → Band) (f : I → α → 𝓞 K)
    (hb : ∀ i, (b i).b ≤ (b i).a * (v.1.val:ℝ)) (hs : Spread v f)
    (htag : ∀ i, x.Tag (b i) (f i)) :
    x.e ≤ Real.log (Nat.card α) - ∑ i, (b i).ell :=
  bound x hs fun i => .inr ⟨_,hb i,htag i,le_rfl⟩

end SpreadCap


end

end OAI.NumberTheory.BSD.C02.Mill.BuildDesk
