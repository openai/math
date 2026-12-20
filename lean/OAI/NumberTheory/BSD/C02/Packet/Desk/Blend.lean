module

public import OAI.NumberTheory.BSD.C02.Packet.Desk.Lab
public import OAI.NumberTheory.BSD.C02.Packet.Desk.Pi
public import OAI.NumberTheory.BSD.C02.Packet.Desk.Factory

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

open Flow (Ports Test Read)
variable {P : Ports} {v : Flavor K}

namespace Reel

structure Blend (s : ℝ) (x y z : Reel C Ω α) : Prop where
  left : x.port = z.port
  right : y.port = z.port
  mix {t : Clock} (ht : 0 ≤ t) :
    Mix s (x.shot t).cfg (y.shot t).cfg (z.shot t).cfg
  q {t : Clock} (ht : 0 ≤ t) :
    (z.shot t).q = (1-s)*(x.shot t).q + s*(y.shot t).q

variable {s : ℝ}

lemma Blend.refl (x : Reel C Ω α) (s : ℝ) : Blend s x x x :=
  ⟨rfl, rfl, fun _ => .refl _, fun _ => by ring⟩

lemma Blend.placeAt {x y z : Reel C Ω α} (h : Blend s x y z) (a b : ℝ) :
    Blend s (x.placeAt a) (y.placeAt b) (z.placeAt ((1-s)*a+s*b)) :=
  ⟨h.left,h.right,fun ht => mix_shift (h.mix ht) a b, fun ht => h.q ht⟩

lemma Blend.place {x y z : Reel C Ω α} (h : Blend s x y z) (a : ℝ) :
    Blend s (x.placeAt a) (y.placeAt a) (z.placeAt a) := by
  simpa only [show (1-s)*a+s*a = a by ring] using h.placeAt a a

lemma Blend.rename {x y z : Reel C Ω α} (h : Blend s x y z)
    (e : β ≃ α) (E : Ω' ≃ Ω) :
    Blend s (x.rename e E) (y.rename e E) (z.rename e E) :=
  ⟨by simp [Reel.rename,h.left], by simp [Reel.rename,h.right],
    fun t => (h.mix t).pull E, fun t => h.q t⟩

lemma Blend.pi {I : Type} [Fintype I] {Ω α : I → Type}
    {x y z : ∀ i, Reel C (Ω i) (α i)} (h : ∀ i, Blend s (x i) (y i) (z i)) :
    Blend s (pi x) (pi y) (pi z) where
  left := pi_port_congr (fun i => (h i).left)
  right := pi_port_congr (fun i => (h i).right)
  mix ht := by
    simp only [pi_cfg]
    exact Mix.sum (fun i _ => ((h i).mix ht).pull _)
  q ht := by
    simp only [pi_q, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => (h i).q ht)

lemma Rail.blend [Finite Ω] [Nonempty Ω] {x : Reel C Ω α} {M : ℝ → Reel C Ω α} {r}
    (h : Rail x M r) (hs : s ∈ Set.Ioo 0 1) (a b : ℝ) :
    Blend s (M a) (M b) (M ((1-s)*a+s*b)) := by
  have p := hs.1.le
  have q := sub_nonneg.mpr hs.2.le
  refine ⟨by rw [h.port,h.port], by rw [h.port,h.port], ?_, fun ht => ?_⟩
  · intro t ht
    have u := (h.joined ((1-s)*a) (s*b)).adv (smul_nonneg q ht) (smul_nonneg p ht)
    rw [(h.scaled q a).eq ht, (h.scaled p b).eq ht, ← add_smul, sub_add_cancel, one_smul] at u
    exact Push.mix hs u.push
  · rw [h.q,h.q,h.q]
    ring

end Reel

namespace Lab
variable [Finite Ω] [Nonempty Ω] (L : Lab C v P)

lemma mount_convex {x y z : Reel C Ω α} (hx : x.Roll) (hy : y.Roll) (hz : z.Roll)
    {s : ℝ} (hs : s ∈ Set.Icc 0 1) (w : Reel.Blend s x y z)
    (h : ℝ) (t u : Test P α) (a b : ℝ) :
    L.mount z h (t + u.shift ((1-s)*a+s*b)) ≤
      (1-s)*L.mount x h (t + u.shift a) + s*L.mount y h (t + u.shift b) := by
  apply le_of_tendsto_of_tendsto (L.tendsto_mount hz h _)
    (((L.tendsto_mount hx h _).const_mul _).add ((L.tendsto_mount hy h _).const_mul _))
  filter_upwards [Clock.eventually_ge 0] with d hd
  unfold raw
  rw [w.left,w.right,w.q hd, mul_sub, mul_sub, ← add_sub_add_comm]
  exact sub_le_sub (L.meter_convex
    (mount_plug (hx.valid hd) h _) (mount_plug (hy.valid hd) h _) (mount_plug (hz.valid hd) h _)
    hs ((w.mix hd).add (.refl _)) t u a b) le_rfl

private lemma bounded_flat (f : ℝ → ℝ) (B : ℝ) (bd : ∀ b, f b ≤ B)
    (cv : ∀ (a b s : ℝ), s ∈ Set.Ioo 0 1 → f ((1-s)*a+s*b) ≤ (1-s)*f a+s*f b)
    (x y : ℝ) : f x = f y := by
  suffices w : ∀ x y, f x ≤ f y from le_antisymm (w _ _) (w _ _)
  intro x y
  have t : Tendsto (fun s => (1-s)*f y + s*B) (𝓝[>] 0) (𝓝 (f y)) := by
    have h : Continuous (fun s => (1-s)*f y+s*B) := by fun_prop
    simpa using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi _))
  apply ge_of_tendsto t
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 from zero_lt_one)] with s hs
  have h := cv y ((x-(1-s)*y)/s) s hs
  rw [mul_div_cancel₀ _ hs.1.ne', add_sub_cancel] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (bd _) hs.1.le))

lemma mount_flat (M : ℝ → Reel C Ω α) (hr : ∀ a, (M a).Roll)
    (reach : ∀ a, (M 0).Reaches (M a))
    (step : ∀ a b (s : ℝ), s ∈ Set.Ioo 0 1 →
      Reel.Blend s (M a) (M b) (M ((1-s)*a+s*b)))
    (h : ℝ) (t : Test P α) (a : ℝ) :
    L.mount (M a) h t = L.mount (M 0) h t := by
  obtain ⟨B,u⟩ := L.mount_bound (M 0) (hr 0) h t
  refine bounded_flat (fun r => L.mount (M r) h t) B
    (fun r => u _ (hr r) (reach r)) ?_ a 0
  intro x y s hs
  simpa only [Test.zero_shift, add_zero] using L.mount_convex (hr x) (hr y) (hr _)
    ⟨hs.1.le,hs.2.le⟩ (step x y s hs) h t 0 0 0

end Lab


end

section


open BSD.C02.Mill.Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs O S K}
variable {Ω Ω' α β : Type}

open Flow (Ports Test Read)
variable {P : Ports} {v : Flavor K}

namespace Reel

variable {x : Reel C Ω α} {y : Reel C Ω' β} {h : ℝ}

lemma Anchor.prod (hx : x.Anchor h) (hy : y.Anchor h) : (x.prod y).Anchor h := by
  filter_upwards [hx,hy] with s a b
  exact (a.pull Prod.fst).add.pair (b.pull Prod.snd).add_left

lemma Iso.anchor {e E} (i : x.Iso y e E) (hy : y.Anchor h) : x.Anchor h := by
  filter_upwards [hy] with s b
  rw [i.shot]
  apply (b.pull E).mono
  rw [← i.port]
  exact fun _ _ a => e.injective a

lemma Anchor.pi {I : Type} [Fintype I] {Ω α : I → Type} {x : ∀ i, Reel C (Ω i) (α i)}
    (hx : ∀ i, (x i).Anchor h) : (pi x).Anchor h := by
  filter_upwards [eventually_all.mpr hx] with s a
  rw [pi_cfg]
  exact RD.tuple (fun i => RD.of_sum (Finset.mem_univ i) ((a i).pull (proj i)))

variable [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']

lemma Ready.anchor (hx : x.Ready) (a : h ≤ 0) : x.Anchor h :=
  hx.behind.recover hx.ported a

lemma Ready.anchor_start (hx : x.Ready) {s : ℝ} (a : h ≤ s) :
    (x.placeAt s).Anchor h := by
  filter_upwards [hx.anchor (sub_nonpos.mpr a)] with d b
  have g := b.shift s
  rw [Scene.shift_core,sub_add_cancel] at g
  exact g

lemma Anchor.free (a : x.Anchor h) (hx : x.Roll)
    (v : Flavor K) {T : Config O S K α} (hT : T.Good) :
    x.price v (send h id + T) = x.price v T := by
  rw [add_comm]
  exact hx.record_free v hT (a.mono fun _ g => g.add)

/-- Mounted at any sufficiently low anchor. -/
structure Run (x : Reel C Ω α) : Prop extends Roll x where
  anchors : ∀ᶠ h in atBot, x.Anchor h

lemma Ready.run (hx : x.Ready) : x.Run :=
  ⟨hx.roll,(eventually_le_atBot 0).mono fun _ => hx.anchor⟩

lemma Ready.run_start (hx : x.Ready) (s : ℝ) : (x.placeAt s).Run :=
  ⟨hx.roll.placeAt s,(eventually_le_atBot s).mono fun _ => hx.anchor_start⟩

lemma Iso.run {e E} (i : x.Iso y e E) (hy : y.Run) : x.Run :=
  ⟨i.roll hy.toRoll, hy.anchors.mono fun _ => i.anchor⟩

lemma Run.prod (hx : x.Run) (hy : y.Run) : (x.prod y).Run :=
  ⟨hx.toRoll.prod hy.toRoll,(hx.anchors.and hy.anchors).mono fun _ g => g.1.prod g.2⟩

lemma Run.pi {I : Type} [Fintype I] {Ω α : I → Type}
    [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)] {x : ∀ i, Reel C (Ω i) (α i)}
    (hx : ∀ i, (x i).Run) : (pi x).Run :=
  ⟨Roll.pi (fun i => (hx i).toRoll),
    (eventually_all.mpr (fun i => (hx i).anchors)).mono fun _ => Anchor.pi⟩

end Reel

namespace Lab

variable [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']
variable (L : Lab C v P) {x : Reel C Ω α} {y : Reel C Ω' β}

def pay (x : Reel C Ω α) (t : Test P α) :=
  limUnder atBot (fun h => L.mount x h t) - x.price v 0

lemma pay_eq (hx : x.Run) {h} (a : x.Anchor h) (t : Test P α) :
    L.pay x t = L.mount x h t - x.price v 0 := by
  have k : Tendsto (fun d => L.mount x d t) atBot (𝓝 (L.mount x h t)) :=
    tendsto_const_nhds.congr'
      (hx.anchors.mono fun _ b => L.mount_anchor hx.toRoll a b t)
  rw [pay,k.limUnder_eq]

lemma pay_plain (hx : x.Run) {t : Test P α} (ht : tape t = 0) :
    L.pay x t = x.up v (manifest (O := O) S K t) := by
  obtain ⟨h,a⟩ := hx.anchors.exists
  rw [L.pay_eq hx a,L.mount_plain hx.toRoll h ht,a.free hx.toRoll v (good_manifest _ _ _)]
  rfl

lemma pay_exact (hx : x.Run) (d : ℝ) (f : α → β) :
    L.pay x (.exact d f) = x.up v (send d f) := by
  rw [L.pay_plain hx (tape_exact ..),manifest_exact]

lemma pay_zero (hx : x.Run) : L.pay x 0 = 0 := by
  rw [L.pay_plain hx (map_zero _),map_zero,Reel.up_zero]

private lemma low (t : Test P α) :
    ∀ᶠ h : ℝ in atBot, ∀ r ∈ t, h ≤ r.depth := by
  induction t using Test.induction with
  | zero => simp
  | step r t ih =>
    filter_upwards [eventually_le_atBot r.depth,ih] with h a b
    intro z hz
    rcases Test.mem_add.mp hz with g|g
    · rwa [Test.mem_singleton.mp g]
    · exact b z g

lemma pay_mono (hx : x.Run) {t u : Test P α} (g : t ≤ u) :
    L.pay x t ≤ L.pay x u := by
  obtain ⟨h,a,b⟩ := (hx.anchors.and (low t)).exists
  rw [L.pay_eq hx a,L.pay_eq hx a]
  exact sub_le_sub (L.mount_mono hx.toRoll g b) le_rfl

lemma pay_iso {e E} (i : x.Iso y e E) (hy : y.Run) (t : Test P β) :
    L.pay x (t.pull e) = L.pay y t := by
  obtain ⟨h,b⟩ := hy.anchors.exists
  rw [L.pay_eq (i.run hy) (i.anchor b),L.pay_eq hy b,L.mount_iso i hy.toRoll]
  have h := i.price hy.toRoll v good_zero
  rw [map_zero] at h
  rw [h]

lemma pay_iso_same {y : Reel C Ω' α} {E} (i : x.Iso y (.refl _) E)
    (hy : y.Run) (t : Test P α) : L.pay x t = L.pay y t := by
  simpa using L.pay_iso i hy t

lemma pay_prod (hx : x.Run) (hy : y.Run) (t : Test P α) (u : Test P β) :
    L.pay (x.prod y) (t.pull Prod.fst + u.pull Prod.snd) = L.pay x t + L.pay y u := by
  obtain ⟨h,a,b⟩ := (hx.anchors.and hy.anchors).exists
  rw [L.pay_eq (hx.prod hy) (a.prod b), L.pay_eq hx a, L.pay_eq hy b,
    L.mount_prod hx.toRoll hy.toRoll, hx.toRoll.base_prod hy.toRoll, add_sub_add_comm]

lemma pay_convex {y z : Reel C Ω α} (hx : x.Run) (hy : y.Run) (hz : z.Run)
    {s : ℝ} (hs : s ∈ Set.Icc 0 1) (w : Reel.Blend s x y z)
    (p : x.price v 0 = z.price v 0) (q : y.price v 0 = z.price v 0)
    (t u : Test P α) (a b : ℝ) :
    L.pay z (t + u.shift ((1-s)*a+s*b)) ≤
      (1-s)*L.pay x (t + u.shift a) + s*L.pay y (t + u.shift b) := by
  obtain ⟨h,i,j,k⟩ := (hx.anchors.and (hy.anchors.and hz.anchors)).exists
  rw [L.pay_eq hx i, L.pay_eq hy j, L.pay_eq hz k,p,q,mul_sub,mul_sub,
    ← add_sub_add_comm, ← add_mul, sub_add_cancel, one_mul]
  exact sub_le_sub (L.mount_convex hx.toRoll hy.toRoll hz.toRoll hs w h t u a b) le_rfl

lemma pay_move {y : Reel C Ω α} (hx : x.Run) (hy : y.Run)
    (p : x.price v 0 = y.price v 0)
    {t : Test P α} (ht : tape t = 0)
    (M : ℝ → Reel C Ω α)
    (zero : M 0 = y)
    (hr : ∀ a, (M a).Roll)
    (reach : ∀ a, (M 0).Reaches (M a))
    (step : ∀ a b (s : ℝ), s ∈ Set.Ioo 0 1 →
      Reel.Blend s (M a) (M b) (M ((1-s)*a+s*b)))
    {d : ℝ} (c : Reel.Chase x (M 1) (manifest (O := O) S K t) d)
    (u : Test P α) :
    L.pay x (u+t) = L.pay y u + d := by
  obtain ⟨h,a,b⟩ := (hx.anchors.and hy.anchors).exists
  rw [L.pay_eq hx a, L.pay_eq hy b, p, add_comm u,
    L.mount_chase hx.toRoll (hr 1) c ht, L.mount_flat M hr reach step, zero,
    add_sub_right_comm]

end Lab


end

section


open BSD.C02.Mill.Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs O S K}
variable {Ω Ω' α β : Type}

open Flow (Test Read Ctx Request)

/-- Free copies at cold. -/
def Reel.ray [Finite Ω] [Nonempty Ω] (x : Reel C Ω α) (p : S.Site) : Prop :=
  x.price .cold (record p id) = 0

@[reducible] def flavor : Option (FinPlace K) → Flavor K
  | none => .cold
  | some v => .fin v

omit [NumberField K] in
lemma flavor_na (v : Option (FinPlace K)) : (flavor v).NA := by cases v <;> constructor

/-- Data we will need to choose for probes. -/
structure Kit (C : Costs O S K) where
  lab (v : Option (FinPlace K)) : Lab C (flavor v) (ports S v)
  world {α : Type} (x : Station C α) (v : FinPlace K) : Spectrum.World S v.1 α

namespace Kit

def setup (k : Kit C) : Setup K S where
  carrier := Station C
  finite := Station.finite
  nonempty := Station.nonempty
  liquid x t := x.ready.liquid (fun w => manifest (O := O) S K (t w))
  cost v _ _ _ x _ e s t := (k.lab v).pay
    ((Reel.pi fun i => (x i).reel.placeAt (s i)).rename e (.refl _)) t
  ray x := x.reel.ray
  world := k.world

abbrev flow (k : Kit C) := k.setup.flow

variable {k : Kit C}

abbrev st (x : Desk k.setup α) : Station C α := x
abbrev box (k : Kit C) (x : Station C α) : Desk k.setup α := x

lemma liquid_eq (x : Desk k.setup α) (t : Ticket K α) :
    x.liquid t = (st x).ready.liquid (fun w => manifest (O := O) S K (t w)) := rfl

lemma ht_eq (x : Desk k.setup α) : x.ht = (st x).ready.ht := by
  rw [Desk.ht,liquid_eq]
  simp only [Pi.zero_apply, map_zero]
  exact (st x).ready.liquid_zero

variable (c : Ctx k.flow)

abbrev item (i : c.I) := st (c.desk i).2
abbrev labels := ∀ i, (item c i).Ω

def part (s : c.I → ℝ) (i : c.I) := (item c i).reel.placeAt (s i)

/-- Rigging a context. -/
def rig (s : c.I → ℝ) : Reel C (labels c) c.Ω :=
  (Reel.pi (part c s)).rename c.symbols (.refl _)

lemma Q_eq (v) (s) (t) : c.Q v s t = (k.lab v).pay (rig c s) t := rfl

lemma parts_run (s) (i) : (part c s i).Run :=
  (item c i).ready.run_start (s i)

lemma rig_iso (s) : (rig c s).Iso (Reel.pi (part c s)) c.symbols (.refl _) :=
  Reel.rename_iso ..

lemma rig_run (s) : (rig c s).Run :=
  (rig_iso c s).run (Reel.Run.pi (parts_run c s))

lemma rig_anchor {s} {h} (hh : ∀ i, h ≤ s i) : (rig c s).Anchor h :=
  (rig_iso c s).anchor (Reel.Anchor.pi (fun i => (item c i).ready.anchor_start (hh i)))

lemma rig_behind (s) : (rig c s).Behind :=
  (rig_iso c s).behind (Reel.Behind.pi (fun i => (item c i).ready.behind.placeAt _))

lemma rig_zero_iso :
    (rig c 0).Iso (Reel.pi (fun i => (item c i).reel)) c.symbols (.refl _) := by
  have eq : part c 0 = fun i => (item c i).reel := by funext i; simp [part]
  rw [← eq]
  exact rig_iso c _

lemma rig_ready : (rig c 0).Ready :=
  (rig_zero_iso c).ready (Reel.Ready.pi (fun i => (item c i).ready))

lemma rig_sym (s) (a) (i) :
    c.sym i ((rig c s).port a) = (item c i).reel.port (a i) :=
  congrFun ((rig_iso c s).comm a) i

lemma rig_port (s) (a) :
    c.symbols ((rig c s).port a) = fun i => (item c i).reel.port (a i) :=
  (rig_iso c s).comm a

lemma rig_shot (s) (t) :
    (rig c s).shot t =
      ∑ i, Shot.pull (proj i) (Shot.shift (s i) ((item c i).reel.shot t)) := by
  rw [(rig_iso c s).shot]
  change Shot.pull id _ = _
  rw [Shot.pull_id]
  rfl

lemma rig_cfg (s) (t) :
    ((rig c s).shot t).cfg = ∑ i,
      pull (proj i) (shift (s i) ((item c i).reel.shot t).cfg) := by
  simp [rig_shot, Shot.cfg_sum]

lemma rig_start (s) (i) {t : Clock} (ht : 0 ≤ t) :
    ((rig c s).shot t).cfg.Holds (S.core (s i)) (c.sym i ∘ (rig c s).port) := by
  rw [rig_cfg]
  apply holds_sum (Finset.mem_univ i)
  have eq : c.sym i ∘ (rig c s).port = (item c i).reel.port ∘ proj i :=
    funext (fun a => rig_sym c s a i)
  rw [eq]
  apply Holds.pull
  rw [← zero_add (s i), ← Scene.shift_core]
  simpa using ((item c i).ready.ported ht).shift (s i)

lemma rig_base (s) (v : Flavor K) :
    (rig c s).price v 0 = ∑ i, (item c i).reel.price v 0 := by
  have r := fun i => (parts_run c s i).toRoll
  have h := (rig_iso c s).price (Reel.Roll.pi r) v good_zero
  rw [map_zero] at h
  rw [h,Reel.base_pi r]
  exact Finset.sum_congr rfl (fun i _ => (item c i).ready.roll.placeAt_base _ v)

lemma Q_exact (v) (s) (d : ℝ) (f : c.Ω → α) :
    c.Q v s (.exact d f) = (rig c s).up (flavor v) (send d f) := by
  rw [Q_eq,Lab.pay_exact _ (rig_run c s)]

lemma Q_cold (s) (t : Exact c.Ω) :
    c.Q none s t = (rig c s).price .cold (manifest (O := O) S K t) := by
  rw [Q_eq, (k.lab none).pay_plain (rig_run c s) (plain_tape t)]
  exact (rig_run c s).toRoll.up_cold _

lemma Q_widen (v) (s) (t : Exact c.Ω) :
    c.Q v s (widen t) = (rig c s).up (flavor v) (manifest (O := O) S K t) := by
  rw [Q_eq, (k.lab v).pay_plain (rig_run c s) (widen_tape t),widen_manifest]

lemma ent_eq (f : c.Ω → α) : c.ent f = (rig c 0).H f := by
  rw [Flow.Ctx.ent,Q_exact]
  exact (rig_run c 0).toRoll.up_cold _

variable (x : Desk k.setup α)

def oneLabel : labels x.ctx ≃ (st x).Ω where
  toFun a := a ()
  invFun b _ := b
  left_inv _ := rfl
  right_inv _ := rfl

lemma single_iso_start (s) :
    (rig x.ctx s).Iso ((st x).reel.placeAt (s ())) (.refl _) (oneLabel x) where
  shot t := by
    rw [rig_shot]
    change ∑ i : Unit, _ = _
    rw [Fintype.sum_unique]
    rfl
  port := funext (fun a => rig_sym x.ctx s a ())

lemma single_iso :
    (rig x.ctx 0).Iso (st x).reel (.refl _) (oneLabel x) := by
  simpa using single_iso_start x 0

lemma Q_single (v) (t) :
    x.ctx.Q v 0 t = (k.lab v).pay (st x).reel t := by
  rw [Q_eq]
  exact Lab.pay_iso_same _ (single_iso x) (st x).ready.run _

lemma Q_single_exact (v) (d : ℝ) (f : α → β) :
    x.ctx.Q v 0 (.exact d f) = (st x).reel.up (flavor v) (send d f) := by
  rw [Q_single]
  exact Lab.pay_exact _ (st x).ready.run _ _

lemma Q_single_cold (t : Exact α) :
    x.ctx.Q none 0 t = (st x).reel.price .cold (manifest (O := O) S K t) := by
  rw [Q_single, (k.lab none).pay_plain (st x).ready.run (plain_tape t)]
  exact (st x).ready.roll.up_cold _

lemma H_eq (f : α → β) : x.H f = (st x).reel.H f := by
  rw [Desk.H,Flow.Ctx.ent,Q_single_exact]
  exact (st x).ready.roll.up_cold _

lemma e_eq : x.e = (st x).reel.e := H_eq x id

lemma flow_e (i : c.I) :
    k.flow.e (c.desk i) = (item c i).reel.e :=
  e_eq (c.desk i).2

end Kit


end

end OAI.NumberTheory.BSD.C02.Mill.BuildDesk
