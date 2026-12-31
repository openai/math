module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.WaveEchoBoxTools
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Spring
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastAdd
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.WaveJukebox

/-!
# Reassembly in a pocket

We pass from stripped coefficients to whole fields in the pocket,
including holomorphy of active phases and of shifted phase ratios.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide Spool
open scoped Matrix FastAdd

variable [Request] [Design] [Forecast] [Zoom]

namespace Spool
variable (c : Chance)

theorem hol_eval {S : Set (K × KV 3 × K4)} :
    Hol (fun z => eval c z.1 z.2.1 z.2.2) S := by
  have i : Hol (fun z => z) S := Hol.id
  have a := i.snd.fst
  have u := i.snd.snd
  unfold eval Chance.place
  simp only [Ann.pocket, Matrix.cons_val_zero, Matrix.cons_val_one, div_eq_mul_inv]
  exact i.fst.pair
    (((((u.apply 1).mul (.const _)).mul (.const _)).add (a.apply 1)).pair
      ((((((u.apply 0).mul (.const _)).mul (.const _)).add (a.apply 0)).pair
        (a.apply 2)).pair ((u.apply 2).pair (u.apply 3))))

theorem lift_eval {S : Set (K × KV 3 × K4)} :
    LiftsOn (fun z => eval c z.1 z.2.1 z.2.2) S := by
  have i : LiftsOn (fun z => z) S := LiftsOn.id
  have a := i.snd.fst
  have u := i.snd.snd
  unfold eval Chance.place
  simp only [Ann.pocket, Matrix.cons_val_zero, Matrix.cons_val_one, div_eq_mul_inv]
  exact i.fst.pair
    (((((u.apply 1).mul (.const _)).mul (.const _)).add (a.apply 1)).pair
      ((((((u.apply 0).mul (.const _)).mul (.const _)).add (a.apply 0)).pair
        (a.apply 2)).pair ((u.apply 2).pair (u.apply 3))))

end Spool

namespace Chance

/-- Intermediate reassembly fee. -/
abbrev rim (c : Chance) := c.f * ADS.c 71

theorem arena_box {c : Chance} {u} (hu : u ∈ c.box) : Price (0.270 * c.ω) (u 2) :=
  mul_comm c.ω _ ▸ hu.2

end Chance

namespace Gateway
variable {f : Gateway}

theorem eval_rim (v : f.c.Valid)
    {a a' : KV 3} {u u' : K4} (θ)
    (da : a' ∈ disc f.c.rim a) (du : u' ∈ disc f.c.rim u) :
    eval f.c θ a' u' ∈ disc f.brush (eval f.c θ a u) := by
  have lt : f.brush ≤ f.c.rim := by eprice [f.c.y.pos]
  have da := high_pi_iff.mp (mem_disc.mp da)
  have du := high_pi_iff.mp (mem_disc.mp du)
  rw [mem_disc, high_prod_iff, high_prod_iff, high_prod_iff, high_prod_iff, high_prod_iff]
  simp only [eval, Chance.place, Prod.fst_sub, Prod.snd_sub, Ann.pocket,
    Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, div_eq_mul_inv]
  refine ⟨.zero, ?_, ⟨?_, (da _).mono lt⟩, (du _).mono lt, (du _).mono lt⟩
  all_goals rw [add_sub_add_comm, ← sub_mul, ← sub_mul]
  · exact ((((du 1).mul_price v.unit_price).mul_price
      (show Price 0 (3 : K)⁻¹ by zprice [])).mono (by eprice [f.c.y.pos])).add ((da _).mono lt)
  · exact ((((du 0).mul_price v.unit_price).mul_price
      v.red_exact.price).mono (by eprice [f.c.y.pos])).add ((da _).mono lt)

theorem arg_eval (ℓ : f.register.Label) (a u) :
    f.road.arg ℓ (eval f.c 0 a u) = f.road.phase ℓ a u := by
  simpa using f.road.arg_eval ℓ 0 a u

theorem Won.lifts_phase (w : f.Won) (ℓ) :
    Lifts (Function.uncurry (f.road.phase ℓ)) := by
  have j : Lifts (fun z : KV 3 × K4 => eval f.c 0 z.1 z.2) :=
    ((LiftsOn.const 0).pair LiftsOn.id).post (lift_eval f.c)
  exact (((LiftsOn.const ℓ).pair j).post w.arg).congr fun z _ => arg_eval ℓ z.1 z.2

namespace Usable
variable (h : f.Usable)
include h
variable {u : K4} {a : KV 3} {ℓ : f.register.Label} {n : ℕ}

theorem active_rig (hu : u ∈ f.c.box) (hn : n ≤ f.c.wall)
    (ha : f.road.Active n ℓ a u) :
    f.RigStage ℓ (f.c.place a u) :=
  ⟨Chance.arena_box hu, ha.mono (h.won.braided _ _ _) le_rfl hn⟩

theorem high_phase [ArcTheory] (hu : u ∈ f.c.box) (hn : n ≤ f.c.wall)
    (ha : f.road.Active n ℓ a u)
    {z} (dz : z ∈ disc f.c.rim (a, u)) :
    High 0 (f.road.phase ℓ z.1 z.2 - f.road.phase ℓ a u) := by
  obtain ⟨da, du⟩ := high_prod_iff.mp (mem_disc.mp dz)
  rw [← arg_eval, ← arg_eval]
  exact h.high_arg (h.active_rig hu hn ha) (eval_rim h.valid _ da du)

theorem rim_slab (hu : u ∈ f.c.box) (a) :
    disc f.c.rim (a, u) ⊆ (f.road.width .regular u).slab a u := by
  exact (disc_anti (by eprice [f.c.y.pos])).trans
    (h.valid.disc_slab f.center270 hu.2 .regular a)

variable [ArcTheory] [ElemTheory]

theorem slab_rim (hu : u ∈ f.c.box) {z} (hz : z ∈ (f.road.width .regular u).slab a u) :
    disc f.c.rim z ⊆ (f.road.width .regular u).slab a u := by
  rw [← Road.slab_eq (R := f.road) h.valid hz]
  exact h.rim_slab (Road.slab_box (R := f.road) h.valid hu hz) _

theorem hall : f.road.Hall where
  box hu hz := Road.slab_box (R := f.road) h.valid hu hz
  active _ hz hn := (h.won.slab_active h.valid hn hz).mp

omit [ElemTheory] in
theorem standing : f.road.Standing where
  phase := h.won.lifts_phase
  chart hu a := ((Geo.Spring.chart h.valid.regular).hol _ (h.valid.box_pocket hu)).comp
    Hol.id.snd fun _ hz => disc_anti (by eprice [f.c.y.pos]) (h.valid.cart_disc _ _ _ hz.2)

omit [ArcTheory] [ElemTheory] in
theorem phase (hu : u ∈ f.c.box) (hn : n ≤ f.c.wall) (ha : f.road.Active n ℓ a u) :
    Hol (Function.uncurry (f.road.phase ℓ)) ((f.road.width .regular u).slab a u) := by
  let S := (f.road.width .regular u).slab a u
  let e (z : KV 3 × K4) := eval f.c 0 z.1 z.2
  have j : Hol e S := (hol_eval f.c (S := Set.univ)).comp
    ((Hol.const 0).pair Hol.id) fun _ _ => trivial
  have sp := (h.rig.here (h.active_rig hu hn ha)).space.comp j.snd.snd.snd fun _ hz =>
    Road.hood_cell (Road.hood_anti (Road.slab_place h.valid hz))
  have arg : Hol (fun z => f.road.arg ℓ (e z)) S := by
    rw [funext (f.road.arg_def ℓ)]
    exact ((((Hol.const _).mul j.snd.snd.fst.fst).add
      ((Hol.const _).mul j.snd.fst)).add sp).add ((Hol.const _).mul j.fst)
  exact arg.congr fun z _ => arg_eval ℓ _ _

theorem hol_wave (hu : u ∈ f.c.box) (hn : n ≤ f.c.wall) (ha : f.road.Active n ℓ a u) :
    Hol (fun z => KC.phase (f.road.phase ℓ z.1 z.2)) (disc f.c.rim (a, u)) :=
  (hol_phase _).comp ((h.phase hu hn ha).mono (h.rim_slab hu _))
    fun _ hz => h.high_phase hu hn ha hz

/-- A tiny holomorphic shift gives a phase *ratio* holomorphic
on the full slab, not just the much smaller physical wave width. -/
theorem phase_ratio (hu : u ∈ f.c.box) (hn : n ≤ f.c.wall)
    (ha : f.road.Active n ℓ a u)
    {T : KV 3 × K4 → KV 3 × K4}
    (g : Hol T ((f.road.width .regular u).slab a u))
    (tiny : ∀ z ∈ (f.road.width .regular u).slab a u, T z ∈ disc f.c.rim z) :
    Hol (fun z => KC.phase (f.road.phase ℓ (T z).1 (T z).2 - f.road.phase ℓ z.1 z.2))
      ((f.road.width .regular u).slab a u) := by
  have p := h.phase hu hn ha
  refine (hol_phase 0).comp ((p.comp g fun z hz => h.slab_rim hu hz (tiny z hz)).sub p) ?_
  intro z hz
  rw [mem_disc, sub_zero]
  exact h.high_phase (h.hall.box hu hz) hn ((h.won.slab_active h.valid hn hz).mpr ha) (tiny z hz)

variable [FourierTheory] {g : Road.Song}

/-- Reassemble along any holomorphic section on which
the finitely many active waves themselves are holomorphic. -/
theorem reassemble (hg : f.road.Hears n g)
    (hu : u ∈ f.c.box) (hn : n ≤ f.c.wall)
    {A : Type} [Arcs A] {S : Set A} {T : A → KV 3 × K4}
    (hol : Hol T S)
    (sl : Set.MapsTo T S ((f.road.width .regular u).slab a u))
    (wave : ∀ i, f.road.Active f.c.wall i a u →
      Hol (fun x => KC.phase (f.road.phase i (T x).1 (T x).2)) S) (θ) :
    Hol (fun x => g (f.road.point θ (T x).1 (T x).2)) S := by
  have e := hg.envelopes h.hall hu hn θ a
  have c := h.won.chamber (f.c.place a u)
  refine (Hol.sum (s := f.road.roll (f.c.place a u))
    (fun i hi => (wave i (c.mem.mp hi)).mul
      ((e.hol i (c.mem.mp hi).toAllowed).comp hol sl))).congr fun x hx => ?_
  rw [← f.road.loop_zero g]
  exact ((e.hums _ (sl hx)).sound_expand c hn (f.road.pitch _ _)).symm

theorem assemble (hg : f.road.Hears n g)
    (hu : u ∈ f.c.box) (hn : n ≤ f.c.wall) (θ) (a : KV 3) :
    Hol (fun z => g (f.road.point θ z.1 z.2)) (disc f.c.rim (a, u)) :=
  h.reassemble hg hu hn Hol.id (fun _ hz => h.rim_slab hu a hz)
    (fun _ => h.hol_wave hu le_rfl) θ

theorem back_box (hg : f.road.Hears n g)
    (hu : u ∈ f.c.box) (hn : n ≤ f.c.wall) (θ) (a : KV 3) :
    Hol (fun v : K => g (f.road.point θ (a + Pi.single 2 v) u)) (disc f.c.η 0) := by
  refine h.reassemble (a := a) hg hu hn (T := fun v => (a + Pi.single 2 v, u)) ?_ ?_ ?_ θ
  · refine ((Hol.const _).add (hol_pi_iff.mpr fun i => ?_)).pair (.const _)
    by_cases hi : i = 2
    · subst i; simpa using (Hol.id (U := disc f.c.η 0))
    · simp only [Pi.single_eq_of_ne hi]
      exact .const _
  · intro v hv
    refine ⟨?_, mem_disc_self, mem_disc_self, mem_disc_self, mem_disc_self⟩
    change _ + _ ∈ disc f.c.η a
    rw [mem_disc, add_sub_cancel_left, high_pi_iff]
    intro i
    by_cases hi : i = 2
    · subst i; simpa using (mem_disc.mp hv)
    · rw [Pi.single_eq_of_ne hi]
      exact .zero
  · intro i _
    simp [Road.phase_shift]
    exact .const _

end Usable
end Gateway

namespace Chance.Valid
variable {c : Chance} (h : c.Valid)
include h

theorem box_rim [ArcTheory] {u} (hu : u ∈ c.box) :
    ∃ i : K4 → K4,
      Hol i (disc c.F75 (c.b.pocketChart u)) ∧
      Set.MapsTo i (disc c.F75 (c.b.pocketChart u)) (disc c.rim u) ∧
      Set.RightInvOn i c.b.pocketChart (disc c.F75 (c.b.pocketChart u)) := by
  have t := hu.2
  have band : u ∈ c.b.pocketBand := h.flag_pocket (t.mono (by eprice [c.y.pos]))
  have hr : 3 * geo c.y ≤ c.F75 := by eprice [c.y.pos]
  have p {d} := Geo.Spring.patch_lifts (d := d) h.regular
    (t.high (by eprice [c.y.pos])) (r := c.F75)
  refine ⟨fun X => Geo.Spring.patch c.b (u, X - c.b.pocketChart u), ?_, ?_, ?_⟩
  · refine ((Geo.Spring.patch_rate h.regular).hol (u, 0) ⟨band, rfl⟩).comp
      ((Hol.const u).pair (Hol.id.sub (.const _))) fun X hx => ?_
    rw [mem_disc, high_prod_iff]
    simpa only [Prod.fst_sub, Prod.snd_sub, sub_self, sub_zero] using
      And.intro (show High (6 * geo c.y) (0 : K4) from .zero)
        (show High (6 * geo c.y) _ from (mem_disc.mp hx).mono (by eprice [c.y.pos]))
  · exact fun _ hx => (p (mem_disc.mp hx) hr).2.2.mono (by eprice [c.y.pos])
  · exact fun _ hx => (p (mem_disc.mp hx) hr).2.1.trans (add_sub_cancel _ _)
end Chance.Valid

namespace Wave.Weft
variable [ArcTheory] [ElemTheory] [FourierTheory]
  {f : Gateway} {n : ℕ} {F : Sweep.Score} (h : Weft f n F)
  (w : f.Usable) (hn : n ≤ f.c.wall)
include h w hn

theorem back
    (belt : ∀ k, Function.support (fun X => F (k, X)) ⊆
      f.c.b.pocketChart '' f.c.box)
    (t θ) : f.c.Back fun z => F (pack t θ z.1, z.2) := by
  intro u _ a
  by_cases hx : f.c.b.pocketChart u ∈ f.c.b.pocketChart '' f.c.box
  · obtain ⟨v, hv, e⟩ := hx
    rw [← e]
    exact w.back_box (h.hears t) hv hn θ a
  · refine (Hol.const 0).congr fun v _ => (not_ne_iff.mp fun ne => hx (belt _ ne)).symm

theorem box {u : K4} (hu : u ∈ f.c.box) (t θ a) :
    Hol (fun z => F (pack z.1 z.2.1 z.2.2.1, f.c.b.pocketChart z.2.2.2))
      (disc 0 t ×ˢ (disc 0 θ ×ˢ disc f.c.rim (a, u))) :=
  hol_prod (fun s _ => hol_prod
    (fun y _ => w.assemble (h.hears s) hu hn y a)
    (fun z _ => h.theta s θ z.1 (f.c.b.pocketChart z.2)))
      (fun z _ => h.ctrl t z.1 z.2.1 (f.c.b.pocketChart z.2.2))

theorem hol_box {u} (hu : u ∈ f.c.box) (k) :
    Hol F (disc f.c.F75 (k, f.c.b.pocketChart u)) := by
  obtain ⟨i, hol, near, right⟩ := w.valid.box_rim hu
  let S := disc f.c.F75 (k, f.c.b.pocketChart u)
  have j := hol.comp (Hol.id (U := S)).snd
    fun _ hz => (high_prod_iff.mp (mem_disc.mp hz)).2
  let e (z : Keys × K4) := (Wave.ctrl z.1, headKey z.1, Pict.sky z.1, i z.2)
  have g := (Hol.id (U := S)).fst
  have q : Hol e S := (g.apply _).pair ((g.apply _).pair
    ((hol_pi_iff.mpr fun _ => g.apply _).pair j))
  have pos : 0 ≤ f.c.F75 := by eprice [f.c.y.pos]
  have le : f.c.rim ≤ f.c.F75 := by eprice [f.c.y.pos]
  refine ((h.box w hn hu (Wave.ctrl k) (headKey k) (Pict.sky k)).comp q ?_).congr ?_
  · intro z hz
    obtain ⟨h1, h2⟩ := high_prod_iff.mp (mem_disc.mp hz)
    have d := high_pi_iff.mp h1
    exact ⟨(d _).mono pos, (d _).mono pos, high_prod_iff.mpr
      ⟨high_pi_iff.mpr (fun _ => (d _).mono le), near h2⟩⟩
  · intro z hz
    change F (pack (Wave.ctrl z.1) (headKey z.1) (Pict.sky z.1),
      f.c.b.pocketChart (i z.2)) = _
    rw [unpack, right (high_prod_iff.mp (mem_disc.mp hz)).2]

theorem wide
    (belt : ∀ k, Function.support (fun X => F (k, X)) ⊆
      f.c.b.pocketChart '' f.c.box) : UniformZ f.c.F75 F where
  lifts := h.lifts
  hol z := by
    by_cases ex : ∃ y ∈ disc f.c.F75 z, F y ≠ 0
    · obtain ⟨⟨k, X⟩, hy, ne⟩ := ex
      obtain ⟨u, hu, rfl⟩ := belt k (show X ∈ _ from ne)
      rw [← disc_eq hy]
      exact h.hol_box w hn hu k
    · push Not at ex
      exact (Hol.const 0).congr fun y hy => (ex y hy).symm

end Wave.Weft

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F
