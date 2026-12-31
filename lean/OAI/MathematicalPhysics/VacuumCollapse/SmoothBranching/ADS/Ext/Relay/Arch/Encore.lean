module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.Jacket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.Mirror.Retrace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastTruck
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastCash
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.Performance
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.Refined
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim.Receipt
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastWardrobeAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.UniformZ.BRawRegular
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KSolve.Solver
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KTrigBox
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Backstage at the arch

Hiring the arch beams based on the depot of local geometry.
* Calendar fees suffice to launch.
* The core has a solution and a return: circle geometry, the
  exact rotation-key argument in retracing, and the horizon.
* Uniform bounds feeding the analytic-width canvas.

Performance:
* The arch piece (solo) for unary and years. In particular
  reprise under returns of the optical data.
* Same-copy calculation: the lace bond.
* Comparison of stages: nominal metrics only move slightly,
  even compared with a pitch.
* Strong clearance tests. Use also the scope (directional
  estimates, including the distinction of copies).
* Contributions to the era: duets, including with the rim.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch

set_option autoImplicit false

noncomputable section
open scoped KSolve

section
namespace Backstage
open scoped ZoomCalc.KTrigBox KArith

open Ultra Set ZoomCalc Geod DSL Silo
open ZoomCalc.Cart (size)

/-! ## Paying -/

section
variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell] [Rider]
variable [AlmanacTables] [Zoom] [Desk] [Calendar]
variable {p : Province} {y : Stagebill}

open Green

omit [Aperture] [Vista] [Bell] [Rider] [AlmanacTables] in
theorem bids {f : Forge K} {s : Slip} {k w t}
    (w0 : 0 ≤ w) (a : Capital s) (m : Means s w k Role.arc.rank t) (z) :
    Bids f (pigment s.toAlmanac z) Calendar.dw w
      (t.gear s.year s.leaflet (Role.arc.cell z) f.port Role.arc.tiled) := by
  have dw : 0 ≤ Calendar.dw * Block.s 650 :=
    mul_nonneg Calendar.dw_nonneg (Nat.cast_nonneg _)
  have yr : 0 ≤ s.year.η * c 60 :=
    mul_nonneg (by price [dw, a.η]) (Nat.cast_nonneg _)
  have Δ : 0 < s.dialPrices.Δ := by price [yr, a.Δ]
  have d : s.fee.deep ≤ s.fee.finer := by
    eprice [a.tailored.deep_pos, a.tailored.deep_finer]
  have b : 10^100 * (w + Calendar.dw * Block.s 650) < t.charge := by
    price [m.charge, d, Δ, a.tailored.deep_pos]
  have ch : 0 < t.charge := by price [dw, w0, b]
  let i := Role.arc.cell z
  have pitch : 10^90 * t.charge < s.year.pen i 20000 := by price [ch, m.upper, a.pitch i]
  have pp : 0 < s.year.pen i 20000 := by price [ch, pitch]
  have stitch : 10^90 * s.year.pen i 20000 < s.year.pen i 45000 := by price [pp, a.stitch i]
  have fee : t.fee = t.η :=
    m.fee.resolve_right fun low => (by decide : ¬(6 ≤ Role.arc.rank)) low.1
  have η : Calendar.dw * Block.s 650 < t.η := by price [dw, m.η]
  have cap : t.cap ≤ t.charge := by price [ch, m.cap_charge]
  have stamp := a.tailored.stamps.deep
  refine
    ⟨w0,
     ⟨a.leaflet.knob_pos i 20000, a.leaflet.knob i 20000⟩,
     ⟨a.leaflet.knob_pos i 45000, a.leaflet.knob i 45000⟩,
     ⟨a.leaflet.ratio_pos i, (a.leaflet.ratio i).inv.price.high ?_⟩,
     ⟨stamp.pos, stamp.price.high a.patterns.deep_lb⟩, stamp.low.mono ?_,
     rfl, rfl, rfl, b, η, fee, fee, cap, pitch, stitch⟩
  · change s.year.pen i 45000 < _
    price [pp, stitch, a.ratio i]
  · change _ ≤ t.charge / _
    price [m.charge, d, Δ, a.tailored.deep_pos, w0, dw]

theorem pay [PiecerAll] [Fit] [Cash] {C : Ceiling}
    {a : Take} {t : Toll} (u : Service p C y)
    (hr : a.role = .arc) (he : a.b = y.b)
    (ht : Fees t y.i a.b.slip y.w a.crop a.role.rank ∨ t = rate a) :
    Bids (base p) (bottle a) Calendar.dw y.w (a.gear t) := by
  have au := Cash.audit u.ok u.event
  unfold rate at ht
  rw [hr, he] at ht
  unfold bottle Take.gear Take.cell
  rw [he, u.port hr he, hr]
  refine bids u.event.nonneg au.capital (au.means (k := a.crop) ?_) _
  rcases ht with h|rfl
  · exact h
  · exact .inl (au.base ..)

end

variable [Zoom]

/-! ## Drift -/

section
variable [ArcTheory] [IntegrationTheory] [GenericTheory] [FilterTheory] [TransferTheory]

namespace Drift

omit [GenericTheory] [FilterTheory] [TransferTheory] in
theorem lip {F : K → K} {w} (u : UniformZ w F) (d : ∀ t, |difZ F t 1| ≤ 1) (v t) :
    |F v - F t| ≤ |v - t| := by
  have dir {a b : K} (h : a < b) : |F b - F a| ≤ |b - a| := by
    obtain ⟨ξ, _, e⟩ := mean_valueZ (f' := fun x => difZ F x 1) h
      (u.lifts.mono (subset_univ _)) (fun x _ => (u.holAt x).hasDifZ _)
    rw [e, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (d ξ)
  rcases lt_trichotomy t v with h | rfl | h
  · exact dir h
  · simp
  · rw [abs_sub_comm, abs_sub_comm v]
    exact dir h

variable {F : K × K4 → KMat 4 4} {w : ℝ}

omit [IntegrationTheory] [GenericTheory] in
theorem uniform (u : UniformZ w F) (n a) :
    UniformZ w (fun x => iterZ n F x a) := by
  refine ⟨?_, fun x => (u.hol x).hol_iterZ_const (.disc ..) ..⟩
  have h := u.lifts.iterZ_local (fun x _ => ⟨subset_univ _, u.hol x⟩) n
  exact h.comp (.pair .id (.const a)) (fun _ hx => ⟨hx, trivial⟩)

theorem sway (u : UniformZ w F) (n a x)
    (d : ∀ z i k, |iterZ (n+1) F (z, x) (Fin.cons (1, 0) a) i k| ≤ 1) (v t) :
    size (iterZ n F (v, x) a - iterZ n F (t, x) a) ≤ |v-t| := by
  apply BigZ.size_matrix_le (abs_nonneg _)
  intro i k
  have b := uniform u n a
  rw [Cart.size_k, Matrix.sub_apply]
  refine lip ((b.fix_snd x).entry i k) ?_ _ _
  intro z
  let L := Matrix.entryLinearMap K K i k
  change |difZ (fun y => L (iterZ n F (y, x) a)) z 1| ≤ 1
  rw [((b.fix_snd x).holAt z).difZ_linear L,
    (b.holAt _).difZ_comp (.pair .id (.const x)),
    HolAt.id.difZ_pair (.const x), difZ_id, difZ_const]
  have e := d z i k
  rw [iterZ_succ] at e
  simp only [Fin.cons_zero, Fin.cons_succ] at e
  exact e

end Drift

variable [Request] [Design] [Block]

theorem drifts {u w h V g} (b : UniformZ u (fun x : K × K4 => V x.2))
    (e : Taut w h V g) (small : h.err ≤ 1) : Forge.Drifts g := by
  intro v t x n hn a ha
  let F := fun z : K × K4 => g z.1 z.2 - V z.2
  have f : UniformZ (max w u) F :=
    (e.width.mono' (le_max_left ..)).sub' (b.mono' (le_max_right ..))
  have eq : g v - g t = fun y => F (v, y) - F (t, y) :=
    funext fun _ => (sub_sub_sub_cancel_right ..).symm
  let j := fun i => ((0:K), a i)
  have r (z) : iterZ n (fun y => F (z, y)) x a = iterZ n F (z, x) j :=
    iterZ_change (P := fun y => (z, y)) (by intros; simp [j]) _ _
  rw [eq, ((f.fix_fst v).holAt x).iterZ_sub ((f.fix_fst t).holAt x), r, r]
  refine Drift.sway f _ _ _ (fun z i k => ?_) _ _
  refine (e.drift (n+1) (by omega) (z, x) (Fin.cons (1, 0) j) ?_ ?_ i k).trans small
  · intro l
    cases l using Fin.cases <;> simp [j]
  · intro l i
    cases l using Fin.cases
    · simp
    · rename_i l
      rw [Fin.cons_succ]
      exact (BigZ.abs_apply_le_size (a l) i).trans ((BigZ.size_apply_le a l).trans ha)

end

/-! ## The profile -/

theorem profile {y t r u v : K} (hy : y ∈ curbY) (ht : t ∈ Icc 0.5 1.4)
    (Y : |K.sin y - crown * K.cos t| ≤ 1e-7)
    (R : |r - (0.08 - 0.02989026115 * Round.cosh t)| ≤ 1e-7)
    (U : |u + crown * K.sin t| ≤ 1e-7)
    (V : |v + 0.02989026115 * Round.sinh t| ≤ 1e-7) :
    Curb y r (v / u * K.cos y) := by
  have b : crown ∈ Icc 0.99679 0.99680 := by unfold crown pitch pitchWith; ktrigbox
  have add {x y a : K} (h : |x+y| ≤ a) : x ∈ Icc (-a-y) (a-y) :=
    ⟨sub_le_iff_le_add.mpr (abs_le.mp h).1, le_sub_iff_add_le.mpr (abs_le.mp h).2⟩
  have U' := add U
  have V' := add V
  rw [sub_eq_add_neg] at R
  have R' := add R
  constructor
  · rcases le_total t 1.27 with h|h
    · ktrigbox [And.intro ht.1 h, R']
    · exact absurd Y (not_le.mpr (by ktrigbox [hy, And.intro h ht.2, b]))
  · intro hz
    rcases le_total 1.18 t with h|h
    · ktrigbox [And.intro h ht.2, R']
    · exact absurd Y (not_le.mpr (by ktrigbox [And.intro hy.1 hz, And.intro ht.1 h, b]))
  · intro hz
    rcases le_total 0.645 t with h|h
    · ktrigbox [And.intro h ht.2, R']
    · exact absurd Y (not_le.mpr (by ktrigbox [And.intro hy.1 hz, And.intro ht.1 h, b]))
  · intro hz
    rcases le_total t 0.65 with h|h
    · ktrigbox [And.intro ht.1 h, R']
    · exact absurd Y (not_le.mpr (by ktrigbox [And.intro hz hy.2, And.intro h ht.2, b]))
  · ktrigbox [ht,hy,b,U',V']

theorem hooked [Request] [Design] [Block] [GenericTheory] {f : Forge K} {dw}
    (h : f.Crafted dw) (y : K) (hy : y ∈ curbY) :
    Curb y (f.hook y) (difZ f.hook y 1) := by
  obtain ⟨t,ht,a,d⟩ := h.hook.curve (y:=y) ⟨by karith [hy.1], by karith [hy.2]⟩
  rw [d]
  have ⟨u,v⟩ := h.dial_range
  have p := h.path t ⟨by karith [ht.1,u.2,h.toe_pos], by karith [ht.2,v.1,h.toe_pos]⟩
  have Y : f.Y f.core t = K.sin y := congrArg Prod.fst a
  have R : f.R f.core t = f.hook y := congrArg Prod.snd a
  exact profile hy ht (by rw [← Y]; exact p.y) (by rw [← R]; exact p.r) p.y' p.r'

/-! ## From the depot -/

variable [Request] [Design] [Block] [RoundTheory] {p : Province}

def loft (p : Province) : Ceiling :=
  ⟨K.real roundC, p.hall.d ^ s 295⟩

theorem high (p : Province) : 1 ≤ (loft p).C :=
  (map_one K.real).symm.le.trans (K.real_strictMono.monotone roundC_lower)

variable [Forecast] [Aperture] [Vista] [Bell] [Rider]
variable [AlmanacTables] [Desk] [Calendar] {y : Stagebill}
variable [T.Ridge] [T.Glide.Loop] [T.Glide.Cap] [T.Bridge.Outlook]
variable [Margin] [Province.Trust]

variable (hp : p.OK)
include hp

theorem m_eq : (base p).m = season_mh := by
  change factor p.hall = _
  rw [factor_def]
  have t : 0 < season_mh := season.pos _
  have r := hp.depot.rd
  have e := Classical.epsilon_spec
    (show ∃ a : K, 0 < a ∧ a^1000 = p.hall.h from ⟨season_mh, t, r⟩)
  exact (pow_left_strictMonoOn₀ (by decide : 1000 ≠ 0)).injOn e.1.le t.le
    (e.2.trans r.symm)

theorem tiny : (base p).Tiny Calendar.dw where
  d_pos := hp.depot.d_pos
  d_le := hp.depot.d_small.trans (by karith)
  exact_d := hp.conditions.coins.d.exactPrice
  now := Calendar.dw_cases.imp_right And.left
  dial := ⟨season.pow, season.anti, season.pos, season.add,
    hp.depot.d_eq.trans season.one.symm, m_eq hp, hp.depot.s_eq⟩

theorem fits : (loft p).C * (base p).m ≤ 1 := by
  refine (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans (high p))).trans hp.depot.small
  rw [hp.depot.d_eq, ←season.one, m_eq hp]
  unfold season_mh T.hVal
  exact season.anti (by price [])

theorem medium {w g} (h : Taut w p.hall p.venue g) (v) :
    (base p).medium (loft p).C (loft p).E (g v) := by
  rw [Forge.medium, m_eq hp]
  have z := hp.depot.round h v
  exact ⟨z, hp.depot.service z⟩

theorem typical : (base p).medium (loft p).C (loft p).E (base p).g :=
  medium hp hp.depot.taut 0

theorem cycle {w g} (h : Taut w p.hall p.venue g) :
    (base p).Cycle (loft p).C (loft p).E g where
  at_each v :=
    ⟨medium hp h v, hp.depot.jet hp.depot.taut h 0 v, _, h.width.fix_fst v⟩
  width := ⟨_, h.width⟩

variable [GenericTheory]

theorem signs (x) (hx : x ∈ Round.band) : Mirror.Signs (p.venue x) := by
  have small : p.hall.s ≤ 1e-12 := by
    refine le_trans ?_ (hp.depot.d_small.trans (by karith))
    rw [hp.depot.d_eq, ←season.one, hp.depot.s_eq]
    exact season.anti (by unfold T.sVal; price [])
  have ⟨m,u⟩ := typical hp
  have frame := Heng.of_slate small hx (m.symm _ hx) (u.slate _ hx)
  exact ⟨frame.time, fun _ => frame.spatial, fun _ _ => frame.bil_unit⟩

theorem fourth (x v) (hv : size v ≤ 1) :
    size (iterZ 4 p.venue x v) ≤ (p.hall.d ^ s 600)⁻¹ := by
  obtain ⟨_, view⟩ := hp.depot.view
  refine (view.coarse x 4 (by decide) v (fun i => (BigZ.size_apply_le v i).trans hv)).trans ?_
  rw [ite_eq_left rfl, ← hp.depot.pow_d,
    inv_eq_of_mul_eq_one_right (show _ * season.pow (-(s 600:ℝ)) = 1 by
      rw [←season.add, add_neg_cancel, season.zero])]
  exact season.anti (by price [])

/-! ## Priming -/

theorem prime (targets : (base p).Targets) :
    (base p).Primed Calendar.dw where
  toTargets := targets
  toTiny := tiny hp
  toric x _ := hp.depot.toric x
  width := (hp.depot.taut.width.fix_fst 0).mono' (by
    unfold Forge.fee
    price [Calendar.dw_nonneg])
  fourth x _ := fourth hp x
  supply := ⟨_, _, high p, fits hp, typical hp⟩

variable [ArcTheory] [IntegrationTheory] [FilterTheory] [TransferTheory]

theorem drift {w g} (h : Taut w p.hall p.venue g) : Forge.Drifts g :=
  drifts hp.depot.taut.width h
    (pow_le_one₀ hp.depot.d_pos.le (hp.depot.d_small.trans (by karith)))

variable [SolveTheory] [Cal.ZoomTheory] [AxK.Theory] [Geod.Theory] [CoreTheory]

/-- Solving for the core and its family. The nonpositive-going
portion has the twist constraint for retracing. -/
theorem string (h : (base p).Horizon p.hall Calendar.dw) :
    (base p).Strung Calendar.dw (loft p).C (loft p).E where
  toCrafted :=
    let primed := prime hp h.targets
    let drawn := CoreTheory.draw primed
    CoreTheory.craft primed (Mirror.retrace primed drawn (signs hp) (h.twist drawn))
  rev x _ := hp.depot.rev x
  one := high p
  fits := fits hp
  base := typical hp

/-! ## Hiring -/

variable [SpoolTheory] [CanvasTheory] [GreenTheory] [Blue] [Rim.Corner]

omit [Rim.Corner] in
theorem theatre (mark : Marked p.hall) : Theatre p (loft p) :=
  let h := Blue.horizon hp mark (tiny hp)
  let s := string hp h
  ⟨hp, s, h, hooked s.toCrafted,
    CanvasTheory.tickets s, SpoolTheory.usable s, Green.good s⟩

variable [Dry]

theorem serve (hy : y.OK p) : Service p (loft p) y :=
  let mark := Matinee.marked hp hy
  .of (theatre hp mark) hy (Dry.axis hp mark (tiny hp))
    (cycle hp hy.taut) (drift hp hy.taut) (fun v => hy.taut.width.fix_fst v)

theorem hire [Cash] [PiecerAll] [Fit] : ∃ c, Venue p c :=
  ⟨loft p, hp, serve hp,
   fun hy => pay (serve hp hy)⟩

end Backstage
end

section
open Set ZoomCalc Geod DSL Silo Rotate Playback Green Filter

/-! ## Echoes -/

section

open Matrix

variable [Zoom]
attribute [local instance 1001] AddCommGroup.toAddCommMonoid DivisionSemiring.toSemiring

def trace (i : Iso) : Motion := ⟨i.m, i.a⟩

theorem trace_spin (t z : K) : trace (.az t z) = orbit false t z := by
  rw [trace, Iso.m_az, Iso.a_az, Iso.azMat_eq_rotM]
  simp only [orbit, Turnover.turn, Bool.false_eq_true, ↓reduceIte, mul_one]
  congr 1
  ext j
  fin_cases j <;> simp [AxK.dt]

theorem trace_rev [AxK.Theory] : trace .rev = orbit true 0 0 := by
  rw [orbit, AxK.rotM_zero, one_mul, zero_smul]
  rfl

theorem trace_echo {i : Iso} {g g' : Background K}
    (nom : NomMatch i univ g g') (x) : Turnover.Echo (trace i) g g' x :=
  Eventually.of_forall fun y => by
    change g y = i.mᵀ * g' (i.pos y) * i.m
    rw [nom (mem_univ _), ← Matrix.mul_assoc, ← Matrix.mul_assoc, i.orth,
      Matrix.one_mul, Matrix.mul_assoc, i.orth, Matrix.mul_one]

theorem loop_zero : Forge.loop 0 := by
  rw [Forge.loop, zero_div]
  exact IntK.zero

theorem loop_angle (e : Bool) {t : K} (h : Forge.loop t) :
    Forge.loop (angle e t) := by
  cases e
  · change Forge.loop (1 * t); rw [one_mul]; exact h
  · change Forge.loop (-1 * t); rw [Forge.loop, neg_one_mul, neg_div]; exact IntK.neg h

end

section

variable [Zoom] {F F' : Half K}

theorem tint_paint {a b} (d : Dye F F' a b) : F.EchoPaint F' a b :=
  ⟨fun s => (d.haze s).symm, fun s => (d.mark s).symm, d.flag.symm, d.light.symm, d.shine.symm,
    d.plus.symm, d.minus.symm, d.canvas.symm, d.hinge.symm⟩

theorem tint_echo {i : Iso} {l h} (r : Green.Replay (trace i) F F' l h) :
    F.bare.EchoLaunch i F'.bare l (l+h) where
  point := by have e := mem_of_mem_nhdsZ r.pos; exact e
  lead := by have e := mem_of_mem_nhdsZ r.lead; exact e
  j := by have e := mem_of_mem_nhdsZ r.j; exact e
  q := r.q
  p := r.p
  fringe := by rw [add_sub_cancel_left]; exact r.fringe
  knit := r.knit
  fine := r.fine

theorem tint_repeat {ratio l k} (r : Return ratio F F' l k) :
    F.bare.Repeat ratio F'.bare l k :=
  ⟨r.theta, r.knit, r.mask⟩

theorem tint_reprise [AxK.Theory] {p : Pigment K} {P : Paint} {i : Iso} {g g'}
    (h : Echo p g g' P) (n : NomMatch i univ g g')
    (e e' : Bool) (t z : K)
    (orb : trace i = orbit (e' ^^ e) t z) (int : Prop)
    (loop : int → Forge.loop t ∧ Forge.loop z)
    (b : K) :
    (P.half e g).reprise i int p.ratio (fun _ => b) (fun _ => b)
      (P.half e' g') (jog e' t z) := by
  intro l s k a a' v
  have paint := tint_paint <| h.dye e e' a a'
    (by dsimp [a, a', k]; rw [jog_two, add_zero]) rfl
  have visible : (P.half e g).Visible (l, s) :=
    v.elim id paint.visible.mpr
  have eq := (as_orbit e e' t z).trans orb.symm
  have sh := h.shift (e' := e') (t := angle e' t) (z := angle e' z) visible
    (by rw [eq]; exact trace_echo n _)
  rw [eq] at sh
  exact ⟨paint, tint_echo sh.1, fun h => tint_repeat
    (sh.2 (loop_angle _ (loop h).1) (loop_angle _ (loop h).2)), rfl⟩

end

open Spark Stave

variable [Zoom]

theorem bright_pos {x} : Bright x → 0 < x :=
  fun ⟨_, hc, hl⟩ => lt_of_lt_of_le (by simpa using K.real_strictMono hc) hl

section
variable [Request] [Design] [Forecast] [PiecerAll] {a b : Take} {r : Toll}

def Clear (a b : Take) (r : Toll) : Prop :=
  ∀ e i v, Strong ((a.costume r).h + (b.costume r).h) a.short (a.half e v) (b.half i v)

theorem Clear.duet (h : Clear a b r) (k : a.role.rank < 6) (i) :
    a.Duet b r i .clear where
  pledge := {
    strong := fun _ e v => h e i v
    weak := by intro y; cases y
    tiled := by intro y; cases y
    roll := by intro y; cases y
    rolled := by intro y; cases y
    holds := by intro y; cases y
  }
  concord := by intro y; cases y
  sparkles y := absurd y (not_le.mpr k)

variable [Block] [Fit]

theorem surveyed (hr : a.role = .arc) (v) : a.Surveyed v := by
  dsimp only [Take.Surveyed]
  left
  dsimp only [Take.half, Take.band]
  rw [hr, Fit.eq]
  exact ⟨fun _ => rfl, rfl⟩

end

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell] [Rider] [PiecerAll]
variable [AlmanacTables] [Desk] [Calendar]
variable {p : Province} {C : Ceiling} {a : Take} {r : Toll}

section
variable [Fit] [AxK.Theory]

namespace Guest
variable (h : Guest p C a r)
include h

omit [Fit] [AxK.Theory] in
theorem ratio : a.ratio = (bottle a).ratio := by
  rw [Take.ratio, Take.cell, h.role]
  rfl

theorem reprise_half {v w i} (n : NomMatch i univ (a.b.nom v) (a.b.nom w))
    (e e' : Bool) (t z : K)
    (orb : trace i = orbit (e' ^^ e) t z) (int : Prop)
    (loop : int → Forge.loop t ∧ Forge.loop z) :
    (a.half e v).reprise i int a.ratio (a.band v) (a.band w)
      (a.half e' w) (jog e' t z) := by
  rw [h.half, h.half, h.ratio, h.band_fn]
  exact tint_reprise (h.completed.echo (h.season w)) n _ _ _ _ orb _ loop _

theorem spin {v w t z} (n : a.CanSpin v w t z) :
    a.Spin v w t z (fun e => jog e t z) := by
  intro e
  rw [Bool.xor_false]
  exact h.reprise_half n.1 _ _ _ _ (by rw [trace_spin, Bool.xor_self]) _ fun h =>
    ⟨h.1, h.2.symm ▸ loop_zero⟩

theorem reprise : a.Reprise where
  spin _ _ _ _ n := ⟨_, h.spin n⟩
  rev _ _ n := ⟨fun e => jog (e ^^ true) 0 0, fun e =>
    h.reprise_half n.1 _ _ _ _ (by rw [trace_rev]; cases e <;> rfl) _
      (fun _ => ⟨loop_zero, loop_zero⟩)⟩

end Guest

omit [AxK.Theory] in
theorem live [House] : Role.arc.Live := fun _ hp _ hy _ hr _ ha =>
  let ⟨_, v⟩ := House.hire hp
  (v.paying hy hr ha).solo

theorem play [House] : Role.arc.Score where
  live := live
  refresh := refresh
  reprise := fun _ hp _ hr ha =>
    let ⟨_, v⟩ := House.hire hp
    (v.valid hr ha).reprise

/-! ## Years -/

section
variable [GenericTheory]

theorem Guest.places (h : Guest p C a r) (e v b)
    (vis : (a.half e v).Visible b) : a.Places ((a.half e v).win.pos b) := by
  have place := h.place (h.season v) (h.reads vis)
  have meets := h.meetsAt vis
  have d : 0 < p.hall.d ∧ p.hall.d ≤ 0.5 := h.tiny.dialSeed
  refine ⟨?_, ?_, ?_, fun hr => absurd (h.role.symm.trans hr) (by decide)⟩
  · rw [h.hall, h.role]
    exact ⟨not_le.mpr ((show 2*p.hall.d^s 612 < p.hall.d^s 611 by
      ksolve (dial := d) []).trans_le meets.level), place.R.2.trans (by norm_num)⟩
  · rw [h.hall]; exact (pow_nonneg d.1.le _).trans meets.level
  · rw [h.hall]; exact meets.off.trans (by norm_num)

theorem years [House] : Role.arc.Years := by
  intro p y hp hy a t hr ha
  obtain ⟨_, v⟩ := House.hire hp
  have h := v.engage hy hr ha
  exact {
    surveyed := fun _ => surveyed hr
    places := fun e v b l => h.places e v b (.inl ⟨_, bright_pos l⟩)
    clad := fun k => by rw [hr] at k; exact absurd k (by decide)
    splendid := fun k => by rw [hr] at k; exact absurd k (by decide)
  }

end

/-! ## Pledges along the same copy -/

/-- The tile phase to be rolled through same-copy encounters. -/
def lace (p : Province) (a : Take) (i : Bool) : Bond K :=
  ⟨true, fun _ => (brush p a).roll i⟩

namespace Guest
variable (h : Guest p C a r)
include h

omit [Fit] [AxK.Theory] in
theorem cleared_pos : 0 < (a.costume r).h := by
  obtain ⟨_, o⟩ := h.order
  have ch := o.bids.charge
  unfold Forge.fee at ch
  change 0 < cleared _
  unfold cleared
  price [ch, o.bids.metric, Calendar.dw_nonneg]

omit [AxK.Theory] in
theorem visible_mark {i e v b} (y : 0 < (a.half e v).mark i b) :
    (a.half e v).Visible b :=
  .inl ⟨i, by rw [(h.groom e v).haze_mark y]; exact zero_lt_one⟩

variable {b : Take} (k : Guest p C b r)
  (same : who a = who b)
  (near : ∀ v, Touch (a.gear r).pitch (a.b.nom v) (b.b.nom v))
include k same near

omit [Fit] [AxK.Theory] in
theorem laced (v) :
    Laced (a.gear r) (a.b.nom v) (b.b.nom v) (brush p a) (brush p b) := by
  obtain ⟨_, o⟩ := k.order
  change Laced _ _ _ _ (recipe.paint (base p) (who b) (shade b.color) (bottle b) (can b))
  rw [← same] at o ⊢
  exact h.completed.laced o (near v) _

theorem concord (i) : a.Concord b i (lace p a i).roll := by
  intro v w t z ha hb
  refine ⟨_, _, h.spin ha, k.spin hb, ?_⟩
  intro e c d hc hd cd
  have hc := h.visible_mark (bright_pos hc)
  have hd : (b.half i v).Visible d := .inl ⟨_, bright_pos hd⟩
  rw [h.half] at hc cd
  rw [k.half] at hd cd
  obtain ⟨rfl, s⟩ := (h.laced k same near v).concord hc hd cd
  dsimp only [lace, Paint.roll]
  rw [h.theta, h.theta, jog, s, mul_sub]

omit [AxK.Theory] in
theorem pledge (i) : Pledge (a.costume r) (b.costume r) i (lace p a i) where
  strong hf := by cases hf
  weak _ e v := by
    change Weak _ _ (a.half e v) (b.half i v)
    rw [h.half, k.half]
    have w := (h.laced k same near v).weak e i
    exact ⟨fun x y eq => (w.sep x y eq).mono
      (show (a.costume r).h ≤ _ from le_add_of_nonneg_right k.cleared_pos.le), w.dir⟩
  tiled _ := h.order.choose_spec.bids.tiled
  roll _ :=
    (h.completed.fit.roll i).pre_snd.mono' (le_add_of_nonneg_right k.cleared_pos.le)
  rolled _ e v := by
    change Rolled _ _ _ _ (a.half e v) (b.half i v) _
    rw [h.half, k.half]
    exact (h.laced k same near v).rolled ..
  holds _ v := by
    change Holds _ (fun e => a.half e v) (b.half i v)
    simp only [h.half, k.half]
    exact (h.laced k same near v).holds ..

theorem duet (i) : a.Duet b r i (lace p a i) where
  pledge := h.pledge k same near i
  concord _ := h.concord k same near i
  sparkles q := by rw [h.role] at q; exact absurd q (by decide)

end Guest

end

/-! ## Comparing stages -/

theorem Guest.toll (h : Guest p C a r) :
    10^100 * (Calendar.dw * s 650) < r.charge := by
  obtain ⟨_, o⟩ := h.order
  have ch := o.bids.charge
  unfold Forge.fee at ch
  change _ < (a.gear r).b
  price [ch, o.bids.metric]

structure Cue (p : Province) (a b : Take) (r : Toll) : Prop where
  ok : p.OK
  left : a.Valid p
  right : b.Valid p
  here : a.b.hall = p.hall
  there : b.b.hall = p.hall
  toll : 10^100 * (Calendar.dw * s 650) < r.charge
  touch (v) : Touch a.pitch (a.b.nom v) (b.b.nom v)
  close (v x) : Cart.size (a.b.nom v x - b.b.nom v x) ≤ p.hall.d ^ s 650

variable {g : Ensemble} {b : Take} {d d' : Bool}

namespace Cue
variable {y : Stagebill}

omit [Rider] in
theorem valid (hy : y.OK p) (ha : a.Pays y r) : a.Valid p where
  plays := ha.plays
  event := ⟨y.i, y.w, ha.eq.symm ▸ hy⟩

omit [Rider] in
theorem hol (hy : y.OK p) (ha : a.Pays y r) (v x) : HolAt (a.b.nom v) x := by
  rw [ha.eq]
  exact (hy.taut.width.fix_fst v).holAt x

variable [Cash]

theorem room (hp : p.OK) (hy : y.OK p) (ha : a.Pays y r) :
    10^100 * r.charge < a.pitch ∧ 10^100 * a.pitch < moveFee a.b.slip := by
  have f := ha.fees
  unfold Take.pitch
  rw [ha.eq] at f ⊢
  have k := Cash.audit hp hy
  exact ⟨(mul_le_mul_of_nonneg_left (k.means f).upper (by positivity)).trans_lt
    (k.capital.pitch _), k.capital.moveFee_pitch _⟩

variable (hp : p.OK) (hg : g.OK p) (ha : a.Pays (g.day d) r) (hb : b.Pays (g.day d') r)
variable (hv : Versus g d a d' b)
include hp hg ha hb hv

theorem delta (v x) :
    Price (moveFee a.b.slip) (a.b.nom v x - b.b.nom v x) ∧
      ∀ z, Price 0 z →
        Price (moveFee a.b.slip) (difZ (a.b.nom v) x z - difZ (b.b.nom v) x z) := by
  rw [ha.eq, hb.eq]
  rcases hv with ⟨rfl, _⟩ | ⟨pair, rfl, rfl, _⟩
  · simp only [sub_self]
    exact ⟨Price.zero, fun _ _ => Price.zero⟩
  · have m := Cash.move hp hg pair
    exact ⟨m.price v x, m.dif v x⟩

variable [ArcTheory] [GenericTheory]

theorem jet (v x) (j : ℕ) (hj : j ≤ 1) (u : Fin j → K4) (hu : Cart.size u ≤ 1) :
    Price (moveFee a.b.slip) (iterZ j (a.b.nom v - b.b.nom v) x u) := by
  have h := delta hp hg ha hb hv v x
  have pu : Price 0 u :=
    Cart.price_size.mp (Price.one.of_le (Cart.size_nonneg _) hu)
  interval_cases j
  · exact h.1
  · change Price _ (difZ (fun x => a.b.nom v x - b.b.nom v x) x (u 0))
    rw [(hol (hg.day _) ha v x).difZ_sub (hol (hg.day _) hb v x)]
    exact h.2 _ (pu.apply 0)

theorem start (toll : 10^100 * (Calendar.dw * s 650) < r.charge) : Cue p a b r := by
  have ⟨r1, r2⟩ := room hp (hg.day _) ha
  refine ⟨hp, valid (hg.day _) ha, valid (hg.day _) hb, ?_, ?_, toll, ?_, ?_⟩
  · rw [ha.eq]; exact (hg.day _).hall
  · rw [hb.eq]; exact (hg.day _).hall
  · intro v
    refine ⟨mon (10^20*a.pitch), (Price.mon _).high ?_, ?_⟩
    · price [r1, toll, Calendar.dw_nonneg]
    · intro x j hj u hu
      have p := Cart.price_size.mpr (jet hp hg ha hb hv v x j hj u hu)
      have k := (p.high (by price [r1, r2, toll, Calendar.dw_nonneg])).abs_lt
        (ExactPrice.mon (10^20*a.pitch)).low
      rw [abs_of_pos (mon_pos _)] at k
      exact (le_abs_self _).trans k.le
  · intro v x
    have d := hp.conditions.coins.d
    have h : ExactPrice Calendar.dw p.hall.d := ⟨d.price, d.low⟩
    have u := Cart.price_size.mpr (delta hp hg ha hb hv v x).1
    have k := (u.high (by price [r1, r2, toll, Calendar.dw_nonneg])).abs_lt
      (h.pow (s 650)).low
    rw [abs_of_pos (pow_pos d.pos _)] at k
    exact (le_abs_self _).trans k.le

end Cue

/-! ## Reduction to the clearance tests -/

variable [ArcTheory] [GenericTheory] [Fit] [AxK.Theory]
variable [House] [Cash]

theorem duet_criterion
    (strong : ∀ {p a b r}, Cue p a b r → p.hall.d ≤ 0.5 → a.Solo r → b.Solo r →
      a.role = .arc → b.role = .arc → who a ≠ who b → Clear a b r) :
    Role.arc.Duets := by
  intro p g hp hg d a d' b _ hv ha hb _ _ i
  obtain ⟨_, v⟩ := House.hire hp
  by_cases q : who a = who b
  · refine ⟨lace p a i, fun _ pa pb => ?_⟩
    have h := v.paying (hg.day d) ha pa
    have k := v.paying (hg.day d') hb pb
    exact h.duet k q (Cue.start hp hg pa pb hv h.toll).touch i
  · refine ⟨.clear, fun _ pa pb => ?_⟩
    have h := v.paying (hg.day d) ha pa
    have k := v.paying (hg.day d') hb pb
    exact (strong (Cue.start hp hg pa pb hv h.toll) h.tiny.d_le h.solo k.solo ha hb q).duet
      (by rw [ha]; decide) i

omit [AxK.Theory] in
theorem mixed_criterion
    (rim : Role.rim.Live)
    (strong : ∀ {p a b r}, Cue p a b r → p.hall.d ≤ 0.5 → a.Solo r → b.Solo r →
      EitherRole a.role b.role .arc .rim → Clear a b r) :
    Role.arc.Mixed .rim := by
  intro p g hp hg d a d' b _ hv hr pa pb i
  obtain ⟨_, v⟩ := House.hire hp
  rcases hr with hr|hr
  · have h := v.paying (hg.day d) hr.1 pa
    have k := rim hp (hg.day d') hr.2 pb
    exact (strong (Cue.start hp hg pa pb hv h.toll) h.tiny.d_le h.solo k (.inl hr)).duet
      (by rw [hr.1]; decide) i
  · have h := rim hp (hg.day d) hr.1 pa
    have k := v.paying (hg.day d') hr.2 pb
    exact (strong (Cue.start hp hg pa pb hv k.toll) k.tiny.d_le h k.solo (.inr hr)).duet
      (by rw [hr.1]; decide) i

end

/-! ## Clearance -/

section

open Set ZoomCalc Silo Spark Stave DSL
open scoped Matrix

variable [Zoom]

section
variable {f : Half K} {α : Coord K} {r : Gear}

theorem visible_light (h : f.Groom r) (l : Bright (f.light α)) : f.Visible α :=
  Or.inl ⟨false,(h.haze_light _ (bright_pos l)).symm ▸ zero_lt_one⟩

theorem visible_mark (h : f.Groom r) {k} (l : Bright (f.mark k α)) : f.Visible α :=
  Or.inl ⟨k,(h.haze_mark (bright_pos l)).symm ▸ zero_lt_one⟩

theorem tiles (h : f.Groom r) {k} (l : Bright (f.mark k α)) : r.tiled = true := by
  cases q : r.tiled with
  | true => rfl
  | false =>
    have u := bright_pos l
    rw [(h.plain q).2] at u
    exact False.elim (lt_irrefl _ u)

theorem ink (h : f.Groom r) (v : f.Visible α) : Bright (f.ink α) := by
  rw [h.check (.inl v)]
  exact ⟨1, zero_lt_one, by simp⟩

variable [Geod.LensTheory]

theorem dir (h : f.Groom r) (v : f.Visible α) :
    f.shot.dir α = Heng.dir (f.guide.heading α) :=
  congrArg Heng.dir (h.head (ink h v))

end

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell] [Rider] [PiecerAll]

def Chorus (ε : K) (a : Take) (I : Set K) : Prop :=
  ∀ v e α x, let F := a.half e v
    F.Visible α → F.win.pos α = x →
    let g := a.b.nom v x
    let u := F.guide.heading α
    Heng.Frame a.b.hall.s x g ∧ Heng.Ray g u ∧ Heng.peg x g u ∈ I ∧
      (a.role.tiled → ∃ c : K, |c| ≤ 1 ∧ Cart.size (c • F.grad α - g *ᵥ Heng.dir u) ≤ ε)

def Clash (δ : K) (a b : Take) : Prop :=
  ∀ v e i α β,
    let F := a.half e v
    let G := b.half i v
    F.Visible α → G.Visible β → F.win.pos α = G.win.pos β →
      δ ≤ Cart.size (Heng.dir (F.guide.heading α) - Heng.dir (G.guide.heading β))

variable [AlmanacTables] [Desk] [Calendar]
variable {p : Province} {a b : Take} {r : Toll}

namespace Cue

variable (k : Cue p a b r) (sml : p.hall.d ≤ 0.5)
include k

theorem paid : 2 * (s 623 * Calendar.dw) ≤ (a.costume r).h + (b.costume r).h := by
  change _ ≤ r.charge / 10^51 + r.charge / 10^51
  price [Calendar.dw_nonneg,k.toll]

theorem low : Low (s 623 * Calendar.dw) (p.hall.d ^ s 623) :=
  k.ok.conditions.coins.d.low.pow _

include sml

theorem dial : 0 < p.hall.d ∧ p.hall.d ≤ 0.5 :=
  ⟨k.ok.conditions.coins.d.pos, sml⟩

theorem cross {v x u w} (h : p.hall.d ^ s 623 ≤ Cart.size (Heng.dir u - Heng.dir w)
      ∨ p.hall.d ^ s 623 ≤ |Heng.peg x (a.b.nom v x) u - Heng.peg x (b.b.nom v x) w|) :
    Heng.Apart x (a.b.nom v x) (b.b.nom v x) u w (p.hall.d ^ s 623) where
  pos := pow_pos (k.dial sml).1 _
  le := by ksolve (dial := k.dial sml) []
  close := (k.close v x).trans (by ksolve (dial := k.dial sml) [])
  gap := h

theorem amp : p.hall.d ^ s 623.9 ≤ 1e-20 * (p.hall.d ^ s 623)^2 := by
  ksolve (dial := k.dial sml) []

variable [Geod.LensTheory] [GenericTheory]
variable (ha : a.Solo r) (hb : b.Solo r) {I J : Set K}
  (ca : Chorus (p.hall.d ^ s 623.9) a I) (cb : Chorus (p.hall.d ^ s 623.9) b J)
  (gap : Clash (p.hall.d ^ s 623) a b ∨ ∀ x ∈ I, ∀ y ∈ J, p.hall.d ^ s 623 ≤ |x-y|)
include ha hb ca cb gap

theorem point (e i v α β) :
    let F := a.half e v
    let G := b.half i v
    let cost := (a.costume r).h + (b.costume r).h
    F.Visible α → G.Visible β → F.win.pos α = G.win.pos β →
      Low cost (F.shot.ring G.shot α β) ∧ (a.role.tiled → Low cost (F.shot.chime G.shot α β)) := by
  intro F G _ sF sG eq
  have h : F.Groom (a.gear r) := (ha.fit.broad e).groom v
  have j : G.Groom (b.gear r) := (hb.fit.broad i).groom v
  have met : F.shot.g = a.b.nom v := ha.fit.metric e v
  obtain ⟨m,r,p₁,t⟩ := ca v e _ _ sF rfl
  obtain ⟨m',r',p₂,_⟩ := cb v i _ _ sG eq.symm
  have apar : Heng.Apart (F.win.pos α) (a.b.nom v _) (b.b.nom v _)
      (F.guide.heading α) (G.guide.heading β) _ :=
    k.cross sml (gap.imp (fun c => c v e i _ _ sF sG eq) (fun g => g _ p₁ _ p₂))
  unfold Lens.Shot.ring Lens.Shot.chime
  rw [met, h.gradient (ink h sF), dir h sF, dir j sG]
  refine ⟨((apar.ring m m' r r').low k.low).mono k.paid, fun tiled => ?_⟩
  obtain ⟨_,u,bound⟩ := t tiled
  have paid := ((apar.chime m m' r r' (bound.trans (k.amp sml))).low k.low).mono k.paid
  apply paid.of_abs_le
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) u

theorem clear : Clear a b r := by
  intro e i v
  have h : (a.half e v).Groom (a.gear r) := (ha.fit.broad e).groom v
  have j : (b.half i v).Groom (b.gear r) := (hb.fit.broad i).groom v
  have t := k.point sml ha hb ca cb gap e i v
  exact {
    ring := fun l l' eq => (t _ _ (visible_light h l) (visible_light j l') eq).1
    chime := fun l l' eq => (t _ _ (visible_mark h l) (visible_light j l') eq).2 (tiles h l)
  }

end Cue

theorem rim [Rim.Receipt] (hp : p.OK) (ar : a.role = .rim) (va : a.Valid p)
    (ha : a.b.hall = p.hall) :
    Chorus (p.hall.d ^ s 623.9) a (Iic (p.hall.d ^ s 604)) := by
  rintro v e α _ _ vis rfl
  obtain ⟨frame, ray, _, _, peg⟩ := Rim.Receipt.ray hp ar va v e _ (.inl vis)
  rw [ha] at peg
  exact ⟨frame, ray, (le_abs_self _).trans peg, by rw [ar]; intro t; cases t⟩

variable [Scope]

theorem arc (hp : p.OK) (ar : a.role = .arc) (va : a.Valid p) (ha : a.b.hall = p.hall) :
    Chorus (p.hall.d ^ s 623.9) a (Icc 0.41 0.42) := by
  rintro v e α _ _ vis rfl
  obtain ⟨frame, ray, _, peg, c, b, err⟩ := Scope.ray hp ar va v e _ (.inl vis)
  rw [ha] at err
  exact ⟨frame,ray,peg,fun _ => ⟨c,b.2,err⟩⟩

variable [Geod.LensTheory] [GenericTheory]

theorem cross_across (k : Cue p a b r) (sml : p.hall.d ≤ 0.5)
    (ha : a.Solo r) (hb : b.Solo r) (ar : a.role = .arc) (br : b.role = .arc)
    (ne : who a ≠ who b) : Clear a b r :=
  k.clear sml ha hb (arc k.ok ar k.left k.here) (arc k.ok br k.right k.there)
    (.inl (Scope.skew k.ok ar k.left br k.right ne))

theorem cross_rim [Rim.Receipt] (k : Cue p a b r) (sml : p.hall.d ≤ 0.5)
    (ha : a.Solo r) (hb : b.Solo r) (rr : EitherRole a.role b.role .arc .rim) : Clear a b r := by
  have gap (x y : K) (hx : 0.41 ≤ x) (hy : y ≤ p.hall.d ^ s 604) :
      p.hall.d ^ s 623 ≤ |x-y| := by ksolve (dial := k.dial sml) [hx,hy]
  rcases rr with ⟨ar,br⟩ | ⟨ar,br⟩
  · exact k.clear sml ha hb (arc k.ok ar k.left k.here) (rim k.ok br k.right k.there)
      (.inr (fun x hx y hy => gap x y hx.1 hy))
  · apply k.clear sml ha hb (rim k.ok ar k.left k.here) (arc k.ok br k.right k.there)
    right
    intro x hx y hy
    rw [abs_sub_comm]
    exact gap y x hy.1 hx

end

/-! ## Providers -/

open ZoomCalc Silo

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell] [Rider] [PiecerAll]

public theorem makeHouse [Geod.RoundTheory] [T.Ridge] [T.Glide.Loop] [T.Glide.Cap]
    [T.Bridge.Outlook] [Margin] [Province.Trust] [GenericTheory] [ArcTheory] [IntegrationTheory]
    [FilterTheory] [TransferTheory] [SolveTheory] [Cal.ZoomTheory] [AxK.Theory] [Geod.Theory]
    [CoreTheory] [SpoolTheory] [CanvasTheory] [GreenTheory] [Blue] [Rim.Corner] [Dry]
    [Cash] [Fit] : House where
  hire hp := Backstage.hire hp

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Relay.Arch.makeHouse

public theorem makeSingle [GenericTheory] [Fit] [AxK.Theory] [House] : Single where
  score := play
  years hp := years hp

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Relay.Arch.makeSingle

public theorem makeHip [ArcTheory] [GenericTheory] [Fit] [AxK.Theory] [House] [Cash]
    [Scope] [Geod.LensTheory] : Hip where
  duets hp := duet_criterion cross_across hp

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Relay.Arch.makeHip

public theorem makeJoint [ArcTheory] [GenericTheory] [Fit] [House] [Cash]
    [Scope] [Geod.LensTheory] [Rim.Receipt] : Joint where
  mixed hp := mixed_criterion Rim.Receipt.score.live cross_rim hp

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Relay.Arch.makeJoint

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch
