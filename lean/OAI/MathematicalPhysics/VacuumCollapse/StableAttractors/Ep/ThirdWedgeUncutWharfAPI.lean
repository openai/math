module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutWharf
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Reeling.ThirdWedgeUncutCoast -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Reeling.ThirdWedgeUncutReelSymbols -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Wharf -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EvRW -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcOnFiber -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Test.SolverTheorems -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas

-- internal

/-!
# Incoming calibration tape estimates

Application of ReelSymbols to matching, in the comoving wharf box:
untapered estimates at cover points, in particular smallness at
one side and calibration of gust at the initial section.
Also a silence estimate for the actual assembled wave.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

noncomputable section
open scoped EvRW

-- begin internal

namespace Reeling

open scoped Accelerate
open Ribbon Wedge Reel Studio
open Set Filter Topology Function
open ER

variable [Epoch] [Ladder] [Coast] {n : ℕ}

local notation "mass" => Source.m rates

namespace Site
open scoped Dominance
variable (s : Site n)

/-- Pull an untapered symbol to boat coordinates. -/
private theorem docked {f g : ℋ (X n → TenF)} {size : ℋ ℝ}
    (a : Jet s.p g s.y s.pc s.dash size)
    (he : Ev (∀ᶠ z in 𝓝 (s.p, s.e), f z.1 z.2 = g z.1 (s.read z.1 z.2))) :
    s.r.Docked s.i f s.u dock size :=
  let k := (a.cost (.more speed_lo) s.dash_fast).pull s.unpack_fast
  (k.cost (.mul s.pc_cover speed_dock) (fun _ => speed_dock)).congr (s.boat_move.germ he)

/-- Data at coverage of the wharf box. The stamp here is exact; thus
`Wharf.dt` agrees with the tape depth weight. -/
structure Landing (seed : ℋ Seed) : Prop where
  full : s.r.Full
  same : Ev (∀ q, s.r.seed s.i q = seed)
  stamp : Ev (s.t + s.τ = s.u 0)
  mast : Ev (s.t ≤ s.A.mast)
  deep : Ev (Wharf.depth s.i (s.u 0) ≤ K.val ^ (-0.30 * Ep.p))
  port : Ev ((X.tail s.u) 0 = seed.z - 3 * shutter) → ¬ K.Lo 0 s.rc

namespace Landing
variable {s} {seed : ℋ Seed} (h : s.Landing seed)
include h

omit [Ladder] [Coast] in
theorem depth : Ev (Wharf.depth s.i (s.u 0) = s.d) :=
  h.stamp.mono fun e => congrArg (fun t => Real.exp (rates.κ * t)) (eq_sub_of_add_eq e).symm

omit [Ladder] [Coast] in
theorem dt : Ev (Wharf.dt s.i s.u = s.d ^ mass) :=
  h.depth.mono fun e => congrArg (fun t => t ^ mass) e

theorem gust {size : ℋ ℝ} (j : ℕ)
    (k : G.Dom (s.d ^ mass * s.rc ^ j) size) :
    s.r.Docked s.i (s.r.gust s.i) s.u dock size := by
  refine s.docked ((s.wave_clip h.full false j).size ?_) ?_
  · unfold amp; dominance only [k, gain_bd]
  · exact .all (Eventually.of_forall fun _ => (s.gust_label ..).symm)

/-- Even the change in equation meets this accuracy: residual plus
untapered noise, the latter paid by a depth-power saving over wave size. -/
theorem surge :
    s.r.Docked s.i (s.r.surge s.i) s.u dock
      (s.d ^ mass / s.d * K.val ^ (-9000 * theta)) := by
  have deep := h.deep
  evrw [h.depth] at deep
  have e : G.Dom (s.echo * s.rc ^ 0) (s.d ^ mass / s.d * K.val ^ (-9000 * theta)) := by
    unfold echo
    dominance only [m_near.1, deep, gain_bd, s.d_pos]
  have a := ((s.noise_clip h.full false 0).cost .refl s.slow_dash).size e
  refine s.docked (g := fun q y => s.residLabel q y + (s.k q).noise false y)
    ((s.residual h.full _).add a) ?_
  exact s.surge_eq.mono fun m => m.mono fun _ => eq_add_of_sub_eq

end Landing

/-! ## Initial section -/

abbrev label₀ : ℋ (X 3) := Fin.init s.y

abbrev depthWeight : ℋ ℝ := s.d ^ mass

abbrev inlet : ℋ (X n → Ten ℝ) :=
  fun q => inBase ((s.g q).frm s.y) ((s.inc q).field (s.label₀, s.phase s.y))

/-- Site on the initial section. -/
structure Arrival (seed : ℋ Seed) : Prop extends s.Landing seed where
  lo : Ev (s.t = s.σ.lo)

namespace Arrival
variable {s} {seed : ℋ Seed} (h : s.Arrival seed)
include h

omit [Coast] [Ladder] in
theorem at_start : Ev ((Fin.snoc s.label₀ s.σ.lo : X 4) = s.y) := by
  evt [h.lo] with t
  rw [← t]
  exact Fin.snoc_init_self _

omit [Coast] [Ladder] in
theorem cross : Ev (s.σ.Cross (Fin.snoc s.label₀ s.σ.lo)) := by
  evrw [h.at_start]
  exact s.inside.1

theorem negligible : K.Negl s.d := by
  unfold d
  evrw [h.lo]
  exact s.valid.good.lo_deep

/-- Fixed mark in comoving coordinates for all nearby plot values. -/
theorem window :
    Ev (plane (seed.label (s.label₀ 0)) (X.tail s.label₀) = X.tail s.u) ∧
    Ev (∀ᶠ q in 𝓝 s.p, s.lab q s.y = s.boat s.v q s.u) := by
  refine Ev.and_iff.mp ?_
  evt [h.lo, h.same, (s.draw.tail s.here h.mast).map, s.boat_pack] with t same m k
  have c : ContinuousAt (fun q => (q, s.y)) s.p := continuousAt_id.prodMk continuousAt_const
  let a := plane (seed.label (s.y 0)) (xx s.y)
  let z := X.cons s.t a + s.c.offset
  have step : ∀ᶠ q in 𝓝 s.p, s.pack q s.y = z := by
    filter_upwards [c.eventually m] with q b
    rw [pack_fwd, b.1, b.2.2 t, same]
  have e : s.u = z := step.self_of_nhds
  constructor
  · change a = _
    rw [e]
    simp [z, Case.offset]
  · filter_upwards [step, c.eventually k] with q b p
    rw [e, ← b]
    exact p.symm

/-- Carrier versus incoming: negligible to all allowed orders,
relative to the depth weight. -/
private theorem carrier (b : ℝ) :
    G.Sym ⊤ (fun q => (s.k q).h false (s.y, s.phase s.y) - s.depthWeight • s.inlet q)
      s.p s.pc (s.depthWeight * K.val ^ b) Mask.simple := by
  obtain ⟨j, hj⟩ := exists_nat_ge (100 - b)
  have a : G.Sym ⊤ (fun q => (s.Q q).h (Fin.snoc s.label₀ s.σ.lo, s.phase s.y) -
        s.σ.dt s.σ.lo • (s.inc q).field (s.label₀, s.phase s.y))
      s.p (s.T.w s.σ.lo) (s.σ.dt s.σ.lo * K.val ^ (-(j:ℤ))) Mask.simple := by
    have k := (s.graph h.full).initial s.valid s.geo (s.incoming h.full) j _ h.cross (s.phase s.y) 0
    simp only [pow_zero, mul_one] at k
    exact Gauge.Sym.onBase k
  evrw [h.at_start, ← h.lo] at a
  have dt [Cur] : s.σ.dt s.t = s.depthWeight := rfl
  simp only [dt] at a
  have v := (s.write false).onBase.eval a
  refine (v.mono ?_).congr ?_
  · dominance only [hj, s.speed_R, speed_bound]
  · evt []
    refine Eventually.of_forall fun q => ?_
    simp only [uncurry, Clip.h, map_sub, map_smul, Clip.set_eq, Clip.trim,
      Bool.false_eq_true, ↓reduceIte, one_smul]

private theorem edge (b : ℝ) :
    G.Sym ⊤ (fun q => (s.k q).p false s.y)
      s.p s.pc (s.depthWeight * K.val ^ b) Mask.simple := by
  refine (s.p_clip h.full false 0).onBase.mono ?_
  unfold depthWeight echo
  dominance only [large, h.negligible, gain_bd, s.d_pos]

theorem matched (b : ℝ) :
    G.Sym ⊤ (fun q =>
        (Wharf.dt s.i s.u)⁻¹ • s.r.gust s.i q (s.boat s.v q s.u) - s.inlet q)
      s.p s.pc (K.val ^ b) Mask.simple := by
  have pos : Ev (0 < s.depthWeight) :=
    s.d_pos.mono fun d => Real.rpow_pos_of_pos d _
  have a := (h.edge b).add (h.carrier b)
  have k : G.Sym ⊤ (fun _ => s.depthWeight⁻¹) s.p s.pc s.depthWeight⁻¹ Mask.simple :=
    .const .refl
  refine ((k.smul a).mono (by dominance only)).congr ?_
  evt [h.window.2, h.dt, s.read_lab, pos] with w d m pos
  have c : ContinuousAt (fun q => (q, s.y)) s.p := continuousAt_id.prodMk continuousAt_const
  filter_upwards [w, c.eventually m] with q w m
  rw [← w, ← gust_label, m, d, ← add_sub_assoc, smul_sub, inv_smul_smul₀ pos.ne']
  rfl

end Arrival

namespace Landing
variable {s} {seed : ℋ Seed}

theorem breezy (h : s.Landing seed) : s.r.Breezy s.i seed s.u where
  gust := by
    evrw [h.dt]
    exact h.gust 0 (by dominance only)
  surge := by
    evrw [h.dt, h.depth]
    exact h.surge
  port e b := by
    obtain ⟨j, k⟩ := power_gain (h.port e) b
    evrw [h.dt]
    exact h.gust j (.mul .refl k)
  initial e := by
    have a : s.Arrival seed :=
      ⟨h, (h.stamp.and e).mono fun k => add_right_cancel (k.1.trans k.2)⟩
    have k := a.at_start
    refine ⟨s.label₀, a.cross.and a.window.1, ?_, fun b => ?_⟩
    · evrw [k]; exact a.window.2
    · evrw [k]; exact (a.matched b).cost s.pc_cover

end Landing

end Site

end Reeling

-- end internal

open Reeling -- internal

public section
open scoped Tactic.Generic

open Ribbon

/-- Tape bounds in the wharf box, when seed is frozen on plot. -/
theorem breezy : Usually (∀ (n : ℕ) (r : Reel n), r.Full →
    ∀ (l : ℋ Kit.Lens) (σ : ℋ Seed), Ev l.Ok → Ev (∀ q, r.seed l q = σ) →
      ∀ u : ℋ (X 4), Ev (Wharf.box l σ u) → r.Breezy l σ u) := /-impl-/ by
  generic e =>
    have := demand% ladder
    have := demand% Reeling.coast
    intro n r h l σ ok seed u b
    obtain ⟨y, m, k, v⟩ := (demand% Wharf.coverage) r l σ h.toValid ok (seed.mono fun a => a _) u b
    let s := visit h.toValid m
    have eq : Ev (s.u = u) := k.mono fun e => s.u_den.trans e.2.2.2
    evrw [← eq] at b
    evrw [← eq] at v
    evrw [← eq] at k
    evrw [← eq]
    have a : s.Landing σ :=
      ⟨h, seed, k.mono (·.2.1), k.mono (·.2.2.1), b.mono (·.1.2), v⟩
    exact a.breezy

/-- Extra smallness for assembled wave at tape points
where the localization factor is power small. -/
theorem wave_silent : Usually (∀ {n} {r : Reel n} {l : ℋ Kit.Lens} {y x : ℋ (X 4)},
    r.Full → Ev (album.SoundAt r.tubes r.p) → r.On l y x →
    (¬ K.Lo 0 ((album l).s.rc y)) →
    let d : ℋ ℝ := (album l).s.d (y 3)
    ∀ b : ℝ, K.g.Sym ⊤ (Function.uncurry r.waves) (r.p, x)
      (Sum.elim ((H.val ^ (3.5 : ℝ) / d ^ 4) • r.pc l (x 0))
        (fun _ => H.val ^ (3.5 : ℝ) / d))
      (K.val ^ b) Mask.simple.left) := /-impl-/ by
  generic e =>
    have := demand% ladder
    have := demand% Reeling.coast
    intro n r l y x h sound m k _ b
    let s := visit h.toValid m
    have j : s.Post := posted h sound m
    have v := (j.tiny_wave (.inr k) b).size (s.faint_bd b)
    have eq : Ev (s.e = x) := m.place
    evrw [← eq]
    exact v.cost ((s.bill_cover _).trans (.mul s.pc_cover .refl)) .refl

end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
