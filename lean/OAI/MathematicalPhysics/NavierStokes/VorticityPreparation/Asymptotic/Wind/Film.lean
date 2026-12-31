module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Wind.Ambient
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Wind.Upper.Entrance
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexWinding.Flux.AdaptedFrameEstimates
import OAI.Analysis.AsymptoticField.ElemBasic
import Mathlib.Analysis.Real.Pi.Bounds


open OAI.Analysis.AsymptoticField Hyperfinite
open SmoothRepresentative OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.IncompressibleFlow.VolumePreserving OAI.Analysis.VectorCalculus
open OAI.Combinatorics.Fin
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace VorticityPreparation.Asymptotic.Wind.Upper

open Splice Taper Lower Set Filter
open scoped FastCol Topology
open scoped FastVector Hyper
open VortexWinding (Cap volumeCoordinates circZ)
variable [Scale]

/-! ## Real displays and charts -/

namespace Stock

open VortexWinding (level)
variable (s : Stock) (i n : ℕ)

-- Normalized physical orbit. `spin` (below) is the step in chart coordinates.
def X : R3 → R3 := ((s.c i).step s.L)^[n]
def spin := (s.c i).lift s.L (s.d i)
def Hot (x) := 0 < (s.c i).gate x
-- Expansion product and width product.
def gain := (s.c i).expansion s.L n
def cross (x) := (s.b ^ n * √(s.gain i n x))⁻¹

def chip (j : ℕ) (x : R3) :=
  s.m i ^ (n - (j + 1)) * (s.c i).off (s.X i j x)

def advance (x : R3) := ∑ j ∈ Finset.range n, s.chip i n j x

-- First two coordinates after n steps (read from X); longitude advance
-- from accumulated offsets, a sum that will descend well. For full
-- longitude must add initial longitude times total degree.
def display (x : R3) : R3 :=
  !₂[s.X i n x 0, level (s.X i n x), s.advance i n x]

def chart (p) :=
  s.display i n (volumeCoordinates p) + (s.m i ^ n * p 2) • unitVec (2 : Fin 3)

theorem step (x) :
    s.X i (n + 1) x = (s.c i).step s.L (s.X i n x) :=
  Function.iterate_succ_apply' ..

theorem X_rep (x) :
    s.X i n x = cyc3.symm ((s.L ^ n)⁻¹ • s.roll i n 1 (cyc3 x)) := by
  rw [roll, cycle, Motion.conjOrtho_apply, LinearIsometryEquiv.symm_apply_apply,
    show (s.c i).roll _ _ = VortexWinding.rollPlain _ _ _ from rfl,
    VortexWinding.Flux.rollPlain_eq s.pos.ne', map_smul, LinearIsometryEquiv.symm_apply_apply,
    inv_smul_smul₀ (s.power n).ne']
  rfl

theorem gain_next (x) :
    s.gain i (n + 1) x = s.gain i n x * (s.c i).q (s.X i n x) :=
  VortexWinding.Flux.accum_succ

private theorem advance_next (x) :
    s.advance i (n + 1) x =
      s.m i * s.advance i n x + (s.c i).off (s.X i n x) := by
  rw [advance, Finset.sum_range_succ,
    show s.chip i (n + 1) n x = (s.c i).off (s.X i n x) by simp [chip],
    advance, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have h := Finset.mem_range.mp hj
  rw [chip, chip, show n + 1 - (j + 1) = n - (j + 1) + 1 by omega, pow_succ', mul_assoc]

private theorem transition {p}
    (e : volumeCoordinates (s.chart i n p) = s.X i n (volumeCoordinates p)) :
    s.chart i (n + 1) p = s.spin i (s.chart i n p) := by
  simp only [spin, Cap.lift, e]
  apply WithLp.ofLp_injective
  apply ext3 <;> simp [chart, display, step, unitVec, advance_next, m]
  ring

namespace Hot

variable {s i} {x : R3} (h : s.Hot i x)
include h

theorem iter : s.Hot i (s.X i n x) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [step, Hot, (s.receipt i).law.next ih]; exact one_pos

private theorem bound :
    s.gain i n x ∈ Icc (1 : ℝ) ((s.K * s.m i) ^ n) ∧
    (s.roll i n).Warp 1 (cyc3 x) (s.price i n) (s.gain i n x) (√(s.gain i n x)) := by
  obtain ⟨_, _, a, -, -, b, c⟩ := (s.receipt i).law.warp n x
  obtain ⟨rfl, rfl⟩ := b h
  exact ⟨⟨(c 1).one_le_l, a⟩, (c 1).conjOrtho cyc3⟩

theorem ge : 1 ≤ s.gain i n x := (h.bound n).1.1
theorem pos : 0 < s.gain i n x := one_pos.trans_le (h.ge n)
theorem le : s.gain i n x ≤ (s.K * s.m i) ^ n := (h.bound n).1.2
theorem warp : (s.roll i n).Warp 1 (cyc3 x) (s.price i n) (s.gain i n x) (√(s.gain i n x)) :=
  (h.bound n).2

private theorem cross_next :
    s.cross i (n + 1) x =
      (s.b * √((s.c i).q (s.X i n x)))⁻¹ * s.cross i n x := by
  rw [cross, cross, gain_next, Real.sqrt_mul (h.pos n).le, pow_succ, mul_mul_mul_comm, mul_inv_rev]

end Hot

namespace Hot

variable {s i} {p : R3} (h : s.Hot i (volumeCoordinates p))
include h

theorem radius : -Real.pi < p 1 := by
  linarith [(abs_le.mp ((s.receipt i).law.bound h).2).1, Real.pi_gt_three]

theorem nhds : ∀ᶠ y in 𝓝 p, s.Hot i (volumeCoordinates y) :=
  ((s.receipt i).law.gev_gate.continuous.continuousAt.comp
    (VortexWinding.differentiableAt_volumeCoordinates h.radius).continuousAt).eventually
      (lt_mem_nhds h)

theorem zero : s.chart i 0 p = p := by
  apply WithLp.ofLp_injective
  apply ext3 <;> simp [chart, display, X, unitVec, advance,
    VortexWinding.level_volumeCoordinates h.radius]

/-- The chart lift tracks the ambient orbit from hot (positive gate) inputs. -/
theorem around : volumeCoordinates (s.chart i n p) = s.X i n (volumeCoordinates p) := by
  induction n with
  | zero => rw [h.zero]; rfl
  | succ n ih =>
    rw [transition _ _ _ ih, step, spin, (s.receipt i).law.lift_eq, ih]
    rw [ih]
    exact h.iter n

theorem close (d : 0 < n) : (s.c i).gate (volumeCoordinates (s.chart i n p)) = 1 := by
  obtain _ | n := n
  · omega
  rw [h.around, step]
  exact (s.receipt i).law.next (h.iter n)

private theorem pass : s.Hot i (volumeCoordinates (s.chart i n p)) := by
  rw [h.around]; exact h.iter n

private theorem next : s.chart i (n + 1) p = s.spin i (s.chart i n p) :=
  s.transition i n (h.around n)

theorem add (j) :
    s.chart i (n + j) p = s.chart i j (s.chart i n p) := by
  induction j with
  | zero => rw [(h.pass n).zero, add_zero]
  | succ j ih => rw [← add_assoc, h.next, ih, (h.pass n).next]

private theorem diff : DifferentiableAt ℝ (s.spin i) p := by
  by_contra! e
  have a := (s.receipt i).law.longitude h (unitVec 2)
  rw [← spin, fderiv_zero_of_not_differentiableAt e] at a
  have k := one_pos.trans_le ((s.receipt i).law.q_mem h).1
  exact k.ne (by simpa [unitVec] using a)

private theorem base : HasFDerivAt (s.chart i 0) (.id ℝ _) p :=
  (hasFDerivAt_id p).congr_of_eventuallyEq (h.nhds.mono fun _ k => k.zero)

private theorem next_eq :
    s.chart i (n + 1) =ᶠ[𝓝 p] (s.spin i) ∘ (s.chart i n) :=
  h.nhds.mono fun _ k => k.next n

private theorem smooth : DifferentiableAt ℝ (s.chart i n) p := by
  induction n with
  | zero => exact h.base.differentiableAt
  | succ n ih =>
    exact ((h.pass n).diff.comp _ ih).congr_of_eventuallyEq (h.next_eq n)

private theorem chain (v) :
    fderiv ℝ (s.chart i (n + 1)) p v =
      fderiv ℝ ((s.c i).lift s.L (s.d i)) (s.chart i n p)
        (fderiv ℝ (s.chart i n) p v) := by
  rw [(h.next_eq n).fderiv_eq, fderiv_comp _ (h.pass n).diff (h.smooth n)]
  rfl

theorem longitude (v) :
    fderiv ℝ (s.chart i n) p v 2 = s.gain i n (volumeCoordinates p) * v 2 := by
  induction n with
  | zero => simp [h.base.fderiv, gain, Cap.expansion]
  | succ n ih =>
    rw [gain_next, h.chain, (s.receipt i).law.longitude (h.pass n),
      ih, h.around, ← mul_assoc, mul_comm _ (s.gain ..)]

theorem transverse (v : R3) (z : v 2 = 0) :
    fderiv ℝ (s.chart i n) p v = s.cross i n (volumeCoordinates p) • v := by
  induction n with
  | zero => simp [h.base.fderiv, cross, gain, Cap.expansion]
  | succ n ih =>
    rw [h.chain, (s.receipt i).law.transverse (h.pass n), ih, h.around, h.cross_next, smul_smul]
    rw [h.longitude, z, mul_zero]

end Hot

namespace Hot

variable {s i} {x} (h : s.Hot i x)
include h

private theorem invariant {S : Set R3} {C : ℝ} (hx : x ∈ S)
    (a : ∀ y ∈ S, s.Hot i y → (s.c i).step s.L y ∈ S ∧ (s.c i).q y = C) :
    s.gain i n x = C ^ n := by
  suffices s.X i n x ∈ S ∧ s.gain i n x = C ^ n from this.2
  induction n with
  | zero => exact ⟨hx, by simp [gain, Cap.expansion]⟩
  | succ n ih =>
    have f := a _ ih.1 (h.iter n)
    rw [step, gain_next, ih.2, f.2, pow_succ]
    exact ⟨f.1, rfl⟩

theorem fast (hx : x ∈ (s.c i).fast) : s.gain i n x = s.m i ^ n :=
  h.invariant n hx fun _ y k =>
    let a := (s.receipt i).law.fast k y
    ⟨a.1, a.2.self_of_nhds⟩

theorem slow (hx : x ∈ (s.c i).slow) : s.gain i n x = 1 :=
  (h.invariant n hx (fun _ y k => (s.receipt i).law.slow k y)).trans (one_pow _)

private theorem cheap (d : s.X i n x ∉ (s.c i).fast) :
    s.gain i n x ≤ s.K ^ n := by
  induction n with
  | zero => simp [gain, Cap.expansion]
  | succ n ih =>
    rw [step] at d
    have a := ih fun e => d ((s.receipt i).law.fast (h.iter n) e).1
    rw [gain_next, pow_succ]
    exact mul_le_mul_of_nonneg a ((s.receipt i).law.q_le (h.iter n) d)
      (h.pos n).le (zero_le_one.trans s.k)

omit h in
private theorem cont (s : Stock) (i n : ℕ) : Continuous (s.X i n) :=
  Continuous.iterate ((continuous_const (y := s.L⁻¹)).smul ((s.c i).M.smooth_at 1).continuous) n

/-- Split at commitment to fast set (or use j = n): prefix has low
expansion; suffix supplies just a constant factor even locally. -/
theorem split :
    ∃ j, j ≤ n ∧ s.gain i j x ≤ s.K ^ j * s.m i ∧
      ∀ᶠ y in 𝓝 x, s.gain i n y = s.gain i j y * s.m i ^ (n - j) := by
  induction n with
  | zero => exact ⟨0, le_rfl, by simp [gain, Cap.expansion, s.mge], by simp⟩
  | succ n ih =>
    by_cases e : s.X i n x ∈ (s.c i).fast
    · obtain ⟨j, hj, b, r⟩ := ih
      refine ⟨j, Nat.le_succ_of_le hj, b, ?_⟩
      filter_upwards [r, (cont s i n).continuousAt.eventually
        ((s.receipt i).law.fast (h.iter n) e).2] with y g q
      rw [gain_next, g, q, Nat.succ_sub hj, pow_succ, mul_assoc]; rfl
    · refine ⟨n + 1, le_rfl, ?_, by simp⟩
      rw [gain_next, pow_succ, mul_assoc]
      exact mul_le_mul_of_nonneg (h.cheap n e)
        ((s.receipt i).law.q_mem (h.iter n)).2 (h.pos n).le
        (mul_nonneg (zero_le_one.trans s.k) (zero_le_one.trans (s.mge i)))

end Hot

end Stock

/-! ## Descending the display -/

section Sum

variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

-- A polynomial number of terms: suffice it to have tameness along
-- every term selection.
private theorem tame_sum {f : RepresentativeSequence (ι → E → F)}
    {x : RepresentativeSequence E} {s : RepresentativeSequence (Finset ι)}
    (hcard : PolyGrowth (fun i => ((s i).card : ℝ)))
    (h : ∀ (j : RepresentativeSequence ι), (Ev i, j i ∈ s i) → TameAt (fun i => f i (j i)) x) :
    TameAt (fun i y => ∑ j ∈ s i, f i j y) x := by
  by_cases a : Ev i, (s i).Nonempty
  · refine tameAt_iff_jetAt.mpr fun k => ?_
    have d : Ev i, ∀ j ∈ s i, ContDiffAt ℝ (k : WithTop ℕ∞) (f i j) (x i) :=
      holds_all.mpr fun _ => holds_imp.mpr fun t => (h _ t).contDiffAt k
    obtain ⟨j, b⟩ := holds_exists.mp (a.mono fun i ha => (s i).exists_max_image
      (fun j => jetNorm k 1 1 (f i j) (x i)) ha)
    refine ⟨_, hcard.mul ((h j (b.mono fun _ => And.left)).jetNorm k),
      (d.and b).mono fun i hi => ?_⟩
    simpa using JetBoundAt.sum (fun _ hn => (contDiffAt_jetAt (hi.1 _ hn)).weaken (hi.2.2 _ hn))
  · push Not at a
    refine (TameAt.const PolyGrowth.zero).congr (a.mono fun i hi => ?_)
    simp [hi]

end Sum

section Vec
variable {x : RepresentativeSequence R3} {a b c : RepresentativeSequence (R3 → ℝ)}

private theorem vec (u : TameAt a x) (v : TameAt b x) (w : TameAt c x) :
    TameAt (fun i y => !₂[a i y, b i y, c i y]) x := by
  have h : ∀ j, TameAt (fun i y => ![a i y, b i y, c i y] j) x := cases_fin_three u v w
  exact (TameAt.pi h).map (PolyGrowth.const
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap)

private theorem readout {X : RepresentativeSequence (R3 → R3)} (t : TameAt X x) (w : TameAt c x) :
    TameAt (fun i y => !₂[X i y 0, VortexWinding.level (X i y), c i y]) x := by
  have u (j) : TameAt (fun i y => X i y j) x :=
    t.map (PolyGrowth.const (EuclideanSpace.proj j))
  simp only [VortexWinding.level, sq]
  exact vec (u _) ((TameAt.const (PolyGrowth.const _)).mul
    ((((u _).mul (u _)).add ((u _).mul (u _))).sub (.const PolyGrowth.one))) w

end Vec

namespace Stock

def screen (s : Stock) (i n : ℕ) := s.display i n ∘ cyc3.symm

private theorem off (s : Stock) (x) : TameAt (fun i => (s.c i).off) x :=
  have h : Envelope (fun i => (s.c i).off) x s.P s.P :=
    holds_of_all fun i => ⟨one_pos.trans_le (s.receipt i).step.bound.one_le,
      fun k => (s.receipt i).off k _ trivial⟩
  have p := s.slow.trans_polyGrowth PolyGrowth.one
  h.tame p p

namespace Slot
variable {s : Stock} {n : RepresentativeSequence ℕ} {j : Hyper ℕ} (a : s.Slot n j)
  {x} {p : CEu 3} (xp : Represents x p)
include a

private theorem card : PolyGrowth (fun i => ((Finset.range (n i)).card : ℝ)) := by
  have h := a.fit.small
  rw [← a.eq] at h
  have z : (fun i => (n i : ℝ)) ≼ 1 := Hyper.slow_mk.mp h
  simpa using z.trans_polyGrowth PolyGrowth.one

include xp

private theorem path :
    TameAt (fun i y => s.X i (n i) (cyc3.symm y)) x := by
  obtain ⟨_, w⟩ := series s
  simp_rw [X_rep, LinearIsometryEquiv.apply_symm_apply]
  exact ((TameAt.const (a.size.inv (s.sz a.fit).pos.ne').poly).smul
    ((w.plays a).f.tameOn trivial xp)).map
      (PolyGrowth.const cyc3.symm.toLinearIsometry.toContinuousLinearMap)

private theorem tame : TameAt (fun i => s.screen i (n i)) x := by
  refine readout (a.path xp) (tame_sum a.card ?_)
  intro l hl
  have b := a.shorter (hl.mono fun _ h => (Finset.mem_range.mp h).le)
  have c := a.shorter (holds_of_all fun i => Nat.sub_le (n i) (l i + 1))
  exact (TameAt.const c.len.poly).mul ((s.off _).comp (b.path xp))

end Slot
end Stock

/-- Descent of the display for each affordable length. -/
def Projection (s : Stock) (D : Hyper ℕ → AsymptoticVector3 → AsymptoticVector3) :=
  ∀ ⦃n j⦄, s.Slot n j → SMVOn (fun i => s.screen i (n i)) (D j) univ

theorem projection (s : Stock) : ∃ D, Projection s D := by
  have t {j} (h : s.clock.fits j) :
      TameOn (fun i => s.screen i (j.seq i)) (univ : Set (CEu 3)) :=
    fun _ _ _ => (s.seq h).tame
  choose! d hd using fun j h => (t (j := j) h).exists_sMRepOn (CEu 3)
  refine ⟨d, ?_⟩
  intro n j a
  have e := Hyper.mk_eq.mp (a.eq.trans j.mk_seq.symm)
  exact (hd j a.fit).congr_represents fun _ _ _ _ => e.mono fun i hi => by rw [hi]

/-! ## Film -/

private theorem tame_circ {x}
    (h : Ev i, x i ∈ VortexWinding.ctube 8 2) : TameAt (fun _ => circZ) x := by
  obtain ⟨P, p, u⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (VortexWinding.jetOn_volumeCoordinates 8 (b := 2) (by linarith [Real.pi_gt_three]))).exists
  have e : Envelope (fun _ => volumeCoordinates) x (fun _ => P) (fun _ => P) :=
    h.mono fun _ hi => ⟨p, fun k => u k _ hi⟩
  exact (e.tame (.const _) (.const _)).map
    (PolyGrowth.const cyc3.toLinearIsometry.toContinuousLinearMap)

/-- Sharp chart lifts in the cap, to each affordable length. These come
from the display argument; they indeed use the real `chart` on this gate. -/
structure Film (s : Stock) (A : Gate)
    (F : Hyper ℕ → AsymptoticVector3 → AsymptoticVector3) : Prop extends Marquee s A where
  reg {j} : s.clock.fits j → Regular (F j)
  deck {j} : s.clock.fits j → Deck (F j)
  sm {n j} : s.Slot n j →
    SMVOn (fun i => s.chart i (n i)) (F j) A.scope

variable {s : Stock} {A : Gate}

private theorem circle (g : Marquee s A) :
    SMVOn (fun _ => circZ) ring A.scope where
  tameOn _ _ hp xp := tame_circ ((g.go xp hp).mono fun i => (s.receipt i).law.bound)
  repOn _ _ hp xp := circum xp (A.on_rim hp g.curved)

theorem film (g : Marquee s A) : ∃ F, Film s A F := by
  obtain ⟨D, d⟩ := projection s
  refine ⟨fun j p => D j (ring p) + (s.clock.len j * p 2) • asymptoticUnitVec 2, g, ?_, ?_, ?_⟩
  · intro j h
    exact ((d (s.seq h)).regMax.after ring_regular).add
      (((RegularOn.const _).mul (RegularOn.id.apply 2)).smul (.const _))
  · intro j h n hn
    refine ⟨_, cInt.mul_mem (s.clock.len_int h) hn, fun p => ?_⟩
    dsimp only
    rw [ring_repeats _ hn, shift_z, mul_add, add_smul, ← add_assoc, shift_asymptoticUnitVec]
  · intro n j a
    have v := (d a).comp_univ (circle g)
    simp only [Stock.screen, Function.comp_def, VortexWinding.circZ,
      LinearIsometryEquiv.symm_apply_apply] at v
    exact v.add (((SMRepOn.const a.len).mul
      ((CEu.toVc_smooth.mono (subset_univ _)).proj 2)).smul (.const (SMRepOn.represents_unitVec 2)))

/-! ## The film on the marquee -/

namespace Film

variable {F} (f : Film s A F) {j k : Hyper ℕ} {n : RepresentativeSequence ℕ}
  {p : AsymptoticVector3} {x : RepresentativeSequence R3}
include f

theorem rim (hp : p ∈ A.scope) : p ∈ Wind.rim := A.on_rim hp f.curved

theorem rep (a : s.Slot n j) (xp : VRep x p) (hp : p ∈ A.scope) :
    VRep (fun i => s.chart i (n i) (x i)) (F j p) :=
  (f.sm a).rep hp xp

theorem ni : NearlyInternalOn (fun z : Hyper ℕ × AsymptoticVector3 => F z.1 z.2)
    ({j | s.clock.fits j} ×ˢ A.scope) :=
  ⟨fun i z => (s.chart i z.1 (WithLp.toLp _ z.2)).ofLp,
    fun _ _ h r => f.rep ⟨r.fst, h.1⟩ r.snd h.2⟩

theorem hot (xp : VRep x p) (hp : p ∈ A.scope) : Ev i, s.Hot i (volumeCoordinates (x i)) :=
  f.go xp hp

theorem zero (hp : p ∈ A.scope) : F 0 p = p := by
  obtain ⟨_, xp⟩ := VRep.exists_rep p
  exact (f.rep s.zero xp hp).eq_of_eq xp ((f.hot xp hp).mono fun _ k => k.zero)

theorem returns (h : s.clock.fits j) : Returns A.scope A.core j (F j) where
  self e _ hp := e.symm ▸ f.zero hp
  core pos p hp := by
    have d : Ev i, 0 < j.seq i := by transfer i [pos]; exact pos
    obtain ⟨_, xp⟩ := VRep.exists_rep p
    exact f.return_core (f.rep (s.seq h) xp hp)
      (((f.hot xp hp).and d).mono fun _ b => b.1.close _ b.2)

theorem lands (h : s.clock.fits j) (hp : p ∈ A.scope) : F j p ∈ Wind.rim :=
  f.rim ((f.returns h).maps.1 hp)

theorem add (h : s.clock.fits j) (g : s.clock.fits k) (hp : p ∈ A.scope) :
    F (j + k) p = F k (F j p) := by
  obtain ⟨_, xp⟩ := VRep.exists_rep p
  have b := f.rep (s.seq g) (f.rep (s.seq h) xp hp) ((f.returns h).maps.1 hp)
  exact (f.rep ((s.seq h).add (s.seq g)) xp hp).eq_of_eq b
    ((f.hot xp hp).mono fun _ k => k.add ..)

theorem position {E} (w : Series s E) (h : s.clock.fits j) :
    Position A (F j) (E j) (s.clock.size j) where
  size := s.sz h
  placed p hp := by
    rw [start, ite_eq_left f.curved]
    obtain ⟨_, xp⟩ := VRep.exists_rep p
    have u := (w.plays (s.seq h)).endpoint (circum xp (f.rim hp))
    have v := circum (f.rep (s.seq h) xp hp) (f.lands h hp)
    refine u.eq_of_eq (v.smul (s.seq h).size) ?_
    exact (f.hot xp hp).mono fun i b => by
      simp [VortexWinding.circZ, b.around, s.X_rep, (s.power _).ne', Stock.play]

section Jacobian
variable (a : s.Slot n j) (xp : VRep x p) (hp : p ∈ A.scope)
include a

-- The hot longitude derivative formula descends smoothly: hot is open.
private theorem magnification :
    SMRepOn (fun i q => s.gain i (n i) (volumeCoordinates q))
      (X := CEu 3) (stretch (F j)) A.scope := by
  have u := (CEu.toVc_smooth.comp_univ ((f.sm a).partialDeriv A.isOpen 2)).proj 2
  refine (u.congr (fun p _ => dirDerivWithin_lon
    (f.reg a.fit) p.toVc (asymptoticUnitVec 2))).congr_represents ?_
  intro x p hp xp
  exact (f.hot (p := p.toVc) xp hp).mono fun _ k => k.nhds.mono fun _ k =>
    ((k.longitude ..).trans (mul_one _)).symm

include xp hp

private theorem diff {y v} (yv : VRep y v) :
    VRep (fun i => fderiv ℝ (s.chart i (n i)) (x i) (y i)) (dirDerivWithin univ v (F j) p) := by
  rw [← dirDerivWithin_of_mem_nhds (A.isOpen.mem_nhds hp)]
  have o : IsOpen (X := CEu 3) A.scope := A.isOpen
  exact ((f.sm a).cd o.uniqueDiffOn (v := .ofVc v) yv).repOn (z := .ofVc p) hp xp

theorem gain : Represents (fun i => s.gain i (n i) (volumeCoordinates (x i))) (stretch (F j) p) :=
  (f.magnification a).repOn (z := .ofVc p) hp xp

theorem cross : Represents (fun i => s.cross i (n i) (volumeCoordinates (x i))) (width (F j) p) :=
  ((f.diff a xp hp (v := asymptoticUnitVec 0) (SMRepOn.represents_unitVec 0)).comp 0).congr
    ((f.hot xp hp).mono fun _ k => by rw [k.transverse _ _ rfl]; exact mul_one _)

end Jacobian

omit f in
private theorem flat {v : AsymptoticVector3} (e : v 2 = 0) : ∃ y, VRep y v ∧ ∀ i, y i 2 = 0 := by
  obtain ⟨x, r⟩ := VRep.exists_rep v
  exact ⟨fun i => !₂[x i 0, x i 1, 0],
    cases_fin_three (r.comp 0) (r.comp 1)
      (show Represents (fun _ => 0) (v 2) by rw [e]; exact Represents.zero),
    fun _ => rfl⟩

variable (h : s.clock.fits j) (hp : p ∈ A.scope)
include h hp

theorem axial (v) : dirDerivWithin univ v (F j) p 2 = stretch (F j) p * v 2 := by
  obtain ⟨_, xp⟩ := VRep.exists_rep p
  obtain ⟨_, y⟩ := VRep.exists_rep v
  exact ((f.diff (s.seq h) xp hp y).comp 2).eq_of_eq ((f.gain (s.seq h) xp hp).mul (y.comp 2))
    ((f.hot xp hp).mono fun _ k => k.longitude ..)

theorem transverse (v : AsymptoticVector3) (e : v 2 = 0) :
    dirDerivWithin univ v (F j) p = width (F j) p • v := by
  obtain ⟨_, xp⟩ := VRep.exists_rep p
  obtain ⟨_, y, b⟩ := flat e
  exact (f.diff (s.seq h) xp hp y).eq_of_eq (y.smul (f.cross (s.seq h) xp hp))
    ((f.hot xp hp).mono fun i k => k.transverse _ _ (b i))

theorem ge : 1 ≤ stretch (F j) p := by
  obtain ⟨_, xp⟩ := VRep.exists_rep p
  exact Represents.one.le (f.gain (s.seq h) xp hp) ((f.hot xp hp).mono fun _ k => k.ge _)

theorem pos : 0 < stretch (F j) p := one_pos.trans_le (f.ge h hp)

theorem fast : 1 ≤ ‖stretch (F j) p‖ := by
  simpa using norm_mono zero_le_one (f.ge h hp)

theorem upper : ‖stretch (F j) p‖ ≤ ‖s.clock.len j‖ := by
  obtain ⟨_, xp⟩ := VRep.exists_rep p
  obtain ⟨_, b, e⟩ := (s.seq h).ceiling
  rw [← e]
  exact norm_mono (f.pos h hp).le
    ((f.gain (s.seq h) xp hp).le b ((f.hot xp hp).mono fun _ k => k.le _))

/-! ## Relative jet estimates -/

private theorem ambient {E} (w : Series s E) :
    CJetOffset (directions ‖stretch (F j) p‖⁻¹) (E j) (ring p) 1 := by
  obtain ⟨_, xp⟩ := VRep.exists_rep p
  have a := s.seq h
  have u := w.plays a
  have g := f.gain a xp hp
  have d := u.rates (circum xp (f.rim hp)) a.price g g.csqrt
    ((f.hot xp hp).mono fun _ k => k.warp _)
  exact jac_offset (u.reg.regAt univ_mem) d.1 (one_pos.trans_le (f.fast h hp))

private theorem cover :
    CJetOffset (directions ‖stretch (F j) p‖⁻¹) (ring ∘ F j) p 1 := by
  obtain ⟨E, w⟩ := series s
  have k := f.fast h hp
  have d := (ring_jet p).map.shrink_ball (inv_pos.mpr (one_pos.trans_le k))
    (inv_le_one_of_one_le₀ k)
  simp only [mul_one] at d
  have u := ((f.ambient h hp w).comp d).const_smul (s.clock.size j)⁻¹
  rw [norm_inv, (s.sz h).unit, inv_one, mul_one] at u
  refine u.congr ((eventually_mem_set.mpr (A.isOpen.mem_nhds hp)).mono fun q hq => ?_)
  have e := (f.position w h).placed q hq
  rw [start, ite_eq_left f.curved] at e
  simp [e, (s.sz h).pos.ne']

theorem jet :
    CJetOffset (directions ‖stretch (F j) p‖⁻¹) (F j) p 1 := by
  have z := ring_jet (F j p)
  have iso := z.dirDerivWithin_iso (by rw [ring_det (f.lands h hp), norm_one])
  have j := PositiveOrderJetBound.of_comp_ball ((f.reg h).regAt univ_mem) z.map (f.cover h hp).toMap
    (fun w => by rw [iso, one_mul]) zero_le_one zero_le_one one_pos le_rfl (by simp)
  simp only [one_pow, one_mul] at j
  exact j.toOffset zero_le_one

private theorem local_rate (u : ‖stretch (F j) p‖ = 1) :
    JetBound (directions 1) (stretch (F j)) p 1 := by
  have d := f.jet h hp
  rw [u, inv_one] at d
  have k := d.dirDerivWithin_ball one_pos (asymptoticUnitVec 2)
  rw [norm_asymptoticUnitVec, div_one, mul_one] at k
  exact (k.apply 2).congr (Eventually.of_forall fun _ => dirDerivWithin_lon (f.reg h) _ _)

omit h in
private theorem affordable (a : s.Slot n j) (xp : VRep x p)
    (u : Ev i, s.gain i (n i) (volumeCoordinates (x i)) ≤ s.K ^ (n i) * s.m i) :
    ‖stretch (F j) p‖ = 1 := by
  apply le_antisymm _ (f.fast a.fit hp)
  apply (represents_small (f.gain a xp hp)).mp
  exact slow_mono (slow_mul (a.slow (zero_le_one.trans s.k)) s.slow_m)
    (((f.hot xp hp).and u).mono fun _ v => ⟨(v.1.pos _).le, v.2⟩)

omit f h hp in
-- Coincidence of scalar real germs gives equality of sharp jets.
private theorem germ {S} {P Q : CEu 3 → 𝓡} {U V}
    (u : SMRepOn U P S) (v : SMRepOn V Q S)
    (o : IsOpen S) {y} (m : y ∈ S) (xp : Represents x y)
    (e : Ev i, U i =ᶠ[𝓝 (x i)] V i) (vs : List (CEu 3)) :
    cds univ vs P y = cds univ vs Q y := by
  rw [← cds_of_mem_nhds (o.mem_nhds m), ← cds_of_mem_nhds (o.mem_nhds m), ← List.ofFn_get vs]
  choose w r using fun j => exists_represents (vs.get j)
  exact ((u.cds o.uniqueDiffOn (u := fun i j => w j i) r).repOn m xp).eq_of_eq
    ((v.cds o.uniqueDiffOn (u := fun i j => w j i) r).repOn m xp)
    (e.mono fun _ h => by rw [(h.iteratedFDeriv ℝ _).self_of_nhds])

/-- Relative stretch jet estimate at unit scale. This is direct for
unit sharp expansion (`local_rate`). For any given point split after
a cheap prefix (unit sharp expansion); it has the whole stretch jet
up to a constant factor. -/
private theorem accurate :
    JetBound (directions 1) (stretch (F j)) p ‖stretch (F j) p‖ := by
  have a := s.seq h
  obtain ⟨x, xp⟩ := VRep.exists_rep p
  obtain ⟨l, t⟩ := holds_exists.mp ((f.hot xp hp).mono fun i b => b.split (j.seq i))
  -- Cheap prefix.
  have b := a.shorter (t.mono fun _ => And.left)
  have u := f.affordable hp b xp (t.mono fun _ z => z.2.1)
  -- Fast tail; gain differs from prefix-gain only by the tail length.
  let r i := j.seq i - l i
  let z := s.clock.len (Hyper.mk r)
  have c := a.shorter (r := r) (holds_of_all fun _ => Nat.sub_le ..)
  have eq (vs) : cds univ vs (stretch (F j)) p =
      cds univ vs (fun q => stretch (F (Hyper.mk l)) q * z) p :=
    germ (f.magnification a) ((f.magnification b).mul (.const c.len))
      A.isOpen (y := .ofVc p) hp xp
      (((f.hot xp hp).and t).mono fun _ g =>
        (VortexWinding.differentiableAt_volumeCoordinates
          g.1.radius).continuousAt.eventually g.2.2.2) vs
  refine ⟨(((f.reg h).apply 2).regAt univ_mem).cd (asymptoticUnitVec 2), fun vs hv => ?_⟩
  have e : stretch (F j) p = _ := eq []
  rw [eq, e, cds, norm_mul, u]
  exact ((f.local_rate b.fit hp u).mul (.const z)).bound vs hv

omit hp

theorem truss : Truss A (F j) where
  reg := f.reg h
  positive _ := f.pos h
  fast _ := f.fast h
  deck _ := f.deck h
  axial _ := f.axial h
  jet _ := f.jet h
  stretch_jet _ hp := f.accurate h hp
  transverse _ := f.transverse h
  volume := by
    obtain ⟨z, b, u⟩ := (s.seq h).factor s.wide
    refine ⟨(z ^ 2)⁻¹, by simp [u.unit], fun p hp => ?_⟩
    obtain ⟨_, xp⟩ := VRep.exists_rep p
    have d := mul_pos u.pos (csqrt_pos.mpr (f.pos h hp))
    rw [(f.cross (s.seq h) xp hp).eq ((b.mul (f.gain (s.seq h) xp hp).csqrt).inv d.ne')]
    refine ⟨inv_pos.mpr d, ?_⟩
    rw [inv_pow, mul_pow, sq_csqrt (f.pos h hp).le, mul_inv, mul_assoc,
      inv_mul_cancel₀ (f.pos h hp).ne', mul_one]

/-! ## Closing the stage -/

private theorem seat : Seated A (F j) := by
  obtain ⟨_, w⟩ := series s
  exact seated (f.position w h) (fun _ => f.lands h)

private theorem link : Link A s.clock j (F j) where
  truss := f.truss h
  seated := f.seat h
  returns := f.returns h
  bound _ := f.upper h

private theorem seam : Seam False A A (F j) 1 ‖s.clock.len j‖ :=
  ⟨f.truss h, f.curved, (f.returns h).maps.1, (f.returns h).maps.2,
    le_rfl, s.clock.norm_len_ge h, fun _ => f.fast h, fun _ => f.upper h,
    push_length h f.curved (fun _ => f.link) (fun a b _ => f.add a b) f.ni, nofun⟩

omit h in
private theorem loop {E d r} (w : Series s E) (b : Boards s.act s.P d r) :
    Loop s.clock False A F (fun _ => 1) E d r where
  radius := ⟨one_pos.trans_le b.ge, b.unit⟩
  step := b.request
  start := w.base
  recur := w.recur b
  warp := w.warp
  ni := w.ni
  ni_symm := w.symm.ni
  seam := f.seam
  add a b _ := f.add a b
  mul _ _ := (mul_one _).symm
  pos := f.position w

theorem crook (d : 0 < j) : Crook s A (F j) ‖s.clock.len j‖ where
  stage := by
    obtain ⟨_, w⟩ := series s
    have l : Light s.act s.P :=
      (Light.mk (holds_of_all fun i => (s.receipt i).step) s.slow).cycleLight
    obtain ⟨_, _, b⟩ := l.board
    exact (f.loop w b).stage h d
  slow _ _ xp hp e := by
    rw [(f.gain (s.seq h) xp hp).eq_of_eq Represents.one
      (((f.hot xp hp).and e).mono fun _ k => k.1.slow _ k.2), norm_one]
  fast _ _ xp hp e :=
    congrArg norm ((f.gain (s.seq h) xp hp).eq_of_eq (s.seq h).len
      (((f.hot xp hp).and e).mono fun _ k => k.1.fast _ k.2))

end Film

end VorticityPreparation.Asymptotic.Wind.Upper

namespace VorticityPreparation.Asymptotic.Wind

open Upper Splice

/-- The capped root. -/
public theorem buildRoot [Scale]
    (W H D : ℝ) (w : 1 ≤ W) (h : 1 ≤ H) (d : 1 ≤ D) :
    ∃ R : Root, R.Law W H D := by
  obtain ⟨s, rfl⟩ := stock w
  obtain ⟨_, a, b, rfl⟩ := s.clock.depth d
  obtain ⟨_, g⟩ := marquee s
  obtain ⟨_, f⟩ := film g
  exact land (reached g (f.crook a b)) h

end VorticityPreparation.Asymptotic.Wind

end

end OAI.MathematicalPhysics.NavierStokes
