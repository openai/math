module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Rad.Stage
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas

/-!
# Constructing the radiative evolution

This file constructs the principal radiative
evolution by Galerkin and proves energy estimates (including one
for chaining). The solution has a temporal frequency cap. The equation
here still has a spatial frequency projection; it will be dropped in
`Rad.Focus` after improving the spatial band.

The evolution uses two nested time shutters, identically one on a neighborhood
of the physical evolution interval, decaying to negligible size somewhat
further away (used on the spacetime torus). Each has a logarithmic derivative
with the damping sign. We work given such shutters here.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Rad

set_option autoImplicit false

open scoped Dominance Price

open Scale Torus Q Window
open scoped Real

namespace Stage

variable (s : Stage)

/-- Time shutter in Q. -/
structure Shutter where
  ζ : Q s.K
  a : Q s.K
  low : s.Low ζ
  low_a : s.Low a
  time : Time ζ
  time_a : Time a
  size : U 0 ζ
  size_a : U s.δ a
  real : bar ζ = ζ
  damping : ∃ f : ℋ (X 4 → ℝ), Rep (cx f) a ∧
    Ev (∀ x ∈ cube 4,
      (s.start ≤ x 0 → f x ≤ 0) ∧ (x 0 ≤ s.start → 0 ≤ f x))
  short : Short (-s.δ) ζ
  phase (x : ℋ (X 4)) : Ev (x 0 ∈ s.W.phases) → eval x ζ = 1 ∧ eval x a = 0
  der : dv 0 ζ = a * ζ

/-- Returned evolution in Q. Data d are viewed as constant in time.
This is the sole starting point for all propagation estimates. -/
structure Wave where
  shutter : Shutter s
  d : Q s.K
  f : Q s.K
  u : Q s.K
  sharp_d : s.Sharp d
  sharp_f : s.Sharp f
  work : s.Work u
  cap : s.Cap u
  short : Short (-s.δ) u
  trace : tr s.start u = d
  proj : projS s.shell u = u
  eqn : dv 0 u = shutter.a * u + projS s.shell (s.gen u) + shutter.ζ * f

/-- Conditions for the energy estimate, with arbitrary bulk term `g`.
Allows an extra time multiplier before the generator and a spatial projection. -/
structure Admissible (z d g : Q s.K) : Prop where
  work : s.Work z
  short : Short (-s.δ) z
  trace : tr s.start z = d
  equation : ∃ (b : Shutter s) (χ : Q s.K) (box : ℋ (Set (Z 3))),
    s.Low χ ∧ Time χ ∧ U 0 χ ∧ bar χ = χ ∧ projS box z = z ∧
    dv 0 z = b.a * z + projS box (χ * s.gen z) + g

lemma start_phase : Ev (s.start ∈ s.W.phases) := by
  evt [s.scene.entry] with he
  exact he.2.trans (by price! only [he.2])

lemma start_cube : Ev (-π ≤ s.start ∧ s.start ≤ π) := by
  have h : Ev (6 * s.W.deck.w < π) := by
    dominance only [Real.pi_pos, s.scene.shutter, s.scene.pos]
  evt [h, s.start_phase] with h hx
  change |s.start| ≤ _ at hx
  price

variable {s} {z d g : Q s.K}

lemma Shutter.tr (b : Shutter s) : tr s.start b.ζ = 1 := by
  apply Q.ext
  intro x
  rw [eval_tr, map_one]
  exact (b.phase _ (by evt [s.start_phase] with h; simpa only [X.cons_zero])).1

lemma Shutter.real_a (b : Shutter s) : bar b.a = b.a := by
  obtain ⟨_, hf, -⟩ := b.damping
  exact hf.bar_eq

lemma admissible (b : Shutter s) (box : ℋ (Set (Z 3)))
    (hz : s.Work z) (hs : Short (-s.δ) z) (hd : tr s.start z = d) (hp : projS box z = z)
    (he : dv 0 z = b.a * z + projS box (s.gen z) + g) :
    s.Admissible z d g :=
  ⟨hz, hs, hd, b, 1, box, Low.one, by
    rw [← map_one (qc (K := s.K))]
    intro k hk
    evt [hk.of_qc] with h
    rw [h]; rfl,
    U.one, map_one _, hp, by rw [one_mul]; exact he⟩

lemma admissible_free (b : Shutter s)
    (hz : s.Work z) (hs : Short (-s.δ) z) (hd : tr s.start z = d)
    (he : dv 0 z = b.a * z + s.gen z + g) : s.Admissible z d g :=
  admissible b Set.univ hz hs hd (projS_univ _) (by rw [projS_univ]; exact he)

lemma Wave.admissible (w : s.Wave) : s.Admissible w.u w.d (w.shutter.ζ * w.f) :=
  Stage.admissible w.shutter s.shell w.work w.short w.trace w.proj w.eqn

end Stage

/-! ## Energy

For an admissible wave, control the change in squared norm between
times by the generator skew estimate plus the bulk term. With one
time being the initial one, remove damping by the sign.

To deduce the balanced estimate (`Admissible.bound`), use that by
short temporal support, passing from uniform trace bound to L² gains
δ/2. For the chaining estimate we actually need the change relative
to the norm of the data, so use the balanced estimate to help compare
the sizes in the change formula.
-/

namespace Stage

variable {s : Stage} {z d g χ : Q s.K} {p q : ℝ}

private lemma proj_skew {box : ℋ (Set (Z 3))} (r : Slab)
    (hf : s.Low χ) (ht : Time χ) (hu : U 0 χ) (hr : bar χ = χ)
    (hp : projS box z = z) (hw : s.Work z) (hz : L p z) :
    A.Bd (p+p+3*s.slack)
      (pairQ r (projS box (χ * s.gen z)) z + pairQ r z (projS box (χ * s.gen z))) := by
  have drop : pairQ r (projS box (χ * s.gen z)) z = pairQ r (χ * s.gen z) z :=
    flux_projS box r _ hp
  rw [← conj_pairQ r _ z, drop, conj_pairQ, pairQ_mul, hr,
    ← s.gen_mul_time hf ht hw]
  exact s.gen_skew r (hf.work hw) hw (hu.mulL_free hz) hz

/-- FTC for a solution with projection and shutter. -/
private lemma Admissible.change (h : s.Admissible z d g) (hz : L p z) (hg : L q g) :
    ∃ b : Shutter s, ∀ r : Slab,
      A.Bd (max (p+p+3*s.slack) (p+q)) (
        (pairQ .full (tr r.right z) (tr r.right z) -
          pairQ .full (tr r.left z) (tr r.left z)) -
        ar s.K (2*π) * (pairQ r (b.a*z) z + pairQ r (b.a*z) z)) := by
  obtain ⟨b, χ, box, hf, ht, hu, hr, hp, he⟩ := h.equation
  refine ⟨b, fun r => ?_⟩
  have hs : pairQ r z (b.a*z) = pairQ r (b.a*z) z := by rw [pairQ_mul, b.real_a]
  rw [← pairQ_time, ← mul_sub, he]
  simp only [pairQ_add_left, pairQ_add_right, hs]
  rw [add_add_add_comm (_+_), add_add_add_comm (pairQ _ _ _),
    add_assoc (_+_), add_sub_cancel_left]
  have h₁ := proj_skew r hf ht hu hr hp h.work hz
  have h₂ := ((hg.pairQ r hz).mono (le_of_eq (add_comm q p))).add (hz.pairQ r hg)
  have hd := (h₁.mono (le_max_left _ _)).add (h₂.mono (le_max_right ..))
  exact ((ar_bd (s.K.const_bd (2*π))).mul hd).mono (le_of_eq (zero_add _))

private lemma Admissible.delta (h : s.Admissible z d g) (hz : L p z) (hg : L q g)
    (t : ℋ ℝ) :
    ∃ c, ANonneg c ∧ A.Bd (max (p+p+3*s.slack) (p+q))
      (pairQ .full (tr t z) (tr t z) - pairQ .full d d + c) := by
  obtain ⟨b, hb⟩ := h.change hz hg
  obtain ⟨f, hf, hp⟩ := b.damping
  have hp' : ANonneg (ar s.K (2*π)) := ANonneg.const (by positivity)
  obtain ⟨u, hu, he⟩ := tr_restrict z t
  rw [he, ← h.trace]
  have : Ev (s.start ≤ u ∨ u ≤ s.start) := by evt []; exact le_total ..
  rcases Ev.or_iff.mp this with he'|he'
  · let r : Slab := ⟨s.start, u, by
      evt [s.start_cube, he', hu] with hs hsu hu'
      exact ⟨hs.1, hsu, hu'.2⟩⟩
    have hn : ANonneg (-pairQ r (b.a*z) z) := by
      rw [pairQ, ← map_neg, mul_assoc, ← neg_mul]
      apply flux_mass_positive r hf.real_neg
      evt [hp]
      intro x hx hs
      exact neg_nonneg.mpr ((hp x hx).1 hs.1.le)
    refine ⟨_, hp'.mul (hn.add hn), ?_⟩
    rw [← neg_add, mul_neg, ← sub_eq_add_neg]
    exact hb r
  · let r : Slab := ⟨u, s.start, by
      evt [s.start_cube, he', hu] with hs hus hu'
      exact ⟨hu'.1, hus, hs.2⟩⟩
    have hn : ANonneg (pairQ r (b.a*z) z) := by
      rw [pairQ, mul_assoc]
      apply flux_mass_positive r hf
      evt [hp]
      intro x hx hs
      exact (hp x hx).2 hs.2
    refine ⟨_, hp'.mul (hn.add hn), ?_⟩
    have heq (x y c : s.K.A ℂ) : x-y+c = -(y-x-c) := by abel
    rw [heq]
    exact (hb r).neg

namespace Admissible

lemma bound (h : s.Admissible z d g) {a : ℝ} (hd : L (a+s.δ/2) d)
    (hg : L (a+s.δ) g) : L a z := by
  apply L.absorb
  intro p hp hm
  let t := max (p+2*s.slack) ((p+a+s.δ)/2)
  have ht (u : ℋ ℝ) : L t (tr u z) := by
    obtain ⟨c, hc, he⟩ := h.delta hm.l hg u
    apply L.of_mass
    apply (mass_positive _).bd_left hc
    rw [sub_add_eq_add_sub] at he
    rw [← sub_add_cancel (pairQ _ _ _ + c) (pairQ .full d d)]
    exact (he.mono (by price! [s.sc])).add ((hd.pairQ .full hd).mono (by price!))
  have := hm.le (L.of_short ht h.short)
  price! only [this, hp, s.sc]

lemma vanishes (h : s.Admissible z 0 0) : z = 0 :=
  L.eq_zero (fun _ => h.bound L.zero L.zero)

/-- If an admissible wave has a certain exact exponent, the inputs
cannot both be strictly smaller than the balanced depths. -/
lemma witness (h : s.Admissible z d g) (hm : LM p z) (hd : L p d) (hg : L q g) :
    p+s.δ ≤ q := by
  have hz : L (max (p-s.δ/2) (q-s.δ)) z :=
    h.bound (hd.mono (by price)) (hg.mono (by price))
  price only [hm.le hz, s.sc]

end Admissible

private lemma violation {E D F : ℋ ℝ} (mE : s.K.Modt E) (mD : s.K.Modt D)
    (nD : Ev (0 ≤ D)) (nF : Ev (0 ≤ F))
    (h : ¬ s.K.Negl (max 0 (E - ((1 + s.K.val ^ (-0.7*s.δ)) * D +
      s.K.val ^ (-0.4*s.δ) * F)))) :
    ∃ a j, s.K.Mag a (E + D) ∧ s.K.Mag j (E - D) ∧
      Ev (D ≤ E) ∧ j ≤ a ∧ a ≤ j + 0.7*s.δ ∧
      s.K.Bd a D ∧ s.K.Bd (j+0.4*s.δ) F := by
  obtain ⟨b, hb⟩ := not_negl_iff.mp h
  have v : Ev (s.K.val ^ (-0.7*s.δ) * D + s.K.val ^ (-0.4*s.δ) * F < E-D) := by
    evt [hb.ne_zero]
    price
  have vp : Ev (0 ≤ E-D) := by
    evt [v, nD, nF]
    have hk := s.K.pos
    exact le_trans (by positivity) v.le
  have l : s.K.Lo b (E-D) := by
    apply hb.mono_left
    evt [vp, nD, nF]
    price [Real.rpow_pos_of_pos s.K.pos (-0.7*s.δ), Real.rpow_pos_of_pos s.K.pos (-0.4*s.δ)]
  obtain ⟨j, mj⟩ := (mE.sub mD).mag l.not_negl
  have l' : s.K.Lo j (E+D) := mj.lo.mono_left (by evt [vp, nD]; price)
  obtain ⟨a, ma⟩ := (mE.add mD).mag l'.not_negl
  have d : s.K.Bd (j+0.7*s.δ) D := by dominance only [v, mj, nD, nF]
  refine ⟨a, j, ma, mj, by evt [vp]; price, l'.le ma.bd, ma.lo.le ?_, ?_, ?_⟩
  · exact (((mj.bd.mono (by price [s.sc])).add d).add d).congr (by evt []; abel)
  · exact ma.bd.mono_left (by evt [vp, nD]; price)
  · dominance only [v, mj, nD, nF]

/-- Sharp estimate with the normalization needed for chaining many crossings.
Here D, F are input norm bounds and D must represent the exact mass. -/
private lemma Admissible.energy (h : s.Admissible z d g)
    (t : ℋ ℝ) {E D F : ℋ ℝ} (mE : s.K.Modt E) (mD : s.K.Modt D)
    (nD : Ev (0 ≤ D)) (nF : Ev (0 ≤ F))
    (he : pairQ .full (tr t z) (tr t z) = ar s.K E ^ 2)
    (hd : pairQ .full d d = ar s.K D ^ 2)
    (hF : ∀ b, s.K.Bd b F → L b g) :
    s.K.Negl (max 0 (E - ((1 + s.K.val ^ (-0.7*s.δ)) * D +
      s.K.val ^ (-0.4*s.δ) * F))) := by
  by_contra hn
  obtain ⟨a, j, ma, mj, hde, hja, haj, hD, hh⟩ := violation mE mD nD nF hn
  have ld : L a d := L.of_mass (by
    change A.Bd _ (pairQ ..)
    rw [hd, sq]
    exact ((ar_bd hD).mul (ar_bd hD)).mono (by price))
  have hg := hF _ hh
  have hz : L (a-s.δ/2) z :=
    h.bound (ld.mono (by price)) (hg.mono (by price [s.sc]))
  obtain ⟨c, hc, δ⟩ := h.delta hz hg t
  rw [he, hd, sq_sub_sq, ← ar_add mE mD, ← ar_sub mE mD] at δ
  have ae : ANonneg (ar s.K (E+D)) :=
    ⟨_, mE.add mD, by evt [nD, hde]; price, rfl⟩
  have je : ANonneg (ar s.K (E-D)) :=
    ⟨_, mE.sub mD, by evt [hde]; price, rfl⟩
  have := ((ar_mag ma).mul (ar_mag mj)).lo.le ((ae.mul je).bd_left hc δ)
  price only [this, haj, s.sc]

lemma Wave.bound (w : s.Wave) {a : ℝ} (hd : L a w.d) (hf : L a w.f) :
    L (a-s.δ/2) w.u :=
  w.admissible.bound (hd.mono (by price))
    ((w.shutter.size.mulL_free hf).mono (by price [s.sc]))

private lemma mass_modt {f : ℋ (X 3 → ℂ)} (hz : Rep (overU f) z) (hf : s.K.RegT f) :
    s.K.Modt (n2t f) := by
  obtain ⟨_, hl⟩ := exists_l z
  exact ((hz.l_over hf).mp hl).bd.modt

lemma Wave.energy (w : s.Wave) {d : ℋ (X 3 → ℂ)} {f u : ℋ (X 4 → ℂ)}
    (rd : s.K.RegT d) (hd : Rep (overU d) w.d) (hf : Rep f w.f) (hu : Rep u w.u)
    (t : ℋ ℝ) :
    s.K.Negl (max 0 (n2t (atU t u) -
      ((1 + s.K.val ^ (-0.7*s.δ)) * n2t d + s.K.val ^ (-0.4*s.δ) * n2t f))) :=
  w.admissible.energy t (mass_modt (hu.tr t) (hu.reg.atU t)) (mass_modt hd rd)
    (by evt []; exact n2t_nonneg _) (by evt []; exact n2t_nonneg _)
    ((hu.tr t).mass_over (hu.reg.atU t)) (hd.mass_over rd)
    (fun _ h => w.shutter.size.mulL_free (hf.l.mpr h))

end Stage

/-! ## Galerkin setup and ordinary solution map -/

open Galerkin

/-- Ordinary shutter functions and clock for constructing the solver. -/
structure Cuts where
  big : X 4 → ℂ
  small : X 4 → ℂ
  hand : X 4 → ℂ

namespace Stage

/-- Shutter requirements. `hand` is a low-frequency clock with unit
derivative where needed. -/
structure CutSetup (s : Stage) (c : ℋ Cuts) where
  big : s.Shutter
  small : s.Shutter
  hand : Q s.K
  rep_big : Rep c.big big.ζ
  rep_small : Rep c.small small.ζ
  rep_hand : Rep c.hand hand
  hand_low : s.Low hand
  unit : big.ζ * dv 0 hand = big.ζ
  nested : small.ζ * big.ζ = small.ζ
  nested_a : small.ζ * big.a = 0

end Stage

namespace Cuts

def liftOp : (X 3 → ℂ) →ₗ[ℂ] FieldFn where
  toFun := overU
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def trOp (t : ℝ) : Module.End ℂ FieldFn where
  toFun f := overU (atU t f)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (c : Cuts) (W : Window) (P : Principal)

/-- Temporal primitive, with trace subtracted. -/
def primitive : Module.End ℂ FieldFn :=
  let t := multiplier (antiSym 0)
  (1 - trOp W.start) *
    (t + LinearMap.mulLeft ℂ c.hand * (1 - pdOp 0 * t))

def feedback : Module.End ℂ FieldFn :=
  project (cage W).lattice *
    (LinearMap.mulLeft ℂ c.big * (c.primitive W * genOp W P))

def input : ((X 3 → ℂ) × FieldFn) →ₗ[ℂ] FieldFn :=
  project (cage W).lattice ∘ₗ LinearMap.mulLeft ℂ c.big ∘ₗ
    (liftOp ∘ₗ LinearMap.fst _ _ _ + c.primitive W ∘ₗ LinearMap.snd _ _ _)

/-- Radiative evolution. -/
def evolve : ((X 3 → ℂ) × FieldFn) →ₗ[ℂ] FieldFn :=
  LinearMap.mulLeft ℂ c.small ∘ₗ scalar (c.feedback W P) ∘ₗ c.input W

end Cuts

/-! ## The temporal antiderivative -/

namespace Stage

variable (s : Stage)

lemma cap_of_zero {z : Q s.K} (h : ∀ k : ℋ (Z 4), Sp z k → Ev (k 0 = 0)) : s.Cap z :=
  fun k hk => Bd.zero.congr (by evt [h k hk] with he; simp [lat, he])

def lowPass : ℋ (Set (Z 4)) := {k | |lat k 0| ≤ s.K.val ^ s.cap}

/-- High-frequency core of the temporal antiderivative: very small norm. -/
def high : Op s.K := anti 0 * (1 - proj s.lowPass)

lemma anti_sub_high (z : Q s.K) : s.Cap (anti 0 z - s.high z) := by
  rw [high, Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply, map_sub,
    sub_sub_cancel]
  have h : s.Cap (proj s.lowPass z) :=
    fun _ hk => Bd.of_le (sp_proj.mp hk).2
  exact h.diag (anti_diag _)

lemma high_good : s.Good (-s.cap) s.high := by
  refine ⟨Keeps.mul (.diag (anti_diag _)) (.sub .one (.diag (proj_diag _))), ?_⟩
  intro z p _ hl
  apply (anti_diag _).cost (hl.sub (hl.proj s.lowPass))
  intro k hk
  have hnk : Ev (¬ |lat k 0| ≤ s.K.val ^ s.cap) := Ev.not_iff.mpr (sp_sub_proj hk).2
  have h : s.K.Lo s.cap (Complex.I * lat k 0) := by
    apply Lo.of_ge
    evt [hnk]
    simpa using (not_le.mp hnk).le
  exact h.inv.asc

namespace CutSetup

variable {s} {c : ℋ Cuts} (b : CutSetup s c)

def base : Op s.K := anti 0 + mx b.hand * (1 - dv 0 * anti 0)

/-- The temporal primitive on Q. -/
def H : Op s.K := (1 - (tr s.start).toLinearMap) * b.base

lemma H_apply (z : Q s.K) : b.H z = b.base z - tr s.start (b.base z) := rfl

lemma base_apply (z : Q s.K) : b.base z = anti 0 z + b.hand * (z - dv 0 (anti 0 z)) := rfl

lemma H_rep {f : ℋ FieldFn} {z : Q s.K} (hz : Rep f z) :
    Rep (c.primitive s.W f) (b.H z) := by
  let g : ℋ FieldFn :=
    multiplier (antiSym 0) f + c.hand * (f - pdOp 0 (multiplier (antiSym 0) f))
  have hb : Rep g (b.base z) :=
    (hz.anti 0).add (b.rep_hand.mul (hz.sub ((hz.anti 0).pdOp 0)))
  exact hb.sub (hb.tr s.start)

lemma H_tr (z : Q s.K) : tr s.start (b.H z) = 0 := by
  rw [H_apply, map_sub, tr_tr, sub_self]

lemma H_dv (z : Q s.K) : b.big.ζ * dv 0 (b.H z) = b.big.ζ * z := by
  rw [H_apply, map_sub, dv_zero_tr, sub_zero, base_apply, map_add, dv_mul, dv_anti_res,
    mul_zero, add_zero, mul_add, ← mul_assoc, b.unit, ← mul_add]
  rw [add_sub_cancel]

lemma H_sub_high (z : Q s.K) : s.Cap (b.H z - s.high z) := by
  rw [H_apply, sub_right_comm, base_apply, add_sub_right_comm]
  exact ((s.anti_sub_high z).add (b.hand_low.cap (s.cap_of_zero (fun _ hk => anti_res hk)))).sub
    (s.cap_of_zero (fun _ hk => hk.of_tr.1))

lemma H_cap {z : Q s.K} (hz : s.Cap z) : s.Cap (b.H z) := by
  rw [← sub_add_cancel (b.H z) (s.high z)]
  exact (b.H_sub_high z).add (s.high_good.keeps.cap hz)

end CutSetup

/-! ## Galerkin solve

The Galerkin principle deals with ordinary solution operators but
test equations in Q. For evolution we use it on a spacetime
projected *integral* equation across a sufficiently large time
shutter.

For any solution of the test equation, remove the temporal
projection by spectral bootstrapping. Then it is admissible for the
energy estimate. Thus (1) the kernel is zero, giving existence by
Galerkin, and (2) multiplying the solution by the smaller shutter
yields a Wave (removes the cutoff on the generator). -/

private lemma cap_bootstrap {T : Op s.K} {a : ℝ} (h : s.Good a T) (ha : a < 0)
    {z : Q s.K} (hw : s.Work z) (hz : s.Cap (z - T z)) : s.Cap z := by
  apply Fq.close
  intro p
  let P (t : ℝ) := ∃ v : Q s.K, s.Work v ∧ s.Cap (z-v) ∧ L t v
  have start : ∃ t, P t := by
    obtain ⟨_, hl⟩ := exists_l z
    exact ⟨_, z, hw, by rw [sub_self]; exact Fq.zero, hl⟩
  have step : ∀ t, P t → P (t - -a) := by
    rintro t ⟨v, hv, hc, hl⟩
    exact ⟨T v, h.work hv,
      by rw [← sub_add_sub_cancel z (T z) _, ← map_sub]; exact hz.add (h.keeps.cap hc),
      (h.cost hv hl).mono (by price)⟩
  obtain ⟨q, hq, v, -, hc, hl⟩ := iterate_improvement (neg_pos.mpr ha) P start step p
  exact ⟨z-v, hc, by rw [sub_sub_cancel]; exact hl.mono hq⟩

namespace CutSetup

variable {s} {c : ℋ Cuts} (b : CutSetup s c)

/-- Projected integral equation for evolution on the larger shutter. -/
structure IntegralEq (d f v : Q s.K) : Prop where
  flat : tr s.start d = d
  sharp_d : s.Sharp d
  sharp_f : s.Sharp f
  eqn : v = proj s.box (b.big.ζ * (d + b.H (s.gen v + f)))

namespace IntegralEq

variable {b} {d f v : Q s.K} (h : b.IntegralEq d f v)

include h

lemma work : s.Work v :=
  work_of_boxed (by rw [h.eqn]; exact fq_proj _ _)

/-- The temporal frequency cap follows by iteration. -/
lemma cap : s.Cap v := by
  have hp : s.Good 0 (proj s.box) :=
    ⟨.diag (proj_diag _), fun _ hl => (hl.proj _).mono (by price)⟩
  apply cap_bootstrap s (hp.mul
    ((Bound.mx b.big.low b.big.size).mul (s.high_good.mul s.gen_good)))
    (by price [s.sc]) h.work
  change s.Cap (v - proj s.box (b.big.ζ * s.high (s.gen v)))
  nth_rw 1 [h.eqn]
  rw [← map_sub, ← mul_sub, map_add, add_sub_assoc, add_sub_right_comm]
  exact (b.big.low.cap (h.sharp_d.cap.add ((b.H_sub_high _).add (b.H_cap h.sharp_f.cap)))).proj _

lemma spatial_eqn :
    v = projS s.shell (b.big.ζ * (d + b.H (s.gen v + f))) :=
  h.eqn.trans (Cap.proj_box (b.big.low.cap
    (h.sharp_d.cap.add (b.H_cap ((s.gen_good.keeps.cap h.cap).add h.sharp_f.cap)))))

lemma short : Short (-s.δ) v := by
  rw [h.spatial_eqn, projS_comm_time _ b.big.time, mul_comm]
  exact b.big.short.mul _

lemma trace : tr s.start v = d := by
  rw [h.spatial_eqn, ← projS_comm_tr, map_mul, map_add, h.flat, b.H_tr, add_zero, b.big.tr,
    one_mul, h.sharp_d.projS_eq]

lemma projected : projS s.shell v = v := by
  rw [h.spatial_eqn]; exact proj_proj _ _

lemma derivative :
    dv 0 v = b.big.a * v + projS s.shell (b.big.ζ * s.gen v) + b.big.ζ * f := by
  have hd : dv 0 d = 0 := by rw [← h.flat, dv_zero_tr]
  nth_rw 1 [h.spatial_eqn]
  have comm (z : Q s.K) : dv 0 (projS s.shell z) = projS s.shell (dv 0 z) :=
    (dv_diag _).proj _ _
  rw [comm, dv_mul, b.big.der, map_add (dv 0), hd, zero_add, b.H_dv, mul_assoc, map_add,
    projS_comm_time _ b.big.time_a, ← h.spatial_eqn, mul_add, map_add, ← add_assoc]
  rw [projS_comm_time _ b.big.time f, h.sharp_f.projS_eq]

lemma admissible : s.Admissible v d (b.big.ζ * f) :=
  ⟨h.work, h.short, h.trace, b.big, b.big.ζ, s.shell,
    b.big.low, b.big.time, b.big.size, b.big.real, h.projected, h.derivative⟩

lemma final_derivative :
    dv 0 (b.small.ζ * v) =
      b.small.a * (b.small.ζ * v) + projS s.shell (s.gen (b.small.ζ * v)) + b.small.ζ * f := by
  rw [dv_mul, b.small.der, h.derivative, mul_add, mul_add, ← mul_assoc b.small.ζ,
    b.nested_a, zero_mul, zero_add, ← projS_comm_time _ b.small.time,
    s.gen_mul_time b.small.low b.small.time h.work]
  simp only [← mul_assoc, b.nested, add_assoc]

def wave (e : b.IntegralEq d f v) : s.Wave where
  shutter := b.small
  d := d
  f := f
  u := b.small.ζ * v
  sharp_d := e.sharp_d
  sharp_f := e.sharp_f
  work := b.small.low.work e.work
  cap := b.small.low.cap e.cap
  short := e.short.mul _
  trace := by rw [map_mul, b.small.tr, one_mul, e.trace]
  proj := by rw [projS_comm_time _ b.small.time, e.projected]
  eqn := e.final_derivative

end IntegralEq

private def feedback (z : Q s.K) := proj s.box (b.big.ζ * b.H (s.gen z))

private lemma kernel (v : Q s.K) (hv : v = b.feedback v) :
    v = 0 := by
  have h : b.IntegralEq 0 0 v :=
    ⟨map_zero _, Fq.zero, Fq.zero, by rw [add_zero, zero_add]; exact hv⟩
  have he := h.admissible
  rw [mul_zero] at he
  exact he.vanishes

private lemma feedback_rep (f : ℋ FieldFn) (z : Q s.K) (hz : Rep f z) :
    Rep (c.feedback s.W s.P f) (b.feedback z) :=
  (b.rep_big.mul (b.H_rep (s.genOp_rep hz))).proj _

end CutSetup

/-- Representatives realizing a radiative evolution in Q. -/
structure Wave.Reps {s : Stage} (w : s.Wave) (d : ℋ (X 3 → ℂ)) (f u : ℋ FieldFn) : Prop where
  reg : s.K.RegT d
  data : Rep (overU d) w.d
  force : Rep f w.f
  output : Rep u w.u

namespace CutSetup

variable {s} {c : ℋ Cuts} (b : CutSetup s c)

private lemma sharp_d {d : ℋ (X 3 → ℂ)} (h : s.scene.Inlet d)
    {z : Q s.K} (hz : Rep (overU d) z) : s.Sharp z := by
  intro k hk
  obtain ⟨h0, hk'⟩ := (hz.sp.mp hk).of_overU h.reg
  obtain ⟨ht, hx⟩ := h.spec _ hk'
  refine ⟨Bd.zero.congr ?_, ht, fun i => ?_⟩
  · evt [h0]; simp [lat, h0]
  · exact hx.mono_left (by evt []; exact norm_le_pi_norm (lat (tailZ k)) i)

include b in
/-- Solve using the cuts, producing a Wave with the expected representatives. -/
theorem solve {d : ℋ (X 3 → ℂ)} {f : ℋ FieldFn}
    (hd : s.scene.Inlet d) (hf : s.scene.Radiative f) :
    ∃ w : s.Wave, w.Reps d f (c.evolve s.W s.P (d, f)) := by
  let z := Q.mk s.K (overU d)
  let y := Q.mk s.K f
  have hz : Rep (overU d) z := rep_mk hd.reg.overU
  have hy : Rep f y := rep_mk hf.band.reg
  have flat : tr s.start z = z := by
    apply (hz.tr s.start).eq
    apply hz.congr
    evt []
    funext x
    simp [overU, atU]
  have hT : Ev (∀ g, c.feedback s.W s.P g ∈ LinearMap.range (project s.box)) := by
    evt []; intro g
    rw [Cuts.feedback, Module.End.mul_apply]; exact ⟨_, rfl⟩
  have hx : Rep (c.input s.W (d, f)) (proj s.box (b.big.ζ * (z + b.H y))) :=
    (b.rep_big.mul (hz.add (b.H_rep hy))).proj _
  obtain ⟨v, hv, he⟩ :=
    solve_scalar _ s.box_valid hT b.feedback_rep b.kernel hx
  have eqn : b.IntegralEq z y v := by
    refine ⟨flat, sharp_d hd hz, (sharp_iff hy).mpr hf, ?_⟩
    rw [map_add, add_left_comm, mul_add, map_add]
    exact he
  exact ⟨eqn.wave, hd.reg, hz, hy, b.rep_small.mul hv⟩

end CutSetup

end Stage

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Rad
