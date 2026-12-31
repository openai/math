module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.MX.Lower
public import OAI.NumberTheory.Langlands.BlochKato.TP.Palace.Keeper
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pendulum.Curtain.Play
public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Jubilee
import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.TempApprox

/-!
# From the Jubilee mass identities to the Glyph statement

Combine the `Threshold` injections with a matching upper bound
(and thus rank equality) coming from `Keeper`. Then temperature
makes those injections bijective, which we can also read back down
as an approximation assertion (`Supply.stable`).

We also reach the packet ceiling, yielding `Ferry` for the projection
step.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.MX

set_option autoImplicit false

open Studio Gait Palace
open scoped NNReal ENNReal

attribute [local instance] ACloud.real
open Scale Pendulum

variable {epochIndex : Unit} [epoch : Epoch epochIndex]

section
variable {E : Point} {V W : Type} [AddCommGroup V] [Module E.R V]
  [AddCommGroup W] [Module E.R W]
  {X : ACloud E V} {j : X.tame →ₗ[E.R] X.tame} {L : ACloud E W} {m : ℕ}

theorem Supply.stable (h : Supply X j L m) (Ω : Zoom E) (fin : X.rank ≠ ⊤)
    (rk : (copies L m).rank = X.rank) : Stable Ω X j L m := by
  obtain ⟨f,hf,rot⟩ := h.supplies
  have finite : (copies L m).rank ≠ ⊤ := rk ▸ fin
  have iso := (injective_temp Ω X _ f fin finite hf).2 rk.ge
  exact ⟨f,hf,rot,ACloud.approx_of_tmap _ Ω X f finite fin iso.2,iso⟩

private def asProd : (Bool → X.tame) ≃ₗ[E.R] X.tame × X.tame where
  toFun w := (w false, w true)
  invFun w := (cond · w.2 w.1)
  left_inv w := funext (by intro b; cases b <;> rfl)
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end

section
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [MeasurableSpace K] [BorelSpace K]
    {D : Cadre K} {dye : D.Pigment} {B : Braid D dye} {T : TanShift D.E}

theorem at_zero (wire : Wire.Warranty B T) :
    Nonempty ((B.cloud T 0).tame ≃ₗ[T.target.R]
      (B.keys.cloud T 0).tame × (B.keys.cloud T 0).tame) := by
  obtain ⟨z,hz⟩ := wire.spare.nonempty
  obtain ⟨C,-,one⟩ := wire.compare 2 le_rfl dvd_rfl
  obtain ⟨f⟩ := one z hz
  obtain ⟨e,-⟩ := f.iso (d := 0) rfl
  exact ⟨e.symm.trans asProd⟩

theorem at_half (wire : Wire.Warranty B T) {S : Finset (Place ℚ)} {A}
    (good : Legal (D.baseline S) D.b S A) (z : ℕ) :
    Nonempty ((B.cloud T (half (D.baseline S) z).v).tame ≃ₗ[T.target.R]
      (B.keys.cloud T 0).tame) := by
  let d := D.baseline S
  let a := Pole.pin K ((d.width z / 2) • Pin.base (firstPlace S))
  have ha : 0 ≤ a :=
    (Pole.pin_nonneg _).mpr (smul_nonneg (half_pos (good.valid.warm z)).le (Pin.base_nonneg _))
  have hz : Pole.width a = (half d z).width z := by
    rw [half_width, ite_eq_left rfl]
    dsimp only [a]
    rw [Pole.width_pin, map_smul, Pin.width_base, smul_eq_mul, mul_one]
  have hh : BoxHigh D.b (half d z).v := fun i => ((good.half z).valid.warm i).le
  have bal : (half d z).v + Finsupp.single z a = 0 := sub_add_cancel d.v _
  rw [← bal]
  exact wire.half (i := z) hh ha hz

end

private theorem halve (m : ℕ) : (1 / 2 : ℝ≥0∞) * ↑(4*m) = ↑(2*m) := by
  push_cast
  rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, mul_assoc (2 : ℝ≥0∞),
    ← mul_assoc, ENNReal.div_mul_cancel (by norm_num) (by simp), one_mul]

section
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {D : Cadre K} {dye : D.Pigment} {B : Braid D dye} {T : TanShift D.E}
  {I : Type} [Fintype I] {r : Echo.Radar K I} {M : Matrix I I ℝ}
  {m : ℕ} {A : Finset ℕ}

theorem Threshold.determined (h : Threshold B T M r m A)
    (Ω : Zoom T.target) (wire : Wire.Warranty B T)
    (law : Law (family B T r) D.b r.S)
    (rot : ∀ j : Spin (family B T r) D.b r.S, Turn B T M j → Rotary j)
    (upper : (solutions B T r A).rank ≤ ↑(4*m : ℕ)) :
    Determined B T Ω M r m A := by
  have e := le_antisymm upper (h.lower Ω (scalar_rank wire))
  have fin : (solutions B T r A).rank ≠ ⊤ := by rw [e]; exact ENNReal.natCast_ne_top _
  obtain ⟨good,j,t,s⟩ := h
  refine ⟨⟨good,j,t,rot j t,?_,?_⟩,e,elliptic_rank wire, scalar_rank wire,?_⟩
  · obtain ⟨β⟩ := at_zero wire
    refine (s.pairs β).stable Ω fin ?_
    rw [copies_rank, elliptic_rank wire,e]
    push_cast
    ring
  · refine s.stable Ω fin ?_
    rw [copies_rank, scalar_rank wire,e]
    push_cast
    ring
  · intro z
    refine ⟨?_,at_half wire good z⟩
    exact (law.rank_half z _ _ good).trans ((congrArg ((1/2)*·) e).trans (halve m))

end

section

open Crown Solo

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {R : Rates K}
  {D : Cadre K} {dye : D.Pigment} {W : D.Swivel dye}
  {B : Braid D dye} {T : TanShift D.E} {S : Finset (Place ℚ)}
  {p : ℕ} [Fact p.Prime]
  {Δ I d : Type} [Fintype Δ] [DecidableEq Δ] [Fintype I] [DecidableEq I] [Fintype d]
  {c : Cargo K p Δ I d}
  {n : ℕ} {w : Solo.Word c n} {r : ℕ}
  [NeZero n]
  {Ω : Zoom T.target} {e : Court (W.aura (T.zoom Ω)).S}
  {z : Zenith R c.χ (W.aura (T.zoom Ω)) e}
  {tr : Routes c S} {f : Orb z.sound c.q S} {d₀ : Dress e tr}

theorem from_chime
    (keep : Keeper R)
    (pw : Powered R) (ch : Charged R W c.q S)
    (cur : Curtain B T (w.R.radar R S) S)
    (wire : Wire.Warranty B T)
    (sx : Sailing w.R c.q) (sy : Sailing c.R c.q)
    (a : Axes D.b)
    (ax : Visit.Apparent (D.baseline S) B T (w.R.radar R S))
    (ay : Visit.Apparent (D.baseline S) B T (c.R.radar R S))
    (jub : Jubilee r w.mode z tr f d₀)
    (h : ChimeIn B T R S w a.J) :
    Glyph B T Ω R S w.R.X c.R.X w.ins w.test w.order a.J ∧
      Ferry a f c.R ((D.baseline S).moor B T (c.R.radar R S) a.J Ω) := by
  obtain ⟨_,pack,modes⟩ := (jub.triumph a).seals
  refine ⟨⟨?_,h.2⟩,?_⟩
  · have harbor := keep.keeps (U := Ω) pw ch sx (warm tr.safe) ax a f
    exact h.1.determined Ω wire cur.law
      (fun j t => cur.rotary _ j (fun d A g => (t d A g).1))
      (harbor.upper.trans_eq (modes 0).exact_mass)
  · have harbor := keep.keeps (U := Ω) pw ch sy (warm tr.safe) ay a f
    exact harbor.moored (pack.exact_mass.trans_le (h.lower Ω (scalar_rank wire)))

end


end OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.MX
