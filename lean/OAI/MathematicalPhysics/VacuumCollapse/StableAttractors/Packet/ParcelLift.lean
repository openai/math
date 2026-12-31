module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelExtra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelFilter -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelEst -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelRolling

-- internal

/-!
# Axial primitives

`liftZ`: analyze, multiply by a localized radial power (inverting the
derivative multiplier on band), synthesize, seal. This preserves packed
profiles by Filter and gives an approximate axial primitive of arbitrary
order. On spacetime profiles commutes with time differentiation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet

set_option autoImplicit false
open scoped Accelerate FastAdditive

public section
noncomputable section

open Set Filter Topology
open scoped Est

open Ep (K H)

variable [Epoch] [Ladder]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {p : ℋ Parcel} {A c t : ℋ ℝ}
  {f : ℋ (X 3 → E)} {g : ℋ (X 4 → E)}

open Net Parcel Gauge
open PO -- internal

theorem Packed.liftZ (hf : Packed p f A) (hp : Shape p) (j : ℕ) :
    Packed p (p.liftZ j f) (A / p.tone ^ j) := /-impl-/ by
  have h : K.g.Dom ((Complex.I / (p.tone : ℂ))^j) (p.tone^j)⁻¹ :=
    Dom.of_le (by evt []; simp)
  exact ((((fit_rad hp _).packed hp hf).smul h).seal hp).mono (by dust [])

theorem Roll.liftZT (hg : Roll p g t c A) (hp : Shape p) (j : ℕ) :
    Roll p (p.liftZT j g) t c (A / p.tone ^ j) := /-impl-/ by
  apply Roll.of_curve hp
  · intro x _ n _
    evt [DJ.hear hg hp n, (hp.cut x).uc n le_top] with h hcut
    unfold Parcel.liftZT liftZ sealAt filterAt synth
    have hc : CAt n (fun z => p.cut (X.tail z)) (X.cons t x) :=
      CAt.chain (f := X.tail) hcut (by est)
    refine hc.fun_smul (contDiffAt_const.fun_smul (ContDiffAt.sum fun k _ => ?_))
    have hl : CAt n (fun z => listen p g k (z 0)) (X.cons t x) :=
      CAt.chain (f := fun z : X 4 => z 0) (h k).cat (by est)
    have hp : CAt n (fun z => plane k (X.tail z)) (X.cons t x) := by unfold plane cis; est
    exact hp.fun_smul (contDiffAt_const.fun_smul hl)
  intro n
  refine (((hg.tower n).liftZ hp j).mono (by dust [])).congr hp ?_
  evt [DJ.hear hg hp n] with h
  intro x _
  filter_upwards with y
  have H : DJ n t (fun r => p.liftZT j g (X.cons r y))
      (p.liftZ j (timeJet g t n) y) := by
    unfold Parcel.liftZT liftZ sealAt filterAt synth
    simp only [X.tail_cons]
    apply DJ.real
    apply DJ.smul
    apply DJ.sum
    intro k _
    exact DJ.smul _ (DJ.real _ (h k))
  exact H.eq.symm

-- begin internal

private theorem repeated (hf : Packed p f A) (hp : Shape p) (j : ℕ) :
    Packed p (pds (List.replicate j 0) f) (A * p.tone ^ j) := by
  induction j with
  | zero => simpa using hf
  | succ j ih =>
    simpa only [List.replicate_succ, pds_cons, pow_succ, ← mul_assoc] using ih.spatial hp 0

omit [Epoch] [Ladder] in
private theorem cancel (j : ℕ) (N : ℝ) (ξ : X 3) (hb : |-ξ 0 / N - 1| ≤ 0.05) (u : E) :
    imaginary (ξ 0)^j • (Complex.I / (N : ℂ))^j •
      radPow (-2*j) (-ξ 0 / N) • u = u := by
  let r := -ξ 0 / N
  have hr : 0 < r := by unfold r; linarith [(abs_le.mp hb).1]
  rw [rad_eq hb]
  have he : imaginary (ξ 0) * (Complex.I / (N : ℂ)) = (r : ℂ) := by
    unfold imaginary r; push_cast
    rw [← mul_div_assoc, mul_right_comm, Complex.I_mul_I, neg_one_mul]
  rw [smul_smul, ← mul_pow, he]
  change (r : ℂ)^j • ((Real.sqrt r)^((-2 : ℤ)*j)) • u = u
  rw [← Complex.ofReal_pow, Complex.coe_smul, smul_smul, zpow_mul, zpow_natCast,
    show (-2 : ℤ) = -(2 : ℤ) from rfl, zpow_neg, zpow_ofNat, Real.sq_sqrt hr.le, ← mul_pow,
    mul_inv_cancel₀ hr.ne', one_pow, one_smul]

-- end internal

/-- Differentiating the lift recovers the original, modulo dust.

Outside heart, both are dust since packed. On heart, differentiate synthesis;
the multipliers cancel on all significant modes. -/
theorem Packed.deriv_liftZ (hf : Packed p f A) (hp : Shape p) (j : ℕ)
    {x : ℋ (X 3)} (hx : Ev (x ∈ p.box)) :
    Dust (pds (List.replicate j 0) (p.liftZ j f) x - f x) A := /-impl-/ by
  by_cases ht : Heart p x
  swap
  · have h := (repeated (hf.liftZ hp j) hp j).mono (B := A) (by dust [])
    exact (h.tail x hx ht).sub (hf.tail x hx ht)
  let v : ℋ (Key → E) := fun k =>
    (Complex.I / (p.tone : ℂ)) ^ j • radPow (-2*j) (-eta k 0 / p.tone) • p.hear f k
  let u : ℋ (Key → E) := fun k => imaginary (eta k 0)^j • v k
  have he : Ev (pds (List.replicate j 0) (p.liftZ j f) x = synth u x) := by
    evt [ht.cut hp] with he
    unfold u
    rw [← diff_synth]
    apply pds_congr
    filter_upwards [he] with y hy
    rw [Parcel.liftZ, sealAt, hy, one_smul, filterAt, synth, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
  have hx' : Ev (x ∈ tile) := by evt [hp.box_tile, hx] with h hx; exact h hx
  refine (Dust.of_eq he).trans (Dust.trans ?_
    (((hf.envelope.sample hp).rec_val hx').trans (hf.dust_seal hp hx)))
  change Dust (synth u x - synth (p.hear f) x) A
  simp only [synth, ← Finset.sum_sub_distrib, ← smul_sub]
  refine Dust.sum keys_modt fun k hk => ?_
  suffices h : Dust (u k - p.hear f k) A by dust [h, dom_plane k x]
  by_cases hn : Dust (p.hear f k) A
  · unfold u v imaginary
    dust [hn, eta_coord_bound hk 0, hp.tone_lo,
      ((Pulse.rad (-2*j)).sym (-eta k 0 / p.tone)).val]
  · apply Dust.of_eq
    evt [(band_bounds (hf.hear_tuned hp hk hn).2.2).2.1] with hb
    exact cancel _ _ _ hb _

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet
