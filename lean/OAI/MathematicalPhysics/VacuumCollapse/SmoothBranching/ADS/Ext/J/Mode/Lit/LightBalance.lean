module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Mode.Lit.LightDiagonal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KRing
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Light inversion with energy savings

In a window with balanced frequencies we prove quantitative
invertibility off resonance and the retained-slot version.
After dropping a narrow band we get a solve even with low resonances.
We also prove analytic dependence for narrow-band columns.

* `energy_parseval`: Price-Plancherel.
* `multiplier`: spectral multiplier theorem.
* `in_balance`: slot solutions.
* `Ribbon.balance_arc`: analytic dependence in a family of
  retained problems.
* `lightTheory`: assembly of `LightTheory`.

The arc argument uses zero oscillator bandwidth (in exponent
units), and expansion using a grid parametrization with *relative*
keys, rather than an explicitly lifted multiplier jointly in all
parameters. Continued observation is right on the fixed spectral
index (level and relative key zero). The scalar oscillator equations
then tell us analyticity one coefficient at a time.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Mode.Lit

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped ZoomCalc.KRing

section
open ZoomCalc
open scoped ComplexConjugate

variable [Zoom]

/-! ## Plancherel price -/

def heat (c : K × K → KC) := ∫ᶻ z, (c z).normSq ∂gridZ

variable {P R w r : ℝ} {l : Label} {p : Plane} {f : K4 → KC}

section
variable (hp : p.Valid w)
include hp

variable [IntegrationTheory] [GenericTheory] [ArcTheory]

omit hp in
theorem weight_unit {a : K → K} (ha : Coef w a)
    (ex : ∀ s, ExactPrice 0 (a s)) (hf : Dry f) :
    Energy r f ↔ Energy r (fun X => a (X 3) * f X) := by
  constructor
  · intro e
    simpa only [add_zero] using hf.mul_energy ha.angle.lifts
      (fun X _ => (ha.price (X 3)).ofK) e
  · intro e
    have i := ha.inv ex
    have t := (hf.mul ha.angle.lifts).mul_energy i.angle.lifts
      (fun X _ => (i.price (X 3)).ofK) e
    have g : (fun X => (↑((a (X 3))⁻¹) : KC) * (a (X 3) * f X)) = f :=
      funext fun X => by kring [(ex (X 3)).ne_zero]
    rw [add_zero] at t
    rw [← g]
    exact t

variable [ElemTheory] [PlaneTheory]

theorem energy_chord (hf : Dry f) :
    Energy r f ↔ Price (2*r) (chord p f f) := by
  have a := hp.coefA.mul hp.coefClock
  have ex s := ((hp.bounds.A_unit s).mul (hp.unitClock s)).exactPrice
  have n s := (mul_pos (hp.A_pos s) (hp.posClock s)).le
  rw [weight_unit (a.sqrt ex)
    (fun s => by zprice [ex s, n s]) hf, energy_iff']
  unfold chord weight
  refine iff_of_eq (congrArg (fun g => Price _ (pave g)) (funext fun X => ?_))
  kring +merge [K.sq_sqrt (n (X 3))]

variable [TransferTheory] [FilterTheory] [FourierTheory]

theorem energy_parseval (q : l.q ≠ 0) (hf : Profile l f) (σ : K) :
    Energy r f ↔ Price (2*r) (heat (score p l σ f)) := by
  rw [energy_chord hp (dry hf), chord_profile hp q σ hf hf,
    ← price_ofK_iff (a := heat _), heat, int_cast]
  simp_rw [← KC.mul_conj, mul_comm _ (conj _)]

theorem basis_energy {n : Note} (q : n.q ≠ 0) (i : IntK n.level) (h : 0 ≤ n.level) :
    Energy 0 (p.basis n) := by
  rw [energy_chord hp (dry (basis_profile hp q i)),
    show chord p (p.basis n) (p.basis n) = 1 from basis_self hp q i h, mul_zero]
  exact Price.one

theorem price_coeff {n : Note} (q : n.q ≠ 0) (i : IntK n.level) (h : 0 ≤ n.level)
    (hf : Dry f) (e : Energy r f) : Price r (p.coeff n f) := by
  have b := (dry (basis_profile hp q i)).conj
  have a := hp.coefA.mul hp.coefClock
  have t := (b.mul a.angle.lifts).cs hf (b.mul_energy a.angle.lifts
    (fun X _ => (a.price (X 3)).ofK) (conj_energy (basis_energy hp q i h))) e
  rw [add_zero, zero_add] at t
  unfold Plane.coeff
  refine Eq.mp (congrArg (fun g => Price _ (pave g)) (funext fun X => ?_)) t
  kring +merge

end

/-! ### Point price from finitely many modes -/

section
variable {c d : K × K → KC}

theorem compact_from {g : K × K → K} (hc : IntegrableZ c gridZ)
    (l : LiftsOn g gridZ.set) (e : ∀ z, c z = 0 → g z = 0) :
    IntegrableZ g gridZ :=
  let ⟨t, k, w, h⟩ := hc.support
  ⟨l, t, k, w, fun z i n => h z i (mt (e z) n)⟩

theorem integrable_square (hc : IntegrableZ c gridZ) :
    IntegrableZ (fun z => (c z).normSq) gridZ :=
  compact_from hc hc.lifts.normSq (fun _ e => by rw [e, KC.normSq_zero])

theorem young (a b m : K) (h : 0 < m) (u : 0 ≤ a) (v : 0 ≤ b) :
    a*b - m*a^2 ≤ m⁻¹*b^2 := by
  apply (mul_le_mul_iff_right₀ h).mp
  rw [← mul_assoc, mul_inv_cancel₀ h.ne']
  nlinarith [sq_nonneg (m*a-b), mul_nonneg (mul_nonneg h.le u) v]

theorem grid_dim : Nat.card (Cart.Index (K × K)) = 2 := by
  change Nat.card (Unit ⊕ Unit) = 2
  simp

variable [IntegrationTheory] [GenericTheory]

/-- Estimate a grid pairing as in CS, knowing bounds on the
second factor only on the support of the first. -/
theorem grid_pair (hc : IntegrableZ c gridZ) (ld : LiftsOn d gridZ.set)
    (e : Price (2*r) (heat c)) (hR : 0 ≤ R)
    (k : ∀ z, CartInt z → c z ≠ 0 → Price (-R) z ∧ Price (-R) (d z)) :
    Price (r-2*R) (∫ᶻ z, c z * d z ∂gridZ) := by
  let m := mon (-2*R-r)
  let F (z) := (c z * d z).abs
  let G (z) := m * (c z).normSq
  let E (z) := max 0 (F z - G z)
  have iF : IntegrableZ F gridZ :=
    compact_from hc (hc.lifts.mul ld).norm (fun z g => by simp [F, g])
  have iG : IntegrableZ G gridZ := (integrable_square hc).const_smul m
  have zero (z) (h : c z = 0) : E z = 0 := by simp [E, F, G, h]
  have iE : IntegrableZ E gridZ :=
    compact_from hc ((LiftsOn.const _).max (iF.lifts.sub iG.lifts)) zero
  have pE (z) (i : CartInt z) : Price r (E z) := by
    by_cases n : c z = 0
    · rw [zero z n]; exact Price.zero
    have pm : 0 < m := mon_pos _
    have pa := (k z i n).2.norm
    have pb : Price r (m⁻¹ * (d z).abs^2) := by unfold m; zprice [pa]
    apply pb.of_le (le_max_left ..)
    apply max_le (mul_nonneg (inv_nonneg.mpr pm.le) (sq_nonneg _))
    unfold F G
    rw [KC.abs_mul, ← KC.sq_abs]
    exact young _ _ _ pm (KC.abs_nonneg _) (KC.abs_nonneg _)

  have u := price_gridZ iE.lifts pE (fun z i n => (k z i (mt (zero z) n)).1)
  rw [grid_dim, min_eq_left (neg_nonpos.mpr hR)] at u
  norm_num at u
  have v : Price (r-2*R) (integralZ gridZ G) := by
    unfold G m
    rw [integralZ_const_mul]
    unfold heat at e
    zprice [e]
  have s : Price (r-2*R) (integralZ gridZ (fun z => E z + G z)) := by
    rw [integralZ_add]
    zprice [u, v]
  have a := (norm_integralZ_le_integralZ_norm (hc.mul_right ld)).trans
    (integralZ_mono iF (iE.add iG) fun _ _ => sub_le_iff_le_add.mp (le_max_right ..))
  exact price_norm_iff.mp (s.of_le (KC.abs_nonneg _) a)

end

section
variable [IntegrationTheory] [GenericTheory] [ArcTheory] [ElemTheory]
         [PlaneTheory] [FourierTheory]
         (hp : p.Valid w) (b : Balanced w P R l)
include hp b

theorem crude_basis (j : Voice) (i : IntK j.level) (h : Price (-P) j.level) (X : K4) :
    Price (-R) (p.basis (l.note j) X) := by
  let n := l.note j
  have a : Width P ((R-P)/2) n.q :=
    ⟨b.nonneg, by rw [show -P-2*((R-P)/2) = -R by ring]; exact b.scale⟩
  let x := (X 2 - n.pitch*p.ξ (X 3))/p.ρ (X 3)
  let v := p.phase n.lab n.spin X
  change Price _ ((Hermite.scaled n.q j.level x / amp p (X 3)) • KC.phase v)
  zprice [a.crude i h x, hp.amp_unit (X 3), Price.phase v, b.radial, nonnegR b]

variable [TransferTheory] [FilterTheory]

theorem Battery.price (hf : Battery P R l r f) : Price (r-2*R) f := by
  obtain ⟨_, _, j, a⟩ := rebase (σ := 0) b.toFitsWindow Price.zero
  have u := hf.win.syn j.symm
  have c := a.record hp u
  have e := (energy_parseval hp a.charge u.toProfile 0).mp hf.energy
  rw [← a.invert hp u]
  intro X
  exact grid_pair c.integrable (track_lifts hp a.charge 0 .id (fun _ i => i) (.const X))
    e (nonnegR b) (fun z i n => by
      obtain ⟨m, k⟩ := grid_mem.mp i
      obtain ⟨_, h, r⟩ := c.support m k n
      exact ⟨⟨h.mono (neg_le_neg b.radial), r⟩, crude_basis hp b _ m h X⟩)

theorem BatteryM.price {u} (h : BatteryM P R l r u) : Price (r-2*R) u :=
  fun X i j => (h.entry i j).price hp b X

end

/-! ## Multiplier lemma

At a balanced label, any multiplier on the spectrum of controlled
price costs the same on energy, exactly.
-/

section
variable {c d : K × K → KC} {v : ℝ}

theorem Record.mul_left (hc : Record P R c) (hd : LiftsOn d gridZ.set) :
    Record P R (fun z => d z * c z) :=
  ⟨hd.mul hc.lifts, fun i j n => hc.support i j (right_ne_zero_of_mul n)⟩

variable [IntegrationTheory] [GenericTheory]

theorem heat_mul (hc : Record P R c) (hd : LiftsOn d gridZ.set)
    (e : Price (2*r) (heat c))
    (h : ∀ z, CartInt z → c z ≠ 0 → Price v (d z)) :
    Price (2*(r+v)) (heat (fun z => d z * c z)) := by
  have a := integrable_square (hc.mul_left hd).integrable
  have t := under_integral a (integrable_square hc.integrable)
    (fun z i => Under.normSq (h z i))
  rw [mul_add, add_comm]
  exact t.price (integralZ_nonneg a (fun _ _ => KC.normSq_nonneg _)) e

end

section
variable [IntegrationTheory] [GenericTheory] [ArcTheory] [ElemTheory]
         [PlaneTheory] [FourierTheory] [TransferTheory] [FilterTheory]
         (hp : p.Valid w) (b : Balanced w P R l)
include hp b

theorem multiplier (hf : Battery P R l r f) {σ} (spin : σ = (1:K) ∨ σ = -1)
    {m : Voice → KC} (lm : Lifts m)
    {v : ℝ} (cost : ∀ i : Voice, i.Valid l → i.spin = σ →
      p.coeff (l.note i) f ≠ 0 → Price v (m i)) :
    ∃ u, Battery P R l (r+v) u ∧
      ∀ i : Voice, i.Valid l → i.spin = σ →
        p.coeff (l.note i) u = m i * p.coeff (l.note i) f := by
  obtain ⟨x, _, j, a⟩ := rebase b.toFitsWindow
    ((spin_unit spin).mono (neg_nonpos.mpr (nonnegR b)))
  have u := hf.win.syn j.symm
  have c := a.record hp u
  have e := (energy_parseval hp a.charge u.toProfile σ).mp hf.energy
  have ld : LiftsOn (fun z : K × K => m (σ, z.1, x+z.2)) gridZ.set :=
    ((LiftsOn.const _).pair (.pair (.fst .id) (.add (.const _) (.snd .id)))).post lm
  have t := c.mul_left ld
  have g := chorus_window hp a t
  refine ⟨_, ⟨g.syn j, (energy_parseval hp a.charge g.toProfile σ).mpr ?_⟩, ?_⟩
  · have d := heat_mul c ld e (fun z i n => by
      obtain ⟨h, k⟩ := grid_mem.mp i
      have b := (c.support h k n).1
      exact cost _ ⟨spin, h, b, show IntK (x+z.2-l.2) from
        (show (x-l.2)+z.2 = x+z.2-l.2 by kring) ▸ j.2.add k⟩ rfl n)
    unfold heat
    refine Eq.mp (congrArg (Price _) (integralZ_congr fun z i =>
      congrArg KC.normSq (chorus_score hp a.charge σ t i).symm)) d
  · rintro ⟨s, h, k⟩ hi e
    change s = σ at e
    subst s
    obtain ⟨k, rfl⟩ : ∃ k', k = x+k' := ⟨_, (add_sub_cancel ..).symm⟩
    exact chorus_score hp a.charge σ t (z := (h, k)) (grid_mem.mpr
      ⟨hi.int, (show x+k-l.2-(x-l.2) = k by kring) ▸ hi.twist.sub j.2⟩)

end

/-! ### The clipped inverse -/

def anti (t : ℝ) (x : K) := -(x / max (mon t ^ 2) (x^2))

theorem anti_large {t : ℝ} {x : K} (h : mon t ≤ |x|) :
    anti t x = -x⁻¹ ∧ x * anti t x + 1 = 0 := by
  have n := abs_pos.mp ((mon_pos _).trans_le h)
  have g := pow_le_pow_left₀ (mon_pos t).le h 2
  rw [sq_abs] at g
  unfold anti
  rw [max_eq_right g]
  exact ⟨by kring [n], by kring [n]⟩

theorem anti_small {t : ℝ} {x : K} (h : ¬ mon t ≤ |x|) : Price t x :=
  (Price.mon t).of_abs_le ((lt_of_not_ge h).le.trans (le_abs_self _))

theorem anti_price (t : ℝ) (x : K) : Price (-t) (anti t x) := by
  unfold anti
  have c := mon_pos t
  refine (show Price (-t) (mon t)⁻¹ by zprice []).of_abs_le ?_
  rw [abs_neg, abs_div, abs_of_pos (inv_pos.mpr c)]
  have g : 0 < max (mon t ^ 2) (x^2) := (pow_pos c 2).trans_le (le_max_left ..)
  rw [abs_of_pos g, ← one_div, div_le_div_iff₀ g c, one_mul]
  rcases le_total |x| (mon t) with h | h
  · exact le_max_of_le_left (by rw [sq]; exact mul_le_mul_of_nonneg_right h c.le)
  · refine le_max_of_le_right ?_
    rw [← sq_abs, sq]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

theorem Λ_voice (p : Plane) (l : Label) (i : Voice) :
    p.Λ (l.note i) = i.key + (p.c * (l.b^2/l.q) + i.spin*p.Ω +
      |l.q|/l.q * p.Φ * (i.level+1/2)) := by
  change i.key - -(p.c*l.b^2/l.q + i.spin*p.Ω +
      |l.q|/l.q * p.Φ * (i.level+1/2)) = _
  kring

theorem gap_voice (p : Plane) (l : Label) (i : Voice) :
    gap p (l.note i) = 2*l.q*p.Λ (l.note i) := rfl

theorem anti_lifts (p : Plane) (l : Label) (t : ℝ) :
    Lifts (fun i => (anti t (gap p (l.note i)) : KC)) := by
  have h : Lifts (fun i => gap p (l.note i)) := by
    simp_rw [gap_voice, Λ_voice]
    have i : Lifts (id : Voice → Voice) := .id
    exact (LiftsOn.const _).mul (i.snd.snd.add (((LiftsOn.const _).add
      (i.fst.mul (.const _))).add ((LiftsOn.const _).mul (i.snd.fst.add (.const _)))))
  exact (h.div ((LiftsOn.const _).max (h.pow 2)) (fun _ _ =>
    ((pow_pos (mon_pos t) 2).trans_le (le_max_left ..)).ne')).neg.ofK

abbrev Sign (σ : K) := σ = 1 ∨ σ = -1

variable {σ : K} {g : ℝ}

section
variable [IntegrationTheory] [GenericTheory] [ArcTheory] [ElemTheory]
         [PlaneTheory] [FourierTheory] [TransferTheory] [FilterTheory]
         (hp : p.Valid w) (b : Balanced w P R l)

include hp in
theorem thin_voice (fit : FitsWindow w P R l)
    (spin : Sign σ) (hf : Profile l f) :
    Window P R l f ↔
      ∀ i : Voice, i.Valid l → i.spin = σ → p.coeff (l.note i) f ≠ 0 →
        Price (-P) i.level ∧ Price (-R) i.key := by
  have a := (spin_unit spin).mono (neg_nonpos.mpr (fit.nonneg.trans fit.radial))
  rw [thin_iff hp fit a hf]
  exact ⟨fun s i h e => by subst σ; exact s _ _ h.int h.nonneg h.twist,
    fun s m k i n j => s (σ, m, k) ⟨spin, i, n, j⟩ rfl⟩

variable [WF.StripTheory]
include hp b

/-- Cancel all but a low residue. The cost is expressed using
the *effective* bound on the clipped inverse, which can be
better than the nominal threshold if there is a gap. -/

theorem cancel_clip (hf : Battery P R l r f) (spin : Sign σ)
    (t : ℝ)
    (cost : ∀ i : Voice, i.Valid l → i.spin = σ → p.coeff (l.note i) f ≠ 0 →
      Price (R-g) (anti t (gap p (l.note i)))) :
    ∃ u, Battery P R l (r+R-g) u ∧
      (∀ i : Voice, i.Valid l → i.spin = σ → p.coeff (l.note i) f = 0 →
        p.coeff (l.note i) u = 0) ∧
      (∀ i : Voice, i.Valid l → i.spin = σ →
        p.coeff (l.note i) (p.osc l σ u + f) ≠ 0 →
        p.coeff (l.note i) f ≠ 0 ∧ Price (t+R) (p.Λ (l.note i))) := by
  obtain ⟨u, a, h⟩ := multiplier hp b hf spin (anti_lifts p l t)
    (fun i v e n => (cost i v e n).ofK)
  rw [← add_sub_assoc] at a
  refine ⟨u, a, fun i v e d => by rw [h i v e, d, mul_zero], ?_⟩
  intro i v e n
  have D : p.coeff (l.note i) (p.osc l σ u) =
      gap p (l.note i) • p.coeff (l.note i) u := by
    subst σ
    exact diagonal_key hp b.charge a.win.toProfile _ v.int v.twist
  rw [coeff_add, D, h i v e] at n
  refine ⟨fun d => n (by rw [d]; kring), ?_⟩
  have c := anti_small (t := t) (x := gap p (l.note i)) (fun d =>
    n (by kring +merge [(anti_large d).2]))
  rw [gap_voice] at c
  zprice [b.scale, c]

theorem cancel_all (hf : Battery P R l r f) (spin : Sign σ)
    (nonres : ∀ i : Voice, i.Valid l → i.spin = σ →
      p.coeff (l.note i) f ≠ 0 → Price (-P) i.level → Low g (p.Λ (l.note i))) :
    ∃ u, Battery P R l (r+R-g) u ∧ p.osc l σ u + f = 0 ∧
      ∀ i : Voice, i.Valid l → i.spin = σ → p.coeff (l.note i) f = 0 →
        p.coeff (l.note i) u = 0 := by
  have thin := (thin_voice hp b.toFitsWindow spin hf.win.toProfile).mp hf.win
  have low i v e n := nonres i v e n (thin i v e n).1
  let t := g-R+1
  obtain ⟨u, a, z, h⟩ := cancel_clip hp b hf spin (g := g) t (fun i v e n => by
    have c : Low (g-R) (gap p (l.note i)) := by
      rw [gap_voice]
      zprice [b.scale, low i v e n]
    have d : mon t ≤ |gap p (l.note i)| := by
      by_contra ne
      exact c ((anti_small ne).high (by unfold t; linarith))
    rw [(anti_large d).1]
    zprice [c])
  refine ⟨u, a, ?_, z⟩
  apply by_coeff hp b.charge σ ((hp.profile_osc _ a.win.toProfile).add hf.win.toProfile)
    Profile.zero
  intro m k i c j
  rw [coeff_zero]
  by_contra n
  have v : Voice.Valid l (σ, m, k) := ⟨spin, i, c, j⟩
  have d := h _ v rfl n
  exact low _ v rfl d.1 (d.2.high (by unfold t; linarith))

end

section
variable [PlaneTheory] (hp : p.Valid w)
include hp

theorem Λ_offset (fit : FitsWindow w P R l) (i : Voice) (spin : Sign i.spin)
    (lev : Price (-P) i.level) :
    Price (-P) (p.Λ (l.note i) - i.key) := by
  rw [Λ_voice, add_sub_cancel_left]
  zprice [fit.nonneg, fit.charge, fit.offset, hp.bounds.Φ.price,
    hp.bounds.c.price, hp.bounds.Ω.price, spin_unit spin, lev]

variable [IntegrationTheory] [GenericTheory] [ArcTheory] [ElemTheory]
         [FourierTheory] [TransferTheory] [FilterTheory] [WF.StripTheory]
         (b : Balanced w P R l)
include b

theorem cancel_high (hf : Battery P R l r f) (spin : Sign σ)
    {S : ℝ} (fit : FitsWindow w S S l)
    (hg : 0 ≤ g) (low : ∀ i : Voice, i.Valid l → Price (-P) i.level →
      Price g (p.Λ (l.note i)) → Price (-S) i.level) :
    ∃ u, Battery P R l (r+R-g) u ∧ Wide S l (p.osc l σ u + f) := by
  obtain ⟨u, a, _, h⟩ := cancel_clip hp b hf spin (g := g) (g-R)
    (fun _ _ _ _ => by simpa only [neg_sub] using anti_price (g-R) _)
  have v := (hp.profile_osc σ a.win.toProfile).add hf.win.toProfile
  refine ⟨u, a, (thin_voice hp fit spin v).mpr fun i hi e n => ?_⟩
  obtain ⟨c, t⟩ := h i hi e n
  rw [sub_add_cancel] at t
  have thin := (thin_voice hp b.toFitsWindow spin hf.win.toProfile).mp hf.win

  have k := low i hi (thin i hi e c).1 t
  exact ⟨k, by zprice [Λ_offset hp fit i hi.spin k, t, hg, fit.nonneg]⟩

end

theorem sign_one : Sign (1 : K) := Or.inl rfl
theorem sign_neg (h : Sign σ) : Sign (-σ) := by
  rcases h with rfl|rfl
  · exact Or.inr rfl
  · rw [neg_neg]; exact sign_one

section
variable [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory] [PlaneTheory]
         (hp : p.Valid w)
include hp

section
variable [IntegrationTheory] [GenericTheory] [FourierTheory] [WF.StripTheory]

theorem tone_window (fit : FitsWindow w P R l) (hf : Window P R l f) (spin : Sign σ) :
    Window P R l (p.toneDen σ f) := by
  let a := reachGrade hp fit.charge fit.geometry fit.nonneg 0 0
  have h : a.ok 0 (fun _ => f) :=
    ⟨hf.toProfile, (sector_base hp fit hf.toProfile).mp hf⟩
  refine Window.matrix fun i j => ?_
  have c := a.toneDen hp (a.ordinary (spin_unit spin)) h i j
  exact (sector_base hp fit (Reach.profile c)).mpr (Reach.sector c)

end

variable [ProfileTheory] [Cal.ZoomTheory] [EE.Theory] [EnergyTheory]
         (b : Balanced w P R l)
include b

/-- Put the two cancellations back through light elimination.
We can treat either polarization as first. -/
theorem duet (spin : Sign σ) (hg : 0 ≤ g)
    {F} (hf : BatteryM P R l r F) (hs : SymF F)
    {u v} (hu : Battery P R l (r+R-g) u) (hv : Battery P R l (r+R-g) v) :
    ∃ U, BatteryM P R l (r+R-g) U ∧ Light U ∧ p.component σ U = u ∧

        keepOff 1 (p.rest.L U + F) =
          p.toneDen σ (p.osc l σ u + p.forcing l σ F) +
          p.toneDen (-σ) (p.osc l (-σ) v + p.forcing l (-σ) F) := by
  have a := hp.wiring b.charge
  have f := (hf.aux b hp).mono (show r+R-g ≤ r+2*R by linarith [nonnegR b])
  have x := hu.extend b hp (spin_unit spin)
  have y := hv.extend b hp (spin_unit (sign_neg spin))
  rcases spin with c|c
  · subst σ
    exact ⟨trial p l F u v, (f.add x).add y, trial_light ..,
      (a.toRadiance.component_trial ..).1,
      a.trial_eq hf.win.toProfile hs hu.win.toProfile hv.win.toProfile⟩
  · subst σ
    rw [neg_neg] at y ⊢
    exact ⟨trial p l F v u, (f.add y).add x, trial_light ..,
      (a.toRadiance.component_trial ..).2,
      (a.trial_eq hf.win.toProfile hs hv.win.toProfile hu.win.toProfile).trans
        (add_comm ..)⟩

variable [IntegrationTheory] [GenericTheory] [FourierTheory] [WF.StripTheory]
         {F : MF}

theorem modulo_low (hf : BatteryM P R l r F) (hs : SymF F)
    {S : ℝ} (fit : FitsWindow w S S l) (hg : 0 ≤ g)
    (low : ∀ i : Voice, i.Valid l → Price (-P) i.level →
      Price g (p.Λ (l.note i)) → Price (-S) i.level) :
    ∃ U, Window P R l U ∧ Light U ∧ Energies (r+R-g) U ∧
      Wide S l (keepOff 1 (p.rest.L U + F)) := by
  have c {σ} (s : Sign σ) :=
    cancel_high hp b (hf.forcing b hp (spin_unit s)) s fit hg low
  obtain ⟨_, a, x⟩ := c sign_one
  obtain ⟨_, d, y⟩ := c (sign_neg sign_one)
  obtain ⟨U, h, k, _, e⟩ := duet hp b sign_one hg hf hs a d
  refine ⟨U, h.win, k, h.energy, ?_⟩
  rw [e]
  exact (tone_window hp fit x sign_one).add (tone_window hp fit y (sign_neg sign_one))

end

/-! ## Gapped solve -/

/-- Criterion: solve the forced problem (zero observation)
and find the column (one observation, no forcing). The solves
clean each other, so these are the canonical answers. -/
structure Test (p : Plane) (P R : ℝ) (l : Label) (Y : MF) (g : ℝ) : Prop where
  slot : Window P R l Y
  light : Light Y
  force {r F} : BatteryM P R l r F → SymF F →
    ∃ U s, BatteryM P R l (r+R-g) U ∧ Price r s ∧ p.rest.Solution l Y F 0 U s
  column : Y ≠ 0 →
    ∃ U s, BatteryM P R l 0 U ∧ Price (-(2*R)) s ∧ p.rest.Solution l Y 0 1 U s

namespace Test
variable {Y F : MF} (test : Test p P R l Y g)
include test

theorem clean {r a U s} (hf : Profile l F) (hu : BatteryM P R l r U)
    (sol : p.rest.Solution l Y F a U s) :
    p.rest.Clean l Y F a U s :=
  let ⟨_, _, _, _, c⟩ := test.force hu sol.light.1
  ⟨sol, test.slot.toProfile, hf, _, _, c⟩

variable [ProfileTheory] [PlaneTheory] (hp : p.Valid w)
include hp

theorem first (hf : BatteryM P R l r F) (hs : SymF F) :
    let x := p.rest.answer Y F 0
    BatteryM P R l (r+R-g) x.1 ∧ Price r x.2 ∧ p.rest.Clean l Y F 0 x.1 x.2 := by
  obtain ⟨_, _, u, s, h⟩ := test.force hf hs
  have c := test.clean hf.win.toProfile u h
  rw [hp.geometry.valid.field.answer_of_clean c]
  exact ⟨u, s, c⟩

variable [EnergyTheory] {a : KC} (b : Balanced w P R l) (hg : 0 ≤ g)
include b hg

theorem full (hf : BatteryM P R l r F) (hs : SymF F)
    (slot : Y = 0 → a = 0) (ha : Price r a) :
    let x := p.rest.answer Y F a
    BatteryM P R l (r-g) x.1 ∧ Price (r-2*R) x.2 ∧ p.rest.Clean l Y F a x.1 x.2 := by
  obtain ⟨u, s, c⟩ := test.first hp hf hs
  have n := nonnegR b
  have v := u.mono (show r-g ≤ r+R-g by linarith)
  have t := s.mono (show r-2*R ≤ r by linarith)
  by_cases z : Y = 0
  · rw [slot z]
    exact ⟨v, t, c⟩
  obtain ⟨_, _, w, e, h⟩ := test.column z
  have l := hp.geometry.valid.field
  have d := l.clean_add c (l.clean_smul (test.clean Profile.zero w h) a)
  rw [smul_zero, add_zero, mul_one, zero_add] at d
  rw [l.answer_of_clean d]
  exact ⟨v.add ((w.scale ha).mono (by linarith)), t.add (ha.mul e), d⟩

variable [IntegrationTheory] [GenericTheory]

theorem solves (hf : Window P R l F) (hs : SymF F) (slot : Y = 0 → a = 0) :
    let x := p.rest.answer Y F a
    Window P R l x.1 ∧ p.rest.Clean l Y F a x.1 x.2 := by
  obtain ⟨r, t⟩ := hf.toProfile.exists_price
  obtain ⟨s, u⟩ := exists_price a
  have h := b.power.of_priceM hf (t.mono (min_le_left r s))

  obtain ⟨c, _, d⟩ := test.full hp b hg ⟨hf, h⟩ hs slot (u.mono (min_le_right ..))
  exact ⟨c.win, d⟩

variable [ArcTheory] [ElemTheory] [FourierTheory] [TransferTheory] [FilterTheory]

theorem gapped : Gapped p P R l Y g where
  gain hf hs _ e := (test.first hp ⟨hf, e⟩ hs).1.energy
  second hf hs _ e := (test.first hp ⟨hf, e⟩ hs).2.1
  pass := {
    slot := test.slot
    slot_light := test.light
    solves := fun _ _ h s t => (test.solves hp b hg h s t).2
    maps := fun _ _ h s t => (test.solves hp b hg h s t).1
    price := fun _ _ _ h s t e a => by
      obtain ⟨v, z, _⟩ := test.full hp b hg ⟨h, b.power.of_priceM h e⟩ s t a
      have n := nonnegR b
      exact ⟨(v.price hp b).mono (by linarith), z.mono (by linarith)⟩
    }

end Test

variable [ArcTheory] [TransferTheory] [FilterTheory] [ElemTheory] [PlaneTheory]
         [IntegrationTheory] [GenericTheory] [FourierTheory]
variable (hp : p.Valid w) (b : Balanced w P R l)
include hp b

theorem member_basis {i : Voice} (hi : i.Valid l) (h : Member P R (l.note i)) :
    Battery P R l 0 (p.basis (l.note i)) := by
  have fit : FitsWindow w P R (l.note i).lab := {
    geometry := b.geometry
    nonneg := b.nonneg
    radial := b.radial
    charge := b.charge
    offset := b.offset }
  obtain ⟨_, a⟩ := rail_of_fit fit h.key
    ((spin_unit h.valid.spin).mono (neg_nonpos.mpr (nonnegR b)))
  exact ⟨(basis_window hp (n := l.note i) a hi.int h.level).syn (syn_key l _ hi.twist),
    basis_energy hp b.charge hi.int hi.nonneg⟩

variable [ProfileTheory] [Cal.ZoomTheory] [EE.Theory] [EnergyTheory] [WF.StripTheory]

theorem vacant (hg : 0 ≤ g)
    (gap : ∀ i : Voice, i.Valid l → Price (-P) i.level → Low g (p.Λ (l.note i))) :
    Gapped p P R l 0 g := by
  refine Test.gapped ⟨Window.zero, ?_, ?_, fun n => (n rfl).elim⟩ hp b hg
  · exact Pinned.zero
  intro r F hf hs
  have k {σ} (s : Sign σ) :=
    cancel_all hp b (hf.forcing b hp (spin_unit s)) s (fun i h _ _ => gap i h)
  obtain ⟨_, a, x, _⟩ := k sign_one
  obtain ⟨_, d, y, _⟩ := k (sign_neg sign_one)

  obtain ⟨U, h, k, _, e⟩ := duet hp b sign_one hg hf hs a d
  rw [x, y, tone_zero, tone_zero, add_zero] at e
  exact ⟨U, 0, h, Price.zero, h.win.toProfile, k, by rw [e, smul_zero],
    listen_zero_left _, fun _ => rfl⟩

section
variable {i : Voice} (hi : i.Valid l) (h : Member P R (l.note i))
include hi h

theorem members : Members p P R l (l.note i) := by
  have c := member_basis hp b hi h
  have s := spin_unit hi.spin
  have x : BatteryM P R l 0 (p.wave (l.note i)) := c.extend b hp s
  have y : BatteryM P R l 0 (p.dual (l.note i)) := by rw [dual_eq]; exact c.tone b hp s
  refine ⟨x.win, x.energy, y.win, y.energy, fun e => ?_⟩
  have z := (wave_analysis hp b.charge h.valid).obs
  rw [e, listen_zero_left] at z
  exact zero_ne_one z

theorem retained (hg : 0 ≤ g) (gapOff : GapOff p P l i g) :
    Gapped p P R l (p.dual (l.note i)) g := by
  let n := l.note i
  have m := members hp b hi h
  have w := wave_analysis hp b.charge h.valid
  refine Test.gapped ⟨m.dual, w.dual_light, ?_, ?_⟩ hp b hg
  · intro r F hf hs
    -- First polarization: silence the forced coefficient before
    -- cancellation, so the response has zero observation.
    have k := hf.forcing b hp (spin_unit hi.spin)
    let s := p.coeff n (p.forcing l i.spin F)
    have ps : Price r s :=
      price_coeff hp b.charge hi.int hi.nonneg (dry k.win.toProfile) k.energy
    have a := (member_basis hp b hi h).scale ps.neg
    rw [zero_add] at a
    have a0 : p.coeff n (p.forcing l i.spin F + -s • p.basis n) = 0 := by
      rw [coeff_add, coeff_scale, basis_self hp b.charge hi.int hi.nonneg,
        mul_one, add_neg_cancel]
    obtain ⟨u, c, x, z⟩ := cancel_all hp b (k.add a) hi.spin
      (fun j hj _ ne => gapOff j hj (fun e => ne (by subst j; exact a0)))
    rw [← add_assoc, neg_smul, ← sub_eq_add_neg, sub_eq_zero] at x
    -- Second polarization: full cancellation.
    have rspin := sign_neg hi.spin
    obtain ⟨v, d, y, _⟩ := cancel_all hp b
      (hf.forcing b hp (spin_unit rspin)) rspin (fun j hj e _ => gapOff j hj (by
        rintro rfl
        rcases hi.spin with h | h <;> rw [h] at e <;> norm_num at e))

    obtain ⟨U, A, L, cu, e⟩ := duet hp b hi.spin hg hf hs c d
    refine ⟨U, s, A, ps, A.win.toProfile, L, ?_, ?_, fun r => (m.ne r).elim⟩
    · rw [e, x, y, tone_zero, add_zero, tone_smul, dual_eq]
      rfl
    · rw [observe, show (l.note i).spin = i.spin from rfl, cu]
      exact z i hi rfl a0
  · intro ne
    have o := (Λ_offset hp b.toFitsWindow i hi.spin h.level).mono (neg_le_neg b.radial)
    have k : Price (-R) i.key := h.key
    have pl : Price (-R) (p.Λ n) := by unfold n; zprice [o, k]
    have pg : Price (-(2*R)) (gap p n) := by
      unfold gap
      zprice [pl, show ExactPrice (-R) n.q from b.scale]
    refine ⟨_, _, ⟨m.wave, m.wave_energy⟩, pg.ofK, m.wave.toProfile, w.wave_light, ?_, w.obs,
      fun r => (ne r).elim⟩
    rw [add_zero, w.density]
    ext X a b : 2
    change gap p n • p.dual (l.note i) X a b =
      (gap p n : KC) • p.dual (l.note i) X a b
    kring

end

theorem in_balance : InBalance p w P R l where
  deriv := b.power.deriv
  of_price := b.power.of_price
  price h _ e := Battery.price hp b ⟨h, e⟩
  member := members hp b
  vacant := vacant hp b
  retained i h _ := retained hp b i h
  modulo_low _ fit _ hg low _ hf hs _ e := modulo_low hp b ⟨hf, e⟩ hs fit hg low

end

section
open ZoomCalc
open scoped ComplexConjugate

variable [Zoom]

/-! ## Varying the label -/

/-- Equation for a solution of a retained problem. -/
structure Triad (p : Plane) (n : Note) (F : MF) (a : KC) (U : MF) (s : KC) : Prop where
  sum : U = trial p n.lab F (p.component 1 U) (p.component (-1) U)
  obs : p.coeff n (p.component n.spin U) = a
  key {σ} (sign : Sign σ) (h k : K) (i : IntK h) (j : IntK (k-n.key)) :
    let m : Note := (n.1, σ, h, k)
    gap p m • p.coeff m (p.component σ U) + p.coeff m (p.forcing n.lab σ F) =
    if m = n then s else 0

variable {p : Plane} {w R g : ℝ}

section
variable [ArcTheory] [TransferTheory] [FilterTheory] [ElemTheory] [PlaneTheory]
         [IntegrationTheory] [GenericTheory] [FourierTheory]
         [ProfileTheory] [Cal.ZoomTheory] [EE.Theory] [WF.StripTheory]

theorem triad (hp : p.Valid w) {n : Note} (q : n.q ≠ 0) (v : n.Valid)
    {F} (hf : Profile n.lab F) (hs : SymF F)
    {a U s} (sol : p.rest.Solution n.lab (p.dual n) F a U s) :
    Triad p n F a U s := by
  let r (σ) := if σ = n.spin then s • p.basis n else 0

  have e : keepOff 1 (p.rest.L U + F) = p.toneDen 1 (r 1) + p.toneDen (-1) (r (-1)) := by
    have ne : (1 : K) ≠ -1 := by norm_num
    rw [sol.eqn, dual_eq]
    have ss : Sign n.spin := v.spin
    rcases ss with h|h <;>
      simp [r, h, ne, Ne.symm ne, tone_zero, tone_smul]
  obtain ⟨x, y, z⟩ := (hp.wiring q).laws.recover hf hs sol.profile sol.light e
  refine ⟨x, (observe p n U).symm.trans sol.obs, ?_⟩
  intro σ sign h k i j
  have t : p.osc n.lab σ (p.component σ U) + p.forcing n.lab σ F = r σ := by
    rcases sign with rfl|rfl
    · exact y
    · exact z
  have d := diagonal_key hp q (hp.profile_component σ sol.profile) σ i j
  rw [show n.lab.1 = n.1 from rfl] at d
  dsimp only
  rw [← d, ← coeff_add, t]
  by_cases b : σ = n.spin
  · subst σ
    have eq : ((n.1, n.spin, h, k) : Note) = n ↔ h = n.level ∧ k = n.key :=
      ⟨fun a => ⟨congrArg Note.level a, congrArg Note.key a⟩, by rintro ⟨rfl, rfl⟩; rfl⟩
    simp only [r, ↓reduceIte, coeff_scale, basis_coeff hp q v.int v.nonneg i j, eq]
    split <;> simp
  · have ne : ((n.1, σ, h, k) : Note) ≠ n := fun c => b (congrArg Note.spin c)
    rw [ite_eq_right ne, show r σ = 0 from ite_eq_right b, coeff_zero]

end

/-- A narrow analytic family with a gap. -/
structure Ribbon (p : Plane) (w R g : ℝ) (n : K → Note) : Prop where
  valid : p.Valid w
  nonneg : 0 ≤ g
  arc : Arc n
  bal {z} : z ∈ delta → Balanced w 0 R (n z).lab
  member {z} : z ∈ delta → Member 0 R (n z)
  level {z} : z ∈ delta → (n z).level = 0
  spin {z} : z ∈ delta → (n z).spin = (n 0).spin
  near {z} : z ∈ delta → Price g (p.Λ (n z))
  off {z} : z ∈ delta → GapOff p 0 (n z).lab (n z).2 g

namespace Ribbon

variable {n : K → Note} (b : Ribbon p w R g n)
include b

theorem sign {z} (h : z ∈ delta) : Sign (n z).spin := (b.member h).valid.spin

theorem q {z} (h : z ∈ delta) : ExactPrice (-R) (n z).q := (b.bal h).scale

theorem key [PlaneTheory] {z} (h : z ∈ delta) : Price 0 (n z).key := by
  have a : Price (-0) (p.Λ (n z) - (n z).key) :=
    Λ_offset b.valid (b.bal h).toFitsWindow (n z).2 (b.sign h) (b.member h).level
  zprice [a, b.near h, b.nonneg]

variable [ArcTheory]

theorem lead : Lead (fun z => (n z).lab) :=
  ⟨b.arc.fst.pair b.arc.snd.snd.snd,
    b.arc.fst.snd.inv (fun _ h => (b.q h).price) (b.q zero_mem_delta).low⟩

def dir (n : Note) := |n.q| / n.q

theorem dir_eq {z} (h : z ∈ delta) : dir (n z) = dir (n 0) := by
  let x := (n z).q
  let y := (n 0).q
  have t : |x-y| < |y| := (b.arc.fst.snd.high_sub (fun _ h => (b.q h).price)
    h zero_mem_delta).abs_lt (b.q zero_mem_delta).low
  change |x|/x = |y|/y
  rcases lt_or_gt_of_ne (show y ≠ 0 from (b.q zero_mem_delta).ne_zero) with a|a
  · rw [abs_of_neg a] at t ⊢
    have c : x < 0 := by linarith [(abs_lt.mp t).2]
    rw [abs_of_neg c]
    kring [a.ne, c.ne]
  · rw [abs_of_pos a] at t ⊢
    have c : 0 < x := by linarith [(abs_lt.mp t).1]
    rw [abs_of_pos c]
    kring [a.ne', c.ne']

theorem abs_arc : Arc (fun z => |(n z).q|) :=
  ((Arc.const (dir (n 0))).mul b.arc.fst.snd).congr fun z h => by
    dsimp only
    rw [← b.dir_eq h]
    change (|(n z).q|/(n z).q)*(n z).q = _
    kring [(b.q h).ne_zero]

theorem eigen_arc : Arc (fun z => p.Λ (n z)) := by
  simp only [Plane.Λ, Plane.baseKey, Reed.B, Reed.q, Reed.spin, Reed.level, Note.flat,
    div_eq_mul_inv]
  exact b.arc.snd.snd.snd.sub ((((((Arc.const _).mul (b.arc.fst.fst.pow _)).mul b.lead.inv).add
    (b.arc.snd.fst.mul (.const _))).add (((b.abs_arc.mul b.lead.inv).mul (.const _)).mul
      (b.arc.snd.snd.fst.add (.const _)))).neg)

theorem gap_arc : Arc (fun z => gap p (n z)) :=
  ((Arc.const _).mul b.arc.fst.snd).mul b.eigen_arc

/-- Scan by oscillator level and relative key; `k` is the difference,
not the absolute key. -/
def scan (n : K → Note) (σ h k z : K) := voice (n z).lab σ h k

variable {σ h k : K}

omit [ArcTheory] in
theorem match_iff {z} (hz : z ∈ delta) :
    scan n σ h k z = n z ↔ σ = (n 0).spin ∧ h = 0 ∧ k = 0 := by
  rw [← b.spin hz, show (h = 0) = (h = (n z).level) by rw [b.level hz]]
  constructor
  · intro e
    have c : (n z).key+k = (n z).key := congrArg Note.key e
    exact ⟨congrArg Note.spin e, congrArg Note.level e, by kring [c]⟩
  · rintro ⟨rfl, rfl, rfl⟩
    unfold scan voice
    rw [add_zero]
    rfl

theorem scan_Λ {z} (hz : z ∈ delta) :
    p.Λ (scan n σ h k z) = p.Λ (n z) +
      (k + (σ-(n 0).spin)*p.Ω + dir (n 0)*p.Φ*h) := by
  rw [← b.spin hz, ← b.dir_eq hz]
  simp only [Plane.Λ, Plane.baseKey, Reed.B, Reed.q, Reed.spin, Reed.level, Note.flat]
  rw [b.level hz]
  simp only [scan, voice, Note.lab, Label.ell, Note.spin, Note.key, Note.level, Voice.spin,
    Voice.level, Voice.key, dir, Note.q]
  kring

omit [ArcTheory] in
theorem scan_low (s : Sign σ) (i : IntK h) (a : 0 ≤ h) (j : IntK k) (ph : Price 0 h)
    (ne : ¬(σ = (n 0).spin ∧ h = 0 ∧ k = 0)) {z} (hz : z ∈ delta) :
    Low g (p.Λ (scan n σ h k z)) :=
  b.off hz (scan n σ h k z).2
    ⟨s, i, a, show IntK ((n z).key+k-(n z).key) by simpa⟩
    (fun e => ne ((b.match_iff hz).mp (Prod.ext rfl e))) (by rw [neg_zero]; exact ph)

omit b in
theorem scan_inv_aux {x : K → K} (c : K) (a : Arc x)
    (pr : ∀ z ∈ delta, Price g (x z)) (lo : Low g (x 0+c)) :
    Arc (fun z => (x z+c)⁻¹) := by
  let t := x 0+c
  have unit : (x 0+c)*t⁻¹ = 1 := mul_inv_cancel₀ lo.ne_zero
  have pp z (h : z ∈ delta) : Price 0 ((x z+c)*t⁻¹) := by
    rw [show (x z+c)*t⁻¹ = 1+(x z-x 0)*t⁻¹ by kring [unit]]
    change Low g t at lo
    zprice [pr z h, pr 0 zero_mem_delta, lo]
  exact ((((a.add (.const c)).mul (.const _)).inv pp (by rw [unit]; zprice [])).mul
    (.const (x 0+c)⁻¹)).congr fun z _ => by
      dsimp only [t]
      kring [lo.ne_zero]

theorem scan_inv (low : Low g (p.Λ (scan n σ h k 0))) :
    Arc (fun z => (gap p (scan n σ h k z))⁻¹) := by
  rw [b.scan_Λ zero_mem_delta] at low
  exact (((Arc.const (2 : K)⁻¹).mul b.lead.inv).mul
    (scan_inv_aux _ b.eigen_arc (fun _ h => b.near h) low)).congr fun z hz => by
      dsimp only [gap]
      rw [b.scan_Λ hz, show (scan n σ h k z).q = (n z).lab.q from rfl]
      kring

theorem pitch_arc : Arc (fun z => (n z).lab.pitch) :=
  (b.arc.fst.fst.mul b.lead.inv).congr fun z _ => by
    dsimp only [Label.pitch]
    rw [div_eq_mul_inv]
    rfl

omit [ArcTheory] in
theorem pitch {z} (hz : z ∈ delta) : Price (R/2) (n z).lab.pitch := by
  unfold Label.pitch
  zprice [(b.bal hz).scale, (b.bal hz).offset]

theorem phase_arc (X : K4) : Arc (fun z => p.phase (n z).lab 0 X) := by
  simp only [Plane.phase, Plane.tune, div_eq_mul_inv]
  have y : Arc (fun z => (n z).lab.b * (n z).lab.q⁻¹) := b.lead.arc.fst.fst.mul b.lead.inv
  have c : Arc (fun z => p.site (-((n z).lab.b * (n z).lab.q⁻¹)) X 1) := by
    simp only [Plane.site, Plane.getFour, div_eq_mul_inv]
    exact ((Arc.const _).sub (y.neg.mul (.const _))).sub
      (((y.neg.pow 2).mul (.const 2⁻¹)).mul (.const _))
  have q := b.lead.arc.fst.snd
  exact (((q.mul c).add (.const _)).add (((q.mul (.const _)).mul (.const _)).mul
    (((Arc.const _).sub (y.mul (.const _))).pow _))).add
      (((b.lead.arc.snd.add (((Arc.const _).mul
        (b.lead.arc.fst.fst.pow 2)).mul b.lead.inv)).add (.const _)).mul (.const _))

variable [PlaneTheory]

omit [ArcTheory] in
theorem phase_small {X : K4} (c : Cabin R X) (x : Price (R/2) (X 2))
    {z} (hz : z ∈ delta) :
    Price 0 (p.phase (n z).lab 0 X) := by
  have v := b.valid.bounds
  let s := X 3
  have r : Price 0 (p.W s) := by
    have t : Price 0 s := c.s
    zprice [(v.W s).price, t, v.c.price]
  have a : Price 0 (p.θ s) := by
    have t : Price 0 s := c.s
    zprice [(v.θ s).price, t]
  unfold s at r a
  have k : Price 0 (n z).lab.ell := b.key hz
  simp only [Plane.phase, Plane.tune, Plane.site, Plane.getFour, zero_mul, add_zero]
  zprice [b.pitch hz, (b.bal hz).scale, c.y, c.u, x, nonnegR (b.bal hz),
    (v.ρ_unit (X 3)).exactPrice, (v.ρ.dif (X 3)).price, (v.ξ.dif (X 3)).price,
    b.valid.coefξ.price (X 3), a, r, k, v.c.price, (b.bal hz).offset]

variable [ElemTheory]

theorem scan_phase {X : K4} (c : Cabin R X) (x : Price (R/2) (X 2)) (σ k : K) :
    Arc (fun z => KC.phase (p.phase (shift (n z).lab k) σ X)) := by
  simp_rw [shift, phase_pitch p _ σ 0, add_sub_cancel_left, KC.phase_add]
  exact ((Lit.phase_arc (b.phase_arc X)
    (fun _ hz => b.phase_small c x hz)).mul (.const _)).mul (.const _)

omit [ArcTheory] b [PlaneTheory] in
theorem rooted {f : K → K} (a : Arc f)
    (q : ∀ z ∈ delta, ExactPrice w (f z)) : Arc (fun z => (f z).sqrt) :=
  a.sqrt (q 0 zero_mem_delta).low fun z hz =>
    (q z hz).price.sub (q 0 zero_mem_delta).price

omit [ArcTheory] [PlaneTheory] [ElemTheory] in
theorem width {z} (hz : z ∈ delta) : Width 0 (R/2) (n z).q :=
  ⟨le_rfl, by rw [show -0-2*(R/2) = -R by ring]; exact b.q hz⟩

variable [IntegrationTheory] [GenericTheory] [TransferTheory] [FilterTheory] [FourierTheory]

/-- At level cost zero the basis itself is analytic, even at
a large (fixed) relative key. -/
theorem scan_local (σ : K) (i : IntK h) (a : 0 ≤ h) (ph : Price 0 h) (k : K) :
    Local R (fun z => p.basis (scan n σ h k z)) := by
  intro X c
  let x z := (X 2-(n z).lab.pitch*p.ξ (X 3))/p.ρ (X 3)
  change Arc (fun z =>
    (Hermite.scaled (n z).q h (x z)/amp p (X 3)) •
      KC.phase (p.phase (shift (n z).lab k) σ X))
  have j := b.valid.coefξ.price (X 3)
  have r := (b.valid.bounds.ρ_unit (X 3)).exactPrice
  by_cases t : Price (R/2) (X 2)
  · have y : Arc x :=
      (((Arc.const _).sub (b.pitch_arc.mul (.const _))).mul
        (.const (p.ρ (X 3))⁻¹)).congr (fun _ _ => (div_eq_mul_inv ..).symm)
    have s : Arc (fun z => speed (n z).q) :=
      rooted b.abs_arc (fun _ hz => (b.q hz).abs)
    have e z hz := (b.width (z := z) hz).price
    have d : Step 0 (fun z => speed (n z).q * x z) :=
      ⟨s.mul y, fun _ hz => (s.mul y).high_sub
        (fun z h => by unfold x; zprice [t, j, r, e z h, b.pitch h]) hz zero_mem_delta⟩
    have u := hermite_laws.regular i a le_rfl (by rw [neg_zero]; exact ph)
    have g : Arc (fun z => Hermite.scaled (n z).q h (x z)) :=
      (rooted s e).mul (d.test u (by simp))

    exact ((g.mul (.const _)).congr (fun _ _ => (div_eq_mul_inv ..).symm)).smul
      (b.scan_phase c t σ k)
  · refine (Arc.const 0).congr fun z hz => ?_
    have e : Hermite.scaled (n z).q h (x z) = 0 := by
      by_contra ne
      have w := (b.width hz).short (by rw [neg_zero]; exact ph) ne
      unfold x at w
      exact t (by zprice [j, r, w, b.pitch hz])
    dsimp only
    rw [e, zero_div, zero_smul]

theorem self_warm : Warm R (fun z => p.basis (n z)) := by
  constructor
  · intro z hz
    exact (basis_profile b.valid (b.q hz).ne_zero (b.member hz).valid.int).reg
  · intro X c
    exact (b.scan_local (n 0).spin (h := 0) .zero le_rfl Price.zero 0 X c).congr
      fun z hz => by
        dsimp only
        rw [(b.match_iff hz).mpr ⟨rfl, rfl, rfl⟩]

omit b [ArcTheory] [TransferTheory] [FilterTheory] [ElemTheory] [PlaneTheory]
  [FourierTheory] in
theorem local_pave {u : Beam} (l : Local R u) (d : ∀ z ∈ delta, Dry (u z)) :
    Arc (fun z => pave (u z)) := by
  refine arc_integralZ_finite (μ := unitZ) (f := fun z t => nint (u z) (2*K.pi*t))
    (fun t h => ?_) (fun z hz =>
      (lifts_nint_turn (d z hz).lifts (d z hz).short).restrict _)
  rw [unitZ_set_k] at h
  have hs : Price 0 (2*K.pi*t) := by zprice [Price.one.of_le h.1 h.2]
  exact arc_integralZ (fun _ _ => l _ (cabin_section _ hs))
    (fun z hz => integrable_normal (d z hz).lifts (d z hz).short _)

theorem scan_score_arc (σ : K) (i : IntK h) (a : 0 ≤ h) (ph : Price 0 h) (k : K)
    {u : Beam} (hu : Warm R u) :
    Arc (fun z => p.coeff (scan n σ h k z) (u z)) := by
  let f z := p.basis (scan n σ h k z)
  have l : Local R f := b.scan_local σ i a ph k
  have A := b.valid.coefA.mul b.valid.coefClock
  let w (X : K4) : KC := (p.A (X 3)*p.clockRate (X 3) : K)
  have e : Arc (fun z => pave fun X => w X*u z X*conj (f z X)) := by
    refine local_pave (R := R) (fun X c => ?_) (fun z hz => ?_)
    · have j : Arc (fun z => conj (f z X)) := by
        constructor
        · simp only [KC.conj_re]; exact (l X c).1
        · simp only [KC.conj_im]; exact (l X c).2.neg
      exact ((Arc.const _).mul (hu.cabin X c)).mul j
    · have d : Dry (f z) := dry (basis_profile b.valid (b.q hz).ne_zero i)
      exact d.conj.mul (A.angle.lifts.mul (hu.reg z hz).lifts)
  refine e.congr (fun z _ => ?_)
  dsimp only [Plane.coeff, f, w]
  congr 1
  funext X
  kring +merge

theorem warm_of_score {u : Beam} (hs : Sign σ)
    (hu : ∀ z ∈ delta, Window 0 R (n z).lab (u z))
    (test : ∀ h k, IntK h → 0 ≤ h → Price 0 h → IntK k →
      Arc (fun z => p.coeff (scan n σ h k z) (u z))) :
    Warm R u := by
  let s z := score p (n z).lab σ (u z)
  have record z (hz : z ∈ delta) : Record 0 R (s z) := by
    have B := b.bal hz
    obtain ⟨_, a⟩ := rail_of_fit B.toFitsWindow (b.member hz).key
      ((spin_unit hs).mono (neg_nonpos.mpr (nonnegR B)))
    exact a.record b.valid (hu z hz)
  refine ⟨fun z hz => (hu z hz).reg, fun X c => ?_⟩
  have t : Arc (fun z => chorus p (n z).lab σ (s z) X) := by
    unfold chorus
    refine arc_integralZ ?_ (fun z hz => (record z hz).integrable.mul_right
      (track_lifts b.valid (b.bal hz).charge σ .id (fun _ i => i) (.const _)))
    rintro ⟨h, k⟩ j
    obtain ⟨i, a⟩ := grid_mem.mp j
    by_cases v : 0 ≤ h ∧ Price 0 h
    · exact (test h k i v.1 v.2 a).mul (b.scan_local σ i v.1 v.2 k X c)
    · refine (Arc.const 0).congr fun z hz => ?_
      have e : s z (h, k) = 0 := by
        by_contra d
        have g := (record z hz).support i a d
        exact v ⟨g.1, by simpa only [neg_zero] using g.2.1⟩
      dsimp only
      rw [e, zero_mul]
  exact t.congr fun z hz => congrFun (expand b.valid (b.bal hz).charge (hu z hz).toProfile σ) X

variable [ProfileTheory]

section
variable {F U : K → MF} {a s : K → KC} (f : WarmM R F) (v : Arc a)
    (d : ∀ z ∈ delta, Triad p (n z) (F z) (a z) (U z) (s z))
include f v d

theorem comp_arc (spin : Sign σ)
    (i : IntK h) (pos : 0 ≤ h) (ph : Price 0 h) (j : IntK k) :
    Arc (fun z => p.coeff (scan n σ h k z) (p.component σ (U z))) := by
  by_cases e : σ = (n 0).spin ∧ h = 0 ∧ k = 0
  · refine v.congr fun z hz => ?_
    rw [(b.match_iff hz).mpr e, e.1, ← b.spin hz, (d z hz).obs]
  have src := f.forcing b.lead b.valid (Arc.const σ)
  have low {z} (hz : z ∈ delta) := b.scan_low spin i pos j ph e hz
  refine ((b.scan_inv (low zero_mem_delta)).smul
    (b.scan_score_arc σ i pos ph k src).neg).congr fun z hz => ?_
  have t := (d z hz).key spin h ((n z).key+k) i (by simpa)
  let m := scan n σ h k z
  change gap p m • p.coeff m _ + p.coeff m _ = if m = n z then _ else _ at t
  have c : m.q ≠ 0 := (b.q hz).ne_zero
  have ne : gap p m ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero c) (low hz).ne_zero
  rw [ite_eq_right (mt (b.match_iff hz).mp e)] at t
  kring +merge [ne, t]

theorem sec_arc : Arc s := by
  have src := f.forcing b.lead b.valid b.arc.snd.fst
  refine ((b.gap_arc.smul v).add (b.scan_score_arc (n 0).spin (h := 0)
    .zero le_rfl Price.zero 0 src)).congr fun z hz => ?_
  have t := (d z hz).key (b.sign hz) (n z).level (b.member hz).valid.int
    (k := (n z).key) (by rw [sub_self]; exact .zero)
  change gap p (n z) • p.coeff (n z) (p.component (n z).spin (U z)) +
    p.coeff (n z) _ = if n z = n z then _ else _ at t
  rw [ite_eq_left rfl, (d z hz).obs] at t
  dsimp only
  rw [(b.match_iff hz).mpr ⟨rfl, rfl, rfl⟩]
  exact t

variable [EnergyTheory]

theorem field_arc (u : ∀ z ∈ delta, Window 0 R (n z).lab (U z)) : Local R U := by
  have cp {σ} (spin : Sign σ) : Warm R (fun z => p.component σ (U z)) := by
    refine b.warm_of_score spin ?_ (fun _ _ => b.comp_arc f v d spin)
    intro z hz
    have B := b.bal hz
    let G := batteryGrade B
    obtain ⟨e, t⟩ := (u z hz).toProfile.exists_price
    have r := BatteryM.mk (u z hz) (B.power.of_priceM (u z hz) t)
    have h := G.component b.valid (G.ordinary (spin_unit spin)) (r.graded B)
    exact Battery.win (r := e) h
  have j {σ} (spin : Sign σ) :=
    (cp spin).extend b.lead b.valid (Arc.const σ)
  have g := ((f.aux b.lead b.valid).add (j sign_one)).add (j (sign_neg sign_one))
  exact fun X c => (g.cabin X c).congr fun z hz => congrFun (d z hz).sum.symm X

end

variable [Cal.ZoomTheory] [EE.Theory] [EnergyTheory] [WF.StripTheory]

open Emission

theorem balance_arc : BalanceArc p R n := by
  have i z (hz : z ∈ delta) : Voice.Valid (n z).lab (n z).2 :=
    ⟨b.sign hz, (b.member hz).valid.int, (b.member hz).valid.nonneg,
      show IntK ((n z).key - (n z).key) by rw [sub_self]; exact .zero⟩
  have col z (hz : z ∈ delta) : Members p 0 R (n z).lab (n z) :=
    members (i := (n z).2) (l := (n z).lab) b.valid (b.bal hz) (i z hz) (b.member hz)
  have strip {U : K → MF}
      (u : ∀ z ∈ delta, Window 0 R (n z).lab (U z)) (h : Local R U) :
      StripArc (fun z => (n z).key) U :=
    h.strip (l := fun z => (n z).lab) (fun z hz => (u z hz).flo) b.lead.arc.snd (fun _ h => b.key h)
  constructor
  · apply strip (fun z hz => (col z hz).dual)
    simp_rw [dual_eq]
    exact (b.self_warm.tone b.lead b.valid b.arc.snd.fst).cabin
  · apply strip (fun z hz => (col z hz).wave)
    exact (b.self_warm.extend b.lead b.valid b.arc.snd.fst).cabin
  intro F a src h v _
  have f : WarmM R F :=
    ⟨fun z hz => (src z hz).1.reg,
      local_of_strip b.lead.arc (fun _ hz => b.bal hz) (fun _ hz => b.key hz)
        (fun z hz => (src z hz).1.flo) h⟩

  let ans z := p.rest.answer (p.dual (n z)) (F z) (a z)
  have pass z (hz : z ∈ delta) :
      p.rest.Pass (n z).lab (p.dual (n z)) (Window 0 R (n z).lab) (g+4*R) :=
    (retained b.valid (b.bal hz) (i z hz) (b.member hz) b.nonneg (b.off hz)).pass
  have ok z (hz : z ∈ delta) : p.dual (n z) = 0 → a z = 0 := fun c => ((col z hz).ne c).elim
  have u z (hz : z ∈ delta) : Window 0 R (n z).lab (ans z).1 :=
    (pass z hz).maps (src z hz).1 (src z hz).2 (ok z hz)
  have d z (hz : z ∈ delta) : Triad p (n z) (F z) (a z) (ans z).1 (ans z).2 :=
    triad b.valid (b.bal hz).charge (b.member hz).valid (src z hz).1.toProfile
      (src z hz).2
      ((pass z hz).solves (src z hz).1 (src z hz).2 (ok z hz)).toSolution
  exact ⟨strip u (b.field_arc f v d u), b.sec_arc f v d⟩

end Ribbon

theorem solver
    [ArcTheory] [TransferTheory] [FilterTheory] [ElemTheory] [PlaneTheory]
    [IntegrationTheory] [GenericTheory] [FourierTheory]
    [ProfileTheory] [Cal.ZoomTheory] [EE.Theory] [WF.StripTheory] [EnergyTheory]
    (hp : p.Valid w) : PlaneSolver p w where
  light charge := (hp.wiring charge).laws
  balance b := in_balance hp b
  arc hn _ hg cond := Ribbon.balance_arc
    ⟨hp, hg, hn,
      fun h => (cond _ h).1,
      fun h => (cond _ h).2.1,
      fun h => (cond _ h).2.2.1,
      fun h => (cond _ h).2.2.2.1,
      fun h => (cond _ h).2.2.2.2.1,
      fun h => (cond _ h).2.2.2.2.2⟩

end

section
open ZoomCalc

theorem lightTheory
    [ArcTheory] [TransferTheory] [FilterTheory] [ElemTheory] [PlaneTheory]
    [IntegrationTheory] [GenericTheory] [FourierTheory]
    [ProfileTheory] [Cal.ZoomTheory] [EE.Theory] [WF.StripTheory] [EnergyTheory] :
    LightTheory where
  hermite := hermite_laws
  size := sizeLaw
  spectral h := spectral h
  energy := energy_laws
  plane := solver

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.Mode.Lit.lightTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Mode.Lit
