module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Transmit.Site
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Harmonic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance

/-!
# Algebraic asymptotics and modes

Part of [V] K8 (`Corner.Eval`).

For the residual estimate we need wires connecting actual fields
(before angle substitution) to the formal asymptotic series (sheets)
on a face. Here is the abstract part: `RealRep` is a polynomial
relation and respects derivatives (with appropriate scaling).

At a site, read the series in the chart of that face; recall a=k⁻¹ᐟ⁴.
For depth N, gain `a^(N/4)` on the error; estimates in all derivatives at any
angle and variation parameter y=0. Angle variable costs 1 and y costs
the inverse square root of that gain. Thus y² is harmless to this order
(just as the formal sheet ring discards y²); but one y derivative
still leaves half the gain.

Also here are actual field definitions (`mean` through `angle`, below)
and their smoothness. That basic fields admit representations is in
`Linear` and `Equation`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Transmit

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Accelerate

open Set Filter Topology

open scoped Dominance
open Focus Focus.Rows Gauge
variable {K : Scale}

/-! Variables -/

abbrev Y := ℝ × Pt
abbrev Q := Y × ℝ
abbrev YI := Unit ⊕ Fin 4
abbrev QI := YI ⊕ Unit

def ym (m : Fin 4 → ℝ) (c : ℝ) : YI → ℝ := Sum.elim (fun _ => c) m

def qm (m : Fin 4 → ℝ) (c : ℝ) : QI → ℝ := Sum.elim (ym m c) (fun _ => 1)

/-! Modes on Q -/

/-- One summand (mode) as function of variation, space, angle. -/
def mode (i : Tone) (u : W) (q : Q) : ℂ :=
  q.1.1 ^ i.δ.toNat • (i.cis q.2 * u q.1.2)

def below (N : ℕ) : Finset Tone := (Tone.through N).filter fun i => i.n < N
@[simp] theorem mem_below {N : ℕ} {i : Tone} : i ∈ below N ↔ i.n < N := by
  simp [below, and_iff_right_of_imp (show i.n < N → i.n ≤ N from le_of_lt)]
@[simp] theorem below_zero : below 0 = ∅ := by ext; simp

/-- Partial sum used to represent fields. -/
def part (f : Face) (k' : ℝ) (U : Sheet) (N : ℕ) :=
  ∑ i ∈ below N, mode i (charged k' i U ∘ face f k')

/-! Elementary operations -/
section

variable {E F G ι κ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Axes E ι] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

section
variable {x : ℋ E} {m : ℋ (ι → ℝ)} {s : ℋ ℝ}

theorem rate_sum (z : Finset κ) {u : ℋ (κ → E → F)}
    (h : ∀ j ∈ z, Rate K x m s (u j)) : Rate K x m s (∑ j ∈ z, u j) :=
  via (Sym.sum z h) (fun _ => Finset.sum_apply ..)

theorem pull [Axes F κ] [Fintype κ] {n : ℋ (κ → ℝ)}
    {f : ℋ (E → F)} {g : ℋ (F → G)}
    (hf : Fit K x m n f) (hg : Rate K (f x) n s g) :
    Rate K x m s (fun y => g (f y)) := hg.comp hf

theorem fit_fst [Axes F κ] {q : ℋ (E × F)} {n : ℋ (κ → ℝ)} :
    Fit K q (Sum.elim m n) m Prod.fst :=
  Fits.of_scaled (fun _ _ => Ev.all contDiffAt_fst) fun i =>
    (Fits.id (x := q) (c := Sum.elim m n)).scaled (.inl i)

theorem fit_snd [Axes F κ] {q : ℋ (E × F)} {n : ℋ (κ → ℝ)} :
    Fit K q (Sum.elim m n) n Prod.snd :=
  Fits.of_scaled (fun _ _ => Ev.all contDiffAt_snd) fun i =>
    (Fits.id (x := q) (c := Sum.elim m n)).scaled (.inr i)
end

theorem cis {x : ℋ E} {m : ℋ (ι → ℝ)} {u : ℋ (E → ℝ)} {i : ℋ Tone}
    (h : K.g.Drift ⊤ u x m 1) (hi : K.g.Dom (fun [Cur] => (i.k : ℝ)) 1) :
    Rate K x m 1 (fun y => i.cis (u y)) := by
  have d : K.g.Drift ⊤ (fun y => i.k * u y) x m 1 :=
    (h.map (hi.clm (ContinuousLinearMap.mul ℝ ℝ))).mono (by dominance only [])
  apply via d.phase
  intro _ y
  simp only [Tone.cis, Complex.ofReal_mul, Complex.ofReal_intCast]
  congr 1
  ring

section
variable {x : ℋ Pt} {m : ℋ (Fin 4 → ℝ)} {c s : ℋ ℝ}

theorem space {u : ℋ (Pt → F)} (h : Rate K x m s u) (θ : ℋ ℝ) :
    Rate K ((0, x), θ) (qm m c) s (fun q : Q => u q.1.2) :=
  pull (f := fun q : Q => q.1) (g := fun y : Y => u y.2) (n := ym m c)
    fit_fst (pull (f := fun y : Y => y.2) fit_snd h)

theorem parameter (θ : ℋ ℝ) (hs : K.g.Dom (1 : ℋ ℝ) (s*c)) :
    Rate K ((0, x), θ) (qm m c) s (fun q : Q => q.1.1) :=
  (Drift.coord_self (E := Q) (c := qm m c) (.inl (.inl ())) hs).sym Dom.zero

theorem angle_drift (θ : ℋ ℝ) :
    K.g.Drift ⊤ (fun q : Q => q.2) ((0, x), θ) (qm m c) 1 :=
  Drift.coord_self (E := Q) (c := qm m c) (.inr ()) (by simp [qm, Dom.refl])

theorem bare_rate {i : ℋ Tone} {u : ℋ W} (hu : Rate K x m s u)
    (hi : K.g.Dom (fun [Cur] => (i.k : ℝ)) 1) (θ : ℋ ℝ) :
    Rate K ((0, x), θ) (qm m c) s (fun q : Q => i.cis q.2 * u q.1.2) :=
  ((cis (angle_drift θ) hi).mul (space hu θ)).mono (by simp [Dom.refl])

theorem mode_rate {i : ℋ Tone} {u : ℋ W} (hu : Rate K x m s u)
    (hi : K.g.Dom (fun [Cur] => (i.k : ℝ)) 1)
    (hc : K.g.Dom (1 : ℋ ℝ) c) (θ : ℋ ℝ) :
    Rate K ((0, x), θ) (qm m c) s (mode i u) := by
  have y : Rate K ((0, x), θ) (qm m c) 1 (fun q : Q => q.1.1 ^ i.δ.toNat) := by
    obtain ⟨d, hd⟩ := Ev.exists_const (fun [Cur] => i.δ)
    have p := (parameter θ (x := x) (m := m) (c := c) (s := 1) (by simpa using hc)).pow d.toNat
    simp only [one_pow] at p
    exact p.congr (hd.mono fun h => by rw [h])
  exact (y.smul (bare_rate hu hi θ)).mono (by simp [Dom.refl])

end

theorem raise {x : ℋ Pt} {θ : ℋ ℝ} {m : ℋ (Fin 4 → ℝ)} {c c' s : ℋ ℝ}
    {u : ℋ (Q → F)} (h : Rate K ((0, x), θ) (qm m c) s u)
    (hc : K.g.Dom c c') : Rate K ((0, x), θ) (qm m c') s u :=
  h.cost (by rintro ((_ | _) | _); exact hc; exact Dom.refl; exact Dom.refl)

theorem site_cts {q : Q} : ContinuousAt (fun q => q.1.2) q :=
  (continuous_snd.comp continuous_fst).continuousAt

theorem rate_cat {x : ℋ E} {m : ℋ (ι → ℝ)} {s : ℋ ℝ} {u : ℋ (E → F)}
    (h : Rate K x m s u) : Ev (∀ᶠ y in 𝓝 x, CAt 1 u y) :=
  (h.uc 1 le_top).mono (fun hh => CAt.ev_nat hh)

theorem rate_diff {x : ℋ E} {m : ℋ (ι → ℝ)} {s : ℋ ℝ} {u : ℋ (E → F)}
    (h : Rate K x m s u) : Ev (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ u y) :=
  (rate_cat h).mono (fun hh => hh.mono fun _ h' => h'.diff1)

end

/-! ## The relation -/

/-- Asymptotic representation before angle substitution.
`u` actual (real), `U` formal (sheet with complex coefficients).
Truncating just before degree N gives the specified error. `c` is the
allowed y cost on the error; we use cost 1 (in `Linear`) and also the larger
cost of `RealRep` below, which lets us do algebra. -/
structure Model (K : Scale) (f : Face) (x : ℋ Pt) (c : ℕ → ℋ ℝ)
    (U : ℋ Sheet) (u : ℋ (Q → ℝ)) : Prop where
  coef (i : Tone) : Rate K x (cn K.val x) (gain K.val i.n)
    (charged K.val i U ∘ face f K.val)
  error (N : ℕ) (θ : ℋ ℝ) :
    Rate K ((0, x), θ) (qm (cn K.val x) (c N)) (gain K.val N)
      ((fun q => (u q : ℂ)) - part f K.val U N)

/-- Representation with y cost inverse square root of gain. -/
abbrev RealRep (K : Scale) (f : Face) (x : ℋ Pt) :=
  Model K f x (fun N => (root K.val N)⁻¹)

namespace RealRep

variable {f : Face} {x : ℋ Pt} {U V : ℋ Sheet} {u v : ℋ (Q → ℝ)}
local notation "k" => (K.val)
local notation "a" => (step K.val)
local notation "m" => (cn k x)

theorem congr (h : RealRep K f x U u)
    (e : ∀ θ : ℋ ℝ, Ev (v =ᶠ[𝓝 ((0, x), θ)] u)) : RealRep K f x U v := by
  refine ⟨h.coef, fun N θ => (h.error N θ).congr ?_⟩
  evt [e θ] with he
  filter_upwards [he] with q hq
  simp only [Pi.sub_apply, hq]

private theorem boundC (h : RealRep K f x U u) (θ : ℋ ℝ) :
    Rate K ((0, x), θ) (qm m 1) 1 (fun q => (u q : ℂ)) := by
  simpa [part, root] using h.error 0 θ

theorem bound (h : RealRep K f x U u) (θ : ℋ ℝ) :
    Rate K ((0, x), θ) (qm m 1) 1 u := (h.boundC θ).clm Complex.reCLM

/-- A real sheet with just one mode and no y or angle dependence. -/
theorem single (i : Tone) (hi : i.k = 0) (hd : i.δ = false) {w z : ℋ (Pt → ℝ)}
    (h : Rate K x m (gain k i.n) z)
    (e : Ev (z =ᶠ[𝓝 x] a^i.n • (w ∘ face f k))) :
    RealRep K f x (Rows.oneAt i (fun y => (w y : ℂ))) (fun q => z q.1.2) where
  coef j := by
    by_cases ej : j = i
    · subst j
      apply (h.clm Complex.ofRealCLM).congr
      evt [e]
      filter_upwards [e] with y hy
      simp [charged, hy]
    · apply via Sym.zero
      intro _ y
      simp [charged, ej]
  error N θ := by
    by_cases hn : i.n < N
    · apply Sym.zero.congr
      evt [e]
      filter_upwards [site_cts.eventually e] with q hq
      simp [hq, part, charged, mode, ite_apply, hn, Tone.cis, hi, hd]
    · apply via ((space (h.clm Complex.ofRealCLM) θ).mono (gain_dom (not_lt.mp hn)))
      intro _ q
      simp [part, charged, mode, ite_apply, hn]

theorem spatial_const {w z : ℋ (Pt → ℝ)}
    (h : Rate K x m 1 z)
    (e : Ev (z =ᶠ[𝓝 x] w ∘ face f k)) :
    RealRep K f x (Face.const w) (fun q => z q.1.2) := by
  apply single 0 rfl rfl
  · simpa using h
  · simpa using e

/-! ## Algebra -/

theorem add (h : RealRep K f x U u) (g : RealRep K f x V v) :
    RealRep K f x (U+V) (u+v) where
  coef i := by
    apply via ((h.coef i).add (g.coef i))
    intro _ y
    simp [charged]
  error N θ := by
    apply via ((h.error N θ).add (g.error N θ))
    intro _ q
    simp [part, charged, mode, mul_add, Finset.sum_add_distrib]
    abel

section Product

/-!
The only subtlety is multiplicativity. The truncated product
(`part_mul`) keeps just pairs that combine; the others in the
product of truncated series are harmless (`rate_product`) by
high combined degree or by y².
-/

private theorem charged_mul (k' : ℝ) (U V : Sheet) (t : Tone) (x : Pt) :
    charged k' t (U*V) x =
      ∑ p ∈ t.splits, charged k' p.1 U x * charged k' p.2 V x := by
  simp only [charged, Rows.coef_mul, Finset.smul_sum, Finset.sum_apply,
    Pi.smul_apply, Pi.mul_apply]
  apply Finset.sum_congr rfl
  intro p hp
  rw [← (Tone.mem_splits.mp hp).n, pow_add, smul_mul_smul_comm]

private def combines (N : ℕ) (p : Tone × Tone) : Bool :=
  p.1.n + p.2.n < N ∧ p.1.δ.toNat + p.2.δ.toNat ≤ 1

open Finset in
private theorem part_mul (k' : ℝ) (U V : Sheet) (N : ℕ) (q : Q) :
    part f k' (U*V) N q =
      ∑ p ∈ ((below N) ×ˢ (below N)).filter (fun p => combines N p),
        mode p.1 (charged k' p.1 U ∘ face f k') q *
        mode p.2 (charged k' p.2 V ∘ face f k') q := by
  simp only [part, Finset.sum_apply, mode, Function.comp_apply, charged_mul,
    mul_sum, smul_sum]
  rw [sum_sigma']
  refine sum_bij' (fun p _ => p.2) (fun p _ => ⟨p.1.joint p.2, p⟩) ?_ ?_ ?_ ?_ ?_
  · simp only [mem_sigma, mem_below, Tone.mem_splits,
      mem_filter, mem_product, combines, decide_eq_true_eq]
    rintro ⟨t, p⟩ ⟨ht, h⟩
    have hd : t.δ.toNat ≤ 1 := by cases t.δ <;> decide
    rw [← h.n] at ht
    exact ⟨⟨by omega, by omega⟩, ht, h.d.trans_le hd⟩
  · simp only [mem_sigma, mem_below, Tone.mem_splits,
      mem_filter, mem_product, combines, decide_eq_true_eq]
    rintro p ⟨_, hn, hd⟩
    have h := Tone.mix_joint hd
    exact ⟨h.n.symm.trans_lt hn, h⟩
  · rintro ⟨t, p⟩ hp
    have h := Tone.mem_splits.mp (mem_sigma.mp hp).2
    dsimp at h
    obtain rfl := h.joint_eq
    rfl
  · exact fun _ _ => rfl
  · intro p hp
    have h := Tone.mem_splits.mp (mem_sigma.mp hp).2
    rw [← h.d, pow_add, h.cis, smul_mul_smul_comm, mul_mul_mul_comm (Tone.cis _ _)]

private theorem bound_part (h : RealRep K f x U u) (N : ℕ) (θ : ℋ ℝ) :
    Rate K ((0, x), θ) (qm m 1) 1 (part f k U N) := by
  unfold part
  apply rate_sum
  exact fun i _ => mode_rate ((h.coef i).mono (gain_one _)) (by dominance only []) Dom.refl θ

private theorem mode_sharp (h : RealRep K f x U u) (N : ℕ) (θ : ℋ ℝ) (i : Tone) :
    Rate K ((0, x), θ) (qm m (root k N)⁻¹)
      (root k N ^ i.δ.toNat * gain k i.n)
      (mode i (charged k i U ∘ face f k)) :=
  ((parameter θ (by dominance only [])).pow i.δ.toNat).smul
    (bare_rate (i := i) (h.coef i) (by dominance only []) θ)

private theorem rate_product (h : RealRep K f x U u) (g : RealRep K f x V v)
    (N : ℕ) (θ : ℋ ℝ) :
    Rate K ((0, x), θ) (qm m (root k N)⁻¹) (gain k N)
      (part f k U N * part f k V N - part f k (U*V) N) := by
  have b : Rate K ((0, x), θ) (qm m (root k N)⁻¹) (gain k N)
      (∑ p ∈ (below N ×ˢ below N).filter (fun p => ¬ combines N p),
        mode p.1 (charged k p.1 U ∘ face f k) * mode p.2 (charged k p.2 V ∘ face f k)) := by
    apply rate_sum
    rintro ⟨i, j⟩ hp
    apply ((h.mode_sharp N θ i).mul (g.mode_sharp N θ j)).mono
    have n : N ≤ i.n+j.n ∨ 2 ≤ i.δ.toNat+j.δ.toNat := by
      have := (Finset.mem_filter.mp hp).2
      simp only [combines, decide_eq_true_eq] at this
      omega
    rcases n with n | n <;> dominance only [n]
  apply via b
  intro _ q
  simp only [Pi.sub_apply, Finset.sum_apply, Pi.mul_apply, part_mul]
  rw [sub_eq_iff_eq_add', Finset.sum_filter_add_sum_filter_not, Finset.sum_product]
  simp only [part, Finset.sum_apply, Finset.sum_mul_sum]

theorem mul (h : RealRep K f x U u) (g : RealRep K f x V v) :
    RealRep K f x (U*V) (u*v) where
  coef t := by
    have b : Rate K x m (gain k t.n) (fun z =>
        ∑ p ∈ t.splits,
          charged k p.1 U (face f k z) * charged k p.2 V (face f k z)) := by
      apply Sym.sum
      intro p hp
      apply ((h.coef p.1).mul (g.coef p.2)).mono
      rw [← (Tone.mem_splits.mp hp).n]
      simp [gain, pow_add, Dom.refl]
    exact via b (fun _ => charged_mul ..)
  error N θ := by
    have p := rate_product h g N θ
    have e₁ := (h.error N θ).mul (raise (g.boundC θ) (one_rootInv N))
    have e₂ := (raise (h.bound_part N θ) (one_rootInv N)).mul (g.error N θ)
    simp only [one_mul, mul_one] at e₁ e₂
    apply via ((p.add e₁).add e₂)
    intro _ q
    simp only [Pi.mul_apply, Pi.sub_apply, Complex.ofReal_mul]
    ring
end Product

theorem rat (r : ℚ) :
    RealRep K f x (algebraMap ℚ Sheet r) (algebraMap ℚ (Q → ℝ) r) := by
  rw [← RingHom.map_rat_algebraMap (Rows.C (R := W))]
  have hw : algebraMap ℚ W r = (fun _ => ((algebraMap ℚ ℝ r : ℝ) : ℂ)) := by
    funext y
    simp
  rw [hw]
  exact spatial_const (Sym.fixed _) (Ev.all (.refl ..))

theorem zero : RealRep K f x 0 0 := by simpa using rat (K := K) (f := f) (x := x) 0

def poly (K : Scale) (f : Face) (x : ℋ Pt) :
    ER.PolyRel Cur Sheet (Cur → Q → ℝ) where
  rel _ := @RealRep K f x
  zero _ := zero
  rat := rat
  add := add
  mul := mul

theorem one : RealRep K f x 1 1 := (poly K f x).one

theorem sub (h : RealRep K f x U u) (g : RealRep K f x V v) :
    RealRep K f x (U-V) (u-v) :=
  (poly K f x).sub (d := 0) h g

theorem natCast (n : ℕ) : RealRep K f x n n :=
  (poly K f x).natCast n

theorem pow (h : RealRep K f x U u) (n : ℕ) :
    RealRep K f x (U^n) (u^n) :=
  (poly K f x).pow (d := 0) n h

theorem sum {ι : Type} {V : ℋ (ι → Sheet)} {v : ℋ (ι → Q → ℝ)}
    (z : Finset ι) (h : ∀ i, RealRep K f x (V i) (v i)) :
    RealRep K f x (∑ i ∈ z, V i) (fun q => ∑ i ∈ z, v i q) := by
  simpa only [Finset.sum_fn] using! (poly K f x).sum (d := 0) z h

/-! ## Derivatives

`liftDiff` reduces differentiated representations to two checks:
the new formal coefficients have the right price; and modes
differentiate to modes. Use for angle and site derivatives. -/

private theorem liftDiff (h : RealRep K f x U u) (j : QI)
    {w : ℋ (Pt → ℝ)} {s : ℋ ℝ} (hw : Rate K x m s w)
    (hs : ∀ N, K.g.Dom (s * qm m (root k N)⁻¹ j) 1)
    (hv : ∀ i : Tone, Rate K x m (gain k i.n) (charged k i V ∘ face f k))
    (d : ∀ (i : Tone) (θ : ℋ ℝ), Ev (mode i (charged k i V ∘ face f k)
      =ᶠ[𝓝 ((0, x), θ)]
        fun q => w q.1.2 • pd j (mode i (charged k i U ∘ face f k)) q)) :
    RealRep K f x V (fun q => w q.1.2 * pd j u q) := by
  refine ⟨hv, fun N θ => ?_⟩
  apply (((space hw θ).smul ((h.error N θ).pd j le_top)).mono ?_).congr
  · have diff : Ev (∀ i ∈ below N,
        CAt 1 (mode i (charged k i U ∘ face f k)) ((0, x), θ)) :=
      ev_forall_finset (fun i _ =>
        (mode_rate (i := i) (h.coef i) (by dominance only []) Dom.refl θ).uc 1 le_top)
    evt [(h.bound θ).uc 1 le_top, diff,
      ev_forall_finset (fun i (_ : i ∈ below N) => d i θ)] with du dm eq
    have hd := ((PD.leaf (i := j) du).ofReal.sub
      (PD.sum (fun i hi => PD.leaf (dm i hi)))).ev
    filter_upwards [hd, (eventually_all_finset _).mpr eq] with q hd eq
    have ep (W : Sheet) : part f k W N =
        fun q => ∑ i ∈ below N, mode i (charged k i W ∘ face f k) q :=
      funext (fun _ => Finset.sum_apply ..)
    rw [ep, ep]
    simp only [Pi.sub_def, Complex.ofReal_mul]
    rw [hd, smul_sub, Finset.smul_sum, Finset.sum_congr rfl eq]
    rfl
  · dominance only [hs N]

private theorem pd_mode (i : Tone) (w : W) (q : Q) (hw : CAt 1 w q.1.2) :
    pd (.inr ()) (mode i w) q = Complex.I * i.k * mode i w q ∧
    ∀ j : Fin 4, pd (.inl (.inr j)) (mode i w) q = mode i (pd j w) q := by
  have d (j : QI) := PD.id (x := q) (i := j)
  have dw (j : QI) := PD.chain (f := fun q : Q => q.1.2) hw (d j).fst.snd
  have dc (j : QI) := ((d j).snd.ofReal.const_mul («a» := Complex.I * i.k)).cexp
  have dm (j : QI) :=
    (((d j).fst.fst.pow (n := i.δ.toNat)).smul ((dc j).mul (dw j))).eq
  unfold mode Tone.cis
  constructor
  · rw [dm]
    simp
    ring
  · intro j
    rw [dm]
    simp [pd]

theorem angle (h : RealRep K f x U u) :
    RealRep K f x (Rows.angDer U) (pd (.inr ()) u) := by
  have eq [Cur] (i : Tone) (y : Pt) :
      charged k i (Rows.angDer U) y = Complex.I * i.k * charged k i U y := by
    simp [charged]
    ring
  apply (liftDiff h (.inr ()) (Sym.fixed 1) ?_ ?_ ?_).congr
  · intro θ; simp
  · simp [qm, Dom.refl]
  · intro i
    apply via (((Sym.fixed (Complex.I * i.k)).mul (h.coef i)).mono (by simp [Dom.refl]))
    exact fun _ => eq ..
  · intro i θ
    evt [rate_cat (h.coef i)] with hh
    filter_upwards [site_cts.eventually hh] with q hq
    rw [(pd_mode i _ q hq).1]
    simp [mode, eq]
    ring

theorem pt (h : RealRep K f x U u) (j : Fin 4)
    {w : ℋ (Pt → ℝ)} {s : ℋ ℝ} (hw : Rate K x m s w)
    (hs : K.g.Dom (s * m j) 1)
    (d : ∀ i, Ev (charged k i V ∘ face f k =ᶠ[𝓝 x]
        fun y => w y • pd j (charged k i U ∘ face f k) y)) :
    RealRep K f x V (fun q => w q.1.2 * pd (.inl (.inr j)) u q) := by
  refine liftDiff h (.inl (.inr j)) hw (fun _ => hs) ?_ ?_
  · intro i
    exact ((hw.smul ((h.coef i).pd j le_top)).mono (by dominance only [hs])).congr (d i)
  · intro i θ
    evt [d i, rate_cat (h.coef i)] with di dc
    filter_upwards [site_cts.eventually di, site_cts.eventually dc] with q h₁ h₂
    rw [(pd_mode i _ q h₂).2]
    unfold mode
    rw [h₁]
    simp
    ring

end RealRep

/-! ## Smooth evaluated fields

We give names to actual fields on Y or Q (variation, point, and
optionally angle). See `Coil.metric`: metric is `mean` plus
`p*loud` at `angle`. The phase in that angle uses the `joint`
correction interpolating the `chi` of each branch.

Here the point isn't asymptotics but smoothness of the fields
themselves (`Fine`). -/

open Coil ER Veil

section
variable (h : Hub) (c : Coil) (k' : ℝ)

def backdrop (l : BG) (z : Y) : ℝ := c.regular k' z.1 l z.2

def singular (l : IdS) (z : Y) : ℝ :=
  c.blend k' z.1 (.sing l) 0 z.2

def mean (z : Y) : Ten ℝ :=
  fun l => backdrop c k' (.bulk l) z + singular c k' l z

def chi (B : Branch) (z : Y) : ℝ :=
  c.blend k' z.1 (.chi B) 0 z.2

def loud (l : IdS) (q : Q) : ℝ :=
  c.blend k' q.1.1 (.amp l) q.2 q.1.2

def joint (z : Y) : ℝ :=
  Coil.weight h k' z.2 * chi c k' .incoming z +
  (1-Coil.weight h k' z.2) * chi c k' .outgoing z

def wavePhase (χ : Y → ℝ) (z : Y) : ℝ :=
  z.2 0 + screenScale k' z.2 * χ z

def angle (z : Y) := k' * wavePhase k' (joint h c k') z

end

variable {h : Hub} {c : ℋ Coil}

/-- Smoothness, reality and finiteness. -/
structure Fine (h : Hub) (c : Coil) : Prop where
  slot (s : Strand) (i : Tone) : SlotLaw h c s i
  smooth (s : Strand) (i : Tone) : COn ⊤ (coef i (c s)) (s.zone h)
  finite (s : Strand) : Rows.Finite (c s)

theorem fine (hc : Ready h K c) : Ev (Fine h c) := by
  have hs : Ev (∀ s i, SlotLaw h c s i) :=
    Ev.forall_finite.mpr fun s => Ev.forall_iff.mpr fun i => (hc.slim i).slot s
  have hd : Ev (∀ s i, COn ⊤ (coef i (c s)) (s.zone h)) :=
    Ev.forall_finite.mpr fun s => Ev.forall_iff.mpr fun i => (hc.slim i).smooth s
  evt [hs, hd, hc.finite] with hs hd hf
  exact ⟨hs, hd, hf⟩

theorem eval_eq {U : Sheet} {n : ℕ} (hn : DegreeLE U n) (k' : ℝ) (q : Q) :
    Sheet.eval (step k', q.1.1) q.2 U q.1.2 =
      (∑ i ∈ Tone.through n, mode i (charged k' i U) q).re := by
  rw [Sheet.eval, evalC_through _ _ hn, Finset.sum_apply]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [Tick.mono, Tone.tick, mode, charged]; ring

theorem cat_scale {k' : ℝ} {y : Pt} : CAt ⊤ (screenScale k') y :=
  contDiffAt_const.mul (cat_rho.chain cat_dilate)

namespace Fine
open scoped Est Price

variable {c : Coil}

theorem eval (hc : Fine h c) (k' : ℝ) (s : Strand) (q : Q) (hq : q.1.2 ∈ s.zone h) :
    CAt ⊤ (fun z : Q => Sheet.eval (step k', z.1.1) z.2 (c s) z.1.2) q := by
  obtain ⟨n, hn⟩ := (hc.finite s).degreeLE
  simp only [eval_eq hn, mode, charged, Tone.cis]
  est [hc.smooth]

theorem reg (hc : Fine h c) (k' : ℝ) (l : BG) {z : Y} (hz : z.2 ∈ h.dom) :
    CAt ⊤ (backdrop c k' l) z :=
  (hc.eval k' (.bg l) (z, 0) hz).chain (f := fun y => (y, 0))
    (contDiffAt_id.prodMk contDiffAt_const)

variable [Cur]

theorem blend (hc : Fine h c) (K : Scale) (l : Front) (q : Q) (hq : q.1.2 ∈ h.dom) :
    CAt ⊤ (fun z : Q => c.blend K.val z.1.1 l z.2 z.1.2) q := by
  let k' := K.val
  let z (q : Q) : Q := ((q.1.1, dilate k' q.1.2), q.2)
  have dz : CAt ⊤ z q :=
    (contDiffAt_fst.fst.prodMk (cat_dilate.chain contDiffAt_fst.snd)).prodMk contDiffAt_snd
  have i := (hc.eval k' (.front .inner l) (z q)
    (Hub.dilate_cyl.mpr (h.dom_cyl hq))).chain dz
  by_cases e : 0 < rad q.1.2
  · have o := hc.eval k' (.front .outer l) q ⟨hq, e⟩
    have v : CAt ⊤ (fun q : Q => veil k' q.1.2) q := by
      unfold veil
      apply Real.smoothTransition.contDiff.contDiffAt.comp q
      refine contDiffAt_const.sub ?_
      exact ((cat_rad e).chain (f := fun q : Q => q.1.2) contDiffAt_fst.snd |>.div_const _)
    exact (v.mul i).add ((contDiffAt_const.sub v).mul o)
  · apply i.congr_of_eventuallyEq
    have h₀ : rad q.1.2 < step K.val ^ 3 := by price [apos K]
    filter_upwards [site_cts.eventually (continuous_rad.continuousAt.eventually
        (gt_mem_nhds h₀))] with w hw
    change rad w.1.2 < _ at hw
    rw [Coil.blend, veil_one hw.le, sub_self, zero_mul, add_zero, one_mul]
    rfl

theorem χ (hc : Fine h c) (K : Scale) (B : Branch) {z : Y} (hz : z.2 ∈ h.dom) :
    CAt ⊤ (chi c K.val B) z :=
  (hc.blend K (.chi B) (z, 0) hz).chain (f := fun y => (y, 0))
    (contDiffAt_id.prodMk contDiffAt_const)

theorem slow_cat (hc : Fine h c) (K : Scale) (l : IdS) {z : Y} (hz : z.2 ∈ h.dom) :
    CAt ⊤ (fun y => mean c K.val y l) z :=
  (hc.reg _ (.bulk l) hz).add ((hc.blend K (.sing l) (z, 0) hz).chain (f := fun y => (y, 0))
    (contDiffAt_id.prodMk contDiffAt_const))

theorem joint_cat (hc : Fine h c) (K : Scale) {z : Y} (hz : z.2 ∈ h.dom) :
    CAt ⊤ (joint h c K.val) z := by
  have w : CAt ⊤ (fun z : Y => Coil.weight h K.val z.2) z :=
    (cat_inner_cut.chain cat_dilate).chain contDiffAt_snd
  exact (w.mul (hc.χ _ _ hz)).add ((contDiffAt_const.sub w).mul (hc.χ _ _ hz))

theorem metric (hc : Fine h c) (K : Scale) {z : Y} (hz : z.2 ∈ h.dom) :
    CAt ⊤ (Function.uncurry (c.metric h K.val)) z := by
  let k' := K.val
  let arg := angle h c k'
  have s : CAt ⊤ (fun z : Y => screenScale k' z.2) z := cat_scale.chain contDiffAt_snd
  have da : CAt ⊤ arg z := by unfold arg angle wavePhase; est [hc.joint_cat K hz]
  apply contDiffAt_pi.mpr
  intro l
  exact (hc.slow_cat K l hz).add
    ((contDiffAt_const.div s (screen_pos K _).ne').mul
      ((hc.blend K (.amp l) (z, arg z) hz).chain (f := fun y => (y, arg y))
        (contDiffAt_id.prodMk da)))

end Fine

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Transmit
