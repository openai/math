module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcLimits
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Integrating a normalization path

An algebraic step in the Hamiltonian normalizations. Common to the outer (spatial
drift) and inner (ambient drift) steps. Implements the finite successive cancellation
of the non-returned modes, building the homotopy at the same time. Instead of homogeneous
truncations we can use a Picard iteration; e.g., the only path polynomials needed are
ordinary polynomials in one variable, with field coefficients. The endpoint will be
exactly legal in the resonance bookkeeping.

See `iterate` and `Setup`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Picard

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc

variable [Zoom]

variable {X : Type}

/-- Acknowledges three things about a field:
restricted support (if `true`), frequency bookkeeping degree, and amount of gain.
Usage: `law loc degree gain field`. -/
abbrev Law (X : Type) := Bool → ℕ → ℕ → (X → K) → Prop

/-- Pilot drift `D`, nonlinear term `br`. These are unconditionally linear on the field
spaces. For instance, `rate` below linearly extends the per-point derivative map.
Only identities where the fields are used (e.g. on the active domain) need tie to
physics; can e.g. set both `D` and `br` identically zero off-domain. -/
structure Drift (X : Type) where
  D : (X → K) → X → K
  br : (X → K) → (X → K) → X → K
  D_add (f g) : D (f + g) = D f + D g
  add_br (f g h) : br (f + g) h = br f h + br g h
  br_add (f g h) : br f (g + h) = br f g + br f h
  smul_br (c : K) (f g) : br (c • f) g = c • br f g

/-- Abstract normalization path hypotheses.

* `legal f` asks if `pilot+f` has the desired support/spectrum.
* `cap` upper bound on frequency bookkeeping degree through which the bracket and
  drift inverse are available.
* `bracket` loses one unit in the gain count.
* `solve` loses one unit (and can absorb an inversion error which raises the gain).
  The choice doesn't have to be linear! -/
structure Setup (law : Law X) (d : Drift X) (legal : (X → K) → Prop) (cap : ℕ) : Prop where
  widen {i n f} : law true i n f → law false i n f
  weaken {l i j n m f} : law l i n f → i ≤ j → m ≤ n → law l j m f
  zero {l i n} : law l i n 0
  add {l i n f g} : law l i n f → law l i n g → law l i n (f + g)
  smul {l i n f} {c : K} : law l i n f → Price 0 c → law l i n (c • f)
  legal_zero : legal 0
  legal_add {f g} : legal f → legal g → legal (f + g)
  bracket {f g i n m} : law false i n f → law true i m g → n + m ≠ 0 → 2 * i ≤ cap →
    law true (2 * i) (n + m - 1) (d.br f g)
  solve {f i n} : law false i n f → 4 ≤ n → i ≤ cap →
    ∃ b g, law true i (n-1) b ∧ law true i (n-1) g ∧
      legal (f - b) ∧ law true i (n+1) (d.D g + b)

/-- Polynomial with good coefficients. Simple induction principle for the users. -/
inductive Path (good : (X → K) → Prop) : (K → X → K) → Prop
  | power {f} (hf : good f) (k : ℕ) : Path good (fun t => t ^ k • f)
  | add {F G} : Path good F → Path good G → Path good (F + G)

variable {law : Law X} {d : Drift X} {legal : (X → K) → Prop} {cap : ℕ}

section Path
variable {good good' : (X → K) → Prop} {F : K → X → K} {l : Bool} {i n : ℕ}

theorem Path.const {f} (hf : good f) : Path good (fun _ => f) := by
  simpa only [pow_zero, one_smul] using power hf 0

theorem Path.line {f} (hf : good f) : Path good (fun t => t • f) := by
  simpa only [pow_one] using power hf 1

theorem Path.mono (hf : Path good F) (h : ∀ ⦃f⦄, good f → good' f) : Path good' F := by
  induction hf with
  | power hf k => exact .power (h hf) k
  | add _ _ p q => exact p.add q

theorem Path.eval (hf : Path (law l i n) F) (s : Setup law d legal cap)
    {t} (ht : Price 0 t) : law l i n (F t) := by
  induction hf with
  | power hf k => exact s.smul hf (by simpa only [mul_zero] using ht.pow k)
  | add _ _ p q => exact s.add p q

end Path

namespace Setup

variable (s : Setup law d legal cap) {F : K → X → K} {l : Bool} {i j n m : ℕ}
include s

theorem neg {f} (hf : law l i n f) : law l i n (-f) := by
  simpa only [neg_smul, one_smul] using s.smul hf Price.one.neg

private theorem zero_path : Path (law l i n) 0 := .const s.zero

private theorem neg_path (hf : Path (law l i n) F) : Path (law l i n) (-F) := by
  induction hf with
  | @power f hf k =>
    rw [show -(fun t : K => t ^ k • f) = fun t => t ^ k • (-f)
      from funext fun _ => (smul_neg _ _).symm]
    exact .power (s.neg hf) _
  | add _ _ p q => rw [neg_add]; exact p.add q

private theorem weaken_path (hf : Path (law l i n) F) (hi : i ≤ j) (hn : m ≤ n) :
    Path (law l j m) F := hf.mono fun _ h => s.weaken h hi hn

private theorem bracket_path (hf : Path (law false i n) F) {g} (hg : law true i m g)
    (hn : n + m ≠ 0) (hi : 2 * i ≤ cap) :
    Path (law true (2 * i) (n + m - 1)) (fun t => d.br (F t) g) := by
  induction hf with
  | power hf k =>
    simp only [d.smul_br]
    exact .power (s.bracket hf hg hn hi) _
  | add _ _ p q => simp only [Pi.add_apply, d.add_br]; exact p.add q

theorem integrate (hf : Path (law l i n) F) :
    ∃ Q, Path (law l i n) Q ∧ Q 0 = 0 ∧
      ∀ t x, HasDifZ (fun u => Q u x) t 1 (F t x) := by
  induction hf with
  | @power f hf k =>
    have hi : 1 ≤ (k : K) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
    have hp : 0 < (k : K) + 1 := zero_lt_one.trans_le hi
    have hprice := Price.one.of_le (inv_nonneg_of_nonneg hp.le) (inv_le_one_of_one_le₀ hi)
    refine ⟨_, .power (s.smul hf hprice) (k+1), ?_, ?_⟩
    · simp
    · intro t x
      simp only [Pi.smul_apply, smul_eq_mul]
      have h := (HasDifZ.id (x:=t) (v:=1)).pow (k+1) |>.mul
        (.const (((k:K)+1)⁻¹ * f x))
      simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, mul_one, mul_zero, add_zero] at h
      rw [mul_comm ((k:K)+1), mul_assoc, mul_inv_cancel_left₀ hp.ne'] at h
      exact h
  | add _ _ p q =>
    obtain ⟨Q, hQ, hQ₀, hQ'⟩ := p
    obtain ⟨R, hR, hR₀, hR'⟩ := q
    exact ⟨_, hQ.add hR, by simp only [Pi.add_apply, hQ₀, hR₀, add_zero],
      fun t x => (hQ' t x).add (hR' t x)⟩

end Setup

/-- Quality of a normalization path `R` (relative to `pilot+h`) and generator `G`. -/
structure Quality (law : Law X) (d : Drift X) (h : X → K) (degree gain : ℕ)
    (R : K → X → K) (G : X → K) (A : K → X → K) : Prop where
  path : Path (law true degree 3) R
  gen : law true degree 3 G
  start : R 0 = 0
  err : Path (law true degree gain) A
  slope (t : K) (x : X) :
    HasDifZ (fun u => R u x) t 1 ((d.D G + d.br (h + R t) G + A t) x)

namespace Setup
variable (s : Setup law d legal cap) {h : X → K} {i n : ℕ}
include s

theorem empty : Quality law d h i n 0 0 0 where
  path := s.zero_path
  gen := s.zero
  start := rfl
  err := s.zero_path
  slope := by
    intro t x
    have hD := d.D_add 0 0
    rw [zero_add, left_eq_add] at hD
    have hb := d.br_add (h + 0) 0 0
    rw [zero_add, left_eq_add] at hb
    rw [Pi.zero_apply, hD, hb, add_zero, add_zero]
    exact HasDifZ.const _

/-- Picard step. `e` is any outstanding error in legality;
`Q` integrates the slope error; `b` takes out the non-legal remainder.
The evolution equation wants the path increment to follow `D g`, so taking
`D g` close to `-b` also raises quality. -/
theorem step (hi : 2 * i ≤ cap) (hn : 4 ≤ n) (hh : law false i 4 h)
    {R G A} (q : Quality law d h i n R G A)
    {e} (he : law false i n e) (hl : legal (h + R 1 - e)) :
    ∃ R' G' A', Quality law d h (2 * i) (n+1) R' G' A' ∧ legal (h + R' 1) := by
  have hi' : i ≤ 2 * i := by omega
  have hn' : 3 ≤ n - 1 := by omega
  obtain ⟨Q,hQ,hQ₀,hQ'⟩ := s.integrate q.err
  obtain ⟨b,g,hb,hg,hlegal,herr⟩ :=
    s.solve (s.add he (s.neg (s.widen (hQ.eval s Price.one)))) hn (hi'.trans hi)
  let δ := -(Q + (fun t => t • b))
  have hδ : Path (law true i (n-1)) δ :=
    s.neg_path ((s.weaken_path hQ le_rfl (Nat.sub_le ..)).add (.line hb))
  have hr := q.path.add (s.weaken_path hδ le_rfl hn')
  let F : K → X → K := (fun _ => h) + (R + δ)
  have hf : Path (law false i 3) F :=
    (Path.const (s.weaken hh le_rfl (by decide))).add (hr.mono fun _ => s.widen)
  let A' : K → X → K := -((fun _ => d.D g + b) +
    (fun t => d.br (δ t) G) + (fun t => d.br (F t) g))
  refine ⟨R + δ, G + g, A', ⟨s.weaken_path hr hi' le_rfl,
    s.weaken (s.add q.gen (s.weaken hg le_rfl hn')) hi' le_rfl, ?_, ?_, ?_⟩, ?_⟩
  · simp [δ, q.start, hQ₀]
  · refine s.neg_path (.add (.add (.const (s.weaken herr hi' le_rfl)) ?_) ?_)
    · have hδ' : Path (law false i (n-1)) δ := hδ.mono fun _ => s.widen
      exact s.weaken_path (s.bracket_path hδ' q.gen (by omega) hi) le_rfl (by omega)
    · exact s.weaken_path (s.bracket_path hf hg (by omega) hi) le_rfl (by omega)
  · intro t x
    have hb' : HasDifZ (fun u => u * b x) t 1 (b x) := by
      simpa using (HasDifZ.id (x:=t) (v:=1)).mul (.const (b x))
    have idA : d.D (G+g) + d.br (h + (R+δ) t) (G+g) + A' t =
        (d.D G + d.br (h + R t) G + A t) + -(A t + b) := by
      unfold A' F
      rw [d.D_add, d.br_add]
      simp only [Pi.add_apply, Pi.neg_apply]
      rw [← add_assoc h, d.add_br _ _ G]
      abel
    rw [idA]
    exact (q.slope t x).add ((hQ' t x).add hb').neg
  · simp only [δ, Pi.add_apply, Pi.neg_apply, one_smul]
    convert s.legal_add hl hlegal using 1
    abel

end Setup

/-- Picard normalization. `h` is the initial perturbation from a pilot,
`d.D` is pilot drift. The output path is `pilot+h+R`, with `R` starting at zero.
`G` generates this path up to small residual `A`:
`∂R = D G + br (h + R) G + A`.
`legal` holds exactly on the final total perturbation `h+R 1`. -/
theorem iterate (s : Setup law d legal cap)
    {h} {i M : ℕ} (hh : law false i 4 h) (hM : 1 ≤ M) (hi : 2^M * i ≤ cap) :
    ∃ R G A, Quality law d h (2^M * i) (4+M) R G A ∧ legal (h + R 1) := by
  induction M, hM using Nat.le_induction with
  | base =>
    rw [pow_one] at *
    apply s.step hi le_rfl hh s.empty hh
    simp only [Pi.zero_apply, add_zero, sub_self]
    exact s.legal_zero
  | succ M _ ih =>
    rw [pow_succ', mul_assoc] at hi ⊢
    obtain ⟨R,G,A,q,l⟩ := ih (by omega)
    have h0 : i ≤ 2^M * i := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
    apply s.step hi (Nat.le_add_right ..) (s.weaken hh h0 le_rfl) q s.zero
    rwa [sub_zero]

/-! ## An auxiliary linear extension -/

variable [Add X] [SMul K X]

private theorem rate_exists (x v : X) :
    ∃ r : (X → K) →ₗ[K] K, ∀ f a, HasDifZ f x v a → r f = a := by
  let p : Submodule K (X → K) :=
    { carrier := {f | ∃ a, HasDifZ f x v a}
      zero_mem' := ⟨_, HasDifZ.const _⟩
      add_mem' := by rintro _ _ ⟨_, hf⟩ ⟨_, hg⟩; exact ⟨_, hf.add hg⟩
      smul_mem' := by rintro c _ ⟨_, hf⟩; exact ⟨_, hf.const_smul c⟩ }
  have H (f : p) : HasDifZ f.1 x v (difZ f.1 x v) := by
    obtain ⟨_, hf⟩ := f.2
    rwa [hf.difZ]
  let L : p →ₗ[K] K :=
    { toFun := fun f => difZ f.1 x v
      map_add' := fun f g => ((H f).add (H g)).difZ
      map_smul' := fun c f => ((H f).const_smul c).difZ }
  obtain ⟨r,hr⟩ := L.exists_extend
  refine ⟨r, fun f a h => ?_⟩
  exact (LinearMap.congr_fun hr ⟨f,_,h⟩).trans h.difZ

/-- A linear extension of `difZ` in the field argument. -/
@[no_expose] def rate (x v : X) : (X → K) →ₗ[K] K := (rate_exists x v).choose

theorem rate_eq {x v : X} {f : X → K} {a} (h : HasDifZ f x v a) :
    rate x v f = a := (rate_exists x v).choose_spec _ _ h

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Picard
