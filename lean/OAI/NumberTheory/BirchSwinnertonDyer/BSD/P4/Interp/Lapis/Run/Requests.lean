module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Lapis.Reach

/-!
# Padded local requests

At one primary source, prepare a unit jet request and use the stadium to
dualize it. The resulting coefficient-pairings, also at its other accessible
sources, are our inputs for trace synthesis.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Lapis

open DivTable Propagation Scene PowerSeries
open Filter Metric
open Real (exp)
open scoped Classical

variable {T : Tower} {S : DivTable T} {n : ℕ+}
  {C : Scene T} {M : C.Mark S} {σ : Emb} {L : Link T C.τ σ}
  {D : Stadium M} {hs : L.Sync S}

namespace Run

variable (r : Run D hs n)

abbrev Ticket (a : S.Index n) := Fin (a.mult*r.prefixLen)

variable (G : Ride C L n)

def peak (p : r.Ports G) := p.1.mult*r.N
def stem (p : r.Ports G) := p.1.mult*r.prefixLen
def weight (p : r.Ports G) := (p.1.mult : ℂ)

abbrev Sheet := r.Ports G → ℂ⟦X⟧

def asks (θ : r.Sheet G) := pairing (r.weight G) (r.peak G) θ

lemma focus (x) (hx : x ∈ r.tests G)
    (hl : ‖low (r.peak G) (r.stem G) x.1‖ ≤ 1) (hsafe : ‖x.2‖ ≤ 1)
    (p : r.Ports G) (hp : p.2.val = []) :
    ∀ q ≤ r.peak G p, ‖(x.1 p).coeff q‖ ≤ exp (4*r.B) := by
  obtain ⟨φ, hφ, uφ, vφ⟩ := hx
  have hd : Degree r.d r.m (2*r.m) := .inr (.inl rfl)
  have ready : φ.Ready D r.m r.R r.loss (0+1) := by
    refine ⟨hφ, fun y hy hs => ?_, ?_⟩
    · have h := (lp.norm_apply_le_norm (by simp) x.2 ⟨y, hy, hs⟩).trans hsafe
      rwa [vφ, token_norm, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_one] at h
    · intro l hl' a
      obtain ⟨a, rfl, ha⟩ := (G.move l).hit r.aligned a
      refine clip D (r.path_loc hl' a hφ _ (disk_zero M)) fun i hi => ?_
      rw [← r.spin_norm a, Real.exp_zero]
      rw [uφ, low_norm_le _ _ _ zero_le_one] at hl
      apply hl ⟨a, l, hl', ha⟩ i
      change i + a.mult*r.prefixLen ≤ a.mult*r.N
      change i < a.mult*(2*r.m+r.m) at hi
      refine (Nat.add_le_add_right hi.le _).trans ?_
      rw [← mul_add]
      refine Nat.mul_le_mul_left _ ?_
      have := r.late
      unfold prefixLen N
      omega
  have t := r.probe hd φ ready
  rw [sub_self, zero_add, max_eq_right zero_le_one] at t
  intro q hq
  rw [uφ, jets, hp]
  refine (r.spin_bound (r.path_loc (l:=[]) (by simpa using r.radius) p.1 hφ)
    (r.screen hd φ t p.1.base) _ _ hq).trans (Real.exp_le_exp.mpr ?_)
  linarith [r.unit]

def seed (p : r.Ports G) (j : ℕ) : r.Sheet G :=
  Pi.single p (peel σ p.1 * X^j)

lemma seed_cost {p : r.Ports G} (j : ℕ) (v : r.Sheet G)
    {V : ℝ} (hv : ∀ q ≤ r.peak G p, ‖(v p).coeff q‖ ≤ exp V) :
    ‖r.asks G (r.seed G p j) v‖ ≤ exp (V + 3*r.B) := by
  rw [asks, pair, seed, Finset.sum_eq_single_of_mem p (Finset.mem_univ _)
    (fun i _ hi => by simp [hi]),
    Pi.single_eq_same, norm_mul, weight, Complex.norm_natCast]
  refine product_bound (B:=V+2*r.B) (r.height _) ?_ (norm_nonneg _) (by linarith)
  rw [coeff_mul]
  refine (norm_sum_le_of_le _ (n:=fun _ => exp (r.B+V)) ?_).trans ?_
  · intro q hq
    have := Finset.mem_antidiagonal.mp hq
    rw [norm_mul]
    refine product_bound ?_ (hv _ (by omega)) (norm_nonneg _) le_rfl
    rw [coeff_mul_X_pow']
    split
    · exact r.peelCost _ _ (show q.1 - j ≤ r.peak G p by omega)
    · simpa using (Real.exp_pos _).le
  · rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    exact product_bound (r.size _) le_rfl (Real.exp_pos _).le (by linarith)

variable {G} {a : S.Index n}

def origin (h : G.Hits M a) : r.Ports G :=
  ⟨a, [], by simpa using r.radius, h⟩

/-- A request indexed by target mark and jet number. -/
structure Request (a : S.Index n) (j : r.Ticket a) where
  G : Ride C L n
  hits : G.Hits M a
  θ : r.Sheet G
  low (p) : Agree (r.stem G p) (θ p) (r.seed G (r.origin hits) j.val p)
  bound (v : r.Sheet G) {V : ℝ} (hv : ∀ p q, q ≤ r.peak G p → ‖(v p).coeff q‖ ≤ exp V) :
    ‖r.asks G θ v‖ ≤ exp (V+8*r.B)
  gain {φ : Form C S (2*r.m)} (hf : φ.Local r.R)
    {V : ℝ} (hv : ∀ x ∈ C.explore r.R, C.foot x ∈ D.safe → ‖φ.f x‖ ≤ exp V) :
    ‖r.asks G θ (r.jets G φ.t)‖ ≤ exp (V+7*r.B-r.loss)

theorem has_request (j : r.Ticket a) : Nonempty (r.Request a j) := by
  obtain ⟨G, hG⟩ := Ride.thru r.aligned a
  let p := r.origin hG
  obtain ⟨θ, hθ, bd, gn⟩ := pad
    (show ∀ i, r.weight G i ≠ 0 from fun i => by unfold weight; exact_mod_cast i.1.pos.ne')
    (r.peak G) (r.stem G) (r.seed G p j.val) (r.tests G)
    (Real.exp_pos (7*r.B)) (fun x hx hl hs =>
      (r.seed_cost G _ _ (r.focus G x hx hl hs p rfl)).trans
        (Real.exp_le_exp.mpr (by linarith)))
  refine ⟨⟨G, hG, θ, hθ, ?_, ?_⟩⟩
  · intro v V hv
    have hl : ‖low (r.peak G) (r.stem G) v‖ ≤ exp V :=
      (low_norm_le _ _ _ (Real.exp_pos _).le).mpr fun i q h => hv _ _ (by omega)
    refine (bd v).trans (both (r.seed_cost G _ _ (hv p)) (B:=7*r.B+V) ?_
      (by linarith [r.unit]) (by linarith [r.unit]))
    exact product_bound le_rfl hl (norm_nonneg _) le_rfl
  · intro φ hf V hv
    obtain ⟨y, hy, ny⟩ := r.mem_tests G hf hv
    exact (gn _ hy).trans (product_bound le_rfl ny (norm_nonneg _) (by linarith))

def request (a : S.Index n) (j : r.Ticket a) : r.Request a j :=
  Classical.choice (r.has_request j)

end Run

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Lapis
