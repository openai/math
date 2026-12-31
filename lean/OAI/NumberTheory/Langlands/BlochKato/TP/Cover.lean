module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ProLattice.Disk

/-! # Cost transfer and lattice covering -/

@[expose] public section

noncomputable section
open Set Filter
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace TanShift

variable {E : Point} (T : TanShift E)
variable {X : Type} [MulAction E.M X] [Nonempty X]

theorem le_cost {P Q : ℕ → Set X} {c : ℝ≥0∞}
    (hp : ∀ᶠ i in hyperfilter ℕ, E.Stable (P i))
    (hq : ∀ᶠ i in hyperfilter ℕ, E.Stable (Q i))
    (h : ∀ᶠ i in hyperfilter ℕ, E.h (P i) (Q i) ≤ c) :
    T.target.h (T.set P) (T.set Q) ≤ c :=
  le_of_tendsto (T.tendsto_h hp hq) (by simpa)

theorem le_cost_univ {Q : ℕ → Set X} {c : ℝ≥0∞}
    (hq : ∀ᶠ i in hyperfilter ℕ, E.Stable (Q i))
    (h : ∀ᶠ i in hyperfilter ℕ, E.h univ (Q i) ≤ c) :
    T.target.h univ (T.set Q) ≤ c := by
  rw [← T.set_univ]
  exact T.le_cost (Eventually.of_forall fun _ => Point.stable_univ) hq h

end TanShift

namespace ProLattice

variable {E : Point}
variable {X : Type} [AddCommGroup X] [Module E.R X]
variable {Y : Type} [AddCommGroup Y] [Module E.R Y]

/-- The sum of the range and P. -/
def tube (f : Y →ₗ[E.R] X) (P : Set X) : Set X :=
  {x | ∃ y : Y, x - f y ∈ P}

lemma tube_mono {P Q : Set X} (f : Y →ₗ[E.R] X) (h : P ⊆ Q) :
    tube f P ⊆ tube f Q :=
  fun _ ⟨y,hy⟩ => ⟨y,h hy⟩

lemma tube_stable (f : Y →ₗ[E.R] X) {P : Set X} (h : E.Stable P) :
    E.Stable (tube f P) := by
  rintro m x ⟨y,hy⟩
  refine ⟨m • y,?_⟩
  rw [E.equivar_linearMap, ← smul_sub]
  exact h m hy

variable (T : TanShift E) (f : ℕ → Y →ₗ[E.R] X)
variable {P : ℕ → Set X}

lemma tube_set_eq (hp : ∀ᶠ i in hyperfilter ℕ, E.Stable (P i)) :
    T.set (fun i => tube (f i) (P i)) = tube (T.lin f) (T.set P) := by
  have h (x : T.copy X) (y : T.copy Y) :
      ∀ᶠ ω in T.env, T.rep (x - T.lin f y) ω = T.rep x ω - f (T.idx ω) (T.rep y ω) := by
    filter_upwards [T.rep_sub x (T.lin f y),T.rep_lin f y] with ω a b
    rw [a,b]
  ext x
  rw [T.mem_set]
  constructor
  · intro hx
    obtain ⟨y,hy⟩ := T.solve (fun i => {p : X × Y | p.1 - f i p.2 ∈ P i}) (by
      filter_upwards [hp] with i hi
      change E.Stable ((fun p : X × Y => p.1 - f i p.2) ⁻¹' P i)
      apply hi.preimage
      intro m p
      simp only [Prod.smul_fst, Prod.smul_snd, smul_sub]
      rw [E.equivar_linearMap]) x hx
    refine ⟨y,T.mem_set.mpr ?_⟩
    filter_upwards [h x y,hy] with ω e hy
    rw [e]; exact hy
  · rintro ⟨y,hy⟩
    filter_upwards [T.mem_set.mp hy,h x y] with ω hy e
    rw [e] at hy
    exact ⟨_,hy⟩

lemma tube_cost {c : ℝ≥0∞} (hp : ∀ᶠ i in hyperfilter ℕ, E.Stable (P i))
    (h : ∀ᶠ i in hyperfilter ℕ, E.h univ (tube (f i) (P i)) ≤ c) :
    T.target.h univ (tube (T.lin f) (T.set P)) ≤ c := by
  rw [← tube_set_eq T f hp]
  exact T.le_cost_univ (hp.mono fun _ => tube_stable _) h

end ProLattice

namespace ProLattice

variable {E : Point}
variable {X : Type} [AddCommGroup X] [Module E.R X]
variable {Y : Type} [AddCommGroup Y] [Module E.R Y]

variable (A : ProLattice E X) (B : ProLattice E Y) (T : TanShift E)

lemma pre_cost (u : Set (A.Fiber T)) :
    T.target.h univ u = T.target.h univ (A.proj T ⁻¹' u) := by
  rw [(T.target.equivar_linearMap _).h_preimage,image_univ,
    (A.proj_surjective T).range_eq]

def margin (H : ℝ) : ℝ := (A.C:ℝ)^2 * H^A.C

lemma one_margin {H : ℝ} (hH : 1 ≤ H) : 1 ≤ A.margin H :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ A.C_one) (one_le_pow₀ hH)

theorem lat_cover {H : ℝ} (hH : 2 ≤ H) :
    T.target.h univ {x : A.Fiber T | ∃ y, x - A.lat T y ∈ A.disk T (A.margin H)}
      ≤ ENNReal.ofReal (A.v/H) := by
  have hp : 0 < H^A.C := by positivity
  have h : T.target.h univ (tube (weight T X) (A.raw T (H^A.C)))
      ≤ ENNReal.ofReal (A.v/H) := by
    refine tube_cost T _ (A.raw_stable₀ hp) (Eventually.of_forall fun i => ?_)
    change E.h univ {x | ∃ y, x - (2^i : ℕ) • y ∈
      A.ball (H^A.C * (↑(2^i:ℕ) : ℝ))} ≤ _
    push_cast
    exact A.dyadic i hH
  rw [pre_cost]
  refine (T.target.h_mono Subset.rfl ?_).trans h
  rintro x ⟨y,hy⟩
  exact ⟨y,_,A.raw_tight T hp hy,map_sub _ _ _⟩

lemma lin_nsmul (n : ℕ) :
    T.lin (X := fun _ => X) (fun _ => n • LinearMap.id) = n • LinearMap.id :=
  LinearMap.ext fun x => T.extend_eq_iff _ _ _ |>.mpr
    ((rep_copy_nsmul T x n).mono fun _ => Eq.symm)

lemma copy_cover {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 < c) :
    ∃ r : ℝ, 1 ≤ r ∧ T.target.h univ
      (tube (E := T.target) (n • LinearMap.id) (T.cset (A.ball r))) ≤ .ofReal c := by
  obtain ⟨r,hr,h⟩ := A.cover hn hc
  refine ⟨r,hr,?_⟩
  rw [← lin_nsmul]
  exact tube_cost T _ (Eventually.of_forall fun _ => A.stable hr)
    (Eventually.of_forall fun _ => h)

lemma cset_tiny {r : ℝ} (hr : 1 ≤ r) : T.cset (A.ball r) ⊆ (A.tiny T : Set _) :=
  fun _ hx => (A.tiny_raw_iff T).mpr fun _ hs =>
    T.set_mono ((eventually_scale hs r).mono fun _ => A.mono hr) hx

lemma eq_zero_of_small {c : ℝ≥0∞} (h : ∀ ε : ℝ, 0 < ε → c ≤ .ofReal ε) : c = 0 := by
  apply nonpos_iff_eq_zero.mp
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  simpa using h ε (by exact_mod_cast hε)

lemma cost_nsmul {n : ℕ} (hn : 0 < n) :
    T.target.h univ (range fun x : A.Fiber T => n • x) = 0 := by
  rw [pre_cost]
  apply eq_zero_of_small
  intro ε hε
  obtain ⟨r,hr,h⟩ := A.copy_cover T hn hε
  refine (T.target.h_mono Subset.rfl ?_).trans h
  rintro x ⟨y,hy⟩
  refine ⟨A.proj T y,?_⟩
  change n • _ = _
  rw [eq_comm, ← sub_eq_zero, ← map_nsmul, ← map_sub, proj_zero]
  exact A.cset_tiny T hr hy

end ProLattice
end OAI.NumberTheory.Langlands.BlochKato.TP
