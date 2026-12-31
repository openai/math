module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Gauge.Persist
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Mileage

/-!
# Depth in caps: arithmetic lemmas

Work with depth variable t (mass, relative to the start D).
Later the integer filtration samples at multiples of D;
traveling switches multiplies depth including the start.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open Gauge
variable {R : Type} [Ring R] {X Y : Type}
  [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
variable {p : ℕ} {U : Submodule R X} {z : Module.End R X}

/-- On bounded bands the high factors are isomorphisms rationally;
we need only injectivity. -/
lemma reflects_band
    (stay : ∀ x ∈ U, z x ∈ U) (nil : ∃ n : ℕ, ∀ x, (z^n) x ∈ U)
    (sep : ∀ x, p • x ∈ U → x ∈ U)
    (l : List ℕ) (hl : ∀ k ∈ l, 2 ≤ k) (x : X)
    (h : high p z l x ∈ U) : x ∈ U := by
  have sp (m : ℕ) (y) (hy : y ∈ U) : (z^m) y ∈ U := by
    induction m with
    | zero => simpa using hy
    | succ m ih => rw [pow_succ']; exact stay _ ih
  induction l with
  | nil => rwa [high_nil] at h
  | cons k l ih =>
    apply ih (fun a ha => hl a (by simp [ha]))
    rw [high_cons] at h
    let y := high p z l x
    change (z^k) y - p • y ∈ U at h
    obtain ⟨n,d⟩ := nil
    suffices ∀ (i m : ℕ), n ≤ i+m → (z^m) y ∈ U by
      simpa using this n 0 le_rfl

    intro i
    induction i with
    | zero =>
      intro m a
      obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le (show n ≤ m by omega)
      rw [pow_add]
      exact d _
    | succ i ih =>
      intro m a
      have s := sp m _ h
      rw [map_sub,map_nsmul] at s
      have big := hl k (by simp)
      specialize ih (m+k) (by omega)
      rw [pow_add] at ih
      apply sep
      exact (U.sub_mem_iff_right ih).mp s

structure Climb (F : ℝ → Submodule R X) (z : Module.End R X) (a b : ℝ) : Prop where
  pos : 0 < a
  nonneg : 0 ≤ b
  send (n : ℕ) (t) : 0 ≤ t → t ≤ n*a → ∀ x, (z^n) x ∈ F t
  got (n : ℕ) (t : ℝ) : n*b ≤ t → F t ≤ LinearMap.range (z^n)

def altimeter (F : ℝ → Submodule R X) (D : ℝ) (n : ℕ) := F (n*D)

def Gains (F : ℝ → Submodule R X) (G : ℝ → Submodule R Y)
    (f : X →ₗ[R] Y) (D r : ℝ) : Prop :=
  ∀ s t, 0 ≤ s → 0 ≤ t → D+t ≤ r*(D+s) → ∀ x ∈ F s, f x ∈ G t

variable {F : ℝ → Submodule R X} {G : ℝ → Submodule R Y} {a b D r : ℝ}
  {w : Module.End R Y} {f : X →ₗ[R] Y}


lemma Climb.deep (h : Climb F z a b) {t} (ht : 0 ≤ t) :
    ∃ k : ℕ, ∀ x, (z^k) x ∈ F t := by
  obtain ⟨k,hk⟩ := exists_nat_gt (t/a)
  exact ⟨k,h.send k t ht ((div_lt_iff₀ h.pos).mp hk).le⟩

lemma Climb.depthZ (h : Climb F z a b) {A : Gauge R p X}
    (hD : 0 < D)
    (dp : A.Depth (altimeter F D)) (iso : A.IsoBall A z) (co : A.Complete) :
    A.DepthZ (altimeter F D) z where
  toDepth := dp
  iso := iso
  complete := co
  pow_deep n := h.deep (by positivity)
  deep_pow k := by
    obtain ⟨n,hn⟩ := exists_nat_gt (k*b/D)
    exact ⟨n,h.got k _ ((div_lt_iff₀ hD).mp hn).le⟩

lemma Gains.jump (g : Gains F G f D r)
    (hD : 0 ≤ D) (hr : 3 ≤ r) (n k : ℕ) (hk : k ≤ n+2) :
    ∀ x ∈ altimeter F D n, f x ∈ altimeter G D k := by
  apply g (n*D) (k*D) (by positivity) (by positivity)
  have : (k : ℝ) ≤ n+2 := by exact_mod_cast hk
  have m := mul_le_mul_of_nonneg_right hr (show 0 ≤ D + n*D by positivity)
  linarith [mul_le_mul_of_nonneg_right this hD, show 0 ≤ n*D by positivity]


lemma Gains.speed (g : Gains F G f D r)
    (hx : Climb F z a b) (hy : Climb G w a b)
    (ratio : b ≤ r*a) (k : ℕ) (price : k*b ≤ (r-1)*D) (n : ℕ) (x) :
    f ((z^n) x) ∈ LinearMap.range (w^(n+k)) := by
  apply hy.got (n+k) _ le_rfl
  have pa := hx.pos
  have pb := hy.nonneg
  apply g (n*a) _ (by positivity) (by positivity)
  · rw [Nat.cast_add]
    linarith [mul_le_mul_of_nonneg_left ratio (Nat.cast_nonneg' n)]
  · exact hx.send n _ (by positivity) le_rfl _

namespace Route

open CMP

def climb (R : Route) (t : ℝ) := blanket R.S (R.D+t)

lemma climb_zero (R : Route) : R.climb 0 = R.cold := by simp [climb,cold]

lemma cold_le_climb (R : Route) {t} (ht : 0 ≤ t) : R.cold ≤ R.climb t :=
  blanket_mono R.S (le_add_of_nonneg_right ht)

lemma climb_here (R : Route) (t) : Here R.S (R.climb t) := blanket_here _ _

end Route


end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
