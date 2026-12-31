module

public import OAI.ArithmeticGeometry.Langlands.Sen.InertiaAPI
public import OAI.ArithmeticGeometry.Langlands.Depth
public import OAI.ArithmeticGeometry.Langlands.Sen.AxAPI
import Mathlib.FieldTheory.Galois.Infinite

/-! # Maintaining a positive ramification break -/

@[expose] public section

noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Sen.Ice

open NumberTheory.Langlands

variable {p : ℕ} [Fact p.Prime]

/-- Additive character to Z/pⁿ, given as a continuous function modulo pⁿ. -/
structure Ch (H : Subgroup (Gp p)) (n : ℕ) where
  q : H → ℚ_[p]
  cont : Continuous q
  deep (g) : Deep p (q g) 0
  add (g h) : Deep p (q (g*h) - (q g + q h)) n

def Ch.Near {H : Subgroup (Gp p)} {n} (c : Ch H n) (D : ℝ) : Prop :=
  ∃ x : Cp p, ∀ g : H, Deep p (g • x - x - algebraMap _ (Cp p) (c.q g)) (n + D)

abbrev Open (H : Subgroup (Gp p)) := IsOpen (H : Set (Gp p))

/--
Ramification input. H presented as absolute Galois group of a local field;
`high g a`: g in upper ramification at a times absolute ramification index.
* Ignite: if a character detects inertia mod p, some positive group detects.
* Heat: if detected mod p at group b, at b+a can find a value exactly of depth 1.
* Last: for a proper smaller open subgroup K, find last group not contained,
  and subsequent groups compare to groups of K with offset that break.
* Bound: if the character detected at a and approximated up to bounded depth loss
  by g(x)−x, then n is bounded.
-/
structure Fuel (p : ℕ) [Fact p.Prime] where
  Field : Subgroup (Gp p) → Type 1
  exists_field {H} : Open H → Nonempty (Field H)
  high {H} : Field H → H → ℝ → Prop
  ignite {H} (F : Field H) {n : ℕ} (hn : 2 ≤ n) (c : Ch H n) (g : H)
    (hg : (g : Gp p) ∈ AbsGal.inertia ℚ_[p]) (hc : Depth p (c.q g) 0) :
    ∃ a, 0 < a ∧ a ≤ 1 ∧ ∃ h, high F h a ∧ Depth p (c.q h) 0
  heat {H} (F : Field H) {n : ℕ} (hn : 2 ≤ n) (c : Ch H n)
    {a b : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hb : a ≤ b)
    (g) (hg : high F g b) (hc : Depth p (c.q g) 0) :
    ∃ h, high F h (b+a) ∧ Depth p (c.q h) 1
  last {H K} (F : Field H) (le : K ≤ H) (o : Open K)
    {a} (ha : 0 < a) (g : H) (hg : high F g a) (ng : (g : Gp p) ∉ K) :
    ∃ b, a ≤ b ∧ (∃ h : H, high F h b ∧ (h : Gp p) ∉ K) ∧
      ∃ L : Field K, ∀ t : H, high F t (b+a) →
        ∃ s : K, high L s a ∧ (s : Gp p) = (t : Gp p)
  bound (D : ℝ) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ {H} (F : Field H) (c : Ch H n), c.Near D →
      ∀ g, high F g a → ¬Depth p (c.q g) 0

structure Levels (p : ℕ) [Fact p.Prime] where
  H : ℕ → Subgroup (Gp p)
  op (n) : Open (H n)
  step (n) : H (n+1) ≤ H n
  D : ℝ
  witness (n) (hn : 2 ≤ n) (g : H n) (ng : (g : Gp p) ∉ H (n+1)) :
    ∃ c : Ch (H n) n, Depth p (c.q g) 0 ∧ c.Near D ∧
      ∀ (h : H n) (i : ℕ), Depth p (c.q h) i → (h : Gp p) ∉ H (n+i+1)

lemma rounds (U : Fuel p) (L : Levels p) (n : ℕ) (hn : 2 ≤ n)
    (g : L.H n) (hg : (g : Gp p) ∈ AbsGal.inertia ℚ_[p]) :
    (g : Gp p) ∈ L.H (n+1) := by
  by_contra ng
  obtain ⟨F⟩ := U.exists_field (L.op n)
  obtain ⟨c,hc,_,off⟩ := L.witness n hn g ng
  obtain ⟨a,ha,ha',h,hh,hc⟩ := U.ignite F hn c g hg hc
  have climb (m : ℕ) (hm : n ≤ m) :
      ∃ F : U.Field (L.H m), ∃ h : L.H m, U.high F h a ∧ (h : Gp p) ∉ L.H (m+1) := by
    induction m, hm using Nat.le_induction with
    | base => exact ⟨F,h,hh,off h 0 (by simpa)⟩
    | succ m hm ih =>
        obtain ⟨F,h,hh,nh⟩ := ih
        obtain ⟨b,hb,⟨k,hk,nk⟩,G,move⟩ := U.last F (L.step m) (L.op _) ha h hh nh
        obtain ⟨c,hc,_,off⟩ := L.witness m (hn.trans hm) k nk
        obtain ⟨t,ht,hct⟩ := U.heat F (hn.trans hm) c ha ha' hb k hk hc
        obtain ⟨s,hs,e⟩ := move t ht
        exact ⟨G,s,hs,by rw [e]; exact off t 1 (by simpa)⟩
  obtain ⟨N,hN⟩ := U.bound L.D ha ha'
  obtain ⟨F,h,hh,nh⟩ := climb _ (le_max_left n N)
  obtain ⟨c,hc,near,_⟩ := L.witness _ (le_max_of_le_left hn) h nh
  exact hN _ (le_max_right ..) F c near h hh hc

lemma depth_p_pow (p : ℕ) [Fact p.Prime] (n : ℕ) : Depth p ((p : ℚ_[p])^n) n := by
  rw [Depth, pRad, Real.rpow_neg (by positivity), Real.rpow_natCast, norm_pow,
    Padic.norm_p, inv_pow]

lemma snap {x : ℚ_[p]} {n : ℕ} (h : Deep p x n) (k : ¬Deep p x (n+1)) :
    Depth p x n := by
  have hx : x ≠ 0 := by rintro rfl; simp at k
  have hval : Depth p x x.valuation := by
    rw [Depth, Padic.norm_eq_zpow_neg_valuation hx, pRad, ← Int.cast_neg, Real.rpow_intCast]
  have a : (n : ℤ) ≤ x.valuation := by exact_mod_cast hval.deep_iff.mp h
  have b : x.valuation < n + 1 := by
    rw [hval.deep_iff, not_le] at k
    exact_mod_cast k
  exact hval.depth_iff.mpr (by exact_mod_cast (show x.valuation = n by omega))

lemma ax [AxAPI] (K : IntermediateField ℚ_[p] (QpBar p))
    {d : ℝ} {x : Cp p} (h : ∀ g : K.fixingSubgroup, Deep p (g • x - x) d) :
    ∃ y : K, Deep p (x - algebraMap _ (Cp p) y) (d-2) := by
  obtain ⟨y,hy⟩ := AxAPI.cp K (pRad_pos p d) h
  refine ⟨y, hy.trans ?_⟩
  rw [sub_eq_add_neg, pRad_add, mul_comm, show pRad p (-2) = (p : ℝ)^2 by norm_num [pRad]]

lemma ax_fixed [AxAPI] {H : Subgroup (Gp p)} (o : Open H)
    {d : ℝ} {x : Cp p} (h : ∀ g : H, Deep p (g • x - x) d) :
    ∃ y : Cp p, Deep p (x-y) (d-2) ∧ ∀ g : H, g • y = y := by
  obtain ⟨K,e⟩ : ∃ K : IntermediateField ℚ_[p] (QpBar p), K.fixingSubgroup = H :=
    ⟨_, InfiniteGalois.fixingSubgroup_fixedField ⟨H,H.isClosed_of_isOpen o⟩⟩
  subst H
  obtain ⟨y,hy⟩ := ax K h
  exact ⟨_,hy,fun _ => Cp.fixing_smul_algebraMap ..⟩

end OAI.ArithmeticGeometry.Langlands.Sen.Ice
