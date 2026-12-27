module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Wild.Comparison
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.TameAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Cyclo
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArtinTrace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Start
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RamificationAbsolute

/-!
# Comparing wild codimensions via a residual congruence

The residual detection criterion for degree two and trivial
residual determinant on a pro-q subgroup is:
codimension two iff some residual trace differs from two.
To apply this to the finite lift even when p=2 we use a
determinant congruence (not just a trace congruence) on an
averaging operator.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Wild

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Common Filter Module IsUltrametricDist

variable {p : Nat.Primes} (σ : ℂ →+* Cp p)

def Match (x : ZMod p) (y : ℂ) :=
  ∀ m : ℤ, (m : ZMod p) = x → Agree σ m y

structure Lift (q : Nat.Primes) (σ : ℂ →+* Cp p)
    (r : GRep Gℚ (ZMod p)) (A : ArtinRep ℚ) : Prop where
  dim : A.dim = 2
  odd : A.character qbarConj = 0
  square (g) : LinearMap.det (A.ρ g) ^ 2 = 1
  two : q.val = 2 → ∀ᶠ p : Nat.Primes in cofinite, (p.val : ZMod 3) = 1 →
    LinearMap.det (A.ρ (Frob p)) = 1
  tr (g) : Match σ (r.tr g) (A.character g)
  det (g) : Match σ (r g).det (LinearMap.det (A.ρ g))


lemma Agree.trans {σ : ℂ →+* Cp p} {x y z} (h : Agree σ x y) (g : Agree σ y z) :
    Agree σ x z :=
  ⟨h.left, by
    rw [show σ x - σ z = (σ x - σ y) + (σ y - σ z) by ring]
    exact (norm_add_le_max ..).trans (max_le h.close g.close)⟩

namespace Match

variable {σ} {x z : ZMod p} {y w : ℂ}

lemma of_int {m : ℤ} (h : Agree σ m y) : Match σ m y :=
  fun _ e => (Agree.of_mod σ e).trans h

lemma int (m : ℤ) : Match σ m m := of_int (Agree.int σ m)
lemma nat (n : ℕ) : Match σ n n := by simpa using int (σ:=σ) n

lemma zero : Match σ 0 0 := by simpa using nat (σ:=σ) 0
lemma one : Match σ 1 1 := by simpa using nat (σ:=σ) 1

lemma add (h : Match σ x y) (g : Match σ z w) :
    Match σ (x+z) (y+w) := by
  obtain ⟨a,rfl⟩ := ZMod.intCast_surjective x
  obtain ⟨b,rfl⟩ := ZMod.intCast_surjective z
  rw [← Int.cast_add]; apply of_int
  rw [Int.cast_add]; exact (h a rfl).add (g b rfl)

lemma neg (h : Match σ x y) : Match σ (-x) (-y) := by
  obtain ⟨a,rfl⟩ := ZMod.intCast_surjective x
  rw [← Int.cast_neg]; apply of_int
  rw [Int.cast_neg]; exact (h a rfl).neg

lemma sub (h : Match σ x y) (g : Match σ z w) :
    Match σ (x-z) (y-w) := by
  simpa [sub_eq_add_neg] using h.add g.neg


lemma mul (h : Match σ x y) (g : Match σ z w) :
    Match σ (x*z) (y*w) := by
  obtain ⟨a,rfl⟩ := ZMod.intCast_surjective x
  obtain ⟨b,rfl⟩ := ZMod.intCast_surjective z
  rw [← Int.cast_mul]; apply of_int
  rw [Int.cast_mul]; exact (h a rfl).mul (g b rfl)

lemma eq_zero (h : Match σ x 0) : x = 0 := by
  obtain ⟨a,rfl⟩ := ZMod.intCast_surjective x
  have n := (h a rfl).close.trans_lt (norm_p_lt_one p)
  rw [map_zero, map_intCast, sub_zero,
    ← map_intCast (algebraMap ℚ_[p] (Cp p)),norm_algebraMap,norm_one,mul_one] at n
  rw [← map_intCast (algebraMap ℤ_[p] (ZMod p)), red_eq_zero]
  change ‖((a:ℤ_[p]) : ℚ_[p])‖ < _
  simpa using n

end Match


namespace Lift

variable {σ} {q : Nat.Primes} {r : GRep Gℚ (ZMod p)} {A : ArtinRep ℚ}

private lemma det_shift (hd : A.dim = 2) (x : End ℂ A) :
    LinearMap.det (x - 1) = LinearMap.det x - LinearMap.trace ℂ A x + 1 := by
  let b := Module.finBasisOfFinrankEq ℂ A hd
  rw [← LinearMap.det_toMatrix b,← LinearMap.det_toMatrix b,
    LinearMap.trace_eq_matrix_trace ℂ b,map_sub,LinearMap.toMatrix_one]
  simp [-LinearMap.det_toMatrix,Matrix.det_fin_two,Matrix.trace_fin_two]
  ring

variable (h : Lift q σ r A)
include h

private lemma trivial (g) (n : ℕ) (hn : (n:ZMod p) ≠ 0)
    (hp : A.ρ g ^ n = 1)
    (hd : (r g).det = 1)
    (hu : ∀ i : ℕ, r.tr (g^i) = 2) :
    A.ρ g = 1 := by
  let S k := ∑ i ∈ Finset.range k, A.ρ g ^ i
  have tr (k : ℕ) : Match σ (2*(k:ZMod p)) (LinearMap.trace ℂ A (S k)) := by
    induction k with
    | zero => simpa [S] using Match.zero (σ:=σ)
    | succ k ih =>
      rw [show S (k+1) = S k + A.ρ (g^k) by rw [map_pow]; exact Finset.sum_range_succ ..,
        Nat.cast_succ,mul_add,mul_one,map_add]
      exact ih.add ((hu k) ▸ h.tr _)

  have step k : S (k+1) - 1 = S k * A.ρ g := by
    rw [sub_eq_iff_eq_add]
    unfold S
    rw [Finset.sum_range_succ',pow_zero]
    simp [pow_succ,Finset.sum_mul]
  have d (k : ℕ) : Match σ ((k:ZMod p)^2) (LinearMap.det (S k)) := by
    induction k with
    | zero =>
      have : Nontrivial A := Module.nontrivial_of_finrank_pos
        (show 0 < A.dim by rw [h.dim]; decide)
      simpa [S] using Match.zero (σ:=σ)
    | succ k ih =>
      have e := det_shift h.dim (S (k+1))
      rw [step,map_mul] at e
      convert ((ih.mul (h.det g)).add (tr (k+1))).sub Match.one using 1
      · rw [hd,Nat.cast_succ]; ring
      · rw [e]; ring
  have u : IsUnit (S n) := by
    rw [LinearMap.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
    intro z
    exact (pow_ne_zero 2 hn) (Match.eq_zero (z ▸ d n))
  apply sub_eq_zero.mp
  apply u.mul_left_cancel
  rw [mul_zero]
  exact (geom_sum_mul _ _).trans (sub_eq_zero.mpr hp)


private lemma no_fixed {g} (hd : (r g).det = 1) (ht : r.tr g ≠ 2)
    (x : A) (hx : A.ρ g x = x) : x = 0 := by
  have m : Match σ ((r g).det - r.tr g + 1) (LinearMap.det (A.ρ g - 1)) := by
    rw [det_shift h.dim]
    exact ((h.det g).sub (h.tr g)).add Match.one
  have u : IsUnit (A.ρ g - 1) := by
    rw [LinearMap.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
    intro z
    rw [z,hd] at m
    exact ht (by linear_combination -m.eq_zero)
  apply (End.isUnit_iff _ |>.mp u).1
  rw [map_zero,LinearMap.sub_apply,hx,End.one_apply,sub_self]

variable (cy : r.Cyclo p) (hq : q ≠ p)
include cy hq

omit h in
private lemma det_one {g} (hg : g ∈ (ratPlace q).inertia) : (r g).det = 1 := by
  obtain ⟨σ,hσ,rfl⟩ := hg
  change (r (loc q σ)).det = 1
  rw [cy,cyc_loc,cyc_Iq hq hσ,Units.val_one,map_one]

lemma codim {t : ℝ} (ht : 0 < t) :
    open scoped Classical in
    A.codim (ratPlace q) t =
      if ∀ g ∈ (ratPlace q).absUpper t, r.tr g = 2 then 0 else 2 := by
  let S := (ratPlace q).absUpper t
  let V := (A.ρ.pull S.subtype).invariants
  have d (g) (hg : g ∈ S) : (r g).det = 1 :=
    det_one cy hq ((ratPlace q).absUpper_le _ hg)

  change (A.dim:ℝ) - finrank ℂ V = _
  split
  · next e =>
    have hv : V = ⊤ := by
      apply eq_top_iff.mpr
      rintro x - ⟨g,hg⟩
      obtain ⟨w,hw,ew⟩ := hg
      let : TopologicalSpace (End ℂ A) := ⊥
      let : DiscreteTopology (End ℂ A) := ⟨rfl⟩
      let φ : Gq q →ₜ* End ℂ A :=
        ContinuousMonoidHom.comp ⟨A.ρ,A.continuous⟩ (loc q)
      obtain ⟨n,hn⟩ := Wq_pow_discrete φ (w:=w) (localUpper_le_wild _ ht hw)
      have nz : (q.val : ZMod p) ≠ 0 :=
        fun z => hq (Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.prop q.prop).mp
          ((CharP.cast_eq_zero_iff _ p.val _).mp z)).symm)
      have hg : g ∈ S := ⟨w,hw,ew⟩
      change A.ρ g x = x
      rw [h.trivial g (q.val ^ n) (by rw [Nat.cast_pow]; exact pow_ne_zero _ nz)
        (by rw [← ew]; exact hn) (d g hg) (fun i => e _ (S.pow_mem hg _))]
      rfl
    rw [hv,finrank_top]
    exact sub_self _
  · next e =>
    push Not at e
    obtain ⟨g,hg,ne⟩ := e
    have hv : V = ⊥ := eq_bot_iff.mpr fun x hx =>
      h.no_fixed (d g hg) ne x (hx ⟨g,hg⟩)
    simp [hv,h.dim]


private lemma swan_cases :
    A.swan (ratPlace q) = 0 ∨ A.fixedDim (ratPlace q) = 0 := by
  by_cases ne : ∃ g ∈ (ratPlace q).inertia, r.tr g ≠ 2
  · obtain ⟨g,hg,ng⟩ := ne
    right
    rw [ArtinRep.fixedDim,Submodule.finrank_eq_zero,eq_bot_iff]
    exact fun x hx => h.no_fixed (det_one cy hq hg) ng x (hx ⟨g,hg⟩)
  left
  push Not at ne
  unfold ArtinRep.swan
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (g:=fun _ => 0)]
  · simp
  · intro t ht
    rw [h.codim cy hq ht,_root_.ite_eq_left (fun g hg => ne g ((ratPlace q).absUpper_le _ hg))]

lemma testable : Testable A q where
  dim := h.dim
  odd := h.odd
  det := h.square
  two := h.two
  high e := by
    rcases h.swan_cases cy hq with hs|hd
    · have t : 2 < (A.N.factorization q : ℝ) := by exact_mod_cast e
      rw [A.factorization_N,A.conductor_split,h.dim,hs] at t
      push_cast at t
      linarith [Nat.cast_nonneg (α:=ℝ) (A.fixedDim (ratPlace q))]
    · exact hd

lemma level : max 2 (A.N.factorization q : ℝ) = 2 + A.swan (ratPlace q) := by
  rw [A.factorization_N,A.conductor_split,h.dim]
  push_cast
  rcases h.swan_cases cy hq with hs|hd
  · simp [hs]
  · simpa [hd] using A.swan_nonneg (ratPlace q)

end Lift
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Wild
