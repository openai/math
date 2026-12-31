module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Sharp
public import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Cuts

/-! # A reverse inequality from a compatible pair of lattices -/

@[expose] public section

noncomputable section
open Set Filter
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.BlochKato.TP


namespace Rail

open scoped NNReal

variable {E : Point}
variable {X : Type} [AddCommGroup X] [Module E.R X]
variable {Y : Type} [AddCommGroup Y] [Module E.R Y]

variable (A : ACloud E X) (B : ACloud E Y)
variable (f : X →ₗ[E.R] Y)

private lemma approx (a b : ℝ≥0) (ha : 0 < a) (hb : 0 < b) :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ m*b ≤ n*a ∧ n*a ≤ 2*(m*b) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (a/b)
  have mp : 0 < m := by
    exact_mod_cast lt_trans (show (0:ℝ≥0) < a/b by positivity) hm
  let n := ⌈m*b/a⌉₊
  refine ⟨m,n,mp,by unfold n; positivity, (div_le_iff₀ ha).mp (Nat.le_ceil _),?_⟩
  calc
    _ ≤ (m*b/a + 1) * a := mul_le_mul_left (Nat.ceil_lt_add_one zero_le).le _
    _ ≤ _ := by
      rw [add_mul,div_mul_cancel₀ _ ha.ne',one_mul,two_mul]
      exact add_le_add le_rfl ((div_lt_iff₀ hb).mp hm).le


lemma calibrate {s a : ℝ≥0} (ha : 0 < a) (hs : s+s ≤ a) (b : ℝ≥0) :
    E.h (B.ball b) (f '' A.ball b) ≤ E.h (B.ball a) (f '' A.ball s) := by
  rcases eq_or_lt_of_le (zero_le (a := b)) with h|hb
  · subst b
    refine le_trans ((B.stable 0).h_subset ?_).le zero_le
    rw [B.sep,A.sep]; simp
  obtain ⟨m,n,hm,hn,h,k⟩ := approx a b ha hb
  have ht : n*s ≤ m*b := by
    rw [← mul_le_mul_iff_of_pos_left (by norm_num : (0:ℝ≥0)<2)]
    refine le_trans ?_ k
    rw [mul_left_comm,two_mul]
    exact mul_le_mul_right hs _
  apply E.h_le.mpr
  intro y hy
  obtain ⟨z,hz,eq⟩ := B.root hn (B.mono h (B.nsmul m hy))
  refine E.payMono (E.le_h hz _) ?_
  rintro g ⟨x,hx,ex⟩
  obtain ⟨w,hw,ew⟩ := A.root hm (A.mono ht (A.nsmul n hx))
  refine ⟨w,hw,B.torsion hm ?_⟩
  dsimp only
  rw [← map_nsmul,ew,map_nsmul,ex,smul_comm n,eq,smul_comm m]


lemma bounded_bot {s : ℝ≥0} (hs : 0 < s) {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (h : ∀ r, E.h (A.ball r) (A.ball s) ≤ c) : A.tame = ⊥ := by
  apply A.rank_zero_iff.mp
  by_contra hn
  obtain ⟨n,hn⟩ := ENNReal.exists_nat_mul_gt hn hc
  apply hn.not_ge
  calc
    _ = A.rank * ENNReal.ofReal n := by simp [mul_comm]
    _ ≤ _ := (A.rank_mul n).trans (by rw [← A.h_mul hs]; exact h _)

/-- Kernel as cuts. -/
theorem cuts (B : ACloud E Y) : A.Cuts (fun x => f x = 0) := by
  -- B used
  refine
    { zero := map_zero f
      sub := by intro _ _ _ _ _ _ hx hy; rw [map_sub,hx,hy,sub_zero]
      desmul := ?_
      compact := ?_
      move := by intro x _ hx m; rw [E.equivar_linearMap,hx,smul_zero]
      reflect := ?_ }
  · intro _ _ _ hn _ h
    apply B.torsion hn
    simpa using h
  · intro r
    have g := A.stone.preimage B.stone (E.equivar_linearMap f) E.compact_zero
    exact A.stone.inter (A.compact r) g
  · intro x _ h
    have g := A.stone.preimage B.stone (E.equivar_linearMap f) E.compact_zero
    change x ∈ f ⁻¹' {0}
    exact E.valid.reflect A.stone g h


variable (P : Submodule E.R X) (Q : Submodule E.R Y)

/-- A lattice transference criterion.
`P`, `Q` are lattices. The map `f` intertwines them, is onto
modulo the lattices, is injective on bounded lattice vectors.
Only `P` needs a covering hypothesis, only `Q` needs separation.

The two cost hypotheses can be given at a single scale `s` each. -/
theorem run {s a : ℝ≥0} (hs : 0 < s) (hsa : s+s ≤ a)
    (maps : ∀ x ∈ P, f x ∈ Q) (onto : ∀ y, ∃ x, y - f x ∈ Q)
    (inj : ∀ r, ∀ x ∈ A.ball r, x ∈ P → f x = 0 → x = 0)
    (sep : ∀ y ∈ B.ball (a+a), y ∈ Q → y = 0)
    {c d : ℝ≥0∞} (fin : c+d ≠ ⊤)
    (cover : E.h univ {x | ∃ z ∈ A.ball s, x-z ∈ P} ≤ c)
    (forward : E.h (A.ball s) (f ⁻¹' B.ball a) ≤ d) :
    (∀ r, E.h (B.ball r) (f '' A.ball r) ≤ c+d) ∧
      ∀ x ∈ A.tame, f x = 0 → x = 0 := by
  have moveX {x : X} (m : E.M) (h : x ∈ P) : m • x ∈ P := P.smul_mem (E.of m) h
  have moveY {y : Y} (m : E.M) (h : y ∈ Q) : m • y ∈ Q := Q.smul_mem (E.of m) h

  have rescue (x y) (hy : y ∈ B.ball a) (h : y - f x ∈ Q) :
      E.cost {g | ∃ z ∈ A.ball s, g • x - z ∈ P ∧ f z = g • y} ≤ c+d := by
    apply E.payBind (E.h_le.mp cover _ (mem_univ x))
    rintro u ⟨z,hz,p⟩
    refine E.payMono (E.h_le.mp forward z hz) ?_
    intro v w
    have q : (v*u) • x - v • z ∈ P := by
      rw [mul_smul,← smul_sub]
      exact moveX _ p
    refine ⟨_,A.stable _ v hz,q,Eq.symm (sub_eq_zero.mp (sep _ (B.sub (B.stable _ (v*u) hy) w) ?_))⟩
    have g := Q.add_mem (moveY (v*u) h) (maps _ q)
    rwa [smul_sub,map_sub,E.equivar_linearMap,sub_add_sub_cancel] at g
  constructor
  · intro r
    refine (calibrate A B f (lt_of_lt_of_le (by positivity) hsa) hsa r).trans ?_
    apply E.h_le.mpr
    intro y hy
    obtain ⟨x,h⟩ := onto y
    exact E.payMono (rescue x y hy h) fun _ ⟨_,p,_,q⟩ => ⟨_,p,q⟩
  let k := cuts A f B
  have bot : k.space.tame = ⊥ := by
    refine bounded_bot k.space hs fin ?_
    intro r
    apply E.h_le.mpr
    intro x hx
    obtain ⟨p,q⟩ := k.ball.mp hx
    refine E.payMono (rescue x 0 (B.zero _) (by simp [q])) ?_
    rintro m ⟨z,hz,w,fz⟩

    rw [smul_zero] at fz
    have e := inj _ _ (A.sub (A.stable _ m p) hz) w (by
      rw [map_sub,E.equivar_linearMap,q,fz,smul_zero,sub_zero])
    rw [sub_eq_zero.mp e]
    exact k.ball.mpr ⟨hz,fz⟩
  intro x hx h
  have := k.tame.mpr ⟨hx,h⟩
  rwa [bot,Submodule.mem_bot] at this

end Rail
end OAI.NumberTheory.Langlands.BlochKato.TP
