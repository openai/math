module
public import OAI.NumberTheory.EllipticRank.SAM.Unroll
public import OAI.NumberTheory.EllipticRank.SAM.Marks

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}

open scoped Clock
variable {I : NSA.Obj.{0}}

/-- A relaxed-start exact midpoint program run. -/
structure Trace (c : Clock G) (n : ℕˢ) (a b : ℕˢ → I → I)
    (X : I → V.Flag) (Y : ℕˢ → I → V.Flag) : Prop where
  lic : Legal Y
  within (t i) : (Y t i).Within 0 1
  holds {g} : (∀ i, Holds g (X i)) → ∀ t i, Holds g (Y t i)
  zero (i) : (Y 0 i).d (X i) ^ 2 ≺ₐ[c.d] 1 ∧
    (n = c.L → (Y 0 i).d (X i) ^ 2 ≺ₐ[G.res c.S] 1)
  step (t) : t < n → ∀ i, Y (t+1) i = (Y t (a t i)).mid (Y t (b t i))

namespace Trace
open _root_.OAI.NumberTheory.EllipticRank.SAM.Tree Marks

abbrev Link (I : NSA.Obj.{0}) := fixed ℕ ⟶ᵢ I ⟶ᵢ I

@[internal] def rule (a b : Link I) (s M : ℕˢ) : Rule (I ×ᵢ fixed ℕ) (Rung M) :=
  ★(fun t ik j d =>
    let m := s * 2^t
    let k := ik.2
    let l := max (k-m) (min k (min m j.val))
    if d then (b t ik.1,k-l) else (a t ik.1,l))

theorem target_properties (a b : Link I) (s M n : ℕˢ) (p : Path n (Rung M))
    (i : I) (k l : ℕˢ) (h : k ≤ l) :
    let x := target (rule a b s M) p (ipair i k)
    let y := target (rule a b s M) p (ipair i l)
    ifst x = ifst y ∧ isnd x ≤ isnd y ∧ (k = 0 → isnd x = 0) := by
  dsimp
  revert i k l h; standardize; intro i k l h
  generalize p.val = q
  induction q generalizing i k l with
  | nil => exact ⟨rfl,h,id⟩
  | cons z q ih =>
    rcases z with ⟨j,d⟩
    cases d <;> simp only [target',Bool.false_eq_true, ↓reduceIte] <;>
      refine (fun e => ⟨e.1,e.2.1,fun k0 => e.2.2 ?_⟩) (ih _ _ _ (by omega)) <;> omega

variable (c : Clock G)

private theorem size [c.Fast] (n : ℕˢ) (w : (n : ℝˢ) ≼ c.t)
    (t : ℕˢ) (h1 : (t : ℝˢ) ≼ (c.t : ℝˢ)^2)
    (h2 : (t : ℝˢ)*n ≼ (c.t : ℝˢ)^2) :
    let M := ((2:ℕˢ)^t) * 2^n
    G.Small (Rung M) ∧ G.Small (Path n (Rung M)) := by
  let M := ((2:ℕˢ)^t) * 2^n
  have e : M = 2^(t+n) := by unfold M; standardize; rw [pow_add]
  change G.Small (Rung M) ∧ G.Small (Path n (Rung M))
  have m : G.Mod M := e ▸ c.depth _ (by xrtrop +cash)
  constructor
  · apply Scale.small_hFin; xrtrop +cash
  apply small
  rw [hcard_hFin]
  have h : ((M+1)*2+1)^n ≤ 2^((t+n+3)*n) := by
    rw [e]; generalize t+n = a
    standardize
    rw [pow_mul,pow_add]
    apply Nat.pow_le_pow_left
    have : 0 < 2^a := by positivity
    norm_num; omega
  have := c.depth ((t+n+3)*n) (by xrtrop +cash)
  trop [(hnatCast_le (α:=ℝ)).mpr h]

/-- Execute midpoint programs via lattice unrolling of `Marks.Shows.merge`
and `Tree.game`. Use finer initial discretization (for later width estimates)
at depth `c.L` than at general depth. Slot monotonicity (propagated to
leaves via `target_properties`) yields marks monotonicity directly,
without induction in HX. -/
theorem run [c.Fast] (n : ℕˢ) (w : (n : ℝˢ) ≼ c.t)
    (a b : Link I) (X : I → V.Flag) (lX : Legal X) (bX : ∀ i, (X i).Within 0 1)
    (vol : V.dim ≼ₐ[c.d] 1) :
    ∃ Y, Trace c n (fun t i => a t i) (fun t i => b t i) X Y := by
  obtain ⟨s,light,kind⟩ :
      ∃ s, (G.Small (Rung (s * 2^n)) ∧ G.Small (Path n (Rung (s * 2^n)))) ∧
        (s = c.M ∨ s = c.S ∧ n ≠ c.L) := by
    by_cases h : n = c.L
    · subst n
      exact ⟨c.M,size c _ w (c.L*c.g^2) (by xrtrop +cash) (by xrtrop +cash),Or.inl rfl⟩
    · exact ⟨c.S,size c _ w c.t (by trop) (by trop),Or.inr ⟨rfl,h⟩⟩
  let m (t : ℕˢ) := s * 2^(min t n)
  let M := s * 2^n
  have sp : 0 < s := by rcases kind with rfl|⟨rfl,_⟩ <;> xrtrop +cash
  have m0 : m 0 = s := by unfold m; standardize; simp
  have bound t : m t ≤ M := by unfold m M; standardize; gcongr ; simp
  have : G.Small (Rung M) := light.1
  have : G.Small (Path n (Rung M)) := light.2
  let U (q : I ×ᵢ fixed ℕ) := (X (ifst q)).cut (tick s (isnd q))
  have lU : Legal U := by legal
  let r := rule a b s M
  let A t i k := game n r U (min t n) (ipair i k)
  have prop := target_properties a b s M n
  have mk t i : Marks (m t) (A t i) := by
    refine ⟨?_,by legal,?_,?_⟩
    · unfold m; standardize with sp; positivity
    · intro k l h; apply game_mono _ _ _ lU
      intro p _
      obtain ⟨e,g,_⟩ := prop p i k l h
      unfold U; rw [e]
      apply Flag.antitone; standardize with g; gcongr
    · apply game_full _ _ _ lU _ (min_le_right ..)
      intro p _; unfold U
      apply (bX _).low
      rw [(prop p i 0 0 le_rfl).2.2 rfl]
      standardize; simp
  let Y t i := (mk t i).flag M
  have y t i : Shows (m t) (A t i) (Y t i) := (mk t i).shows M (bound _)
  refine ⟨Y,by legal,fun t i => (y t i).within,?_,?_,?_⟩
  · intro g hx t i
    apply (y t i).holds
    intro k; apply game_stable _ _ _ lU
    intro q; exact hx _ _
  · intro i
    have u := y 0 i
    rw [m0] at u
    have h k : A 0 i k = (X i).cut (tick s k) := by
      unfold A; rw [min_eq_left (by standardize; omega),game_zero n r U lU]; simp [U]
    have l := u.round (bX i) h
    rcases kind with rfl|⟨rfl,ne⟩
    · constructor
      · rtrop only [l,vol]
      intro; rtrop only [l,vol]
    · exact ⟨by rtrop only [l,vol], fun h => (ne h).elim⟩
  · intro t tn i
    have mt : m t = s * 2^t := by unfold m; rw [min_eq_left tn.le]
    have tn' : t+1 ≤ n := by standardize with tn; omega
    have j : m (t+1) = 2*m t := by
      rw [mt]; unfold m; rw [min_eq_left tn']; standardize; ring
    have z := y (t+1) i
    rw [j] at z
    apply (y t _).merge M (y t _) z (bound t)
    intro k
    unfold A
    rw [min_eq_left tn',min_eq_left tn.le,game_succ n r U lU _ tn,mt]
    congr! 4 <;> unfold r <;> standardize <;> rfl

end Trace
end OAI.NumberTheory.EllipticRank.SAM
