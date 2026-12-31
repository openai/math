module

public import OAI.ArithmeticGeometry.Langlands.LAND.Polish
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Clip
import OAI.NumberTheory.Langlands.RepeatBasic

/-! # Double the board to find a gate-invariant center, then descend. -/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Filter
open scoped Topology Classical

namespace OAI.ArithmeticGeometry.Langlands.LAND


open NumberTheory.Langlands.ArithmeticIntersections.Sep

variable {E : Type} [NormedAddCommGroup E]
    {I : Type} [Finite I] {n : ℕ}

namespace Double

open NumberTheory.Langlands

local notation "D" => I ⊕ I
local notation "W" => Word n I
local notation "V" => Word n (I ⊕ I)

def color (y : I → E) : (D) → E := Sum.elim (fun _ ↦ 0) y
def eqv : V ≃ W × W := Equiv.sumArrowEquivProdArrow _ _ _
def pair (g h : MatIso W W) : MatIso V V :=
  (g.kronecker h).pull eqv eqv
def lift (h : MatIso W W) : MatIso V V := pair (.refl _) h

private lemma local_refl (p : I → Prop) : Local p (MatIso.refl W) where
  zero a b i _ h := by
    rw [MatIso.mat_refl, Matrix.one_apply_ne]
    exact fun e ↦ h (congrFun e i)
  same a b a' b' hon hoff := by
    have : a = b ↔ a' = b' := by
      rw [funext_iff, funext_iff]
      apply forall_congr'
      intro i
      by_cases h : p i
      · rw [(hon i h).1, (hon i h).2]
      · rw [(hoff i h).1, (hoff i h).2]
        simp
    simp [MatIso.mat_refl, Matrix.one_apply, this]

private lemma mat_pair (f g : MatIso W W) (a b : V) :
    (pair f g).mat a b = f.mat (a ∘ Sum.inl) (b ∘ Sum.inl) * g.mat (a ∘ Sum.inr) (b ∘ Sum.inr) := by
  rw [pair, MatIso.mat_pull, MatIso.mat_kronecker]
  rfl

private lemma pair_local {f g : MatIso W W} {p : D → Prop}
    (hf : Local (p ∘ Sum.inl) f) (hg : Local (p ∘ Sum.inr) g) : Local p (pair f g) where
  zero a b i hi h := by
    rw [mat_pair]
    cases i with
    | inl i => rw [hf.zero _ _ i hi h, zero_mul]
    | inr i => rw [hg.zero _ _ i hi h, mul_zero]
  same a b a' b' hon hoff := by
    rw [mat_pair, mat_pair]
    exact congrArg₂ (· * ·)
      (hf.same _ _ _ _ (fun _ ↦ hon _) (fun _ ↦ hoff _))
      (hg.same _ _ _ _ (fun _ ↦ hon _) (fun _ ↦ hoff _))

variable {y : I → E}

private lemma pair_blank (f : MatIso W W) : Local (fun i ↦ color y i = 0) (pair f (.refl _)) := by
  refine pair_local ?_ (local_refl _)
  exact ⟨fun _ _ _ h ↦ (h rfl).elim, fun _ _ _ _ h _ ↦
    congrArg₂ f.mat (funext fun i ↦ (h i rfl).1) (funext fun i ↦ (h i rfl).2)⟩

private lemma lift_local {g : MatIso W W} {v : E} (h : Local (fun i ↦ y i = v) g) :
    Local (fun i ↦ color y i = v) (lift g) :=
  pair_local (local_refl _) h

private def rel (σ : Equiv.Perm I) : Equiv.Perm (D) := Equiv.sumCongr (.refl _) σ

private lemma lift_move (σ : Equiv.Perm I) : lift (move n σ) = move n (rel σ) := by
  ext a b
  let b' := (Equiv.arrowCongr (rel σ) (Equiv.refl _)) b
  have e : a = b' ↔ a ∘ Sum.inl = b ∘ Sum.inl ∧
      a ∘ Sum.inr = (Equiv.arrowCongr σ (Equiv.refl _)) (b ∘ Sum.inr) := by
    change a = b' ↔ (eqv a).1 = (eqv b').1 ∧ (eqv a).2 = (eqv b').2
    simp [← Prod.ext_iff]
  rw [lift, mat_pair, move, move, MatIso.mat_refl, Matrix.one_apply,
    MatIso.mat_ofEquiv_apply, MatIso.mat_ofEquiv_apply, e]
  split_ifs <;> simp_all

omit [Finite I] in
private lemma rel_invol {σ : Equiv.Perm I} (h : Function.Involutive σ) :
    Function.Involutive (rel σ) := by
  rintro (i|i)
  · rfl
  · exact congrArg Sum.inr (h i)

private lemma rel_travel (σ : Equiv.Perm I) : travel (color y) (rel σ) = travel y σ := by
  cases nonempty_fintype I
  simp [travel, finsum_eq_sum_of_fintype, Fintype.sum_sum_type, rel, color]

omit [Finite I] in
private lemma rel_swaps {σ : Equiv.Perm I} {k : ℕ} {a b : E} (h : Swaps y σ k a b) :
    Swaps (color y) (rel σ) k a b where
  invol := rel_invol h.invol
  ne := h.ne
  pairs := by
    rintro (i|i) hi
    · exact (hi rfl).elim
    · exact h.pairs i (fun e ↦ hi (congrArg Sum.inr e))
  pos := h.pos
  count := by
    rw [← h.count]
    symm
    apply Nat.card_congr
    refine Equiv.ofBijective (fun i ↦ ⟨.inr i.val, ?_, i.property.2⟩) ⟨?_, ?_⟩
    · exact fun e ↦ i.property.1 (Sum.inr.inj e)
    · exact fun _ _ e ↦ Subtype.ext (Sum.inr.inj (congrArg Subtype.val e))
    · rintro ⟨i|i, h', c⟩
      · exact (h' rfl).elim
      · exact ⟨⟨i, fun e ↦ h' (congrArg Sum.inr e), c⟩, rfl⟩


private lemma exch :
    (move n (Equiv.sumComm I I)).trans (.ofEquiv eqv) =
      (MatIso.ofEquiv eqv).trans (.ofEquiv (Equiv.prodComm ..)) := by
  rw [move, ← MatIso.ofEquiv_trans, ← MatIso.ofEquiv_trans]
  rfl

variable {C : Ac.{0}} [Tensor C] [Rows C] [QLinear C]
    {S : LMS C} {A : Row C} {x x' : S (A.reps (Word n I))} {w v : S (A.reps (Word n (I ⊕ I)))}

private lemma pair_action (f g : MatIso W W) (w : S (A.reps V)) :
    S.gate (.ofEquiv eqv) (S.gate (pair f g) w) =
      S.gate (f.kronecker g) (S.gate (.ofEquiv eqv) w) := by
  simp [pair, MatIso.pull_eq, ← S.gate_trans, MatIso.trans_assoc, MatIso.ofEquiv_symm]

private def Model (x : S (A.reps W)) (w : S (A.reps V)) :=
  S.tile W x = S.gate (.ofEquiv eqv) w

private lemma Model.gate (h : Model x w) (g) : Model (S.gate g x) (S.gate (lift g) w) := by
  rw [Model, lift, pair_action, ← h, S.gate_tile]

private lemma Model.move (h : Model x w) (σ) :
    Model (S.gate (move n σ) x) (S.gate (move n (rel σ)) w) := by
  rw [← lift_move]
  exact h.gate _

private lemma Model.rep (c : S A) : Model (S.rep W c) (S.rep V c) := by
  rw [Model, S.tile_rep, S.gate_rep]

private lemma Model.zero : Model (0 : S (A.reps W)) 0 := by simp [Model]

private lemma Model.shift (h : Model x w) (t) : Model (shift x t) (shift w t) := by
  rw [Model, S.tile_shift, h, S.gate_shift]

private lemma Model.dist (h : Model x w) (k : Model x' v) : dist x x' = dist w v := by
  rw [← S.dist_tile W, h, k, S.dist_gate]

private lemma Model.gap (h : Model x w) (k : Model x' v) : gap x x' = gap w v := by
  rw [← S.gap_tile W, h, k, S.gap_gate]

private lemma Model.le (h : Model x w) (k : Model x' v) : x ≤ x' ↔ w ≤ v := by
  rw [← S.tile_le_tile W, h, k, S.gate_le_gate]

private lemma Model.near (h : Model x w) (k : Model x' v) {H d} : Near H d x x' ↔ Near H d w v := by
  simp [Near, h.gap (k.shift H), k.gap (h.shift H)]


private lemma modeled [RepDescent.{0}] {M : ℝ}
    (lo : shift 0 (-M) ≤ w) (hi : w ≤ shift 0 M)
    (blank : ∀ g, Local (fun i ↦ color y i = 0) g → S.gate g w = w) :
    ∃ x, IsScalarBound 0 x ∧ Model x w := by
  refine tiled ⟨M, ?_, ?_⟩ ?_
  · simpa [LMS.gate_shift] using (S.gate_le_gate (.ofEquiv eqv)).mpr lo
  · simpa [LMS.gate_shift] using (S.gate_le_gate (.ofEquiv eqv)).mpr hi
  · intro g
    rw [← pair_action, blank _ (pair_blank _)]

variable [NormedSpace ℝ E] {r : Ruler E} {G : Finset (MatIso (Word n I) (Word n I))}
    {H δ ε cap h : ℝ}

private lemma single_cert
    (p : Cert S r (color y) ε (G.image lift) h A w)
    (m : Model x w) : Cert S r y ε G h A x where
  blank g hg := by
    rw [← dist_eq_zero, (m.gate g).dist m, p.blank _ (lift_local hg), dist_self]
  gate g hg ho := by
    obtain ⟨a, ha⟩ := ho
    rw [m.dist (m.gate g)]
    exact p.gate _ (Finset.mem_image_of_mem _ hg) ⟨a, lift_local ha⟩
  dist_le σ := by
    rw [m.dist (m.move σ), ← rel_travel]
    exact p.dist_le _
  gaussian σ hσ t ht := by
    rw [(m.move σ).gap (m.shift _), m.dist (m.move σ)]
    exact p.gaussian _ (rel_invol hσ) _ ht
  swaps σ k a b hs := by
    rw [m.dist (m.move σ)]
    exact p.swaps _ _ _ _ (rel_swaps hs)

private lemma near_swap
    (p : Proto r (color y) (G.image lift) H δ cap h w v) (m : Model x w) :
    Near (H*h) (δ*h) (S.tile W x)
      (S.gate (.ofEquiv (Equiv.prodComm ..)) (S.tile W x)) := by
  have hw : gap (S.gate (.ofEquiv (Equiv.prodComm ..)) (S.tile W x)) (shift (S.tile W x) (H*h)) ≤ δ*h := by
    rw [m, ← S.gate_trans, ← exch, S.gate_trans, ← S.gate_shift, S.gap_gate]
    have : S.gate (move n (Equiv.sumComm I I)) w ≤ shift v (H*h) :=
      ((S.gate_le_gate _).mpr p.mono).trans (p.cut _)
    exact (gap_mono_left this _).trans (by rw [gap_shift_shift]; exact p.near)
  refine ⟨?_, hw⟩
  rw [← S.gap_gate (.ofEquiv (Equiv.prodComm ..)), S.gate_shift, S.switch_twice]
  exact hw


lemma certify [RepDescent.{0}] [BT.AptAPI.{0}]
    (p : Proto r (color y) (G.image lift) H δ cap h w v)
    (hp : 0 ≤ cap) (hh : 0 < h) (t : Tight H δ ε) :
    ∃ x, Cert S r y ε G h A x ∧ shift 0 (-(cap*h)) ≤ x ∧ x ≤ shift 0 (cap*h) := by
  obtain ⟨x,hx,m⟩ := modeled p.lo p.hi p.blank
  obtain ⟨c,_,hc⟩ := exists_rep_near hx (near_swap p m)
  obtain ⟨w',p',l,u⟩ := p.certify hh hp t c ((m.near (.rep c)).mp hc)
  obtain ⟨x',_,m'⟩ := modeled l u p'.blank
  exact ⟨x', single_cert p' m', ((Model.zero.shift _).le m').mpr l,
    (m'.le (Model.zero.shift _)).mpr u⟩

end Double

end OAI.ArithmeticGeometry.Langlands.LAND
