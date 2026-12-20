module

public import OAI.NumberTheory.BSD.C11.B.Initial.Run

/-!
# Retaining successful sites

Record-compatible sector permutations preserve slots. A position is
active if there is any successful slot. We choose one success on both
sides by a fixed choice function of the column of outcomes. Thus the
retained sites are matched in **every** compatible sector.

The fraction of inactive positions is small in weighted sum pointwise
in the noises.
-/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C11.Startup

open HeckeWeil.AR ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj MRP

variable {J P S : Type}

@[expose] public section

abbrev lifted (J : Type) (π : S → Equiv.Perm P) (s : S) : Equiv.Perm (J × P) :=
  (Equiv.refl J).prodCongr (π s)

variable [Fintype P]

/-- Active positions. -/
def active (u : J × P → Fin 3) : Finset P := by
  classical
  exact Finset.univ.filter (fun p => ∃ j, u (j,p) = 1)

def loss (u : J × P → Fin 3) : ℝ :=
  (Fintype.card P - (active u).card : ℝ) / Fintype.card P

lemma loss_nonneg (u : J × P → Fin 3) : 0 ≤ loss u :=
  div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (Finset.card_le_univ _))) (Nat.cast_nonneg _)

end

variable [Fintype P]

private lemma mem_active {u : J × P → Fin 3} {p : P} :
    p ∈ active u ↔ ∃ j, u (j,p) = 1 := by
  classical simp [active]

/-- Choose retained sites, indexed on both sides by active left positions. -/
public lemma thinning [Nonempty J] (π : S → Equiv.Perm P) (r : Log (J × P)) :
    ∃ k : Keep (lifted J π) r (active r.left),
      ∃ fst snd : (active r.left) ↪ P,
        ∀ a : r.Compatible (lifted J π), ∀ i, π a (fst i) = snd (k.mate a i) := by
  classical
  -- Pick a reference permutation, ensuring that relative permutations
  -- preserve left outcomes.
  obtain ⟨g,hg⟩ : ∃ g : Equiv.Perm P,
      ∀ a : r.Compatible (lifted J π), ∀ j p,
        r.left (j,p) = r.left (j,g.symm (π a p)) := by
    cases isEmpty_or_nonempty (r.Compatible (lifted J π)) with
    | inl h => exact ⟨.refl _, fun a => isEmptyElim a⟩
    | inr h =>
      obtain ⟨b⟩ := h
      refine ⟨π b, fun a j p => ?_⟩
      refine (a.property (j,p)).trans (?_ : _ = _)
      rw [b.property]
      simp [lifted]
  have pick (x : J → Fin 3) : ∃ j, (∃ i, x i = 1) → x j = 1 := by
    by_cases h : ∃ i, x i = 1
    · obtain ⟨j,hj⟩ := h
      exact ⟨j, fun _ => hj⟩
    · exact ⟨Classical.ofNonempty, fun e => (h e).elim⟩
  choose f hf using pick
  let slot (p : P) := f (fun j => r.left (j,p))
  let A := active r.left
  let fst : A ↪ P := ⟨_, Subtype.val_injective⟩
  let snd := fst.trans g.toEmbedding
  let pickSite (e : A ↪ P) : A ↪ J × P :=
    ⟨fun i => (slot i, e i), fun _ _ h => e.injective (Prod.mk.inj h).2⟩
  have active_rel (a : r.Compatible (lifted J π)) (p) :
      p ∈ A ↔ g.symm (π a p) ∈ A := by
    rw [mem_active, mem_active]
    exact exists_congr fun j => eq_iff_eq_cancel_right.mpr (hg a j p)
  let mate (a : r.Compatible (lifted J π)) : Equiv.Perm A :=
    ((π a).trans g.symm).subtypeEquiv (active_rel a)
  have hπ (a : r.Compatible (lifted J π)) (i : A) :
      π a (fst i) = snd (mate a i) :=
    (g.apply_symm_apply _).symm
  exact ⟨⟨pickSite fst, pickSite snd, mate,
    fun a i => Prod.ext (congrArg f (funext fun j => hg a j i)) (hπ a i),
    fun i => hf _ (mem_active.mp i.property)⟩, fst, snd, hπ⟩

section

variable [DecidableEq P]

private def missed (p : P) (u : J × P → Fin 3) : ℝ :=
  1 - (if p ∈ active u then 1 else 0)

private lemma loss_sum (u : J × P → Fin 3) :
    loss u = (∑ p, missed p u) / Fintype.card P := by
  simp [loss, missed, Finset.sum_sub_distrib]

variable [Fintype J]

private lemma missed_prod (p : P) (u : J × P → Fin 3) :
    missed p u = ∏ i, if i.2 = p ∧ u i = 1 then (0 : ℝ) else 1 := by
  unfold missed
  split
  next h =>
    obtain ⟨j,hj⟩ := mem_active.mp h
    rw [sub_self]
    symm; exact Finset.prod_eq_zero (Finset.mem_univ (j,p)) (ite_eq_left ⟨rfl,hj⟩)
  next h =>
    rw [sub_zero]
    symm
    apply Finset.prod_eq_one
    rintro ⟨j,q⟩ _
    apply ite_eq_right
    rintro ⟨rfl,hj⟩
    exact h (mem_active.mpr ⟨j,hj⟩)

variable [DecidableEq J] (w : J × P → Fin 3 → ℝ)
  (h₁ : ∀ i, ∑ o, w i o = 1)
include h₁

private lemma missed_prob (p : P) :
    (∑ u, missed p u * ∏ i, w i (u i)) = ∏ j, (1 - w (j,p) 1) := by
  simp only [missed_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i o => (if i.2 = p ∧ o = 1 then 0 else 1) * w i o),
    Fintype.prod_prod_type_right]
  rw [Fintype.prod_eq_single p]
  · refine Finset.prod_congr rfl fun j _ => ?_
    conv_rhs => rw [← h₁ (j,p)]
    simp [Fin.sum_univ_three]
    abel
  · intro q hq
    simp [hq, h₁]

private lemma loss_prob [Nonempty P] (hw : ∀ i o, 0 ≤ w i o) (q : ℝ)
    (hq : ∀ i, 1 - w i 1 ≤ q) :
    ∑ u, loss u * ∏ i, w i (u i) ≤ q ^ Fintype.card J := by
  simp only [loss_sum, div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
  rw [div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos), Finset.sum_comm]
  simp only [missed_prob w h₁]
  calc
    _ ≤ ∑ _p : P, ∏ _j : J, q := by
      refine Finset.sum_le_sum fun p _ => Finset.prod_le_prod₀ ?_ (fun _ _ => hq _)
      intro j _
      apply sub_nonneg.mpr
      rw [← h₁ (j,p)]
      exact Finset.single_le_sum (fun o _ => hw (j,p) o) (Finset.mem_univ 1)
    _ = _ := by simp [mul_comm]

end

private lemma loss_record [Nonempty P] [Fintype J] [Fintype S]
    (π : S → Equiv.Perm (J × P)) (w : S → J × P → Fin 3 → ℝ)
    (v : S → ℝ) (hv : ∀ s, 0 ≤ v s)
    (hw : ∀ s i o, 0 ≤ w s i o)
    (h₁ : ∀ s i, ∑ o, w s i o = 1)
    (q : ℝ) (hq : ∀ s i, 1 - w s i 1 ≤ q) :
    (∑ r : Log (J × P), loss r.left *
      ∑ a : r.Compatible π, v a * ∏ i, w a i (r.left i)) ≤
    q ^ Fintype.card J * ∑ s, v s := by
  classical
  calc
    _ = ∑ s, ∑ u, loss u * (v s * ∏ i, w s i (u i)) := by
      simp only [Finset.mul_sum]
      rw [← Fintype.sum_sigma', ← Fintype.sum_prod_type']
      exact Fintype.sum_equiv (Record.equivCompatible π) _ _ (fun _ => rfl)
    _ = ∑ s, v s * ∑ u, loss u * ∏ i, w s i (u i) := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm ..
    _ ≤ _ := by
      rw [mul_comm, Finset.sum_mul]
      exact Finset.sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left
        (loss_prob (w s) (h₁ s) (hw s) q (hq s)) (hv s))

namespace Lab

open C10

variable {C : Stage} [C.Full] [C.Tensor] (L : Lab C)

@[expose] public def Enough (J : Type) [Fintype J] (δ : ℝ) : Prop :=
  ∃ q : ℝ, (∀ x y, 1 - L.weight x y 1 ≤ q) ∧ q ^ Fintype.card J ≤ δ

public lemma exists_enough {δ : ℝ} (hδ : 0 < δ) : ∃ m : ℕ, L.Enough (Fin (m+1)) δ := by
  let : Nonempty Θ := ⟨⟨0, by constructor <;> norm_num⟩⟩
  obtain ⟨z, _, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    L.good.continuous_success.continuousOn
  let q := max 0 (1 - L.s.success z.1 z.2)
  have hq : q < 1 := max_lt zero_lt_one (sub_lt_self _ (L.good.success_pos ..))
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (le_max_left ..) hq).eventually
    (gt_mem_nhds hδ)
  obtain ⟨m,hm⟩ := Filter.eventually_atTop.1 h
  refine ⟨m,q, fun x y => ?_, ?_⟩
  · rw [L.weight_one]
    exact le_trans (sub_le_sub_left (hmin (Set.mem_univ (x,y))) _) (le_max_right ..)
  · rw [Fintype.card_fin]
    exact le_of_lt (hm (m+1) (Nat.le_succ m))

public lemma loss_le [C.TensorVol] [Nonempty P] [Fintype J] [Fintype S]
    {δ : ℝ} (h : L.Enough J δ)
    (π : S → Equiv.Perm (J × P)) (X : S → C.Obj) (θ : Cube (J × P)) :
    (∑ r : Log (J × P), loss r.left * (C.pi (L.lanes π X r θ)).vol) ≤
      δ * (C.pi X).vol := by
  obtain ⟨q,hq,qδ⟩ := h
  apply le_trans _ (mul_le_mul_of_nonneg_right qδ (C.pi X).vol_nonneg)
  simp only [vol_pi, vol_lane]
  exact loss_record π (fun s i => L.weight (θ (i,false)) (θ (π s i,true)))
    (fun s => (X s).vol) (fun s => (X s).vol_nonneg)
    (fun _ _ _ => L.weight_nonneg ..) (fun _ _ => L.sum_weight ..)
    q (fun _ _ => hq _ _)

end Lab

end OAI.NumberTheory.BSD.C11.Startup
