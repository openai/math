module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Album

/-!
# All full-rank links saturate

Stack an output identity reading with the graph. The joint reading
is equivalent to a split reading. Thus saturation already holds
on the input chart, by evaluating at the split ray.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal.Album

open Probability.Langlands

open _root_.Matrix EN Cov

section
variable {R m n : Type} [CommRing R] [DecidableEq n]

private def rows (A : Matrix n m R) : Matrix (n ⊕ n) (m ⊕ n) R :=
  fromRows (graph A) (fromCols 0 1)

private def cols (A : Matrix m n R) : Matrix (m ⊕ n) (n ⊕ n) R :=
  fromCols (fromRows A 1) (fromRows 0 1)

variable [Fintype n]

private lemma cols_vec (A : Matrix m n R) (x) :
    cols A *ᵥ x =
    Sum.elim (A *ᵥ (x ∘ Sum.inl)) (x ∘ Sum.inl + x ∘ Sum.inr) := by
  rw [cols,fromCols_mulVec,fromRows_mulVec,fromRows_mulVec,one_mulVec,one_mulVec,zero_mulVec]
  funext j; cases j <;> simp

private lemma cols_into {A : Matrix m n R} (h : Into A) : Into (cols A) := by
  intro x y e
  rw [cols_vec,cols_vec] at e
  have hx : x ∘ Sum.inl = y ∘ Sum.inl := h (funext fun i => congrFun e (.inl i))
  rw [hx] at e
  funext j; cases j with
    | inl j => exact congrFun hx j
    | inr j => exact add_left_cancel (a := y (.inl j)) (congrFun e (.inr j))

variable [Fintype m]

private lemma rows_vec (A : Matrix n m R) (x) :
    rows A *ᵥ x =
    Sum.elim (-(A *ᵥ (x ∘ Sum.inl)) + x ∘ Sum.inr) (x ∘ Sum.inr) := by
  rw [rows,fromRows_mulVec,graph,fromCols_mulVec,fromCols_mulVec,one_mulVec,zero_mulVec,
    zero_add,neg_mulVec]

private lemma rows_on {A : Matrix n m R} (h : On A) : On (rows A) := by
  intro y
  obtain ⟨x,hx⟩ := h (y ∘ Sum.inr - y ∘ Sum.inl)
  refine ⟨Sum.elim x (y ∘ Sum.inr), ?_⟩
  rw [rows_vec]
  change Sum.elim (-(A *ᵥ x) + y ∘ Sum.inr) (y ∘ Sum.inr) = y
  rw [hx,neg_sub,sub_add_cancel]
  funext j; cases j <;> rfl

variable [Finite R]

set_option backward.isDefEq.respectTransparency.types false in
private lemma rows_heat (A : Matrix n m R) {a : ℝ} (ha : 0 ≤ a) :
    heat (A := reg (m ⊕ n) R) Port.std (rows A) a =
    blend (Equiv.sumArrowEquivProdArrow ..)
      (heat (A := reg m R) Port.std A a) (Tone.full (reg n R) a) := by
  funext x y
  have e : rows A *ᵥ x = rows A *ᵥ y ↔
      A *ᵥ (x ∘ Sum.inl) = A *ᵥ (y ∘ Sum.inl) ∧ x ∘ Sum.inr = y ∘ Sum.inr := by
    rw [rows_vec,rows_vec]
    constructor
    · intro h
      have h₂ : x ∘ Sum.inr = y ∘ Sum.inr := funext fun i => congrFun h (.inr i)
      rw [h₂] at h
      refine ⟨?_,h₂⟩
      rw [← neg_inj, ← add_left_inj (y ∘ Sum.inr)]
      exact funext fun i => congrFun h (.inl i)
    · rintro ⟨h₁,h₂⟩; rw [h₁,h₂]
  simp only [heat,Tone.single,Port.std,id_eq,blend,Tone.pull,Tone.product,Tone.full,
    Equiv.sumArrowEquivProdArrow,e]
  split_ifs <;> simp_all

private lemma logic {a : ℝ} (ha : 0 ≤ a) {p q h g : Prop}
    {dp : Decidable p} {dq : Decidable q} {dq' : Decidable q}
    {dg : Decidable g} {dn : Decidable (¬p ∧ h)}
    (e : g ↔ ¬ (p ∧ q) ∧ h) (s : p → h) :
    @ite ℝ g dg (-a) 0 =
      let u := @ite ℝ q dq 0 (-a)
      let v := @ite ℝ _ dn (-a) 0
      @ite ℝ p dp u (@ite ℝ q dq' v (max v u)) := by
  dsimp only
  split_ifs <;> simp_all

private lemma cols_cool (A : Matrix m n R) {a : ℝ} (ha : 0 ≤ a) :
    cool (A := reg (m ⊕ n) R) Port.std (cols A) a =
    blend (Equiv.sumArrowEquivProdArrow ..)
      (cool (A := reg m R) Port.std A a) (Tone.full (reg n R) (-a)) := by
  funext x y
  have e : (∃ z, y = x + cols A *ᵥ z) ↔
      ∃ z, y ∘ Sum.inl = x ∘ Sum.inl + A *ᵥ z := by
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨z ∘ Sum.inl,by rw [cols_vec]; rfl⟩
    · rintro ⟨z,hz⟩
      refine ⟨Sum.elim z (-z + (- (x ∘ Sum.inr) + y ∘ Sum.inr)), ?_⟩
      rw [cols_vec]
      funext j
      cases j with
        | inl j => exact congrFun hz j
        | inr j => simp
  have e' : x = y ↔ x ∘ Sum.inl = y ∘ Sum.inl ∧ x ∘ Sum.inr = y ∘ Sum.inr :=
    (Equiv.sumArrowEquivProdArrow ..).injective.eq_iff.symm.trans Prod.ext_iff
  have same : x ∘ Sum.inl = y ∘ Sum.inl →
      ∃ z, y ∘ Sum.inl = x ∘ Sum.inl + A *ᵥ z := fun h => ⟨0,by simp [h]⟩
  simp only [cool,Port.std,blend,Tone.pull,Tone.product,Tone.full,
    Equiv.sumArrowEquivProdArrow,ne_eq]
  exact logic ha (and_congr (not_congr e') e) same

end

section

variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]

private lemma pair_proj (A : Matrix n m ℂ) (H : Herm m) (h : RowProj A H) :
    proj (fromBlocks A (1 : Matrix n n ℂ) 0 (1 : Matrix n n ℂ)) = H.prod 1 := by
  symm
  apply RowProj.eq_proj
  constructor
  · simp [fromBlocks_multiply,h.1]
  · obtain ⟨L,hL⟩ := h.2
    exact ⟨fromBlocks L (-L) 0 1, by simp [fromBlocks_multiply,hL]⟩

private lemma rows_proj (A : Matrix n m ℂ) : -(proj (rows A)) =
    (-proj A).prod ((-(1 : ℝ)) • 1) := by
  have h : RowProj (-A) (proj A) := by
    obtain ⟨h,L,hL⟩ := rowProj_proj A
    exact ⟨by simp [h], -L, by simp [hL]⟩
  rw [rows, graph,fromRows_fromCols_eq_fromBlocks,pair_proj _ _ h]
  exact Herm.ext (by simp [fromBlocks_neg])

private lemma cols_proj (A : Matrix m n ℂ) : proj ((cols A)ᴴ) =
    (proj Aᴴ).prod ((-(-(1 : ℝ))) • 1) := by
  rw [cols,fromCols_fromRows_eq_fromBlocks,fromBlocks_conjTranspose,
    conjTranspose_one,conjTranspose_zero,pair_proj _ _ (rowProj_proj _),neg_neg,one_smul]

end

end OAI.NumberTheory.Langlands.BlochKato.Cal.Album

namespace OAI.NumberTheory.Langlands.BlochKato.Cal.Album

open Filter _root_.Matrix EN Probability.Langlands.Cov

variable {I κ m n k v : Type} {q : Filter I}
  {W : I → Type} [∀ i, CommRing (W i)] [∀ i, Finite (W i)]
  {E : κ → Type} {B : Album W E} {G : I → Geo finiteKit} {r : ℝ}
  [Fintype m] [Fintype n] [Fintype k] [Fintype v]
  {S : Stack E m}

variable [q.NeBot] (hB : B.Sound q G r) (hr : WordRate q G r W)
  {T : Stack E n}

lemma link_to_warm {A M} (h : (atlas hB hr).Link S T A M)
    (hA : ∀ᶠ i in q, On (A i)) (hM : On M) : B.Warm q S A M := by
  classical
  have hj : B.Warm q (S.sum T) (fun i => rows (A i)) (rows M) :=
    (link_warm hB hr h).stack hB hr (warm_right hB hr S T)
      (hA.mono fun _ => rows_on) (rows_on hM)
  have hs := hj.scan
  rw [rows_proj] at hs
  refine ⟨hA,hM,(scan_split hB T 1 (fun _ => hr.moderate_heat _ hA) ?_ (by simp)).mp hs⟩
  intro a ha
  rw [one_mul]
  funext i; exact rows_heat _ ha

lemma link_to_icy {A M} (h : (atlas hB hr).Link T S A M)
    (hA : ∀ᶠ i in q, Into (A i)) (hM : Into M) : B.Icy q S A M := by
  classical
  have hj : B.Icy q (S.sum T) (fun i => cols (A i)) (cols M) :=
    (link_icy hB hr h).stack hB hr (icy_right hB hr S T)
      (hA.mono fun _ => cols_into) (cols_into hM)
  have hs := hj.scan
  rw [cols_proj] at hs
  refine ⟨hA,hM,(scan_split hB T (-1) (fun _ => hr.moderate_cool _ hA) ?_ (by simp)).mp hs⟩
  intro a ha
  rw [neg_one_mul]
  funext i; exact cols_cool _ ha

lemma fulfills (C : Circuit q W E)
    (h : ∀ {m n : Type} [Fintype m] [Fintype n] {S : Stack E m} {T : Stack E n} {A M},
      C S T A M → (atlas hB hr).Link S T A M) : B.Fulfills C where
  hot c hA hM := (link_to_warm hB hr (h c) hA hM).sat hB hr
  cold c hA hM := (link_to_icy hB hr (h c) hA hM).sat hB hr

end OAI.NumberTheory.Langlands.BlochKato.Cal.Album
