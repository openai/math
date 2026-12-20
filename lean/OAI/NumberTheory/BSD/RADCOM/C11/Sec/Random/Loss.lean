module
public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Random.Eval

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Grid
open C11EC Sheet SectCode OAI.NumberTheory.HeckeWeil.AR Rand Filter Topology

variable {C : Sheet} [C.Linear KB] [C.Length] [C.Complete] [C.Reg] {V : C.Ob}
  {I Λ : Type} [Fintype I] [Fintype Λ] [CodeFacts]
  (g : Grid V I Λ) (A : Atlas I Λ) (x : I → ℤ)
  {X Y : C.Cut}

local notation "S" => g.sec A x
local notation "δ" => g.delta A x

private lemma loss_to_load {ι κ : Type} [Fintype κ] [Fintype ι] (le : X ≤ Y)
    (F : ι → C.Cut) (j : κ → ι)
    (inside : ∀ i, (i ∈ Set.range j ∧ X ≤ F i) ∨ Y ≤ F i)
    (T : Finset Γ) {H G : Twist}
    (hi : H.deg + Fintype.card κ + 2 ≤ G.deg + T.card)
    {c} (hx : g.Lower A x X c) :
    (S H).loss T X Y + (c + G.deg * len X) ≤ g.load A x F G := by
  classical
  have ae : ∀ᶠ b : Ω ι in sure, ∀ i, b i ∉ T :=
    eventually_all.mpr fun i ↦ (eventually_all.mpr (fun t : T ↦ sure_ne i t)).mono
      fun _ ne ht ↦ ne ⟨_,ht⟩ rfl
  refine (law.const _).symm.trans_le
    (avg_mono (.const _) (bdd_len fun _ ↦ tests_le_full ..) (ae.mono fun b hb ↦ ?_))
  let L := G + Twist.divisor T
  let K := Finset.univ.image (b ∘ j)
  have lk : K.card ≤ Fintype.card κ := Finset.card_image_le.trans (by simp)
  obtain ⟨D,hD,sub⟩ := Twist.step_contains (H := H) (G := L) K (by
    simp only [L, Twist.deg_add, Twist.deg_divisor]
    omega)
  let J : Set Γ := T ∪ (D : Set Γ)
  have step := g.step_loss A x (J := T) (K := J) hD Set.Subset.rfl X Y
  obtain ⟨W,hw,l,o⟩ := g.step_cost A x (G.step_divisor T) ((S L).pass_le_full J X Y)
  have incl : W ≤ (S G).tests b F := by
    refine (le_tests_iff ..).mpr ⟨hw,fun i ↦ (o _ (hb i)).trans ?_⟩
    rcases inside i with ⟨⟨k,rfl⟩,h⟩|h
    · exact ((S L).pass_at J X Y (Or.inr
        (sub (Finset.mem_image.mpr ⟨k,Finset.mem_univ k,rfl⟩)))).trans h
    · exact ((S L).pass_le ..).trans h
  have l' : len ((S L).pass J X Y) ≤ len ((S G).tests b F) + ∑ _ ∈ T, len X :=
    l.trans (add_le_add (len_mono incl)
      (Finset.sum_le_sum fun t ht ↦ len_mono ((S L).pass_at J X Y (Or.inl ht))))
  rw [Finset.sum_const, nsmul_eq_mul] at l'
  rw [loss_eq _ J le] at step
  have r := hx.through L
  rw [show L.deg = G.deg + T.card from rfl, Int.cast_add, Int.cast_natCast] at r
  linarith only [step, r, l']

variable [Clamp]

lemma loss_le_penalizeSeg (le : X ≤ Y) (hx : (δ).Reg X)
    (J : Finset Γ) (H : Twist) {r : ℝ} (hr : 0 ≤ r) :
    let t := (J.card : ℝ) - H.deg - 2
    (S H).loss J X Y + (δ).score t X ≤
      ((δ).penalizeSeg X Y r).H t - r * len X := by
  intro t
  let F (b : Bool) := if b then Y else X
  let a (_ : Bool) := r
  let L := Twist.std (H.deg + 2)
  rw [le_sub_iff_add_le, Deg.penalizeSeg, Deg.H_shift, sub_neg_eq_add]
  change _ ≤ ((δ).addCuts F a).H (t+r)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨n,hn⟩ := (g.eventually_load A x F (a := a) (fun _ ↦ hr) (t+r) hε).exists
  obtain ⟨T,eT,ct⟩ := nsmul_sites (amp n) J
  let U := L.up (amp n)
  let G := Twist.std (U.deg + count r n + 2 - T.card)
  have eq : (G.deg : ℝ) = -t * vol n + count r n + 2 := by
    simp only [G,U,L,Twist.deg_std,Twist.deg_up,ct, vol_eq]
    push_cast
    unfold t
    ring
  have high : (G.deg : ℝ) ≤ (mass a - (t+r)) * vol n + 2 := by
    rw [eq, show mass a = r+r by simp [mass,a,two_mul]]
    linarith only [count_le hr n]
  have low : (-t+r) * vol n ≤ (G.deg : ℝ) := by
    rw [eq]
    linarith only [lt_count r n]
  let j (i : Fin (count r n)) : Batch a n := ⟨false,i⟩
  have inside (i : Batch a n) : (i ∈ Set.range j ∧ X ≤ F i.1) ∨ Y ≤ F i.1 := by
    rcases i with ⟨_ | _,i⟩
    · exact .inl ⟨⟨i,rfl⟩,le_rfl⟩
    · exact .inr le_rfl
  have l : vol n * (S H).loss J X Y ≤ (g.sec A (amp n • x) U).loss T X Y := by
    rw [eT,vol_eq]
    exact g.le_loss_up A x (amp n) (G := L) le_rfl _ _ _
  have q := (g.lower_nsmul A x (amp n) ..).mpr (deg_lower hx)
  rw [← vol_eq] at q
  refine le_trans ?_ (hn high)
  rw [RL, le_div_iff₀' (vol_pos n), Deg.score]
  refine le_trans ?_ (g.loss_to_load A _ le _ j inside T (H := U) (by simp [G]) q)
  linarith only [l, mul_le_mul_of_nonneg_right low (Cut.len_nonneg X)]

theorem loss_le_interval (le : X ≤ Y) (hx : (δ).Reg X) (hy : (δ).Reg Y)
    (J : Finset Γ) (H : Twist) :
    (S H).loss J X Y ≤ ((δ).interval X Y).H (J.card - (H.deg : ℝ) - 2) :=
  le_of_add_le_add_right (ge_of_tendsto
    (Clamp.limit_full (g.delta_fullOn A x) le hx hy _)
    ((eventually_ge_atTop 0).mono fun _ hr ↦ g.loss_le_penalizeSeg A x le hx J H hr))

end OAI.NumberTheory.BSD.RADCOM.C11.Grid
