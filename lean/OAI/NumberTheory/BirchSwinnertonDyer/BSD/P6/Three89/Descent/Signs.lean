module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Descent.Focus
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical

/-! # Four common classes -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Descent
open Star.Two

@[no_expose] instance : Places K := Places.canonical K

theorem above_two : ∃ v : FPlace K, v.p.val = 2 := by
  obtain ⟨v,h⟩ := FPlace.below_surjective ℚ K (ratPlace ⟨2,by decide⟩)
  rw [v.below_rat] at h
  exact ⟨v,congrArg (fun w => w.p.val) h⟩

def a := sc (- (θ/2))
def b := sc (1-θ/2)

lemma b_eq : b = sc (1+2*θ^2-4*θ) := by
  have ne : θ ≠ 0 := by
    intro e
    have := rel
    norm_num [e] at this
  rw [show 1+2*θ^2-4*θ = (1-θ/2)*θ^2 by linear_combination rel/2,
    sc_mul_of_isSquare _ (pow_ne_zero _ ne) (IsSquare.sq _)]
  rfl

lemma r_eq : sc (13+2*θ) = b := by
  have e : 13+2*θ = (1-θ/2)*(2*θ^2+7*θ-6)^2 := by
    linear_combination (2*θ^2+6*θ-23/2) * rel
  rw [e, sc_mul_of_isSquare _ _ (IsSquare.sq _)]
  · rfl
  · intro h
    obtain ⟨s,h1,-⟩ := lift_hi
    rw [h, mul_zero] at e
    have := congrArg s e
    simp [map_ofNat] at this
    linarith

lemma local_signs (v : FPlace K) (hv : v.p.val = 2) :
    let y := Sq.map (algebraMap K v.Completion) b
    let z := sc (5+algebraMap K v.Completion θ)
    y ≠ 0 ∧ z ≠ 0 ∧ y ≠ z := by
  rw [b_eq]
  simpa [map_ofNat] using dyad_test v hv

lemma b_ne : b ≠ 0 := by
  obtain ⟨v,hv⟩ := above_two
  exact fun e => (local_signs v hv).1 (by rw [e,map_zero])

private lemma plus (s : K →+* ℝ) (hs : s θ < 2) : Sq.map s b = 0 := by
  rw [b,Sq.map_sc,sc_eq_zero,Real.isSquare_iff,map_sub,map_div₀,map_ofNat,map_one]
  linarith

private lemma foul (ξ : Sq K) (h : ξ = a ∨ ξ = a+b) (s : K →+* ℝ) (hs : s θ < 2) :
    Sq.map s ξ = 0 ↔ s θ ≤ 0 := by
  have eq : Sq.map s ξ = Sq.map s a := by
    rcases h with rfl|rfl
    · rfl
    · rw [map_add,plus s hs,add_zero]
  rw [eq,a,Sq.map_sc,sc_eq_zero,Real.isSquare_iff,map_neg,map_div₀,map_ofNat]
  constructor <;> intro <;> linarith

theorem badge_card : Nat.card (Sq.badge K) = 4 := by
  rw [Sq.card_badge (by rw [finrank]; decide),NumberField.Units.rank,cardPlace]
  decide

private lemma bad (ξ : Sq K) (h : ξ = a ∨ ξ = a+b) : ξ ≠ 0 := by
  obtain ⟨s,t,u⟩ := lift_hi
  exact fun e => not_lt.mpr ((foul ξ h s u).mp (by simp [e])) (by linarith)

def four : Set (Sq K) := {a+b,a,b,0}

lemma four_card : four.ncard = 4 := by
  have na := bad a (Or.inl rfl)
  have nc := bad (a+b) (Or.inr rfl)
  have ne : a ≠ b := (Sq.add_eq_zero a b).not.mp nc
  simp [four,Set.ncard_insert_of_notMem,na,b_ne,nc,ne]

lemma full (M : AddSubgroup (Sq K)) (sub : M ≤ Sq.badge K)
    (ha : a ∈ M) (hb : b ∈ M) : (M : Set (Sq K)) = four := by
  have fin : ((Sq.badge K) : Set (Sq K)).Finite :=
    Set.finite_coe_iff.mp (show Finite (Sq.badge K) from
      Nat.finite_of_card_ne_zero (by rw [badge_card]; decide))
  refine (Set.eq_of_subset_of_ncard_le ?_ ?_ (fin.subset sub)).symm
  · rintro _ (rfl|rfl|rfl|h)
    · exact M.add_mem ha hb
    · exact ha
    · exact hb
    · exact (Set.mem_singleton_iff.mp h).symm ▸ M.zero_mem
  · rw [four_card,← badge_card,← SetLike.coe_sort_coe, Nat.card_coe_set_eq]
    exact Set.ncard_le_ncard sub fin

theorem real_test (ξ : Sq K) (h : ξ ∈ four)
    (r x : ℝ) (hr : r < 0) (hx : ∀ s : K →+* ℝ, Sq.map s ξ = sc (x-r*s θ)) :
    ξ = 0 ∨ ξ = b := by
  by_contra! he
  have bad : ξ = a ∨ ξ = a+b := by
    simpa [four,he,or_comm] using h
  have iff (s : K →+* ℝ) (hs : s θ < 2) : 0 ≤ x-r*s θ ↔ s θ ≤ 0 := by
    rw [← Real.isSquare_iff, ← sc_eq_zero, ← hx]
    exact foul ξ bad s hs
  obtain ⟨s,hs⟩ := lift_lo
  obtain ⟨t,ht,ht'⟩ := lift_hi
  have lo := (iff s (by linarith)).mpr (by linarith)
  have hi : ¬ 0 ≤ x-r*t θ := (iff t ht').not.mpr (by linarith)
  linarith [mul_lt_mul_of_neg_left (show s θ < t θ by linarith) hr]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Descent
