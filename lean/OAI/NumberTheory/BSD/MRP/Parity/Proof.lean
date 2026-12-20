module

public import OAI.NumberTheory.BSD.MRP.Parity.Flags
import OAI.NumberTheory.BSD.MRP.Parity.Separated
import OAI.NumberTheory.BSD.Cat.DiagEstimate
import OAI.NumberTheory.BSD.Cat.DiagSectors
import OAI.NumberTheory.BSD.C05.Sep.Query
import OAI.NumberTheory.BSD.C05.Sep.PermCostOps

noncomputable section

namespace OAI.NumberTheory.BSD.MRP.Parity
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj HeckeWeil.AR

section
variable {C : Stage} {V : C.Obj} {S U k ι : Type} [CommRing k]
local notation "B" => ZMod 2

/-! ### Sign matrices and their conjugates -/

def zcast : ℤˣ →* k :=
  (Int.castRingHom k).toMonoidHom.comp (Units.coeHom ℤ)

def sdiag (s : B → ℤˣ) : Matrix B B k :=
  Matrix.diagonal (fun a => zcast (s a))

def conjBit (T : GLbit k) (s : B → ℤˣ) : Matrix B B k :=
  T.val * sdiag s * (T⁻¹).val

lemma sdiag_sq (s : B → ℤˣ) :
    sdiag (k := k) s * sdiag s = 1 := by
  rw [sdiag, Matrix.diagonal_mul_diagonal]
  rw [← Matrix.diagonal_one]
  congr 1
  funext a
  rw [← map_mul]
  rcases Int.units_eq_one_or (s a) with h | h <;> simp [h]

lemma conjBit_sq (T : GLbit k) (s : B → ℤˣ) :
    conjBit T s * conjBit T s = 1 := by
  simp only [conjBit, mul_assoc]
  rw [Units.inv_mul_cancel_left, ← mul_assoc (sdiag s), sdiag_sq, one_mul, Units.mul_inv]

lemma conjBit_entry (T : GLbit k) (s : B → ℤˣ) (a b : B) :
    conjBit T s a b =
      zcast (s 1) * (1 : Matrix B B k) a b +
      (zcast (s 0) - zcast (s 1)) * (T.val a 0 * (T⁻¹).val 0 b) := by
  rw [← Units.mul_inv T, conjBit, sdiag]
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal]
  rw [Matrix.mul_apply]
  simp only [sumB]
  ring

section
variable (q : U → S) (π : S → Equiv.Perm ι)
variable (T : U → ι → GLbit k) (s : ι → B → ℤˣ)
variable (G : Subring (U → k))

lemma zcast_mem (z : ℤˣ) : (fun _ => zcast z) ∈ G := by
  change (fun _ => ((z : ℤ) : k)) ∈ G
  have eq : (fun _ : U => ((z : ℤ) : k)) = ((z : ℤ) : U → k) := by
    funext u; simp
  rw [eq]
  exact intCast_mem G _

/-- The separation expansion of the projector yields one for conjugated signs. -/
lemma conj_separated {P : (U → k) → Prop}
    (hc : ∀ f, P f → f ∈ G)
    {m : ℕ} (hs : Separated q π T m P)
    (a b : B) :
    ∃ L R : Option (Fin m) → ι → U → k,
      (∀ j i, L j i ∈ G) ∧ (∀ j i, R j i ∈ G) ∧
      ∀ u i, conjBit (T u i) (s i) a b =
        ∑ j, L j i u * R j (π (q u) i) u := by
  obtain ⟨L, R, hl, hr, he⟩ := hs a b
  let c (i : ι) (r : B) (_ : U) : k := zcast (s i r)
  let e (_ : U) := (1 : Matrix B B k) a b
  let L' : Option (Fin m) → ι → U → k
    | none => fun i => c i 1 * e
    | some n => fun i => (c i 0 - c i 1) * L n i
  let R' : Option (Fin m) → ι → U → k
    | none => fun _ => 1
    | some n => R n
  have hcost (i r) : c i r ∈ G := zcast_mem G _
  have he' : e ∈ G := by
    simp only [e, Matrix.one_apply]
    split
    · exact G.one_mem
    · exact G.zero_mem
  refine ⟨L', R', ?_, ?_, ?_⟩
  · rintro (_ | n) i
    · exact G.mul_mem (hcost i 1) he'
    · exact G.mul_mem (G.sub_mem (hcost i 0) (hcost i 1)) (hc _ (hl n i))
  · rintro (_ | n) i
    · exact G.one_mem
    · exact hc _ (hr n i)
  · intro u i
    rw [conjBit_entry, he, Fintype.sum_option, Finset.mul_sum]
    simp only [L', R', c, e, Pi.one_apply, Pi.sub_apply, Pi.mul_apply, mul_one, mul_assoc]

end

/-! ### Product signs -/

variable [Fintype ι]

def parity : (ι → B → ℤˣ) →* (Bits ι → ℤˣ) where
  toFun s d := ∏ i, s i (d i)
  map_one' := funext fun _ => Finset.prod_const_one
  map_mul' _ _ := funext fun _ => Finset.prod_mul_distrib

lemma parity_sep (a b : Bits ι) (hne : a ≠ b) :
    ∃ s, parity s a ≠ parity s b := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  let s (j : ι) (r : B) : ℤˣ := if j = i ∧ r = b i then -1 else 1
  have eval (d : Bits ι) : parity s d = s i (d i) :=
    Fintype.prod_eq_single i (fun _ h => ite_eq_right fun e => h e.1)
  refine ⟨s, ?_⟩
  rw [eval, eval]
  simp only [s, true_and, ↓reduceIte, hi]
  decide

section
variable (ρ : (U → k) →+* V.End)
  (T : U → ι → GLbit k) (s : ι → B → ℤˣ)

/-- Parity sign action. -/
def flip : (C.copies (Bits ι) V).End :=
  rack ρ (fun _ => kron (fun i => sdiag (s i)))

lemma flip_apply (x : C.copies (Bits ι) V) (d : Bits ι) :
    flip ρ s x d = (parity s d : ℤ) • x d := by
  classical
  rw [flip, rack_apply, Fintype.sum_eq_single d]
  · simp only [kron_apply, sdiag, Matrix.diagonal_apply_eq, ← map_prod]
    have he : (fun _ : U => zcast (parity s d)) = ((parity s d : ℤ) : U → k) := by
      funext u; rw [Pi.intCast_apply]; rfl
    change ρ (fun _ => zcast (parity s d)) _ = _
    rw [he, map_intCast]
    rcases Int.units_eq_one_or (parity s d) with h | h <;> simp [h]
  · intro e hne
    have he : (fun _ : U => kron (fun i => sdiag (s i)) d e) = (0 : U → k) := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp (Ne.symm hne)
      funext _
      rw [kron_apply]
      exact Finset.prod_eq_zero (Finset.mem_univ i)
        (by simp only [sdiag, Matrix.diagonal_apply_ne _ hi])
    rw [he, map_zero]; rfl

lemma flip_unit : IsUnit (flip ρ s) := by
  have sq : flip ρ s * flip ρ s = 1 := by
    refine Hom.ext fun x => ?_
    funext d
    rw [Hom.mul_apply, flip_apply, flip_apply]
    rcases Int.units_eq_one_or (parity s d) with h | h <;> simp [h]
  exact ⟨⟨_, _, sq, sq⟩, rfl⟩

lemma move_flip [C.Full] (F : V.Flt) :
    move (startF ρ T F) (flip ρ s) =
      move (Flt.copies (Bits ι) F)
        (rack ρ (fun u => kron (fun i => conjBit (T u i) (s i)))) := by
  classical
  have eq : rack ρ (fun u => kron (fun i => conjBit (T u i) (s i))) =
      basisEnd ρ T * (flip ρ s * basisEnd ρ T⁻¹) := by
    rw [← mul_assoc, basisEnd, basisEnd, flip, ← rack_mul, ← rack_mul]
    congr 1
    funext u
    rw [Pi.mul_apply, Pi.mul_apply, basis, basis, ← kron_mul, ← kron_mul]; rfl
  have h := basisEnd_isUnit ρ T
  have g := basisEnd_isUnit ρ T⁻¹
  have f := flip_unit ρ s
  rw [move, ← unit_dist _ h, startF, ← unit_comp _ h g, basisEnd_mul_inv,
      one_action, ← unit_comp _ f g, ← unit_comp _ h (f.mul g), ← eq]
  rfl

end

variable [C.Full] [Fintype S] [Fintype (Bits ι)]
variable {X : S → C.Obj} {ρ : (U → k) →+* (C.pi X).End} {q : U → S}
variable {π : S → Equiv.Perm ι} {T : U → ι → GLbit k} {F : (C.pi X).Flt}
variable {P : (U → k) → Prop} {m : ℕ}

lemma move_flip_le
    (h : Standard ρ q) (hc : ∀ f, P f → f ∈ free ρ F)
    (hs : Separated q π T m P) (s : ι → B → ℤˣ) :
    move (startF ρ T F) (flip ρ s) ≤
      Real.sqrt (Fintype.card (Bits ι)) *
      (48 * (m + 1 : ℝ) * Real.sqrt (permCost π F)) := by
  rw [move_flip]
  refine (move_kron_le _ _ h (fun u i => conjBit (T u i) (s i))
    (fun _ _ => conjBit_sq ..) (conj_separated _ _ _ s _ hc hs)).trans_eq ?_
  rw [Fintype.card_option, Fintype.card_fin, Nat.cast_add, Nat.cast_one,
    mul_left_comm (Real.sqrt _), ← Nat.card_eq_fintype_card, ← dist_bitPerm]
  rfl

attribute [local instance] keyOrder

lemma close [C.Rational]
    (h : Standard ρ q) (hc : ∀ f, P f → f ∈ free ρ F)
    (hs : Separated q π T m P) :
    dist (startF ρ T F) ((sectors fun _ => C.pi X).grF (startF ρ T F)) ≤
      Real.sqrt (Fintype.card (Bits ι)) *
      (2 * (48 * (m + 1 : ℝ)) * Real.sqrt (permCost π F)) := by
  rw [mul_assoc (2:ℝ), mul_left_comm _ (2:ℝ)]
  let Y := fun _ : Bits ι => C.pi X
  refine (diag_maskHom Y).dist_grF_le parity (map_mul parity) ?_ ?_
  · intro a b hab
    by_contra ne
    obtain ⟨s, hne⟩ := parity_sep a b ne
    exact hne (hab s)
  · intro s
    have eq : (diag_maskHom Y).sign (parity s) = flip ρ s := by
      apply Hom.ext
      intro x
      funext d
      exact (diag_maskHom_sign_apply ..).trans (flip_apply ..).symm
    rw [eq]
    exact move_flip_le h hc hs s

end

attribute [local instance] keyOrder

public theorem estimate : Estimate := by
  constructor
  intro m
  refine ⟨2 * (2 * (48 * (m + 1 : ℝ)) + 8), by positivity, ?_⟩
  intro C _ _ V ι S U k _ _ _ _ ρ q π T X e F P hv he hc hs hl
  apply reduce_estimates ρ q π T e F P hv he hc
  intro σ G hv h hc
  exact finish q T π h hv hl hc (close h hc hs) fun d G =>
    ⟨permCost_grF_le π (tau π d) G, dist_query_inv_le π d id G⟩

end OAI.NumberTheory.BSD.MRP.Parity
