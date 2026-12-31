module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Wall
public import OAI.NumberTheory.Langlands.ED.Code.Infinite
public import OAI.NumberTheory.Langlands.ED.Torsion.TorsionBasic

/-!
# Bézout for bills
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Edges
open ED ED.Torsion

open Wall Code

theorem total_add (l m : Bill) : (l + m).total = l.total + m.total :=
  Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

theorem total_single (x : DeckMod) (n : ℕ) : Bill.total (Finsupp.single x n) = n := by
  simp [Bill.total]

theorem total_zero : (0 : Bill).total = 0 := by simp [Bill.total]

@[elab_as_elim]
theorem bill_ind {p : Bill → Prop} (l : Bill) (zero : p 0)
    (single : ∀ x, p (Finsupp.single x 1))
    (add : ∀ a b, p a → p b → p (a + b)) : p l := by
  refine Finsupp.induction_linear l zero add ?_
  intro x n
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Finsupp.single_add]
    exact add _ _ ih (single x)

theorem total_mono : Monotone Bill.total := by
  intro l m h
  obtain ⟨k,rfl⟩ := exists_add_of_le h
  rw [total_add]
  exact Nat.le_add_right ..

theorem zero_of_total {l : Bill} (h : l.total = 0) : l = 0 := by
  induction l using bill_ind with
  | zero => rfl
  | single => simp [total_single] at h
  | add _ _ ia ib =>
    rw [total_add, Nat.add_eq_zero_iff] at h
    rw [ia h.1, ib h.2, zero_add]

theorem total_nsmul (l : Bill) (n : ℕ) : (n • l).total = n * l.total := by
  induction n with
  | zero => simp [total_zero]
  | succ n ih => rw [succ_nsmul, total_add, ih, Nat.succ_mul]

theorem away (l : Bill) : ∃ m : Bill, Disjoint l m ∧ m.total = l.total := by
  obtain ⟨x,h⟩ := Infinite.exists_notMem_finset l.support
  refine ⟨Finsupp.single x l.total, Finsupp.disjoint_iff.mpr ?_, total_single ..⟩
  exact Disjoint.mono_right (Finsupp.support_single_subset) (by simpa using h)

def representative (x : DeckMod) : P := (red_surjective x).choose
theorem red_representative (x : DeckMod) : red (representative x) = x :=
  (red_surjective x).choose_spec

variable [Division] [TorsionData]

/-- Coprime sections generating above sum width. -/
structure Coprime (d e : ℚ) (s t : P → K0) : Prop where
  snn : 0 ≤ d
  tnn : 0 ≤ e
  left : s ∈ unary d
  right : t ∈ unary e
  generate : ∀ r, d + e < r → ∀ f ∈ unary r,
    ∃ a ∈ unary (r - d), ∃ b ∈ unary (r - e), s * a + t * b = f

namespace Coprime

variable {d d' e : ℚ} {s s' t : P → K0}

theorem symm (h : Coprime d e s t) : Coprime e d t s := by
  refine ⟨h.tnn, h.snn, h.right, h.left, fun r hr f hf => ?_⟩
  obtain ⟨_,ha,_,hb,rfl⟩ := h.generate _ (by linarith) _ hf
  exact ⟨_,hb,_,ha,add_comm ..⟩

theorem bar [Phases] [InfiniteLaws] {u v} (h : red u ≠ red v) :
    Coprime 1 1 (thetaBar u) (thetaBar v) := by
  refine ⟨zero_le_one, zero_le_one, thetaBar_mem _, thetaBar_mem _, fun r hr f hf => ?_⟩
  obtain ⟨_,ha,_,hb,rfl⟩ := thetaBar_generate h (by linarith) hf
  exact ⟨_,ha,_,hb,rfl⟩

variable [TorsionLaws]

theorem one (ht : t ∈ unary e) (he : 0 ≤ e) : Coprime 0 e 1 t :=
  ⟨le_rfl, he, unary_one, ht, fun _ _ f hf =>
    ⟨f, by simpa, 0, Submodule.zero_mem _, by rw [mul_zero, add_zero, one_mul]⟩⟩

theorem mul (h : Coprime d e s t) (k : Coprime d' e s' t) :
    Coprime (d+d') e (s*s') t := by
  refine ⟨add_nonneg h.snn k.snn, h.tnn, unary_mul h.left k.left, h.right, ?_⟩
  intro r hr f hf
  obtain ⟨a,ha,b,hb,rfl⟩ := h.generate _ (by linarith [k.snn]) _ hf
  obtain ⟨a',ha',b',hb',rfl⟩ := k.generate _ (by linarith) _ ha
  refine ⟨_, by rwa [← sub_sub], s*b'+b, Submodule.add_mem _ ?_ hb, ?_⟩
  · convert unary_mul h.left hb' using 2
    ring
  · ring

end Coprime

variable [Phases]

theorem theta_add (l m : Bill) : theta (l + m) = theta l * theta m :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add ..)

theorem theta_single (x) : theta (Finsupp.single x 1) = thetaBar (-representative x) := by
  simp [theta, representative]

theorem theta_zero : theta 0 = 1 := by simp [theta]

variable [TorsionLaws] [InfiniteLaws]

theorem theta_mem (l : Bill) : theta l ∈ unary l.total := by
  induction l using bill_ind with
  | zero => simpa [theta_zero, total_zero] using unary_one
  | single => rw [theta_single, total_single, Nat.cast_one]; exact thetaBar_mem _
  | add _ _ ih jh =>
    rw [theta_add, total_add, Nat.cast_add]
    exact unary_mul ih jh

theorem theta_coprime {l m : Bill} (h : Disjoint l m) :
    Coprime l.total m.total (theta l) (theta m) := by
  induction l using bill_ind with
  | zero =>
    rw [theta_zero, total_zero, Nat.cast_zero]
    exact Coprime.one (theta_mem _) (by positivity)
  | add _ _ ih jh =>
    rw [theta_add, total_add, Nat.cast_add]
    exact (ih (h.mono_left le_self_add)).mul (jh (h.mono_left le_add_self))
  | single x =>
    apply Coprime.symm
    induction m using bill_ind with
    | zero =>
      rw [theta_zero, total_zero, Nat.cast_zero]
      exact Coprime.one (theta_mem _) (by positivity)
    | add _ _ ih jh =>
      rw [theta_add, total_add, Nat.cast_add]
      exact (ih (h.mono_right le_self_add)).mul (jh (h.mono_right le_add_self))
    | single y =>
      simp only [theta_single,total_single,Nat.cast_one]
      apply Coprime.bar
      simp only [map_neg, red_representative, ne_eq, neg_inj]
      rintro rfl
      simpa using Finsupp.disjoint_iff.mp h

section
omit [InfiniteLaws] [TorsionLaws]
def shiftLinear (a : P) : (P → K0) →ₗ[K0] P → K0 where
  toFun := shift4 a
  map_add' _ _ := funext fun _ => add_div ..
  map_smul' _ _ := funext fun _ => mul_div_assoc ..

omit [Division] [TorsionData] in
theorem shiftLinear_apply (a : P) (f) : shiftLinear a f = shift4 a f := rfl

variable [PhaseLaws] [UnaryLaws]

omit [PhaseLaws] in
private theorem translate (a : P) {f} (hf : f ∈ code 4 0) :
    (fun x => f (x+a)) ∈ code 4 ((4 : ℕ) • a) := by
  simpa using code_shift hf a

theorem unary_shift4 (a : P) (f) (hf : f ∈ code 4 0) : shift4 a f ∈ unary 4 := by
  have h := (mem_code.mp (translate a hf)).2
  have e : shift4 a f = untwist ((4 : ℕ) • a) (fun x => f (x+a)) := by
    funext
    rw [untwist_apply, phase_nsmul_left]
    rfl
  rw [e]
  exact_mod_cast h

theorem div_shift (η : P) {f} (hf : f ∈ code 4 0) (hz : f 0 = 0) :
    ∃ g ∈ unary 3, shift4 (-η) f = theta (Finsupp.single (red η) 1) * g := by
  let t := representative (red η)
  let p := (4 : ℕ) • -η
  have h := translate (-η) hf
  have ht : Period (t - η) := red_eq_iff.mp (red_representative _)
  have hv : f (t + -η) = 0 := by simpa [hz, sub_eq_add_neg] using (mem_code.mp hf).1 0 _ ht
  obtain ⟨g,⟨hg,e⟩,_⟩ := code_div h (t := fun _ : Unit => t) (fun _ _ _ => rfl) (fun _ => hv)
  have hg' : g ∈ code 3 (p+t) := by simpa [p] using hg
  refine ⟨untwist (p+t) g, ?_, ?_⟩
  · exact_mod_cast (mem_code.mp hg').2
  rw [theta_single]
  funext x
  change f (x + -η) / _ = _
  rw [e, ←phase_nsmul_left, Pi.mul_apply, thetaBar, untwist_apply, ←mul_div_mul_comm,
    ←PhaseLaws.phase_add_left]
  simp [t, p, sub_eq_add_neg, add_left_comm, mul_comm]

private theorem shift_witness (a b : P) :
    ∃ f : code 4 0,
      shift4 a f = let u := thetaBar (a+b) * thetaBar (a + -b); u*u := by
  have h := code_add_mul (theta_shift b) (theta_shift (-b))
  have h' := code_add_mul h h
  rw [add_neg_cancel, add_zero, show (1+1) + (1+1 : ℤ) = 4 by decide] at h'
  refine ⟨⟨_,h'⟩, ?_⟩
  funext p
  simp only [shift4, Pi.mul_apply, thetaBar, add_assoc]
  rw [←mul_div_mul_comm, ←mul_div_mul_comm, ←PhaseLaws.phase_add_left]
  rw [show a+b+(a + -b) = a+a by abel, PhaseLaws.phase_add_left]
  ring

end

variable [PhaseLaws] [UnaryLaws]

theorem shift_pair (a : P) :
    ∃ f g : code 4 0, Coprime 4 4 (shift4 a f) (shift4 a g) := by
  obtain ⟨d,hd⟩ := exists_ne (0 : DeckMod)
  obtain ⟨b,rfl⟩ := red_surjective d
  obtain ⟨f,hf⟩ := shift_witness a 0
  obtain ⟨g,hg⟩ := shift_witness a b
  refine ⟨f,g,?_⟩
  rw [hf,hg,neg_zero,add_zero]
  have h := Coprime.mul
    (Coprime.bar (show red (a+b) ≠ red a from by simpa only [map_add, Ne,
      add_eq_left] using hd))
    (Coprime.bar (show red (a + -b) ≠ red a from by simpa only [map_add,
      map_neg, Ne, add_eq_left, neg_eq_zero] using hd))
  have i := (h.mul h).symm
  have j := i.mul i
  rw [show (4 : ℚ) = 1+1+(1+1) by norm_num]
  exact j.mul j
