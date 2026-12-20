module

public import OAI.NumberTheory.BSD.C06.Frame.Coin
public import OAI.NumberTheory.BSD.Cat.Mat.Reindex
public import Mathlib.SetTheory.Cardinal.Finite
public import OAI.NumberTheory.BSD.Prob.Label.Basic
public import OAI.NumberTheory.BSD.Prob.Label.StageDefs
import OAI.NumberTheory.BSD.Prob.Label.Map
import Mathlib.Tactic.Linarith

set_option autoImplicit false

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.C06.Frame.Copy

variable {C : Stage} {X Y : C.Obj}
variable {ι κ γ : Type} [Finite ι] [Finite κ] [Finite γ]

abbrev Cuts (ι : Type) [Finite ι] (X : C.Obj) := (C.copies ι X).Cut

def size (ι : Type) : ℝ := Nat.card ι

lemma size_pos (ι : Type) [Finite ι] [Nonempty ι] : 0 < size ι :=
  Nat.cast_pos.mpr Nat.card_pos

lemma size_prod (ι κ : Type) : size (ι × κ) = size ι * size κ := by
  simp [size, Nat.card_prod]

def arrow (ι : Type) [Finite ι] (f : X ⟶ₒ Y) :
    C.copies ι X ⟶ₒ C.copies ι Y := Hom.piMap fun _ => f

@[simp] lemma arrow_apply (f : X ⟶ₒ Y) (x : C.copies ι X) (i : ι) :
    arrow ι f x i = f (x i) := rfl

lemma arrow_injective (ι : Type) [Finite ι] {f : X ⟶ₒ Y} (hf : Function.Injective f) :
    Function.Injective (arrow ι f) :=
  fun _ _ e => funext fun i => hf (congrFun e i)

lemma arrow_surjective (ι : Type) [Finite ι] {f : X ⟶ₒ Y} (hf : Function.Surjective f) :
    Function.Surjective (arrow ι f) := by
  intro y
  choose x hx using fun i => hf (y i)
  exact ⟨x, funext hx⟩

lemma arrow_bijective (ι : Type) [Finite ι] {f : X ⟶ₒ Y} (hf : Function.Bijective f) :
    Function.Bijective (arrow ι f) :=
  ⟨arrow_injective ι hf.1, arrow_surjective ι hf.2⟩

lemma arrow_comp (ι : Type) [Finite ι] {Z : C.Obj} (g : Y ⟶ₒ Z) (f : X ⟶ₒ Y) :
    arrow ι (g.comp f) = (arrow ι g).comp (arrow ι f) := rfl

def dup (ι : Type) [Finite ι] (S : X.Cut) : Cuts ι X :=
  Cut.pi fun _ => S

lemma mem_dup {S : X.Cut} {x : C.copies ι X} :
    x ∈ dup ι S ↔ ∀ i, x i ∈ S := .rfl

@[simp] lemma dup_bot : dup ι (⊥ : X.Cut) = ⊥ := Cut.pi_bot

@[simp] lemma dup_top : dup ι (⊤ : X.Cut) = ⊤ := Cut.pi_top

lemma dup_mono (ι : Type) [Finite ι] : Monotone (dup ι (X := X)) :=
  fun _ _ h _ hx i => h (hx i)

lemma dup_inf (ι : Type) [Finite ι] (S T : X.Cut) :
    dup ι (S ⊓ T) = dup ι S ⊓ dup ι T := by
  ext x
  simp only [mem_dup, Cut.mem_inf, forall_and]

lemma dup_sup (ι : Type) [Finite ι] (S T : X.Cut) :
    dup ι (S ⊔ T) = dup ι S ⊔ dup ι T := by
  refine le_antisymm ?_ (sup_le (dup_mono ι le_sup_left) (dup_mono ι le_sup_right))
  intro x hx
  choose y hy z hz e using fun i => Cut.mem_sup.mp (hx i)
  exact Cut.mem_sup.mpr ⟨y, hy, z, hz, funext e⟩

lemma map_dup (ι : Type) [Finite ι] (f : X ⟶ₒ Y) (S : X.Cut) :
    (arrow ι f).map (dup ι S) = dup ι (f.map S) := by
  refine le_antisymm (Hom.map_le.mpr (fun _ hx i => f.map_mem (hx i))) ?_
  intro y hy
  choose x hx e using fun i => Hom.mem_map.mp (hy i)
  exact Hom.mem_map.mpr ⟨x, hx, funext e⟩

lemma comap_dup (ι : Type) [Finite ι] (f : X ⟶ₒ Y) (S : Y.Cut) :
    (arrow ι f).comap (dup ι S) = dup ι (f.comap S) := Cut.ext fun _ => .rfl

lemma len_dup (ι : Type) [Finite ι] (S : X.Cut) :
    len (dup ι S) = size ι * len S := by
  let := Fintype.ofFinite ι
  simp [dup, Cut.len_pi, size, Nat.card_eq_fintype_card]

lemma gap_dup (ι : Type) [Finite ι] (S T : X.Cut) :
    gap (dup ι S) (dup ι T) = size ι * gap S T := by
  rw [gap_eq, ← dup_inf, len_dup, len_dup, gap_eq, mul_sub]

lemma dist_dup [C.Full] (ι : Type) [Finite ι] (S T : X.Cut) :
    dist (dup ι S) (dup ι T) = size ι * dist S T := by
  rw [dist_eq_d1, dist_eq_d1, d1_eq, d1_eq, gap_dup, gap_dup, mul_add]

lemma len_comap_bijective {f : X ⟶ₒ Y} (hf : Function.Bijective f) (S : Y.Cut) :
    len (f.comap S) = len S := by
  rw [← Hom.len_map_of_injective hf.1, Hom.map_comap_of_surjective hf.2]

lemma comap_sup_surjective {f : X ⟶ₒ Y} (hf : Function.Surjective f) (S T : Y.Cut) :
    f.comap (S ⊔ T) = f.comap S ⊔ f.comap T := by
  rw [← Hom.comap_sup_map, Hom.map_comap_of_surjective hf]

/-- Group a collection of copies into blocks via e. -/
def groupIso (e : γ × ι ≃ κ) (X : C.Obj) :
    C.copies κ X ≅ₒ C.copies γ (C.copies ι X) :=
  (copiesEquiv e.symm X).trans (piProd _)

lemma groupIso_apply (e : γ × ι ≃ κ) (x : C.copies κ X) (j i) :
    groupIso e X x j i = x (e (j,i)) := rfl

/-- Amplify a cut on copies. Each block indexed by j satisfies S. -/
def amp (e : γ × ι ≃ κ) (S : Cuts ι X) : Cuts κ X :=
  (groupIso e X).hom.comap (dup γ S)

lemma mem_amp {e : γ × ι ≃ κ} {S : Cuts ι X} {x : C.copies κ X} :
    x ∈ amp e S ↔ ∀ j, (show C.copies ι X from fun i => x (e (j,i))) ∈ S := .rfl

lemma amp_dup (e : γ × ι ≃ κ) (S : X.Cut) :
    amp e (dup ι S) = dup κ S := by
  ext x
  simp only [mem_amp, mem_dup]
  refine ⟨fun h j => ?_, fun h _ _ => h _⟩
  obtain ⟨⟨a,b⟩, rfl⟩ := e.surjective j
  exact h a b

@[simp] lemma amp_bot (e : γ × ι ≃ κ) : amp (X := X) e ⊥ = ⊥ := by
  rw [← dup_bot, amp_dup, dup_bot]

@[simp] lemma amp_top (e : γ × ι ≃ κ) : amp (X := X) e ⊤ = ⊤ := by
  rw [← dup_top, amp_dup, dup_top]

lemma amp_mono (e : γ × ι ≃ κ) : Monotone (amp (X := X) e) :=
  (groupIso e X).hom.comap_mono.comp (dup_mono γ)

lemma amp_inf (e : γ × ι ≃ κ) (S T : Cuts ι X) :
    amp e (S ⊓ T) = amp e S ⊓ amp e T := by
  simp only [amp, dup_inf, Hom.comap_inf]

lemma amp_sup (e : γ × ι ≃ κ) (S T : Cuts ι X) :
    amp e (S ⊔ T) = amp e S ⊔ amp e T := by
  rw [amp, dup_sup, comap_sup_surjective (groupIso e X).bijective.2]
  rfl

lemma len_amp (e : γ × ι ≃ κ) (S : Cuts ι X) :
    len (amp e S) = size γ * len S := by
  rw [amp, len_comap_bijective (groupIso e X).bijective, len_dup]

lemma gap_amp (e : γ × ι ≃ κ) (S T : Cuts ι X) :
    gap (amp e S) (amp e T) = size γ * gap S T := by
  rw [gap_eq, ← amp_inf, len_amp, len_amp, gap_eq, mul_sub]

lemma dist_amp [C.Full] (e : γ × ι ≃ κ) (S T : Cuts ι X) :
    dist (amp e S) (amp e T) = size γ * dist S T := by
  rw [dist_eq_d1, dist_eq_d1, d1_eq, d1_eq, gap_amp, gap_amp, mul_add]

lemma comap_amp (e : γ × ι ≃ κ) (f : X ⟶ₒ Y) (S : Cuts ι Y) :
    (arrow κ f).comap (amp e S) = amp e ((arrow ι f).comap S) :=
  Cut.ext fun _ => .rfl

lemma map_groupIso (e : γ × ι ≃ κ) (S : Cuts ι X) :
    (groupIso e X).hom.map (amp e S) = dup γ S :=
  Hom.map_comap_of_surjective (groupIso e X).bijective.2 _

lemma map_amp (e : γ × ι ≃ κ) (f : X ⟶ₒ Y) (S : Cuts ι X) :
    (arrow κ f).map (amp e S) = amp e ((arrow ι f).map S) := by
  have h : (groupIso e Y).hom.comp (arrow κ f) =
      (arrow γ (arrow ι f)).comp (groupIso e X).hom := rfl
  rw [← Hom.comap_map_of_injective (groupIso e Y).bijective.1
      ((arrow κ f).map (amp e S)), ← Hom.comp_map, h,
    Hom.comp_map, map_groupIso, map_dup]
  rfl

/-- Amplify a cut on the first factor of the index type. -/
abbrev left (κ : Type) [Finite κ] (S : Cuts ι X) : Cuts (ι × κ) X :=
  amp (Equiv.prodComm ..) S

/-- Amplify a cut on the second factor of the index type. -/
abbrev right (ι : Type) [Finite ι] (T : Cuts κ X) : Cuts (ι × κ) X :=
  amp (Equiv.refl _) T

/-- Column at j. -/
def col (ι : Type) [Finite ι] (X : C.Obj) (j : κ) :
    C.copies (ι × κ) X ⟶ₒ C.copies ι X :=
  Hom.pi fun i => eval _ (i,j)

/-- Row at i. -/
def row (κ : Type) [Finite κ] (X : C.Obj) (i : ι) :
    C.copies (ι × κ) X ⟶ₒ C.copies κ X :=
  Hom.pi fun j => eval _ (i,j)

lemma mem_left {S : Cuts ι X} {x : C.copies (ι × κ) X} :
    x ∈ left κ S ↔ ∀ j, col ι X j x ∈ S := .rfl

lemma mem_right {T : Cuts κ X} {x : C.copies (ι × κ) X} :
    x ∈ right ι T ↔ ∀ i, row κ X i x ∈ T := .rfl

lemma len_left (κ : Type) [Finite κ] (S : Cuts ι X) :
    len (left κ S) = size κ * len S := len_amp ..

lemma len_right (ι : Type) [Finite ι] (T : Cuts κ X) :
    len (right ι T) = size ι * len T := len_amp ..

lemma comap_swap_left (T : Cuts κ X) :
    (copiesEquiv (Equiv.prodComm ι κ) X).hom.comap (left ι T) = right ι T :=
  Cut.ext fun _ => .rfl

lemma comap_swap_right (S : Cuts ι X) :
    (copiesEquiv (Equiv.prodComm ι κ) X).hom.comap (right κ S) = left κ S :=
  Cut.ext fun _ => .rfl

section
variable (δ : Type) [Finite δ]

lemma left_dup (S : X.Cut) :
    left δ (dup ι S) = dup _ S := amp_dup ..

lemma left_inf (S T : Cuts ι X) :
    left δ (S ⊓ T) = left δ S ⊓ left δ T := amp_inf ..

lemma left_sup (S T : Cuts ι X) :
    left δ (S ⊔ T) = left δ S ⊔ left δ T := amp_sup ..

lemma dist_left [C.Full] (S T : Cuts ι X) :
    dist (left δ S) (left δ T) = size δ * dist S T := dist_amp ..

end

section
variable (δ : Type) [Finite δ]

lemma right_dup (S : X.Cut) :
    right δ (dup ι S) = dup _ S := amp_dup ..

lemma right_inf (S T : Cuts ι X) :
    right δ (S ⊓ T) = right δ S ⊓ right δ T := amp_inf ..

lemma right_sup (S T : Cuts ι X) :
    right δ (S ⊔ T) = right δ S ⊔ right δ T := amp_sup ..

lemma dist_right [C.Full] (S T : Cuts ι X) :
    dist (right δ S) (right δ T) = size δ * dist S T := dist_amp ..

end

def meet (S : Cuts ι X) (T : Cuts κ X) : Cuts (ι × κ) X :=
  left κ S ⊓ right ι T

def join (S : Cuts ι X) (T : Cuts κ X) : Cuts (ι × κ) X :=
  left κ S ⊔ right ι T

lemma len_meet_comm (S : Cuts ι X) (T : Cuts κ X) :
    len (meet S T) = len (meet T S) := by
  rw [← len_comap_bijective (copiesEquiv (Equiv.prodComm κ ι) X).bijective,
    meet, Hom.comap_inf, comap_swap_left, comap_swap_right, inf_comm]
  rfl

section Assoc

private abbrev associator (ι κ γ : Type) [Finite ι] [Finite κ] [Finite γ] (X : C.Obj) :=
  copiesEquiv (Equiv.prodAssoc ι κ γ) X

private lemma assoc₁ (S : Cuts ι X) :
    (associator ι κ γ X).hom.comap (left _ S) = left _ (left _ S) := by
  ext x
  rw [Hom.mem_comap, mem_left, mem_left]
  simp only [mem_left]
  exact ⟨fun h k j => h (j,k), fun h jk => h jk.2 jk.1⟩

private lemma assoc₂ (T : Cuts κ X) :
    (associator ι κ γ X).hom.comap (right _ (left _ T)) = left _ (right _ T) := by
  ext x
  rw [Hom.mem_comap, mem_right, mem_left]
  simp only [mem_left, mem_right]
  exact ⟨fun h k i => h i k, fun h i k => h k i⟩

private lemma assoc₃ (R : Cuts γ X) :
    (associator ι κ γ X).hom.comap (right _ (right _ R)) = right _ R := by
  ext x
  simp only [Hom.mem_comap, mem_right]
  exact ⟨fun h ij => h ij.1 ij.2, fun h i j => h (i,j)⟩

lemma len_meet_assoc (S : Cuts ι X) (T : Cuts κ X) (R : Cuts γ X) :
    len (meet (meet S T) R) = len (meet S (meet T R)) := by
  symm
  rw [← len_comap_bijective (associator ι κ γ X).bijective]
  unfold meet
  rw [right_inf, Hom.comap_inf, Hom.comap_inf, assoc₁, assoc₂, assoc₃, left_inf, inf_assoc]

lemma len_join_assoc (S : Cuts ι X) (T : Cuts κ X) (R : Cuts γ X) :
    len (join (join S T) R) = len (join S (join T R)) := by
  symm
  have h := (associator ι κ γ X).bijective
  rw [← len_comap_bijective h]
  unfold join
  rw [right_sup, comap_sup_surjective h.2, comap_sup_surjective h.2,
    assoc₁, assoc₂, assoc₃, left_sup, sup_assoc]

end Assoc

/-! ## Descent -/

lemma gap_map_add_gap_ker_le (f : X ⟶ₒ Y) (U V : X.Cut) :
    gap (f.map U) (f.map V) + gap (U ⊓ f.ker) (V ⊓ f.ker) ≤ gap U V := by
  have h := len_mono (le_inf (f.map_mono (inf_le_left (a := U) (b := V)))
    (f.map_mono inf_le_right))
  rw [gap_eq, gap_eq, gap_eq, inf_assoc, inf_left_comm f.ker, inf_idem,
    sub_add_sub_comm, f.rank U, ← f.rank (U ⊓ V), ← inf_assoc]
  exact sub_le_sub_left (add_le_add_left h _) _

lemma dist_map_add_dist_ker_le [C.Full] (f : X ⟶ₒ Y) (U V : X.Cut) :
    dist (f.map U) (f.map V) + dist (U ⊓ f.ker) (V ⊓ f.ker) ≤ dist U V := by
  simp only [dist_eq_d1, d1_eq]
  rw [add_add_add_comm]
  exact add_le_add (gap_map_add_gap_ker_le f U V) (gap_map_add_gap_ker_le f V U)

lemma col_right (ι : Type) [Finite ι] (j : κ) (T : Cuts κ X) :
    (col ι X j).map (right ι T) = dup ι ((eval _ j).map T) := by
  have h : col ι X j = (arrow ι (eval (fun _ => X) j)).comp
      (groupIso (Equiv.refl _) X).hom := rfl
  rw [h, Hom.comp_map, right, map_groupIso, map_dup]

lemma inf_ker_col_right (ι : Type) [Finite ι] (j : κ) (T : Cuts κ X) :
    right ι T ⊓ (col ι X j).ker = right ι (T ⊓ (eval _ j).ker) := by
  rw [right_inf]
  congr 1
  ext x
  simp only [mem_right, Hom.mem_ker]
  exact funext_iff

private def columns (s : κ → Cuts ι X) : Cuts (ι × κ) X :=
  (groupIso (Equiv.prodComm ..) X).hom.comap (Cut.pi s)

private lemma mem_columns {s : κ → Cuts ι X} {x : C.copies (ι × κ) X} :
    x ∈ columns s ↔ ∀ j, col ι X j x ∈ s j := .rfl

private lemma col_columns (s : κ → Cuts ι X) (j : κ) :
    (col ι X j).map (columns s) = s j := by
  have h : col ι X j = (eval _ j).comp
      (groupIso (Equiv.prodComm ..) X).hom := rfl
  rw [h, Hom.comp_map, columns, Hom.map_comap_of_surjective
    (groupIso _ X).bijective.2, Cut.eval_map_pi]

private lemma inf_ker_col_columns [DecidableEq κ] (s : κ → Cuts ι X) (j : κ) :
    columns s ⊓ (col ι X j).ker = columns (fun i => if i = j then ⊥ else s i) := by
  ext x
  rw [Cut.mem_inf, mem_columns, Hom.mem_ker, mem_columns]
  constructor
  · rintro ⟨h, e⟩ i
    split
    · rename_i he
      subst i
      exact Cut.mem_bot.mpr e
    · exact h i
  · intro h
    refine ⟨fun i => ?_, by simpa using h j⟩
    have le : (if i = j then ⊥ else s i) ≤ s i := by split <;> simp
    exact le (h i)

variable [C.Full]

private lemma descent_aux (J : Finset κ) (s : κ → Cuts ι X) (T : Cuts κ X) (d : ℝ)
    (h : ∀ j ∈ J, ∀ q : X.Cut, d ≤ dist (s j) (dup ι q)) :
    J.card * d ≤ dist (columns s) (right ι T) := by
  classical
  induction J using Finset.induction_on generalizing s T with
  | empty => simp
  | @insert j J hj ih =>
    refine le_trans ?_ (dist_map_add_dist_ker_le (col ι X j) _ _)
    rw [col_columns, col_right, inf_ker_col_columns, inf_ker_col_right,
      Finset.card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul, add_comm]
    refine add_le_add (h j (Finset.mem_insert_self ..) _) (ih _ _ ?_)
    intro i hi
    rw [ite_eq_right (by rintro rfl; exact hj hi)]
    exact h i (Finset.mem_insert_of_mem hi)

/-- Descent from repeated measurements by grading. -/
theorem descent_lt (S : Cuts ι X) (T : Cuts κ X) {d : ℝ}
    (h : dist (left κ S) (right ι T) < size κ * d) :
    ∃ q : X.Cut, dist S (dup ι q) < d := by
  by_contra! hn
  let := Fintype.ofFinite κ
  rw [size, Nat.card_eq_fintype_card, ← Finset.card_univ] at h
  exact h.not_ge (descent_aux Finset.univ (fun _ => S) T d (fun _ _ => hn))

/-- Normalized discrepancy with a single-copy cut. -/
def err (S : Cuts ι X) (q : X.Cut) : ℝ :=
  dist S (dup ι q) / size ι

variable [Nonempty ι] [Nonempty κ]

lemma err_dup (q r : X.Cut) : err (dup ι q) r = dist q r := by
  rw [err, dist_dup, mul_div_cancel_left₀ _ (size_pos ι).ne']

lemma err_bot (q : X.Cut) : err (⊥ : Cuts ι X) q = len q := by
  rw [← dup_bot, err_dup, dist_comm, dist_bot]

lemma dist_eq_err (S : Cuts ι X) (q : X.Cut) :
    dist S (dup ι q) = size ι * err S q := by
  rw [err, mul_div_cancel₀ _ (size_pos ι).ne']

lemma dist_err (S : Cuts ι X) (q r : X.Cut) :
    |dist q r - err S r| ≤ err S q := by
  have h := abs_dist_sub_le (dup ι q) S (dup ι r)
  rw [dist_dup, dist_comm _ S, dist_eq_err, dist_eq_err,
    ← mul_sub, abs_mul, abs_of_pos (size_pos ι)] at h
  exact le_of_mul_le_mul_left h (size_pos ι)

lemma err_dist (S : Cuts ι X) (q r : X.Cut) :
    |err S q - err S r| ≤ dist q r := by
  have h := abs_dist_sub_le (dup ι q) (dup ι r) S
  rw [dist_dup, dist_comm _ S, dist_comm _ S, dist_eq_err, dist_eq_err,
    ← mul_sub, abs_mul, abs_of_pos (size_pos ι)] at h
  exact le_of_mul_le_mul_left h (size_pos ι)

omit [Nonempty ι] in
lemma err_left (S : Cuts ι X) (q : X.Cut) : err (left κ S) q = err S q := by
  rw [err, ← left_dup, dist_left, size_prod, mul_comm (size ι),
    mul_div_mul_left _ _ (size_pos κ).ne']
  rfl

omit [Nonempty κ] in
lemma err_right (T : Cuts κ X) (q : X.Cut) : err (right ι T) q = err T q := by
  rw [err, ← right_dup, dist_right, size_prod, mul_div_mul_left _ _ (size_pos ι).ne']
  rfl

lemma err_sep {S : Cuts ι X} {T : Cuts κ X} {d : ℝ}
    (h : dist (left κ S) (right ι T) = size (ι × κ) * d) (q : X.Cut) :
    |err S q - d| ≤ err T q := by
  have H := abs_dist_sub_le (dup _ q) (right ι T) (left κ S)
  rw [dist_comm _ (left _ _), dist_comm (right _ _) (left _ _), h,
    dist_comm _ (right _ _), dist_eq_err, dist_eq_err, err_left, err_right,
    ← mul_sub, abs_mul, abs_of_pos (size_pos _)] at H
  exact le_of_mul_le_mul_left H (size_pos _)

omit [Nonempty κ] in
lemma descent_err {S : Cuts ι X} {T : Cuts κ X} {d : ℝ}
    (h : dist (left κ S) (right ι T) < size (ι × κ) * d) :
    ∃ q : X.Cut, err S q < d := by
  rw [size_prod, mul_comm (size ι), mul_assoc, mul_comm (size ι)] at h
  obtain ⟨q, hq⟩ := descent_lt S T h
  exact ⟨q, (div_lt_iff₀ (size_pos ι)).mpr hq⟩

lemma gap_map_le_err {f : X ⟶ₒ Y} {S : Cuts ι X} {T : Cuts ι Y}
    (h : (arrow ι f).map S ≤ T) (q : X.Cut) (r : Y.Cut) :
    gap (f.map q) r ≤ err S q + err T r := by
  apply le_of_mul_le_mul_left _ (size_pos ι)
  rw [← gap_dup, ← map_dup, mul_add, ← dist_eq_err, ← dist_eq_err,
    dist_comm S, dist_eq_d1, dist_eq_d1]
  exact (gap_triangle _ ((arrow ι f).map S) _).trans
    (add_le_add ((Hom.gap_map_le_map ..).trans (gap_le_d1 ..))
      ((gap_mono_left h _).trans (gap_le_d1 ..)))

end OAI.NumberTheory.BSD.C06.Frame.Copy

/-! ## Label recovery -/

open MeasureTheory Filter Topology

namespace OAI.NumberTheory.BSD.C06.Frame

open Copy

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {C : Stage} [C.Full] {X Y : C.Obj}

/-- A cut "reading" a coin with respect to the label x:
the error against each event cut is given by the discord. -/
def Reads (x : Label X.Cut Ω) {ι : Type} [Finite ι]
    (S : Cuts ι X) (f : Coin Ω) : Prop :=
  ∀ s (hs : MeasurableSet s), err S (x.ev s) = Coin.discord x.mass f (Coin.event hs)

/-- Reading data. -/
structure Reading (Ω : Type) [MeasurableSpace Ω] (X : C.Obj) where
  ι : Type
  [finite : Finite ι]
  [nonempty : Nonempty ι]
  cut : Cuts ι X
  coin : Coin Ω

attribute [instance] Reading.finite Reading.nonempty

namespace Reading

/-- Expected distance for readings fresh with respect to each other. -/
def Sep (μ : Measure Ω) (r r' : Reading Ω X) : Prop :=
  dist (left _ r.cut) (right _ r'.cut) =
    size (r.ι × r'.ι) * Coin.discord μ r.coin r'.coin

/-- Hypotheses on the set of available readings, and on the law. -/
structure Dense (μ : Measure Ω) (R : Set (Reading Ω X)) : Prop where
  total : X.vol = μ.real Set.univ
  zero : ∃ r ∈ R, r.cut = ⊥ ∧ r.coin = 0
  fresh (s : Set Ω) (hs : MeasurableSet s) {ε : ℝ} (he : 0 < ε) :
    ∀ r ∈ R, ∀ r' ∈ R, ∃ u ∈ R, Coin.discord μ u.coin (Coin.event hs) < ε ∧
      Sep μ r u ∧ Sep μ r' u

lemma Sep.error {r r' : Reading Ω X} (h : Sep μ r r') (q : X.Cut) :
    |err r.cut q - Coin.discord μ r.coin r'.coin| ≤ err r'.cut q :=
  err_sep h q

lemma Sep.error' {r r' : Reading Ω X} (h : Sep μ r r') (q : X.Cut) :
    err r'.cut q ≤ Coin.discord μ r.coin r'.coin + err r.cut q := by
  apply le_of_mul_le_mul_left _ (size_pos (r.ι × r'.ι))
  rw [← err_right (ι := r.ι), ← err_left (κ := r'.ι) r.cut,
    mul_add, ← h, ← dist_eq_err, ← dist_eq_err]
  rw [dist_comm (left _ _) (right _ _)]
  exact dist_triangle ..

lemma dist_eq (q q' : X.Cut) :
    dist q q' = len q + len q' - 2 * len (q ⊓ q') := by
  rw [dist_eq_d1, d1_eq, gap_eq, gap_eq, inf_comm q q']
  ring

variable [IsFiniteMeasure μ]

lemma sep_of_meet (r r' : Reading Ω X)
    (h : len r.cut = size r.ι * Coin.mass μ r.coin)
    (h' : len r'.cut = size r'.ι * Coin.mass μ r'.coin)
    (k : len (meet r.cut r'.cut) = size (r.ι × r'.ι) * Coin.mass μ (r.coin * r'.coin)) :
    Sep μ r r' := by
  rw [Sep, dist_eq, len_left, len_right, ← meet, h, h', k, Coin.discord_eq, size_prod]
  ring

private lemma discord_sub (f g k : Coin Ω) :
    |Coin.discord μ f g - Coin.discord μ f k| ≤ Coin.discord μ g k := by
  rw [abs_sub_le_iff]
  constructor
  · rw [Coin.discord_comm μ g k, sub_le_iff_le_add, add_comm]
    exact Coin.discord_triangle ..
  · rw [sub_le_iff_le_add, add_comm]
    exact Coin.discord_triangle ..

variable {R : Set (Reading Ω X)} {s t : Set Ω}

omit [IsFiniteMeasure μ] in
lemma Dense.approx_coin (h : Dense μ R) (hs : MeasurableSet s) {ε : ℝ} (he : 0 < ε) :
    ∃ r ∈ R, Coin.discord μ r.coin (Coin.event hs) < ε :=
  let ⟨r, hr, _⟩ := h.zero
  let ⟨u, hu, hd, _⟩ := h.fresh _ hs he r hr r hr
  ⟨u, hu, hd⟩

private def Approx (μ : Measure Ω) (R : Set (Reading Ω X))
    (hs : MeasurableSet s) (ε : ℝ) (q : X.Cut) : Prop :=
  ∀ r ∈ R, |err r.cut q - Coin.discord μ r.coin (Coin.event hs)| ≤ ε

private lemma approx_exists (h : Dense μ R) (hs : MeasurableSet s) {ε : ℝ} (he : 0 < ε) :
    ∃ q, Approx μ R hs ε q := by
  have he' : 0 < ε / 5 := by positivity
  obtain ⟨r, hr, hdr⟩ := h.approx_coin hs he'
  have close (g : Coin Ω) (hg : Coin.discord μ g (Coin.event hs) < ε / 5) :
      Coin.discord μ r.coin g < ε / 5 + ε / 5 :=
    (Coin.discord_triangle μ _ (Coin.event hs) _).trans_lt
      (add_lt_add hdr ((Coin.discord_comm ..).trans_lt hg))
  obtain ⟨u, _, hdu, sep, _⟩ := h.fresh _ hs he' r hr r hr
  obtain ⟨q, hq⟩ := descent_err (sep.trans_lt (mul_lt_mul_of_pos_left (close _ hdu) (size_pos _)))
  refine ⟨q, fun r' hr' => ?_⟩
  obtain ⟨v, _, hdv, sep₁, sep₂⟩ := h.fresh _ hs he' r hr r' hr'
  calc
    _ ≤ err v.cut q + Coin.discord μ v.coin (Coin.event hs) :=
      (abs_sub_le _ (Coin.discord μ r'.coin v.coin) _).trans
        (add_le_add (sep₂.error q) (discord_sub ..))
    _ ≤ _ := by linarith only [hdv, close _ hdv, sep₁.error' q, hq]

private lemma approx_dist (h : Dense μ R) {hs : MeasurableSet s} {ht : MeasurableSet t}
    {q q' : X.Cut} {a b : ℝ} (hq : Approx μ R hs a q) (hq' : Approx μ R ht b q') :
    |dist q q' - Coin.discord μ (Coin.event hs) (Coin.event ht)| ≤ a + b := by
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨r, hr, hd⟩ := h.approx_coin hs (half_pos he)
  calc
    _ ≤ err r.cut q + |err r.cut q' - Coin.discord μ (Coin.event hs) (Coin.event ht)| :=
      (abs_sub_le _ (err r.cut q') _).trans (add_le_add (dist_err ..) le_rfl)
    _ ≤ (a + ε / 2) + (b + ε / 2) := by
      refine add_le_add ?_ ((abs_sub_le _ (Coin.discord μ r.coin (Coin.event ht)) _).trans
        (add_le_add (hq' r hr) ?_))
      · linarith only [(abs_sub_le_iff.mp (hq r hr)).1, hd]
      · rw [Coin.discord_comm _ _ (Coin.event ht), Coin.discord_comm _ _ (Coin.event ht)]
        exact (discord_sub ..).trans hd.le
    _ = _ := by ring

private lemma anchor (h : Dense μ R) (hs : MeasurableSet s) :
    ∃ q, Approx μ R hs 0 q := by
  obtain ⟨a, ha, pos, ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose q hq using fun i => approx_exists h hs (pos i)
  have hc : CauchySeq q := by
    refine cauchySeq_of_le_tendsto_0 (fun i => a i + a i) ?_ (by simpa using ht.add ht)
    intro i j k hi hj
    have hd := (abs_sub_le_iff.mp (approx_dist h (hq i) (hq j))).1
    rw [Coin.discord_event_self, sub_zero] at hd
    exact hd.trans (add_le_add (ha.antitone hi) (ha.antitone hj))
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨p, fun r hr => ?_⟩
  have ct : Continuous (err r.cut) :=
    (show LipschitzWith 1 (err r.cut) from LipschitzWith.of_dist_le_mul fun x y => by
      simpa [Real.dist_eq] using err_dist r.cut x y).continuous
  exact le_of_tendsto_of_tendsto'
    ((((ct.tendsto p).comp hp).sub tendsto_const_nhds).abs) ht
    (fun i => hq i r hr)

/-- Recovery of the label. -/
theorem Dense.exists_label (h : Dense μ R) :
    ∃ x : Label X.Cut Ω, x.mass = μ ∧ ∀ r ∈ R, Reads x r.cut r.coin := by
  choose q hq using fun (s : Set Ω) (hs : MeasurableSet s) => anchor h hs
  have eq (r : Reading Ω X) (hr : r ∈ R) {s} (hs : MeasurableSet s) :
      err r.cut (q s hs) = Coin.discord μ r.coin (Coin.event hs) := by
    simpa [sub_eq_zero] using hq s hs r hr
  have rank {s} (hs : MeasurableSet s) : len (q s hs) = μ.real s := by
    obtain ⟨r, hr, hc, hf⟩ := h.zero
    simpa only [hc, hf, err_bot, Coin.discord_comm μ 0, Coin.discord_zero, Coin.mass_event]
      using eq r hr hs
  have rankInf {s t} (hs : MeasurableSet s) (ht : MeasurableSet t) :
      len (q s hs ⊓ q t ht) = μ.real (s ∩ t) := by
    have e : dist (q s hs) (q t ht) = Coin.discord μ (Coin.event hs) (Coin.event ht) := by
      simpa [sub_eq_zero] using approx_dist h (hq s hs) (hq t ht)
    rw [dist_eq, rank, rank, Coin.discord_eq, ← Coin.event_inter] at e
    simp only [Coin.mass_event] at e
    linarith only [e]
  have mono {s t} {hs : MeasurableSet s} {ht : MeasurableSet t} (le : s ⊆ t) :
      q s hs ≤ q t ht :=
    inf_eq_left.mp (eq_of_len_eq inf_le_left (by rw [rankInf, rank, Set.inter_eq_left.mpr le]))
  have dis {s} (hs : MeasurableSet s) :
      q s hs ⊓ q (sᶜ) hs.compl = ⊥ :=
    (eq_of_len_eq bot_le (by rw [rankInf]; simp)).symm
  have cover {s} (hs : MeasurableSet s) :
      q s hs ⊔ q (sᶜ) hs.compl = ⊤ := by
    refine eq_of_len_eq le_top ?_
    have g := gap_eq_sup (q s hs) (q sᶜ hs.compl)
    rw [gap_eq, dis hs, rank, rank, len_bot, sub_zero] at g
    change _ = X.vol
    rw [h.total, ← measureReal_add_measureReal_compl hs, g, sub_add_cancel]
  let x : Label X.Cut Ω := {
    mass := μ
    raw := fun s hs => ⟨q s hs, q sᶜ hs.compl, dis hs, cover hs⟩
    len_raw := by
      intro s hs
      exact show ENNReal.ofReal (len (q s hs)) = μ s by
        rw [rank, Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    raw_mono := fun le => ⟨mono le, mono (Set.compl_subset_compl.mpr le)⟩
    raw_univ := by
      apply Cell.yes_eq_top.mp
      exact eq_of_len_eq le_top ((rank _).trans h.total.symm)
    raw_compl := by
      intro s hs
      refine Cell.ext rfl ?_
      change q sᶜᶜ hs.compl.compl = q s hs
      exact le_antisymm (mono (by simp)) (mono (by simp))
  }
  refine ⟨x, rfl, fun r hr s hs => ?_⟩
  rw [Label.ev, ← x.raw_eq hs]
  exact eq r hr hs

end Reading

lemma Reads.map {Ψ : Type} [MeasurableSpace Ψ] {φ : Ψ → Ω} {hm : Measurable φ}
    {x : Label X.Cut Ψ} {ι : Type} [Finite ι] {S : Cuts ι X} {f : Coin Ω}
    (h : Reads x S (f.pre hm)) :
    Reads (x.map φ) S f := by
  intro s hs
  rw [x.ev_map hm hs, x.mass_map hm, h _ (hm hs), ← Coin.event_pre hm hs,
    Coin.discord_pre]

variable [TopologicalSpace Ω] [CompactSpace Ω] [TopologicalSpace.MetrizableSpace Ω]
variable [BorelSpace Ω]
variable {R : Set (Coin Ω)}

private theorem force (hr : Rich R) (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {s : Set Ω} (hs : MeasurableSet s) {c d : ℝ} (hc : 0 ≤ c)
    (h : ∀ f ∈ R,
      d ≤ c * Coin.discord μ f (Coin.event hs) + Coin.discord ν f (Coin.event hs)) :
    d ≤ 0 := by
  apply le_of_forall_pos_le_add
  intro ε he
  rw [zero_add]
  have p : 0 < c + 1 := by positivity
  obtain ⟨f, hf, hd⟩ := hr.exists_event (μ + ν) hs (div_pos he p)
  rw [lt_div_iff₀' p, Coin.discord_add_measure, add_mul, one_mul] at hd
  refine (h f hf).trans ((add_le_add ?_ ?_).trans hd.le)
  · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Coin.discord_nonneg ..)) hc
  · exact le_add_of_nonneg_left (Coin.discord_nonneg ..)

theorem intertwines_of_readings (hr : Rich R)
    {x : Label X.Cut Ω} {y : Label Y.Cut Ω} {g : X ⟶ₒ Y}
    (h : ∀ f ∈ R, ∃ (ι : Type) (_ : Finite ι) (_ : Nonempty ι)
      (S : Cuts ι X) (T : Cuts ι Y),
      Reads x S f ∧ Reads y T f ∧ (arrow ι g).map S ≤ T) :
    x.Intertwines g y := by
  intro s hs
  apply gap_eq_zero.mp
  refine le_antisymm (force hr x.mass y.mass hs zero_le_one (fun f hf => ?_)) (gap_nonneg ..)
  obtain ⟨ι, _, _, S, T, hx, hy, hle⟩ := h f hf
  rw [one_mul, ← hx s hs, ← hy s hs]
  exact gap_map_le_err hle _ _

theorem push_of_readings (hr : Rich R)
    {D : Stage} [D.Full] {Z : D.Obj}
    {x : Label X.Cut Ω} {z : Label Z.Cut Ω} {g : X.Cut → Z.Cut}
    {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ f ∈ R, ∃ (ι : Type) (_ : Finite ι) (_ : Nonempty ι)
      (S : Cuts ι X) (T : Cuts ι Z),
      Reads x S f ∧ Reads z T f ∧ (∀ q, err T (g q) ≤ c * err S q)) :
    x.Push g z := by
  intro s hs
  symm
  apply dist_le_zero.mp
  refine force hr x.mass z.mass hs hc (fun f hf => ?_)
  obtain ⟨ι, _, _, S, T, hx, hz, hle⟩ := h f hf
  rw [← hx s hs, ← hz s hs]
  exact (sub_le_iff_le_add.mp (abs_sub_le_iff.mp (dist_err T _ _)).1).trans
    (add_le_add (hle _) le_rfl)

end OAI.NumberTheory.BSD.C06.Frame
