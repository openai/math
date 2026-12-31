module

public import OAI.NumberTheory.Langlands.Arena.Exterior
public import Mathlib.Analysis.Normed.Module.Alternating.Curry
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic

/-!
# Projective universal property for completed exterior powers

We transfer products not to a target Arena, but to a representation;
we specialize to contraction operators on a tuple of spaces of forms.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Arena.Exterior

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
variable {n d : ℕ}

namespace Action

-- Transfer to an operator algebra. As in Grid.lean.
variable {A : Type} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
  (f : V →L[ℂ] A) (sq : ∀ v, f v * f v = 0)

def column : slot V →L[ℂ] A :=
  ((cell V).aug.smulRight 1) + f.comp (cell V).mid

omit [CompleteSpace A] in
lemma column_one : column f 1 = 1 := by simp [column]

omit [CompleteSpace A] in
lemma column_form (v) : column f ((cell V).form v) = f v := by simp [column]

/-- Note reversed multiplication (right action). -/
def place : (n : ℕ) → grid V n →L[ℂ] A
  | 0 => ContinuousLinearMap.toSpanSingleton ℂ 1
  | n+1 => Arena.lift ((ContinuousLinearMap.mul ℂ A).flip.bilinearComp
      (column f) (place n))

lemma place_box (n x y) : place f (n+1) (box x y) = place f n y * column f x := by
  rw [place,lift_box]
  rfl

lemma place_one (n) : place f n 1 = 1 := by
  induction n with
  | zero => exact one_smul ℂ _
  | succ n ih => rw [← box_one, place_box, ih, column_one, mul_one]

omit [CompleteSpace A] in
lemma column_mul {i x} (hx : (slot V).gr.Homog i x) (u) :
    column f ((cell V).form u * x) = (1-(i:ℂ)) • (column f x * f u) := by
  by_cases h0 : i = 0
  · subst i
    rw [(cell V).eq_aug hx,mul_smul_comm,map_smul,map_smul]
    simp [column_one,column_form]
  by_cases h1 : i = 1
  · subst i
    have : (cell V).form u * x = 0 :=
      ((slot V).homog_mul ((cell V).homog_form u) hx).zero_high
        (by change ((1:ℕ):ℤ) < _; decide)
    simp [this]
  simp [slot_zero hx h0 h1]

open Hyper
include sq

omit [CompleteSpace A] in
lemma signed_column {i x} (hx : (slot V).gr.Homog i x) (u) :
    sgn ℂ (1*i) • (f u * column f x) = column f x * f u := by
  by_cases h0 : i = 0
  · subst i
    rw [(cell V).eq_aug hx,map_smul]
    simp [column_one,sgn]
  by_cases h1 : i = 1
  · subst i
    rw [(cell V).eq_form hx,column_form]
    have h := sq (u + (cell V).mid x)
    rw [map_add,add_mul,mul_add,mul_add,sq,sq,zero_add,add_zero] at h
    simpa [sgn] using neg_eq_of_add_eq_zero_right h
  simp [slot_zero hx h0 h1]

lemma place_mul (u) {k t} (ht : (grid V n).gr.Homog k t) :
    place f n (diagonal V n u * t) = ((n:ℂ)-k) • (place f n t * f u) := by
  induction n generalizing k with
  | zero =>
    by_cases h : k = 0
    · subst k; rw [diagonal_zero]; simp
    have : t = 0 := ht.zero (by rw [CGrade.mem_degrees,height_grid]; omega)
    simp [this]
  | succ n ih =>
    refine (slot V).homog_tensor_induction (grid V n)
      (P := fun t => place f (n+1) (diagonal V (n+1) u * t) =
        (((n+1:ℕ):ℂ)-k) • (place f (n+1) t * f u)) ht ?_ ?_ ?_
    · exact isClosed_eq (by fun_prop) (by fun_prop)
    · rintro i j x y hx hy rfl
      rw [diagonal_succ,add_mul,left_mul_box,right_apply,
        box_mul_sgn (diagonal_homog V n u) hx, one_mul x,
        map_add,map_smul,place_box,place_box,place_box,
        column_mul f hx,ih hy,
        smul_mul_assoc,smul_comm (sgn ℂ _), mul_assoc (place f n y) (f u),
        ← mul_smul_comm (sgn ℂ _), signed_column f sq hx u]
      rw [mul_smul_comm, ← mul_assoc]
      push_cast
      module
    · intro x y hx hy
      rw [mul_add,map_add,hx,hy,map_add,add_mul,smul_add]

def run : List V → A
  | [] => 1
  | u::l => run l * f u

lemma place_word (l) (hl : l.length ≤ n) :
    place f n (word (diagonal V n) l) =
      (n.descFactorial l.length : ℂ) • run f l := by
  induction l with
  | nil => simp [word,run,place_one]
  | cons u l ih =>
    have h : l.length ≤ n := by simpa using le_trans (Nat.le_succ l.length) hl
    have hw := word_homog (diagonal V n) (diagonal_homog V n) l
    simp only [word,List.map_cons,List.prod_cons,List.length_cons]
    change place f n (diagonal V n u * word (diagonal V n) l) = _
    rw [place_mul f sq _ hw,ih h,smul_mul_assoc,smul_smul]
    rw [Nat.descFactorial_succ, Nat.cast_mul,Nat.cast_sub h]
    simp [run]

lemma place_read (l) (hl : l.length ≤ n) :
    place f n (sectionL V n (word (form V n) l)) = run f l := by
  simp only [sectionL,ContinuousLinearMap.comp_apply,SHom.L_coe]
  rw [SHom_word _ (incl_form V n),
    correct_homog (word_homog _ (diagonal_homog _ _) l),
    Int.toNat_natCast,map_smul, place_word f sq l hl, inv_smul_smul₀]
  exact_mod_cast (Nat.descFactorial_pos.mpr hl).ne'

end Action

namespace Forms
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
variable (V W) in
abbrev Fam (d : ℕ) :=
  ∀ i : Fin (d+1), V [⋀^Fin i.val]→L[ℂ] W

local notation "M" => Fam V W d

omit [CompleteSpace V]

def row (i : Fin (d+1)) :
    V →L[ℂ] M →L[ℂ] V [⋀^Fin i.val]→L[ℂ] W :=
  if h : i.val + 1 < d+1 then
    (ContinuousAlternatingMap.curryLeftLI.toContinuousLinearMap.comp
      (ContinuousLinearMap.proj (⟨i.val+1,h⟩ : Fin (d+1)))).flip
  else 0

def contract : V →L[ℂ] M →L[ℂ] M :=
  ∑ i : Fin (d+1), ((ContinuousLinearMap.single ℂ
      (fun i : Fin (d+1) => V [⋀^Fin i.val]→L[ℂ] W) i).postcomp M).comp (row i)

lemma eval (u) (f : M) (i) :
    contract u f i =
      if h : i.val + 1 < d+1 then (f ⟨i.val+1,h⟩).curryLeft u else 0 := by
  rw [contract,sum_apply,sum_apply,
    Finset.sum_apply,Finset.sum_eq_single i]
  · change (Pi.single i (row i u f) : M) i = _
    rw [Pi.single_eq_same,row]
    split <;> rfl
  · intro j _ h
    change (Pi.single j (row j u f) : M) i = _
    rw [Pi.single_eq_of_ne h.symm]
  · simp

lemma square (u) : contract u * contract u = (0 : M →L[ℂ] M) := by
  apply ContinuousLinearMap.ext; intro f; funext i
  change contract u (contract u f) i = 0
  rw [eval]
  split
  · rw [eval]
    split
    · exact ContinuousAlternatingMap.curryLeft_same _ u
    · rfl
  · rfl

def base : M →L[ℂ] W :=
  (ContinuousAlternatingMap.apply ℂ V W (0 : Fin 0 → V)).comp
    (ContinuousLinearMap.proj 0)

lemma run (f : M) {k : ℕ} (hk : k < d+1) (v : Fin k → V) :
    base (Action.run (A := M →L[ℂ] M) contract (List.ofFn v) f) = f ⟨k,hk⟩ v := by
  induction k generalizing f with
  | zero =>
    have : v = 0 := Subsingleton.elim ..
    rw [this]; rfl
  | succ k ih =>
    rw [List.ofFn_succ,Action.run,mul_apply_eq_comp,
      ih _ (by omega),eval,dite_eq_left hk,ContinuousAlternatingMap.curryLeft_apply_apply]
    have h : Matrix.vecCons (v 0) (fun i => v i.succ) = v := by
      funext i; cases i using Fin.cases <;> simp
    rw [h]

end Forms

local notation "E" => exterior V n
local notation "G" => Arena.gr E

lemma wedge_map (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    (n d : ℕ) :
    ∃ a : V [⋀^Fin d]→L[ℂ] (exterior V n).gr.piece d,
      ∀ v, (a v : exterior V n) = word (form V n) (List.ofFn v) := by
  let p := ExteriorAlgebra.lift ℂ
    ⟨(form V n).toLinearMap,fun v => (exterior V n).square_zero (homog_form V n v)⟩
  let f := p.toLinearMap.compAlternatingMap (ExteriorAlgebra.ιMulti ℂ d)
  have h (v) : f v = word (form V n) (List.ofFn v) := by
    change p (ExteriorAlgebra.ιMulti ℂ d v) = _
    rw [ExteriorAlgebra.ιMulti_apply,map_list_prod]
    simp [word,Function.comp_def,p]
  have hc : Continuous f := by
    change Continuous fun v => f v
    simp_rw [h]
    simpa only [word,List.map_ofFn,Function.comp_def,id_eq] using
      continuous_list_prod (f := fun i : Fin d => fun v : Fin d → V => form V n (v i))
        (List.ofFn id) (fun i _ => by fun_prop)
  let g : V [⋀^Fin d]→L[ℂ] (exterior V n) := { f with cont := hc }
  refine ⟨((exterior V n).gr.coord d).compContinuousAlternatingMap g,fun v => ?_⟩
  change (exterior V n).gr.proj d (f v) = _
  rw [h]
  exact CGrade.Homog.proj_self (by
    simpa using word_homog _ (homog_form V n) (List.ofFn v))

variable (V n d) in
/-- Canonical wedge product. -/
public def wedge : V [⋀^Fin d]→L[ℂ] ((exterior V n).gr.piece d) :=
  (wedge_map V n d).choose

variable (V n d) in
public lemma wedge_apply (v) :
    (wedge V n d v : E) = word (form V n) (List.ofFn v) :=
  (wedge_map V n d).choose_spec _

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]

lemma wedge_ext {p q : ((G).piece d) →L[ℂ] W}
    (h : ∀ v, p (wedge V n d v) = q (wedge V n d v)) : p = q := by
  let r := (G).coord d
  have re (x : (G).piece d) : r x = x :=
    Subtype.ext (CGrade.Homog.proj_self x.prop)
  apply ContinuousLinearMap.ext; intro x
  rw [← re x]
  refine (generates V n).of_homog x.prop (fun y => p (r y) = q (r y))
    (isClosed_eq (by fun_prop) (by fun_prop)) (by simp) ?_
    (fun c y e => by rw [map_smul,map_smul,map_smul,e])
    (fun y z e g => by rw [map_add,map_add,map_add,e,g])
  intro l hl
  have : d = l.length := by omega
  subst d
  rw [show word (form V n) l = word (form V n) (List.ofFn l.get) by simp, ← wedge_apply, re, h]

open Forms
local notation "M" => Fam V W d

/-- Grade d is universal for continuous alternating d-forms to Banach spaces. -/
public theorem wedge_universal [CompleteSpace W] (h : d ≤ n)
    (f : V [⋀^Fin d]→L[ℂ] W) :
    ∃! p : ((G).piece d) →L[ℂ] W, ∀ v, p (wedge V n d v) = f v := by
  let a : M := Pi.single (Fin.last d) f
  let ρ := Action.place (A := M →L[ℂ] M) contract n
  let s := sectionL V n
  let p := base.comp ((ρ.flip a).comp (s.comp ((G).piece d).subtypeL))
  have e (v) : p (wedge V n d v) = f v := by
    change base (Action.place (A := M →L[ℂ] M) contract n
      (sectionL V n (wedge V n d v)) a) = _
    rw [wedge_apply,Action.place_read _ square _ (by simpa using h),run a (Nat.lt_succ_self d)]
    have : a ⟨d,by omega⟩ = f := Pi.single_eq_same (Fin.last d) _
    rw [this]
  exact ⟨p,e,fun q g => wedge_ext fun v => (g v).trans (e v).symm⟩

end OAI.NumberTheory.Langlands.Arena.Exterior
