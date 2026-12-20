module
public import OAI.NumberTheory.EllipticRank.XTR.Dither.Cone

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Dither
open NSA Growth Tally HX HX.Obj Classical
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

variable {t : Tilt G}

abbrev Coin := fixed Bool
namespace Tilt
variable (t : Tilt G)
abbrev Mat := t.Col ⟶ᵢ t.Row ⟶ᵢ Coin
instance : Nonempty t.Mat := by standardize; infer_instance
abbrev Goal (V : C.Obj) := Πₕ _ : t.Row, V
abbrev Deck (V : C.Obj) := Πₕ _ : t.Col, V

def tail (V : C.Obj) (i : ℕˢ) : (t.Goal V).Sub :=
  Sub.pi (fun k => if hval k < i then ⊥ else ⊤)
@[legal] theorem legal_tail : Legal (t.tail (C := C)) := by unfold tail; legal
end Tilt

def inj (V : C.Obj) (i : t.Row) : V ⟶ₕ t.Goal V := Hom.single (fun _ => V) i
@[legal] theorem legal_inj : Legal (inj (t := t) (C := C)) := by unfold inj; legal

theorem tail_disjoint (i : t.Row) :
    (inj V i).preimage (t.tail V (hval i+1)) = ⊥ := by
  unfold inj Tilt.tail
  rw [Hom.preimage_single_pi, ite_eq_left (by standardize; omega)]

theorem tail_step (i : t.Row) :
    t.tail V (hval i) = (inj V i).image ⊤ ⊔ t.tail V (hval i+1) := by
  unfold inj Tilt.tail
  apply le_antisymm
  · rw [Sub.le_iff]
    intro x hx
    rw [Sub.mem_pi] at hx
    refine Sub.mem_sup.mpr ⟨_,(Hom.single (fun _ => V) i).mem_image_of_mem (Sub.mem_top (x := x.eval i)),
      _, ?_, add_sub_cancel ..⟩
    rw [Sub.mem_pi]
    intro k
    split_ifs with h
    · rw [El.eval_sub, Hom.eval_single]
      split_ifs with e
      · subst k; simp
      · rw [sub_zero]
        simpa [ite_eq_left (show hval k < hval i by standardize with h e; omega)] using hx k
    · exact Sub.mem_top
  · refine sup_le ?_ (Sub.pi_mono ?_)
    · rw [Hom.image_le,Hom.preimage_single_pi,ite_eq_right (lt_irrefl _)]
    · intro k
      split_ifs with h g g <;> try simp
      exfalso
      standardize with h g; omega

/-- Rank up to first i rows. -/
def through (X : (t.Goal V).Sub) (i : ℕˢ) := X.leak (t.tail V i)

/-- Kernel when going back one row, seen as a cut on the new row. -/
def line (X : (t.Goal V).Sub) (i : t.Row) :=
  (inj V i).preimage (X ⊔ t.tail V (hval i+1))

@[legal] theorem legal_through : Legal (through (t := t) (V := V)) := by unfold through; legal
@[legal] theorem legal_line : Legal (line (t := t) (V := V)) := by unfold line; legal

theorem jump (X : (t.Goal V).Sub) (i : t.Row) :
    through X (hval i+1) - through X (hval i) = (line X i).dim := by
  have h := (inj V i).leak_image ⊤ (t.tail V (hval i+1))
  have e := (inj V i).leak_image ⊤ (X ⊔ t.tail V (hval i+1))
  rw [tail_disjoint,Sub.leak_bot,Sub.dim_top,Sub.leak_eq,← tail_step] at h
  rw [Sub.top_leak,Sub.leak_eq,sup_left_comm,← tail_step] at e
  unfold through line
  rw [Sub.leak_eq, Sub.leak_eq]
  trop only [h,e]

theorem final_rank (X : (t.Goal V).Sub) : through X t.m = X.dim := by
  have h : t.tail V t.m = ⊥ := by
    unfold Tilt.tail
    convert! Sub.pi_bot (A := fun (_ : t.Row) => V)
    ext i : 1
    rw [ite_eq_left (by standardize; omega)]
  rw [through,h,Sub.leak_bot]
/-- Row gain on X plus rank gain Z to Y pays for
the join of U and the old row kernel, if U (supported at
the new row) is in the span of X and Y. -/
theorem cross (X Y Z : (t.Goal V).Sub) (i : t.Row) (U : V.Sub)
    (common : Z ≤ X ⊓ Y) (add : (inj V i).image U ≤ X ⊔ Y) :
    (U ⊔ line Z i).dim ≤
      (through X (hval i+1) - through X (hval i)) +
      (through Y (hval i+1) - through Z (hval i+1)) := by
  have zx : Z ≤ X := common.trans inf_le_left
  have zy : Z ≤ Y := common.trans inf_le_right
  have a : U ⊔ line Z i ≤ line (X ⊔ Y) i :=
    sup_le (Hom.image_le.mp (add.trans le_sup_left))
      (Hom.preimage_mono _ (sup_le_sup_right (zx.trans le_sup_left) _))
  apply (Sub.dim_mono a).trans
  rw [← jump]
  have b : through X (hval i) ≤ through (X ⊔ Y) (hval i) := Sub.leak_mono_left le_sup_left _
  let T := t.tail V (hval i+1)
  have s := (X ⊔ T).dim_inf_add_sup (Y ⊔ T)
  have q := Sub.dim_mono (le_inf (sup_le_sup_right zx T) (sup_le_sup_right zy T))
  rw [sup_sup_sup_comm,sup_idem] at s
  unfold through at b ⊢
  simp only [Sub.leak_eq] at b ⊢
  unfold T at s q
  linarith only [s,q,b]

def col (V : C.Obj) (A : t.Mat) (j : t.Col) : V ⟶ₕ t.Goal V :=
  Hom.pi (fun i => if A j i = std true then Hom.id V else 0)

@[legal] theorem legal_col : Legal (col (C := C) (t := t)) := by unfold col; legal

@[internal] def toggle {I J : NSA.Obj.{0}} (i : I) (j : J) (A : J ⟶ᵢ I ⟶ᵢ Coin) :
    J ⟶ᵢ I ⟶ᵢ Coin := ★(fun k l => if k = j ∧ l = i then !(A k l) else A k l)

theorem toggle_bij (i : t.Row) (j : t.Col) : Function.Bijective (toggle i j) := by
  apply Function.Involutive.bijective
  intro A
  standardize; funext; simp only []; split_ifs <;> simp

theorem toggle_col (i : t.Row) (j : t.Col) (A : t.Mat) (k : t.Col) (h : k ≠ j) :
    col V (toggle i j A) k = col V A k := by
  have e : toggle i j A k = A k := by standardize with h; simp [h]
  rw [col,col,e]

theorem eval_col (A : t.Mat) (j : t.Col) (i : t.Row) (x : V.El ⊤) :
    (col V A j x).eval i = if A j i = std true then x else 0 := by
  rw [col,Hom.eval_pi]; split_ifs <;> simp

theorem toggle_span (i : t.Row) (j : t.Col) (A : t.Mat) (U : V.Sub) :
    (inj V i).image U ≤ (col V A j).image U ⊔ (col V (toggle i j A) j).image U := by
  rw [Hom.image_le_iff]
  intro x hx
  let a := col V A j x
  let b := col V (toggle i j A) j x
  let W := (col V A j).image U ⊔ (col V (toggle i j A) j).image U
  have ha : a ∈ₕ W := (show _ ≤ W from le_sup_left) (Hom.mem_image_of_mem _ hx)
  have hb : b ∈ₕ W := (show _ ≤ W from le_sup_right) (Hom.mem_image_of_mem _ hx)
  have e : inj V i x = (if A j i = std true then a - b else b - a) := by
    ext k
    unfold a b
    rw [inj, Hom.eval_single, apply_ite (fun z => El.eval z k)]
    simp only [El.eval_sub,eval_col]
    by_cases h : k = i
    · subst k
      have f : toggle i j A j i = std true ↔ A j i ≠ std true := by standardize; simp
      simp [f]; split_ifs <;> simp_all
    · have f : toggle i j A j k = A j k := by standardize with h; simp [h]
      simp [h,f]
  rw [e]
  split_ifs
  · exact W.sub_mem ha hb
  · exact W.sub_mem hb ha

def fold (V : C.Obj) (A : t.Mat) : t.Deck V ⟶ₕ t.Goal V := Hom.copi (col V A)
@[legal] theorem legal_fold : Legal (fold (C := C) (t := t)) := by unfold fold; legal

/-- Image on first n columns. -/
def fan (A : t.Mat) (T : t.Col → V.Sub) (n : ℕˢ) :=
  ⋁ₕ j, if hval j < n then (col V A j).image (T j) else ⊥

@[legal] theorem legal_fan : Legal (fan (V := V) (t := t)) := by unfold fan; legal

variable (A : t.Mat) {T : t.Col → V.Sub} (lT : Legal T)

theorem fan_part (j : t.Col) {n} (h : hval j < n) : (col V A j).image (T j) ≤ fan A T n := by
  unfold fan
  apply le_trans _ (Sub.le_join _ j)
  rw [ite_eq_left h]

theorem fan_early (n) (S : t.Col → V.Sub) (h : ∀ j, hval j < n → T j = S j) :
    fan A T n = fan A S n := by
  unfold fan
  congr 1; funext k
  split_ifs with hk
  · rw [h k hk]
  · rfl

include lT

theorem fan_last : fan A T (2*t.m) = (fold V A).image (Sub.pi T) := by
  rw [fold,Hom.image_copi_pi,fan]
  congr 1; funext j
  rw [ite_eq_left (by standardize; omega)]

theorem fan_cap (n : ℕˢ) : fan A T n ≤ fan A T (2*t.m) := by
  unfold fan
  refine Sub.join_mono ?_
  intro k
  rw [ite_eq_left (show hval k < 2*t.m by standardize; omega)]
  split_ifs <;> simp
/-- Deterministic step inequality by toggling the corner entry:
the two images together span at least the input at that corner
(on the last row). -/
theorem corner (i : t.Row) (j : t.Col) :
    (T j ⊔ line (fan A T (hval j)) i).dim ≤
      (through (fan A T (hval j + 1)) (hval i+1) -
        through (fan A T (hval j + 1)) (hval i)) +
      (through (fan (toggle i j A) T (hval j + 1)) (hval i+1) -
        through (fan A T (hval j)) (hval i+1)) := by
  have h : hval j < hval j + 1 := by standardize; omega
  apply cross
  · conv_lhs => unfold fan
    refine Sub.join_le ?_
    intro k
    split_ifs with e
    · refine le_inf (fan_part A k (e.trans h)) ?_
      rw [← toggle_col i j A k (by rintro rfl; exact lt_irrefl _ e)]
      exact fan_part _ k (e.trans h)
    · exact bot_le
  · exact (toggle_span ..).trans (sup_le_sup (fan_part A j h) (fan_part _ j h))

end OAI.NumberTheory.RankCircuits.XTR.Dither
