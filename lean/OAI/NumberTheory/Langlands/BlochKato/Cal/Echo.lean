module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Press
public import OAI.NumberTheory.Langlands.BlochKato.Cal.Port
public import Mathlib.Basic.Finite.Sum

/-!
# Echo: grading in one step

Paper 9 SR §14, SW C8. A pressure state matches the desired registers
to formal registers. The ideal copies (formal registers on the scalar
chart) are made cold in the matching process, and discrepancies hot.
One heating and split projection suffice here.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal
open EN

/-- Words on a strip. -/
abbrev Ribbon (W I : Type) := I → W

/-- Coordinates and their formal copies. -/
abbrev Pairline (W I : Type) := Ribbon W I × Ribbon W I

variable {I C W : Type}

/-- Overwrite internal coordinates of a point. -/
def patch (s : I ↪ C) (v : Ribbon W C) (x : Ribbon W I) : Ribbon W C :=
  Function.extend s x v

lemma patch_at (s : I ↪ C) (v : Ribbon W C) (x : Ribbon W I) (i : I) :
    patch s v x (s i) = x i :=
  s.injective.extend_apply ..

lemma patch_off (s : I ↪ C) (v : Ribbon W C) (x : Ribbon W I) (c : C)
    (h : ∀ i, s i ≠ c) :
    patch s v x c = v c :=
  Function.extend_apply' _ _ _ (not_exists.mpr h)

lemma ribbon_ext (s : I ↪ C) {v w : Ribbon W C}
    (atloc : ∀ i, v (s i) = w (s i)) (off : ∀ c, (∀ i, s i ≠ c) → v c = w c) : v = w := by
  funext c
  by_cases h : ∃ i, s i = c
  · obtain ⟨i,rfl⟩ := h
    exact atloc i
  · exact off c (not_exists.mp h)

variable [AddCommGroup W] (s : I ↪ C)

/-- Matching coordinates. Pressure coordinates (x,a), ideal v
(including external scalar coordinates) become:

* final coordinates `y`: `x` inside, `v` outside;
* hot discrepancy `a - v|I`;
* cold ideal `v|I`.
-/
def echoMap : Pairline W I × Ribbon W C ≃ Ribbon W C × Pairline W I where
  toFun := fun (p,v) => (patch s v p.1, p.2 - v ∘ s, v ∘ s)
  invFun := fun (y,h,c) => ((y ∘ s, h+c), patch s y c)
  left_inv := by
    rintro ⟨⟨x,a⟩,v⟩
    refine Prod.ext (Prod.ext (funext fun i => patch_at ..) (sub_add_cancel ..)) ?_
    refine ribbon_ext s (fun i => ?_) (fun c hc => ?_)
    · exact patch_at s (patch s v x) (v ∘ s) i
    · exact (patch_off _ _ _ c hc).trans (patch_off _ _ _ c hc)
  right_inv := by
    rintro ⟨y,h,c⟩
    have e : patch s y c ∘ s = c := funext fun i => patch_at ..
    refine Prod.ext ?_ (Prod.ext ?_ e)
    · exact ribbon_ext s (patch_at s (patch s y c) (y ∘ s))
        (fun i hi => (patch_off _ _ _ _ hi).trans (patch_off _ _ _ _ hi))
    · exact (congrArg ((h+c) - ·) e).trans (add_sub_cancel_right ..)

lemma echoMap_apply (p : Pairline W I) (v : Ribbon W C) :
    echoMap s (p,v) = (patch s v p.1,p.2 - v ∘ s,v ∘ s) := rfl

lemma echoMap_add (z z' : Pairline W I × Ribbon W C) :
    echoMap s (z + z') = echoMap s z + echoMap s z' := by
  obtain ⟨⟨x,a⟩,v⟩ := z
  obtain ⟨⟨x',a'⟩,v'⟩ := z'
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · change patch s (v+v') (x+x') = patch s v x + patch s v' x'
    exact ribbon_ext s (by simp [patch_at]) (fun c h => by simp [patch_off _ _ _ c h])
  · exact add_sub_add_comm a a' (v ∘ s) (v' ∘ s)

variable [Finite W] [Finite I] [Finite C] {G : Geo finiteKit}

/-- Move to matching coordinates. -/
def once (p : Node G (Pairline W I)) (y : Node G (Ribbon W C)) :
    Node G (Ribbon W C × Pairline W I) :=
  sendBy (echoMap s) (tandem p y)

/-- Match registers and retain the physical/external ones. -/
def echo (u : ℝ) (p : Node G (Pairline W I)) (y : Node G (Ribbon W C)) :
    Node G (Ribbon W C) :=
  press u (once s p y)

lemma Bracket.once {p : Node G (Pairline W I)} {y : Node G (Ribbon W C)}
    {u a b : ℝ} (hp : Bracket p u a) (hy : Bracket y u b) :
    Bracket (once s p y) u (a+b) :=
  (hp.pair hy).send _ (echoMap_add s)

variable [IsCone G]

lemma echo_outer [IsEmpty I] (u : ℝ) (p : Node G (Pairline W I)) (y : Node G (Ribbon W C)) :
    echo s u p y = y := by
  have e : echoMap (W := W) s = Equiv.prodComm .. := by
    refine Equiv.ext ?_
    rintro ⟨z,v⟩
    exact Prod.ext (funext fun c => patch_off _ _ _ _ (fun i => isEmptyElim i)) (by
      change (z.2 - v ∘ s, v ∘ s) = z
      exact Subsingleton.elim ..)
  rw [echo,once,e,send_swap,press_tandem]

lemma echo_lip (u : ℝ) (p : Node G (Pairline W I)) (x y : Node G (Ribbon W C)) :
    dist (echo s u p x) (echo s u p y) ≤ dist x y :=
  (press_le ..).trans_eq <| (dist_push (regate (echoMap s)) (tandem p x) (tandem p y)).trans
    (dist_tens_tens_left p x y)

lemma echo_size (u : ℝ) (p : Node G (Pairline W I)) (x : Node G (Ribbon W C)) :
    dist (echo s u p x) 0 ≤ dist p 0 + dist x 0 := by
  have h : dist (once s p x) (tandem 0 0) = dist (p ⊗ₑ x) 0 := by
    have eq : tandem (0 : Node G (Ribbon W C)) (0 : Node G (Pairline W I)) = 0 :=
      zero_tens_zero ..
    rw [eq]
    exact dist_push_zero (regate (echoMap s)) (tandem p x)
  have le := press_le u (once s p x) (tandem 0 0)
  rw [press_tandem,h] at le
  refine le.trans (le_of_sq_le_sq ?_ (by positivity))
  nlinarith only [dist_tens_zero_sq p x,
    (by positivity : 0 ≤ dist p 0 * dist x 0)]

variable {J D : Type} [Finite J] [Finite D]

/-- Equivariance in fully internal layouts. -/
lemma echo_inner (u : ℝ) (p : Node G (Pairline W I)) (x : Node G (Ribbon W I))
    (e : Ribbon W I ≃ Ribbon W J) (h : ∀ v w, e (v-w) = e v - e w) :
    echo (.refl J) u (sendBy (e.prodCongr e) p) (sendBy e x) =
      sendBy e (echo (.refl I) u p x) := by
  have m :
      ((e.prodCongr e).prodCongr e).trans (echoMap (.refl _)) =
      (echoMap (.refl _)).trans (e.prodCongr (e.prodCongr e)) := by
    apply Equiv.ext
    rintro ⟨⟨y,a⟩,v⟩
    change (patch _ (e v) (e y), e a - e v,e v) = (e (patch _ v y),e (a-v),e v)
    rw [h,show patch (.refl _) (e v) (e y) = e y from funext (patch_at (.refl _) _ _),
      show patch (.refl _) v y = y from funext (patch_at (.refl _) _ _)]
  unfold echo once
  rw [← send_pair, ← send_trans, m, send_trans,press_send]

/-- Concatenate coordinates. -/
abbrev catRub : Ribbon W I × Ribbon W J ≃ Ribbon W (I ⊕ J) :=
  (Equiv.sumArrowEquivProdArrow ..).symm

abbrev catPair : Pairline W I × Pairline W J ≃ Pairline W (I ⊕ J) :=
  interlace.trans (catRub.prodCongr catRub)

omit [AddCommGroup W] [Finite W] [Finite I] [Finite C] [Finite J] [Finite D] in
lemma patch_sum (t : J ↪ D)
    (x : Ribbon W I) (y : Ribbon W J) (v : Ribbon W C) (w : Ribbon W D) :
    patch (s.sumMap t) (catRub (v,w)) (catRub (x,y)) =
      catRub (patch s v x, patch t w y) := by
  apply ribbon_ext (s.sumMap t)
  · intro i
    rw [patch_at]
    cases i with
    | inl i => exact (patch_at s v x i).symm
    | inr i => exact (patch_at t w y i).symm
  · intro k h
    rw [patch_off _ _ _ _ h]
    cases k with
    | inl k => exact (patch_off s v x k (fun i e => h (.inl i) (congrArg _ e))).symm
    | inr k => exact (patch_off t w y k (fun i e => h (.inr i) (congrArg _ e))).symm

lemma echo_pair [Split G] (t : J ↪ D) (u : ℝ)
    (p : Node G (Pairline W I)) (q : Node G (Pairline W J))
    (v : Node G (Ribbon W C)) (w : Node G (Ribbon W D)) :
    echo (s.sumMap t) u (sendBy catPair (tandem p q)) (sendBy catRub (tandem v w)) =
      sendBy catRub (tandem (echo s u p v) (echo t u q w)) := by
  have e :
      interlace.trans ((catPair.prodCongr catRub).trans (echoMap (W := W) (s.sumMap t))) =
        (((echoMap s).prodCongr (echoMap t)).trans trilace).trans
          (catRub.prodCongr (catRub.prodCongr catRub)) := by
    refine Equiv.ext ?_
    rintro ⟨⟨⟨x,a⟩,z⟩,⟨⟨y,b⟩,r⟩⟩
    refine Prod.ext (patch_sum s t x y z r) (Prod.ext ?_ ?_)
    · funext i
      cases i <;> rfl
    · funext i
      cases i <;> rfl
  unfold echo once
  rw [← send_pair, ← send_trans, ← send_interlace p v q w, ← send_trans, e,
    send_trans, send_trans, send_pair, press_send, press_pair]

end OAI.NumberTheory.Langlands.BlochKato.Cal
