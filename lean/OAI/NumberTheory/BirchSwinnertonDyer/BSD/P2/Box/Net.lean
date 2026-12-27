module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Twist
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Bridge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Multi

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

/-!
# Finite-axis windows

Agreement of the box binary laws with the unary formulation.
-/

namespace BSD.P2.Box

attribute [local instance 2000] Preorder.smallCategory

variable {I J P : Type*} {r : P}

/-- A slice where only one pole varies; here taking values in a parameter T. -/
structure Vary {T : Type*} (a : I) (v : T → P) (D : T → Box I r) : Prop where
  hit (t : T) : D t a = v t
  off (t u : T) (j) (h : j ≠ a) : D t j = D u j

variable {T : Type*} {a : I} {v : T → P} {D : T → Box I r} {s t u : T}

lemma Vary.le [Preorder P] (h : Vary a v D) (e : v s ≤ v t) : D s ≤ D t := by
  intro j
  by_cases hj : j = a
  · simpa [hj,h.hit]
  · exact (h.off _ _ j hj).le

lemma Vary.mono [Preorder P] [Preorder T] (h : Vary a v D) (hv : Monotone v) :
    Monotone D := fun _ _ e => h.le (hv e)

variable [AddCommGroup P] [Lattice P] [Mass P ℝ]

lemma Vary.split (h : Vary a v D) (e : UnarySplit (v s) (v t) (v u)) :
    Split a (D s) (D t) (D u) :=
  ⟨by simpa [h.hit], h.off _ _, h.off _ _⟩

variable {C : Type*} [Category C] (V : Box I r ⥤ C)

section
variable [Preadditive C] [Binary V]

lemma iso_vary [IsOrderedAddMonoid P] [Fresh P] (h : Vary a v D) (e : v s ≤ v t)
    (eq : (mass (v s))⁺ = (mass (v t))⁺) :
    IsIso (inc V (h.le e)) := by
  let E := D s
  have hh (x : T) : E.update a (v x) = D x := by
    ext j
    by_cases hj : j = a
    · simp [hj,h.hit]
    · rw [update_of_ne _ hj]; exact h.off _ _ j hj
  suffices ∀ (X Y : Box I r) (_ : X ≤ Y), E.update a (v s) = X → E.update a (v t) = Y →
      IsIso (inc V ‹X ≤ Y›) from this _ _ (h.le e) (hh s) (hh t)
  rintro X Y _ rfl rfl
  exact (binary_axis V E a).same e (by simpa)

lemma binary_vary [IsOrderedAddMonoid P] [Fresh P] {D : P → Box I r}
    (h : Vary a id D) :
    Rect.Binary (0:ℝ) ((h.mono monotone_id).functor ⋙ V) where
  zero t ht := Binary.vanishes (V := V) (D t) a (by simpa [h.hit] using ht)
  duo t hm := (Binary.split (V := V)
    (h.split ⟨t.sup_eq, by simpa [t.inf_eq] using hm⟩)).duo
  same e hm := iso_vary V h e (by simpa using hm)
end

variable [Finite J] (k : J ↪ I)

omit [Mass P ℝ] in
lemma window_mono : Monotone (window r k) := fun _ _ e => (window_le ..).mpr e

@[instance_reducible]
def net : Rect.Net (J → P) C := (window_mono k).functor ⋙ V

omit [Lattice P] [Mass P ℝ] in
lemma vary_window (j : J) (w : J → T) :
    Vary (k j) v (fun x => window r k (fun i => v (Rect.put j w x i))) := by
  refine ⟨by simp, fun x y i hi => ?_⟩
  by_cases hi' : i ∈ Set.range k
  · obtain ⟨l,rfl⟩ := hi'
    simp [show l ≠ j from fun e => hi (congrArg _ e)]
  · simp [hi']

lemma law [Preadditive C] [Binary V] [IsOrderedAddMonoid P] [Fresh P] :
    Rect.BoxLaw (0 : J → ℝ) (net V k) :=
  fun j w => binary_vary V (vary_window (v := id) k j w)

/-- Restrict an all-axis net to boxes. -/
@[instance_reducible]
def ofNet (r : P) (W : Rect.Net (I → P) C) : Box I r ⥤ C :=
  (show Monotone (pole (I := I) (r := r)) from fun _ _ => id).functor ⋙ W

lemma binary_ofNet [Preadditive C] {W : Rect.Net (I → P) C}
    (h : Rect.BoxLaw (0 : I → ℝ) W) : Binary (ofNet r W) where
  vanishes D i hi := by
    change IsZero (W.obj D.pole)
    rw [← Rect.put_rfl i D.pole]
    exact (h i D.pole).zero (D i) (by simpa)
  split {i D E F} e := by
    change IsSum (W.go e.left) (W.go e.right)
    let p := Rect.put i D.pole
    have hl : p (E i) = E.pole := by
      ext j; by_cases h : j = i
      · simp [p,h]
      · rw [e.left_off j h]
        exact Rect.put_ne _ _ _ h
    have hr : p (F i) = F.pole := by
      ext j; by_cases h : j = i
      · simp [p,h]
      · rw [e.right_off j h]
        exact Rect.put_ne _ _ _ h
    suffices ∀ (d l r : I → P) (a : l ≤ d) (b : r ≤ d), p (D i) = d → p (E i) = l → p (F i) = r →
        IsSum (W.go a) (W.go b) from this _ _ _ e.left e.right (Rect.put_rfl ..) hl hr
    rintro _ _ _ _ _ rfl rfl rfl
    exact ((h i D.pole).duo ⟨rfl,e.unary.sup_eq⟩ (by simpa using e.unary.zero)).isSum

private lemma congr_pre {X Y : Type*} [Preorder X] [Preorder Y]
    {f g : X → Y} (hf : Monotone f) (hg : Monotone g) (W : Y ⥤ C) (e : f = g) :
    hf.functor ⋙ W = hg.functor ⋙ W := by subst g; rfl

omit [Mass P ℝ] in
lemma net_ofNet [Finite I] (r : P) (W : Rect.Net (I → P) C) :
    net (ofNet r W) (.refl I) = W :=
  congr_pre (f := fun p => (window r (.refl I) p).pole) (fun _ _ h => window_mono _ h)
    monotone_id W (funext fun _ => funext fun i => window_hit (.refl I) _ i)

end BSD.P2.Box

end OAI.NumberTheory.BirchSwinnertonDyer
