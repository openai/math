module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.CapsDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky.TensorGrade
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky.Gates
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Dance.Tactic.Tactic

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

/-!
# Inserting a spectator into grading

Computing grade when the state in split coordinates is a product
of an arbitrary split-wires input and a spectator positioned as part
of the quotient (resp kernel).
Used e.g. for measuring how a displacement passes to a factor,
in the uncapped setting.
-/

namespace World.Sky

variable {S : World} {X Q K Y : Type} [Finite X] [Finite Q] [Finite K] [Finite Y]

section

variable [Nonempty X] [Nonempty Q] [Nonempty K] [Nonempty Y]
  {A B V : Type} [Finite A] [Finite B] [Finite V]
  [Nonempty A] [Nonempty B] [Nonempty V]
  (x : S.Sky X) (e : X ≃ Q × K) (y : S.Sky Y)
  {v : S.Sky V} {d : V ≃ A × B}

lemma grade_with_head {a : Y × Q ≃ A} {b : K ≃ B}
    (h : d ◂ₛ v = a.prodCongr b ◂ₛ (Equiv.prodAssoc Y Q K).symm ◂ₛ
      (y ⊗ₛ e ◂ₛ x)) :
    v.head d = a ◂ₛ (y ⊗ₛ x.head e) ∧ v.tail d = b ◂ₛ x.tail e := by
  have w := grade_ten_of y x (Equiv.prodPUnit Y).symm e (v:=v) (f:=d) (r:=a)
    (s:=(Equiv.punitProd K).trans b) (by rw [h]; dance; intros; rfl)
  rw [head_all, perm_trans, show (Equiv.punitProd K) = Equiv.uniqueProd K Unit from rfl,
    ten_unique_left] at w
  exact w

lemma grade_with_tail {a : Q ≃ A} {b : K × Y ≃ B}
    (h : d ◂ₛ v = a.prodCongr b ◂ₛ Equiv.prodAssoc Q K Y ◂ₛ
      (e ◂ₛ x ⊗ₛ y)) :
    v.head d = a ◂ₛ x.head e ∧ v.tail d = b ◂ₛ (x.tail e ⊗ₛ y) := by
  have w := grade_ten_of x y e (Equiv.punitProd Y).symm (v:=v) (f:=d)
    (r:=(Equiv.prodPUnit Q).trans a) (s:=b) (by rw [h]; dance; intros; rfl)
  rw [tail_all, perm_trans, show Equiv.prodPUnit Q = Equiv.prodUnique Q Unit from rfl,
    ten_unique_right] at w
  exact w

private lemma wobble_with_head (i : Equiv.Perm (Y × X)) (j : Equiv.Perm (Y × Q))
    (h : ∀ u v, let w := i (u,v)
      ((w.1, (e w.2).1), (e w.2).2) = (j (u,(e v).1), (e v).2)) :
    (y ⊗ₛ x.head e).wobble j ≤ (y ⊗ₛ x).wobble i := by
  let g := ((Equiv.refl Y).prodCongr e).trans (Equiv.prodAssoc ..).symm
  have ht := (y ⊗ₛ x).dist_head (i ◂ₛ (y ⊗ₛ x)) g
  rw [(grade_with_head x e y (a:=.refl _) (b:=.refl _) ?_).1,
    (grade_with_head x e y (a:=j) (b:=.refl _) ?_).1, perm_refl] at ht
  · exact ht
  · dance
    exact h
  · dance
    intros; rfl

private lemma wobble_with_tail (i : Equiv.Perm (X × Y)) (j : Equiv.Perm (K × Y))
    (h : ∀ u v, let w := i (u,v)
      ((e w.1).1, ((e w.1).2, w.2)) = ((e u).1, j ((e u).2,v))) :
    (x.tail e ⊗ₛ y).wobble j ≤ (x ⊗ₛ y).wobble i := by
  let g := (e.prodCongr (Equiv.refl Y)).trans (Equiv.prodAssoc ..)
  have ht := (x ⊗ₛ y).dist_tail (i ◂ₛ (x ⊗ₛ y)) g
  rw [(grade_with_tail x e y (a:=.refl _) (b:=.refl _) ?_).2,
    (grade_with_tail x e y (a:=.refl _) (b:=j) ?_).2, perm_refl] at ht
  · exact ht
  · dance
    exact h
  · dance
    intros; rfl

end

section

variable [Nonempty X] [Nonempty Q] [Nonempty K] [AddCommGroup Y]
  (x : S.Sky X) (e : X ≃ Q × K) (y : S.Sky Y)

lemma head_disp (f : Q → Y) :
    (x.head e).disp f y ≤ x.disp (fun a => f (e a).1) y := by
  rw [← wobble_shearL, ← wobble_shearL]
  exact wobble_with_head x e y _ _ (fun _ _ => rfl)

lemma tail_disp (f : K → Y) :
    (x.tail e).disp f y ≤ x.disp (fun a => f (e a).2) y := by
  rw [disp_eq, disp_eq]
  exact wobble_with_tail x e y _ _ (fun _ _ => rfl)

end

section

variable [AddCommGroup X] [Nonempty Y] (x : S.Sky X) (e : X ≃ Q × K) (y : S.Sky Y)

lemma disp_head [AddCommGroup Q] [Nonempty K] (f : Y → Q) (g : Y → X)
    (h : ∀ u v, e (v - g u) = ((e v).1 - f u, (e v).2)) :
    y.disp f (x.head e) ≤ y.disp g x := by
  rw [disp_eq, disp_eq]
  apply wobble_with_head
  intro u v
  change ((u, (e (v - g u)).1), (e (v - g u)).2) = _
  rw [h]
  rfl

lemma disp_tail [Nonempty Q] [AddCommGroup K] (f : Y → K) (g : Y → X)
    (h : ∀ u v, e (v - g u) = ((e v).1, (e v).2 - f u)) :
    y.disp f (x.tail e) ≤ y.disp g x := by
  rw [← wobble_shearL, ← wobble_shearL]
  apply wobble_with_tail
  intro v u
  change ((e (v - g u)).1, ((e (v - g u)).2, u)) = _
  rw [h]
  rfl

end

section

variable [Nonempty X] [Nonempty Q] [Nonempty K]
  (x : S.Sky X) (e : X ≃ Q × K)

/-- Swap test against a spectator on the quotient register.
Both the quotient-vs-spectator and original-vs-product distances
are paid for by swap displacement. -/
lemma swap_head (y : S.Sky Q) (i : Equiv.Perm (X × Q))
    (p : ∀ a b c, i (e.symm (a,b), c) = (e.symm (c,b), a)) :
    dist (x.head e) y ^ 2 + dist x (e.symm ◂ₛ (y ⊗ₛ x.tail e)) ^ 2 ≤
      dist (x ⊗ₛ y) (i ◂ₛ (x ⊗ₛ y)) ^ 2 := by
  have h := (x ⊗ₛ y).dist_grade (i ◂ₛ (x ⊗ₛ y)) (Equiv.prodComm ..)
  obtain ⟨a,b⟩ := grade_of _ _ (ten_swap x y)
  obtain ⟨c,d⟩ := grade_with_tail x e y (v:=i ◂ₛ (x ⊗ₛ y)) (d:=Equiv.prodComm ..)
    (a:=.refl _) (b:=(Equiv.prodComm ..).trans e.symm) (by
      dance
      intro u v
      obtain ⟨⟨_,_⟩,rfl⟩ := e.symm.surjective u
      rw [p, e.apply_symm_apply]; rfl)
  rw [a,b,c,d,perm_refl,perm_trans,ten_swap,dist_comm y] at h
  exact h

lemma swap_tail (y : S.Sky K) (i : Equiv.Perm (X × K))
    (p : ∀ a b c, i (e.symm (a,b), c) = (e.symm (a,c), b)) :
    dist (x.tail e) y ^ 2 + dist x (e.symm ◂ₛ (x.head e ⊗ₛ y)) ^ 2 ≤
      dist (x ⊗ₛ y) (i ◂ₛ (x ⊗ₛ y)) ^ 2 := by
  have h := (x ⊗ₛ y).dist_grade (i ◂ₛ (x ⊗ₛ y)) (Equiv.refl _)
  obtain ⟨a,b⟩ := grade_of _ _ (perm_refl (x ⊗ₛ y))
  obtain ⟨c,d⟩ := grade_with_head x e y (v:=i ◂ₛ (x ⊗ₛ y)) (d:=Equiv.refl _)
    (a:=(Equiv.prodComm ..).trans e.symm) (b:=.refl _) (by
      dance
      intro u v
      obtain ⟨⟨_,_⟩,rfl⟩ := e.symm.surjective u
      rw [p, e.apply_symm_apply]; rfl)
  rw [a,b,c,d,perm_refl,perm_trans,ten_swap,dist_comm y,add_comm] at h
  exact h

end

/-! ## Relabelling a displacement register -/

section

variable [Nonempty X] [AddCommGroup Y] [Nonempty Q] [AddCommGroup K]

lemma disp_wire (x : S.Sky X) (y : S.Sky Y) (f : X → Y)
    (e : X ≃ Q) (a : Y ≃+ K) (g : Q → K) (h : ∀ u, g (e u) = a (f u)) :
    (e ◂ₛ x).disp g (a ◂ₛ y) = x.disp f y := by
  rw [perm_disp, funext h, disp_perm]

lemma beacon_disp_wire (y : S.Sky Y) (t : ℝ) (f : X → Y)
    (e : X ≃ Q) (a : Y ≃+ K) (g : Q → K) (h : ∀ u, g (e u) = a (f u)) :
    (S.beacon Q t).disp g (a ◂ₛ y) = (S.beacon X t).disp f y := by
  simpa using disp_wire (S.beacon _ t) y f e a g h

lemma disp_beacon_wire (x : S.Sky X) (t : ℝ) (f : X → Y)
    (e : X ≃ Q) (a : Y ≃+ K) (g : Q → K) (h : ∀ u, g (e u) = a (f u)) :
    (e ◂ₛ x).disp g (S.beacon K t) = x.disp f (S.beacon Y t) := by
  simpa using disp_wire x (S.beacon _ t) f e a g h

end

section

variable [AddCommGroup Q] [AddCommGroup K]
  (p : K →+ Q) (i : Q →+ K) (h : Function.LeftInverse p i)

omit [Finite Q] [Finite K] in
private def retractEquiv (h : Function.LeftInverse p i) : K ≃+ Q × p.ker where
  toFun u := (p u, ⟨u - i (p u), by change p _ = 0; rw [map_sub,h,sub_self]⟩)
  invFun z := z.2.1 + i z.1
  left_inv u := sub_add_cancel _ _
  right_inv := by
    rintro ⟨a,b⟩
    have hb : p b.val = 0 := b.2
    ext <;> simp [hb, h _]
  map_add' u v := by ext <;> simp; abel

include h

lemma disp_beacon_retract [Nonempty X] (x : S.Sky X) (t : ℝ) (f : X → Q) :
    x.disp f (S.beacon _ t) =
      x.disp (fun a => i (f a)) (S.beacon _ t) := by
  have hs : ∀ a, retractEquiv p i h (i (f a)) = (f a, 0) := by
    intro a
    ext <;> simp [retractEquiv, h _]
  rw [← disp_perm _ _ _ (retractEquiv p i h), funext hs,
    perm_beacon, ← ten_beacon, disp_inl]

lemma beacon_disp_retract [AddCommGroup Y] (y : S.Sky Y) (t : ℝ) (f : Q → Y) :
    (S.beacon _ t).disp f y =
      (S.beacon _ t).disp (fun a => f (p a)) y := by
  have e := perm_disp y (fun a : Q × p.ker => f a.1) (retractEquiv p i h).toEquiv (S.beacon _ t)
  rw [perm_beacon, ← ten_beacon, disp_fst] at e
  exact e

end

end World.Sky
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
