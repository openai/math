module
public import OAI.NumberTheory.BSD.C08.Pose.Basic

/-!
# Finite sums of intervals
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj.Pose

variable {C : Stage} {ι : Type} {B Y D Z : C.Obj} {Q : B.Pose Y} {R : D.Pose Z}

theorem Desc.sum (s : Finset ι) {f : ι → (B ⟶ₒ D)} {g : ι → (Y ⟶ₒ Z)}
    (h : ∀ i ∈ s, Q.Desc R (f i) (g i)) : Q.Desc R (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  intro a x e
  rw [Coin, Hom.sum_apply, Hom.sum_apply, map_sum, map_sum]
  exact Finset.sum_congr rfl (fun i hi => h i hi e)

theorem Desc.of_inl_inr {A X : C.Obj} {P : A.Pose X} {f : A ×ₒ B ⟶ₒ D} {g : X ×ₒ Y ⟶ₒ Z}
    (h₁ : P.Desc R (f.comp (A.inl B)) (g.comp (X.inl Y)))
    (h₂ : Q.Desc R (f.comp (A.inr B)) (g.comp (X.inr Y))) :
    (P.prod Q).Desc R f g := by
  intro a x e
  have decomp {A B : C.Obj} (a : A ×ₒ B) : A.inl B a.1 + A.inr B a.2 = a := by
    change (a.1, 0) + (0, a.2) = a
    exact Prod.ext (add_zero _) (zero_add _)
  rw [Coin, ← decomp a, ← decomp x, map_add, map_add, map_add, map_add]
  obtain ⟨e₁,e₂⟩ := (P.prod_coin Q a x).mp e
  exact congrArg₂ (·+·) (h₁ e₁) (h₂ e₂)

variable [Finite ι] {A X : ι → C.Obj} (P : ∀ i, (A i).Pose (X i))

@[implicit_reducible] def pi : (C.pi A).Pose (C.pi X) where
  bar := C.pi fun i => (P i).bar
  π := Hom.piMap fun i => (P i).π
  ι := Hom.piMap fun i => (P i).ι
  surjective x := by
    choose a ha using (fun i => (P i).surjective (x i))
    exact ⟨a, funext ha⟩
  injective _ _ h := funext fun i => (P i).injective (congrFun h i)

theorem pi_coin (a : C.pi A) (x : C.pi X) :
    (pi P).Coin a x ↔ ∀ i, (P i).Coin (a i) (x i) :=
  funext_iff

theorem pre_pi (U : ∀ i, (X i).Cut) :
    (pi P).pre (Cut.pi U) = Cut.pi fun i => (P i).pre (U i) := by
  ext a
  simp only [mem_pre, Cut.mem_pi, pi_coin]
  constructor
  · exact fun ⟨_,h,e⟩ i => ⟨_,h i,e i⟩
  · intro h
    choose x hx e using h
    exact ⟨x,hx,e⟩

theorem pi_lo : (pi P).lo = Cut.pi fun i => (P i).lo := by
  simp only [lo, ← pre_pi, Cut.pi_bot]

theorem pi_hi : (pi P).hi = Cut.pi fun i => (P i).hi := by
  simp only [hi, ← pre_pi, Cut.pi_top]

theorem Desc.eval (i : ι) : (pi P).Desc (P i) (eval A i) (eval X i) :=
  fun _ _ e => (pi_coin ..).mp e i

theorem Desc.single [DecidableEq ι] (i : ι) :
    (P i).Desc (pi P) (single A i) (single X i) := by
  intro a x e
  rw [pi_coin]
  intro j
  obtain rfl | h := eq_or_ne j i
  · simpa using e
  · simp [h,Coin]

variable {P}

theorem Desc.pi {f : ∀ i, B ⟶ₒ A i} {g : ∀ i, Y ⟶ₒ X i}
    (h : ∀ i, Q.Desc (P i) (f i) (g i)) :
    Q.Desc (pi P) (Hom.pi f) (Hom.pi g) :=
  fun _ _ e => (pi_coin ..).mpr (fun i => h i e)

theorem Desc.piMap {A' X' : ι → C.Obj} {P' : ∀ i, (A' i).Pose (X' i)}
    {f : ∀ i, A i ⟶ₒ A' i} {g : ∀ i, X i ⟶ₒ X' i}
    (h : ∀ i, (P i).Desc (P' i) (f i) (g i)) :
    (Pose.pi P).Desc (Pose.pi P') (Hom.piMap f) (Hom.piMap g) :=
  Desc.pi fun i => (h i).comp (Desc.eval P i)

theorem Desc.of_single [DecidableEq ι] {f : C.pi A ⟶ₒ B} {g : C.pi X ⟶ₒ Y}
    (h : ∀ i, (P i).Desc Q (f.comp (Obj.single A i)) (g.comp (Obj.single X i))) :
    (Pose.pi P).Desc Q f g := by
  let := Fintype.ofFinite ι
  intro a x e
  rw [Coin, ← sum_single a, ← sum_single x, map_sum, map_sum, map_sum, map_sum]
  exact Finset.sum_congr rfl (fun i _ => h i ((pi_coin ..).mp e i))

end OAI.NumberTheory.ShaFiniteness.Stage.Obj.Pose
