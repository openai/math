module

public import OAI.NumberTheory.Langlands.ED.CurveMaps
public import OAI.NumberTheory.Langlands.ED.Origin
public import OAI.NumberTheory.Langlands.AG.LinePic

/-!
# Parallelogram identity

Square law for the origin line, and some algebraic consequences.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED

open CategoryTheory AG

variable [Curve] [OriginData]
variable {X Y : Space K0}

/-- Class of the pulled-back origin line. -/
def thetaClass (f : X ⟶ E) : Pic X := Pic.pull f theta.cls

lemma thetaClass_comp (g : X ⟶ Y) (f : Y ⟶ E) :
    thetaClass (g ≫ f) = Pic.pull g (thetaClass f) := Pic.pull_comp ..

/-- Gaussian unit giving the CM action. -/
def gi : GaussianInt := ⟨0, 1⟩

class CurveSquare : Prop where
  zero {X : Space K0} (f : X ⟶ E) (h : ∀ {A} (x : X A), f.app x = 0) : thetaClass f = 0
  rotate : thetaClass (eMul gi) = theta.cls
  square :
    thetaClass eAdd + thetaClass eSub =
      thetaClass Space.prod.fst + thetaClass Space.prod.fst +
      thetaClass Space.prod.snd + thetaClass Space.prod.snd

namespace CurveSquare

variable [CurveSquare]

lemma parallelogram (a b c d : X ⟶ E)
    (h : ∀ {A} (x : X A), c.app x = a.app x + b.app x)
    (k : ∀ {A} (x : X A), d.app x = a.app x - b.app x) :
    thetaClass c + thetaClass d = thetaClass a + thetaClass a + thetaClass b + thetaClass b := by
  rw [show c = Space.prod.lift a b ≫ eAdd from Space.hom_ext (fun _ => h),
    show d = Space.prod.lift a b ≫ eSub from Space.hom_ext (fun _ => k),
    thetaClass_comp, thetaClass_comp, ← map_add, square]
  rw [map_add, map_add, map_add]
  rfl

lemma rotate_comp (a : X ⟶ E) : thetaClass (a ≫ eMul gi) = thetaClass a := by
  rw [thetaClass_comp, rotate]
  rfl

/-- The mixed term on an additive family satisfies Jensen's equation. -/
def mixed (a b : X ⟶ E) : Pic X :=
  thetaClass (Space.prod.lift a b ≫ eAdd) - thetaClass a - thetaClass b

omit [CurveSquare] in
lemma mixed_comm (a b : X ⟶ E) : mixed a b = mixed b a := by
  unfold mixed
  rw [show Space.prod.lift a b ≫ eAdd = Space.prod.lift b a ≫ eAdd from
    Space.hom_ext (fun _ _ => add_comm ..)]
  abel

lemma mixed_zero (a b : X ⟶ E) (h : ∀ {A} (x : X A), b.app x = 0) : mixed a b = 0 := by
  have he : Space.prod.lift a b ≫ eAdd = a := Space.hom_ext fun _ x => by
    change a.app x + b.app x = _
    rw [h, add_zero]
  simp [mixed, he, zero b h]

lemma jensen (e a b c d : X ⟶ E)
    (h : ∀ {A} (x : X A), c.app x = a.app x + b.app x)
    (k : ∀ {A} (x : X A), d.app x = a.app x - b.app x) :
    mixed e c + mixed e d = mixed e a + mixed e a := by
  let add (m : X ⟶ E) := Space.prod.lift e m ≫ eAdd
  have hf : ∀ (m : X ⟶ E) {A} (x : X A), (add m).app x = e.app x + m.app x := by intros; rfl
  have p := parallelogram (add a) b (add c) (add d)
    (fun x => by rw [hf, hf, h, add_assoc]) (fun x => by rw [hf, hf, k, add_sub_assoc])
  unfold mixed
  rw [eq_sub_of_add_eq (parallelogram a b c d h k)]
  change thetaClass (add c) - _ - _ + (thetaClass (add d) - _ - _) = _
  rw [eq_sub_of_add_eq p]
  unfold add
  abel

lemma mixed_mid (e a b c t : X ⟶ E)
    (h : ∀ {A} (x : X A), c.app x = a.app x + b.app x)
    (k : ∀ {A} (x : X A), c.app x = t.app x + t.app x) :
    mixed e c = mixed e a + mixed e b := by
  have ht := jensen e t t c (t ≫ eMul 0) k (by simp)
  rw [mixed_zero e (t ≫ eMul 0) (by simp), add_zero] at ht
  rw [ht]
  refine (jensen e t (Space.prod.lift t b ≫ eSub) a b ?_ ?_).symm
  · intro A x
    change _ = _ + (t.app x - b.app x)
    rw [← add_sub_assoc, ← k, h, add_sub_cancel_right]
  · intro A x
    change _ = _ - (t.app x - b.app x)
    rw [sub_sub_cancel]

omit [Curve] [OriginData] [CurveSquare] in
private lemma recurrence {A : Type*} [AddCommGroup A] (p q : ℤ → A) (c : A)
    (hz : p 0 = q 0) (ho : p 1 = q 1)
    (hp : ∀ n, p (n+1) + p (n-1) = p n + p n + c)
    (hq : ∀ n, q (n+1) + q (n-1) = q n + q n + c) (n) : p n = q n := by
  suffices p n = q n ∧ p (n+1) = q (n+1) from this.1
  induction n using Int.induction_on with
  | zero => exact ⟨hz, ho⟩

  | succ n ih =>
    have h := hp (n+1)
    rw [ih.2, ← hq, add_sub_cancel_right, ih.1] at h
    exact ⟨ih.2, add_right_cancel h⟩
  | pred n ih =>
    have h := hp (-n)
    rw [ih.1, ← hq, ih.2] at h
    rw [sub_add_cancel]
    exact ⟨add_left_cancel h, ih.1⟩

lemma mixed_int (e a : X ⟶ E) (n : ℤ) :
    mixed e (a ≫ eMul n) = n • mixed e a := by
  refine recurrence (fun i => mixed e (a ≫ eMul i)) (fun i => i • mixed e a) 0
    ?_ (by simp) ?_ ?_ n
  · rw [mixed_zero _ _ (by simp), zero_smul]
  · intro i; rw [add_zero]
    exact jensen e _ a _ _ (by simp [add_smul]) (by simp [sub_smul])
  · intro i; rw [add_zero, ← add_smul, ← add_smul]; congr 1; omega

lemma int (n : ℤ) : thetaClass (eMul n) = n^2 • theta.cls := by
  refine recurrence (fun i => thetaClass (eMul i)) (fun i => i^2 • theta.cls)
    (theta.cls + theta.cls) ?_ ?_ ?_ ?_ n
  · rw [zero _ (by simp)]; simp
  · simp; rfl
  · intro i
    rw [parallelogram (eMul i) (𝟙 E) _ _ (by simp [add_smul]) (by simp [sub_smul]),
      add_assoc _ (thetaClass (𝟙 E))]
    rfl
  · intro i
    rw [← add_smul, show (i+1)^2 + (i-1)^2 = i^2+i^2+(1+1) by ring,
      add_smul, add_smul, add_smul, one_smul]

lemma mixed_i (e a : X ⟶ E) :
    mixed (e ≫ eMul gi) (a ≫ eMul gi) = mixed e a := by
  unfold mixed
  have eq : Space.prod.lift (e ≫ eMul gi) (a ≫ eMul gi) ≫ eAdd =
      (Space.prod.lift e a ≫ eAdd) ≫ eMul gi :=
    Space.hom_ext fun _ x => (smul_add _ (e.app x) (a.app x)).symm
  rw [eq, rotate_comp, rotate_comp, rotate_comp]

lemma mixed_i_self :
    mixed (𝟙 E) (eMul gi) = -mixed (𝟙 E) (eMul gi) := by
  conv_lhs => rw [← mixed_i, Category.id_comp, ← eMul_mul]
  have gi2 : gi * gi = -1 := by ext <;> simp [gi]
  rw [gi2]
  simpa [mixed_comm (𝟙 E)] using mixed_int (eMul gi) (𝟙 E) (-1)

/-- Factor two handles possible 2-torsion diagonal twist. -/
lemma gaussian (z : GaussianInt) :
    thetaClass (eMul z) + thetaClass (eMul z) =
      z.norm • theta.cls + z.norm • theta.cls := by
  let a := eMul z.re
  let b := eMul gi ≫ eMul z.im
  have he : (z.re : GaussianInt) + z.im * gi = z := by ext <;> simp [gi]
  have eq : Space.prod.lift a b ≫ eAdd = eMul z := Space.hom_ext fun _ x => by
    change (_ : GaussianInt) • x + (_ : GaussianInt) • (gi • x) = z • x
    rw [← mul_smul, ← add_smul, he]
  have hm : mixed a b = z.im • (z.re • mixed (𝟙 E) (eMul gi)) := by
    rw [mixed_int, mixed_comm, mixed_comm (𝟙 E), ← mixed_int _ _ z.re, Category.id_comp]
  have h0 : mixed a b + mixed a b = 0 := by
    rw [hm, ← smul_add, ← smul_add, eq_neg_iff_add_eq_zero.mp mixed_i_self, smul_zero, smul_zero]
  have hb : thetaClass b = z.im^2 • theta.cls := by
    rw [thetaClass_comp, int, map_zsmul, show Pic.pull _ theta.cls = _ from rotate]
  have h : thetaClass (eMul z) = mixed a b + z.norm • theta.cls := by
    rw [mixed, eq, int, hb, show z.norm = z.re^2 + z.im^2 by unfold Zsqrtd.norm; ring, add_smul]
    abel
  rw [h, add_add_add_comm, h0, zero_add]

end CurveSquare
end OAI.NumberTheory.Langlands.ED
