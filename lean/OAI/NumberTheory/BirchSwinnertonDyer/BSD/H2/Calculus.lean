module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.GatesBasic

/-!
# Shear calculus
Basic displacement and emission lemmas. In particular:

* `displacement` is subadditive, equivariant on source and (additive)
  target, respects padding.
* `Emit` closed under row/column assembly, postcomposition with exact
  additive arrows.
* `Therm` basics of caps (`Bounds`, `Emitter`).

No small-error arguments yet. Those are in Defect.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory MonoidalCategory
open BSD.P2.Count

namespace BSD.H2

variable {σ : Option Scale} {A B C D : Label σ} {X : Device (Label σ)}
open Label (Map)

namespace displacement

theorem nonneg (x : X.pt A) (f : Map A B) (y : X.pt B) :
    0 ≤ displacement x f y := dist_nonneg

theorem add_le (x : X.pt A) (f g : Map A B) (y : X.pt B) :
    displacement x (f + g) y ≤ displacement x f y + displacement x g y := by
  have H : Label.S (f + g) = Label.S f ≪≫ Label.S g := by
    refine Iso.ext (Label.hom_ext fun n z => Prod.ext rfl ?_)
    exact (add_assoc z.2 (f n z.1) (g n z.1)).symm
  simp only [displacement, H, Device.act_trans]
  convert dist_triangle _ (Label.S g ◃ (x ⊗ₛ y)) _ using 1
  rw [Device.dist_act]

@[simp] theorem neg (x : X.pt A) (f : Map A B) (y : X.pt B) :
    displacement x (-f) y = displacement x f y := by
  have H : Label.S (-f) = (Label.S f).symm := Iso.ext (Label.hom_ext fun _ _ => rfl)
  rw [displacement, H, ← X.dist_act (Label.S f), Device.act_symm_act, dist_comm]
  rfl

theorem sub_le (x : X.pt A) (f g : Map A B) (y : X.pt B) :
    displacement x (f-g) y ≤ displacement x f y + displacement x g y := by
  simpa only [sub_eq_add_neg, neg] using add_le x f (-g) y

@[simp] theorem zero (x : X.pt A) (y : X.pt B) :
    displacement x 0 y = 0 := by
  have H : Label.S (0 : Map A B) = Iso.refl _ :=
    Iso.ext (Label.hom_ext fun _ z => Prod.ext rfl (add_zero z.2))
  rw [displacement, H, Device.act_refl, dist_self]

theorem le (x x' : X.pt A) (f : Map A B) (y y' : X.pt B) :
    displacement x f y ≤ displacement x' f y' + 2 * (dist x x' + dist y y') := by
  unfold displacement
  refine (dist_triangle4 _ (Label.S f ◃ (x' ⊗ₛ y')) (x' ⊗ₛ y') _).trans ?_
  rw [Device.dist_act, dist_comm (x' ⊗ₛ y') (x ⊗ₛ y)]
  linarith [Device.dist_ten_le x x' y y']

theorem act_src (e : C ≅ A) (x : X.pt C) (f : Map A B) (y : X.pt B) :
    displacement (e ◃ x) f y =
      displacement x (fun n => f n ∘ e.hom n) y := by
  have h : (e ▷ᵢ B) ≪≫ Label.S f =
      Label.S (fun n => f n ∘ e.hom n) ≪≫ (e ▷ᵢ B) :=
    Iso.ext (Label.hom_ext fun _ _ => rfl)
  rw [displacement, ← Device.act_whiskerRight, ← Device.act_trans, h,
      Device.act_trans, Device.dist_act]
  rfl

theorem act_tgt (e : B ≅ C)
    (he : ∀ n a b, e.hom n (a+b) = e.hom n a + e.hom n b)
    (x : X.pt A) (f : Map A B) (y : X.pt B) :
    displacement x (fun n => e.hom n ∘ f n) (e ◃ y) =
      displacement x f y := by
  have h : (A ◁ᵢ e) ≪≫ Label.S (fun n => e.hom n ∘ f n) =
      Label.S f ≪≫ (A ◁ᵢ e) :=
    Iso.ext (Label.hom_ext fun n z => Prod.ext rfl (he n z.2 (f n z.1)).symm)
  rw [displacement, ← Device.act_whiskerLeft, ← Device.act_trans, h,
      Device.act_trans, Device.dist_act]
  rfl

/-- Precomposition by an automorphism. In particular any fresh
shear can be exploited twice at its displacement cost. -/
theorem pre_le (x : X.pt A) (e : A ≅ A) (f : Map A B) (y : X.pt B) :
    displacement x (fun n => f n ∘ e.hom n) y ≤
      displacement x f y + 2 * dist (e ◃ x) x := by
  simpa [act_src] using le (e ◃ x) x f y y

theorem snd (x : X.pt A) (y : X.pt B) (f : Map B C) (z : X.pt C) :
    displacement (x ⊗ₛ y) (fun n a => f n a.2) z =
      displacement y f z := by
  have h : Label.S (A := A ⊗ B) (fun n a => f n a.2) ≪≫ α_ A B C =
      α_ A B C ≪≫ (A ◁ᵢ Label.S f) := Iso.ext (Label.hom_ext fun _ _ => rfl)
  rw [displacement, ← X.dist_act (α_ A B C), ← Device.act_trans, h,
      Device.act_trans, Device.act_assoc, Device.act_whiskerLeft, Device.dist_ten_left]
  rfl

theorem fst (x : X.pt A) (y : X.pt B) (f : Map A C) (z : X.pt C) :
    displacement (x ⊗ₛ y) (fun n a => f n a.1) z =
      displacement x f z := by
  rw [← Device.act_braid, act_src]
  exact snd y x f z

theorem inl (x : X.pt A) (f : Map A B) (y : X.pt B) (z : X.pt C) :
    displacement x (fun n a => (f n a,0)) (y ⊗ₛ z) =
      displacement x f y := by
  have h : Label.S (fun n a => (f n a,0)) ≪≫ (α_ A B C).symm =
      (α_ A B C).symm ≪≫ (Label.S f ▷ᵢ C) :=
    Iso.ext (Label.hom_ext fun _ b => Prod.ext rfl (add_zero b.2.2))
  rw [displacement, ← X.dist_act (α_ A B C).symm, ← Device.act_trans, h,
      Device.act_trans, Device.act_assoc_symm, Device.act_whiskerRight, Device.dist_ten_right]
  rfl

theorem inr (x : X.pt A) (f : Map A C) (y : X.pt B) (z : X.pt C) :
    displacement x (fun n a => (0,f n a)) (y ⊗ₛ z) =
      displacement x f z := by
  rw [← act_tgt (β_ B C) (fun _ _ _ => rfl), Device.act_braid]
  exact inl x f z y

end displacement

namespace Emit
variable {x : X.pt A} {y : X.pt B} {z : X.pt C} {f g : Map A B}

theorem disp_zero (h : Emit x f y) : displacement x f y = 0 :=
  (displacement_eq_zero ..).mpr h

theorem zero (x : X.pt A) (y : X.pt B) : Emit x 0 y :=
  (displacement_eq_zero ..).mp (displacement.zero ..)

theorem add (h : Emit x f y) (k : Emit x g y) : Emit x (f + g) y := by
  rw [← displacement_eq_zero]
  apply le_antisymm ((displacement.add_le ..).trans _) dist_nonneg
  rw [h.disp_zero, k.disp_zero, add_zero]

theorem neg (h : Emit x f y) : Emit x (-f) y := by
  rw [← displacement_eq_zero, displacement.neg, h.disp_zero]

theorem sub (h : Emit x f y) (k : Emit x g y) : Emit x (f-g) y := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem congr (h : Emit x f y) (eq : ∀ n a, f n a = g n a) : Emit x g y := by
  rwa [← show f = g from funext fun n => funext (eq n)]

theorem act_src_iff (e : C ≅ A) (z : X.pt C) (f : Map A B) (y : X.pt B) :
    Emit (e ◃ z) f y ↔ Emit z (fun n => f n ∘ e.hom n) y := by
  simp only [← displacement_eq_zero, displacement.act_src]

theorem act_tgt_iff (e : B ≅ C)
    (he : ∀ n a b, e.hom n (a+b) = e.hom n a + e.hom n b)
    (x : X.pt A) (f : Map A B) (y : X.pt B) :
    Emit x (fun n => e.hom n ∘ f n) (e ◃ y) ↔ Emit x f y := by
  simp only [← displacement_eq_zero, displacement.act_tgt e he]

theorem fst_iff (x : X.pt A) (y : X.pt B) (f : Map A C) (z : X.pt C) :
    Emit (x ⊗ₛ y) (fun n a => f n a.1) z ↔ Emit x f z := by
  simp only [← displacement_eq_zero, displacement.fst x y f]

theorem snd_iff (x : X.pt A) (y : X.pt B) (f : Map B C) (z : X.pt C) :
    Emit (x ⊗ₛ y) (fun n a => f n a.2) z ↔ Emit y f z := by
  simp only [← displacement_eq_zero, displacement.snd x y f]

theorem inl_iff (x : X.pt A) (f : Map A B) (y : X.pt B) (z : X.pt C) :
    Emit x (fun n a => (f n a,0)) (y ⊗ₛ z) ↔ Emit x f y := by
  simp only [← displacement_eq_zero, displacement.inl x f]

theorem inr_iff (x : X.pt A) (f : Map A C) (y : X.pt B) (z : X.pt C) :
    Emit x (fun n a => (0,f n a)) (y ⊗ₛ z) ↔ Emit x f z := by
  simp only [← displacement_eq_zero, displacement.inr x f]

theorem fst (h : Emit x f y) (z : X.pt C) :
    Emit (x ⊗ₛ z) (fun n a => f n a.1) y := (fst_iff ..).mpr h

theorem snd (h : Emit x f y) (z : X.pt C) :
    Emit (z ⊗ₛ x) (fun n a => f n a.2) y := (snd_iff ..).mpr h

theorem inl (h : Emit x f y) (z : X.pt C) :
    Emit x (fun n a => (f n a,0)) (y ⊗ₛ z) := (inl_iff ..).mpr h

theorem inr (h : Emit x f y) (z : X.pt C) :
    Emit x (fun n a => (0,f n a)) (z ⊗ₛ y) := (inr_iff ..).mpr h

theorem row {g : Map C B} (h : Emit x f y) (k : Emit z g y) :
    Emit (x ⊗ₛ z) (fun n p => f n p.1 + g n p.2) y :=
  (h.fst z).add (k.snd x)

theorem col {g : Map A C} (h : Emit x f y) (k : Emit x g z) :
    Emit x (fun n a => (f n a, g n a)) (y ⊗ₛ z) :=
  ((h.inl z).add (k.inr y)).congr fun n a => Prod.ext (add_zero (f n a)) (zero_add (g n a))

theorem tensor {w : X.pt D} {g : Map C D} (h : Emit x f y) (k : Emit z g w) :
    Emit (x ⊗ₛ z) (fun n a => (f n a.1, g n a.2)) (y ⊗ₛ w) :=
  (h.fst z).col (k.snd x)

/-- Differencing (commutator of shears). -/
theorem difference {g : Map B C} (h : Emit x f y) (k : Emit y g z) :
    Emit (x ⊗ₛ y) (fun n p => g n (p.2 + f n p.1) - g n p.2) z :=
  let s := k.snd x
  have t : Emit (Label.S f ◃ (x ⊗ₛ y)) (fun n p => g n p.2) z := by rw [h]; exact s
  ((act_src_iff ..).mp t).sub s

/-- Composition when the second map is additive. -/
theorem comp {g : Map B C} (h : Emit x f y) (k : Emit y g z)
    (hg : ∀ n a b, g n (a+b) = g n a + g n b) :
    Emit x (fun n => g n ∘ f n) z :=
  (fst_iff x y _ z).mp <|
    (h.difference k).congr fun n p => by rw [hg, add_sub_cancel_left]; rfl

theorem trans {z : X.pt B} (h : Emit x f y) (k : Emits y z) : Emit x f z :=
  h.comp k (fun _ _ _ => rfl)

end Emit

abbrev Label.identity (A : Label σ) : Map A A := fun _ x => x

namespace Emits
variable {x x' : X.pt A} {y y' : X.pt B}

theorem tensor (h : Emits x x') (k : Emits y y') :
    Emits (x ⊗ₛ y) (x' ⊗ₛ y') :=
  Emit.tensor h k

end Emits

section

variable {s : Scale} {T : Therm s}
variable {P Q R S : Label s}
variable {x : T.pt P} {y : T.pt Q} {a b t : ℝ}

theorem Therm.emit_tensor_iff (T : Therm s)
    (x : T.pt P) (y : T.pt Q) (z : T.pt R) (w : T.pt S)
    (f : Map P R) (g : Map Q S) :
    Emit (x ⊗ₛ y) (fun n p => (f n p.1,g n p.2)) (z ⊗ₛ w) ↔
      Emit x f z ∧ Emit y g w := by
  refine ⟨fun h => ?_, fun h => h.1.tensor h.2⟩
  have sh : Label.S (A := P ⊗ Q) (fun n p => (f n p.1,g n p.2)) ≪≫ shuffle4 P Q R S =
      shuffle4 P Q R S ≪≫ (Label.S f ⊗ᵢ Label.S g) :=
    Iso.ext (Label.hom_ext fun _ _ => rfl)
  apply T.ten_injective
  rw [← Device.act_tensor, ← Device.act_shuffle4 x y z w, ← Device.act_trans,
      ← sh, Device.act_trans, h]

namespace Therm

theorem emits_tensor_iff (T : Therm s) (x x' : T.pt P) (y y' : T.pt Q) :
    Emits (x ⊗ₛ y) (x' ⊗ₛ y') ↔ Emits x x' ∧ Emits y y' :=
  T.emit_tensor_iff x y x' y' P.identity Q.identity

theorem Low.mono (h : T.Low a x) (hle : b ≤ a) : T.Low b x :=
  h.emits.trans (T.low_c hle)

theorem High.mono (h : T.High a x) (hle : a ≤ b) : T.High b x :=
  (T.low_c hle).emits.trans h

theorem Bounds.mono (h : T.Bounds a b x) {a' b' : ℝ} (ha : a' ≤ a) (hb : b ≤ b') :
    T.Bounds a' b' x := ⟨h.low.mono ha,h.high.mono hb⟩

theorem Low.emit (h : T.Low t x) (f : Map P Q) : Emit x f (T.c t Q) :=
  (T.ea t).emit h.emits f

theorem High.emit (h : T.High t y) (f : Map P Q) : Emit (T.c t P) f y :=
  ((T.control le_rfl).emit f).trans h

theorem Low.toHigh (hx : T.Low t x) (hy : T.High t y) (f : Map P Q) : Emit x f y :=
  (hx.emit f).trans hy

@[simp] theorem low_tensor_iff :
    T.Low t (x ⊗ₛ y) ↔ T.Low t x ∧ T.Low t y := by
  simp only [Low, c_tensor, emits_tensor_iff]

@[simp] theorem high_tensor_iff :
    T.High t (x ⊗ₛ y) ↔ T.High t x ∧ T.High t y := by
  simp only [High, c_tensor, emits_tensor_iff]

theorem Low.tensor (h : T.Low t x) (k : T.Low t y) : T.Low t (x ⊗ₛ y) :=
  low_tensor_iff.mpr ⟨h,k⟩

theorem High.tensor (h : T.High t x) (k : T.High t y) : T.High t (x ⊗ₛ y) :=
  high_tensor_iff.mpr ⟨h,k⟩

theorem Bounds.tensor (h : T.Bounds a b x) (k : T.Bounds a b y) :
    T.Bounds a b (x ⊗ₛ y) :=
  ⟨h.low.tensor k.low, h.high.tensor k.high⟩

@[simp] theorem bounds_tensor_iff :
    T.Bounds a b (x ⊗ₛ y) ↔ T.Bounds a b x ∧ T.Bounds a b y := by
  refine ⟨fun h => ?_, fun h => h.1.tensor h.2⟩
  have l := low_tensor_iff.mp h.low
  have r := high_tensor_iff.mp h.high
  exact ⟨⟨l.1,r.1⟩,⟨l.2,r.2⟩⟩

theorem Lower.tensor (h : T.Lower x) (k : T.Lower y) : T.Lower (x ⊗ₛ y) :=
  let ⟨_,hx⟩ := h
  let ⟨_,hy⟩ := k
  ((hx.mono (min_le_left ..)).tensor (hy.mono (min_le_right ..))).lower

theorem Upper.tensor (h : T.Upper x) (k : T.Upper y) : T.Upper (x ⊗ₛ y) :=
  let ⟨_,hx⟩ := h
  let ⟨_,hy⟩ := k
  ((hx.mono (le_max_left ..)).tensor (hy.mono (le_max_right ..))).upper

theorem Capped.tensor (h : T.Capped x) (k : T.Capped y) : T.Capped (x ⊗ₛ y) :=
  ⟨h.lower.tensor k.lower, h.upper.tensor k.upper⟩

theorem Emitter.tensor (h : T.Emitter x) (k : T.Emitter y) : T.Emitter (x ⊗ₛ y) :=
  ⟨h.capped.tensor k.capped, h.self_emit.tensor k.self_emit⟩

@[simp] theorem emitter_tensor_iff :
    T.Emitter (x ⊗ₛ y) ↔ T.Emitter x ∧ T.Emitter y := by
  refine ⟨fun h => ?_, fun h => h.1.tensor h.2⟩
  obtain ⟨_,_,b⟩ := h.exists_bounds
  obtain ⟨hx,hy⟩ := bounds_tensor_iff.mp b
  obtain ⟨ex,ey⟩ := (T.emits_tensor_iff ..).mp h.self_emit
  exact ⟨⟨hx.capped,ex⟩,⟨hy.capped,ey⟩⟩

theorem Low.act (h : T.Low t x) (e : P ≅ Q) : T.Low t (e ◃ x) :=
  (Emit.act_src_iff ..).mpr (h.emit _)

theorem Lower.act (h : T.Lower x) (e : P ≅ Q) : T.Lower (e ◃ x) :=
  let ⟨_,hx⟩ := h
  (hx.act e).lower

end Therm
end

/-! ## Swaps -/

private def rotate (f : Map A A) : A ⊗ A ≅ A ⊗ A :=
  Label.S f ≪≫ β_ A A ≪≫ Label.S (-f) ≪≫ β_ A A ≪≫ Label.S f

private theorem rotate_fix {x y : X.pt A} {f : Map A A}
    (h : Emit x f y) (k : Emit y f x) :
    rotate f ◃ (x ⊗ₛ y) = x ⊗ₛ y := by
  simp only [rotate, Device.act_trans]
  rw [h, Device.act_braid, k.neg, Device.act_braid, h]

def Label.negation (A : Label σ) : A ≅ A :=
  Label.iso (fun _ => Equiv.neg _)

private theorem rotate_id :
    rotate A.identity = β_ A A ≪≫ (A.negation ▷ᵢ A) := by
  refine Iso.ext (Label.hom_ext fun n z => Prod.ext ?_ ?_)
  · change z.1 + -(z.2 + z.1) = -z.2
    simp
  · change z.2 + z.1 + (z.1 + -(z.2 + z.1)) = z.1
    rw [add_comm z.1, ← add_assoc, add_neg_cancel, zero_add]

namespace Therm

theorem antisymm {s : Scale} (T : Therm s) {P : Label s} {x y : T.pt P}
    (h : Emits x y) (k : Emits y x) : x = y := by
  have e := rotate_fix (f := P.identity) h k
  rw [rotate_id, Device.act_trans, Device.act_braid, Device.act_whiskerRight] at e
  exact (T.ten_injective e).2

end Therm

private abbrev onSnd (A B : Label σ) : Map (A ⊗ B) (A ⊗ B) := fun _ p => (0,p.2)

private theorem rotate_snd :
    rotate (onSnd A B) =
      flipSnd A B ≪≫ ((A ◁ᵢ B.negation) ▷ᵢ (A ⊗ B)) := by
  refine Iso.ext (Label.hom_ext fun n z => ?_)
  let x := z.1.1
  let u := z.1.2
  let y := z.2.1
  let v := z.2.2
  change ((x + -0, u + -(v+u)), (y+0+0, v+u+(u + -(v+u)))) =
    ((x,-v),(y,u))
  have : u + -(v+u) = -v := by simp
  rw [this, add_comm v u]
  simp

/-- Partial swap via signed swap generated by shears. -/
theorem Therm.swap_of_emit {s : Scale} (T : Therm s) {P Q : Label s}
    {z : T.pt (P ⊗ Q)} (h : Emit z (fun _ w => (0,w.2)) z) : Device.Swap z := by
  let e := P ◁ᵢ Q.negation
  have h1 := rotate_fix (f := onSnd P Q) h h
  have h2 : (rotate (onSnd P Q) ≪≫ rotate (onSnd P Q)) ◃ (z ⊗ₛ z) = z ⊗ₛ z := by
    rw [Device.act_trans, h1, h1]
  rw [rotate_snd, Device.act_trans] at h1
  rw [show rotate (onSnd P Q) ≪≫ rotate (onSnd P Q) = e ⊗ᵢ e by
        rw [rotate_snd]
        exact Iso.ext (Label.hom_ext fun _ _ => rfl),
      Device.act_tensor] at h2
  apply T.toDevice.act_injective (e ▷ᵢ (P ⊗ Q))
  simpa [Device.act_whiskerRight, (T.ten_injective h2).1] using h1

/-- Commutator using a fresh register. `e` translates by `f(a)` through an
additive map `i`, and `f` doesn't depend on translated coordinates. -/
theorem Emit.twist {x : X.pt A} {y : X.pt B} {f : Map A B} {i : Map B A}
    (h : Emit x f y) (hi : Emit y i x)
    (add : ∀ n a b, i n (a+b) = i n a + i n b)
    (hf : ∀ n a b, f n (a + i n b) = f n a)
    (e : A ≅ A) (he : ∀ n a, e.hom n a = a + i n (f n a)) :
    e ◃ x = x := by
  have comm :
      Label.S f ≪≫ β_ A B ≪≫ Label.S i ≪≫ β_ B A ≪≫
        Label.S (-f) ≪≫ β_ A B ≪≫ Label.S (-i) ≪≫ β_ B A =
      (e ▷ᵢ B) := by
    refine Iso.ext (Label.hom_ext fun n z => ?_)
    let a := z.1
    let b := z.2
    let b₁ := b + f n a
    let a₁ := a + i n b₁
    change (a₁ + -i n (b₁ + -f n a₁), b₁ + -f n a₁) = (e.hom n a,b)
    rw [show b₁ + -f n a₁ = b by dsimp [a₁,b₁]; rw [hf]; simp]
    unfold a₁ b₁
    rw [he, add, add_comm (i n b), ← add_assoc]
    simp
  apply (Device.ten_right_inj _ _ y).mp
  simp only [← Device.act_whiskerRight]
  rw [← comm]
  simp only [Device.act_trans]

  rw [h, Device.act_braid, hi, Device.act_braid, h.neg, Device.act_braid, hi.neg,
      Device.act_braid]

end BSD.H2

end OAI.NumberTheory.BirchSwinnertonDyer
