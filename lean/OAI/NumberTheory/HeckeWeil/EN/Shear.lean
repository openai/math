module
public import OAI.NumberTheory.HeckeWeil.EN.Circuit
public import OAI.NumberTheory.HeckeWeil.EN.Value

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent

open OAI.NumberTheory.Transcendence.Schanuel.CAT AR
open scoped unitInterval

variable {s : Scale} {G : Geo s} {A B C D : Reg s}

namespace Gate
variable (g h : Gate A A) (x y : G A)

lemma disp_nonneg : 0 ≤ g.disp x := dist_nonneg
lemma disp_eq_zero : g.disp x = 0 ↔ g.act x = x := by rw [disp, dist_eq_zero, eq_comm]
@[fun_prop] lemma continuous_disp : Continuous (g.disp (G := G)) := by unfold disp; fun_prop

@[simp] lemma disp_symm : g.symm.disp x = g.disp x := by
  rw [disp, ← dist_act_eq, dist_comm]; rfl

lemma disp_trans : (g.trans h).disp x ≤ g.disp x + h.disp x :=
  Trip.move g x ≫ₑ Trip.move h x

lemma disp_le : g.disp x ≤ g.disp y + 2 * dist x y := by
  apply (Trip.pay x y ≫ₑ .move g y ≫ₑ (Trip.pay x y).symm).finish
  · linarith
  · rfl

lemma disp_congr (p : Gate A B) (k : Gate B B) (comm : g.trans p = p.trans k)
    (y : G B) (e : p.act x = y) :
    g.disp x = k.disp y := by
  rw [← e, disp, ← p.dist_act, ← act_trans, comm, act_trans]; rfl

@[simp] lemma disp_prod_left (y : G B) :
    (g.prod (.refl B)).disp (x ⊗ₑ y) = g.disp x := by simp [disp]

@[simp] lemma disp_prod_right (y : G B) :
    ((refl B).prod g).disp (y ⊗ₑ x) = g.disp x := by simp [disp]

@[simp] lemma disp_shift (t : ℝ) : g.disp (shift x t) = g.disp x := by simp [disp, act_shift]

lemma disp_chord (r : I) :
    g.disp (chord x y r) ≤ (1 - (r : ℝ)) * g.disp x + r * g.disp y := by
  rw [disp, act_chord]; exact dist_chord_le ..

lemma disp_dil [Conical G] {t : ℝ} (ht : 0 ≤ t) : g.disp (dil t x) = t * g.disp x := by
  rw [disp, act_dil, dist_dil ht]; rfl

@[simp] lemma shear_zero : shear (0 : Value A B) = refl _ := ext (by simp)

lemma shear_add (f k : Value A B) :
    shear (f + k) = (shear f).trans (shear k) := ext (by simp [add_assoc])

lemma shear_neg (f : Value A B) :
    shear (-f) = (shear f).symm := ext (by simp)

end Gate

section
variable (x : G A) (f g : Value A B) (y : G B)

lemma disp_nonneg : 0 ≤ disp x f y := dist_nonneg

@[simp] lemma disp_eq_zero : disp x f y = 0 ↔ Emit x f y := Gate.disp_eq_zero ..

@[simp] lemma disp_nonpos : disp x f y ≤ 0 ↔ Emit x f y := by
  rw [← disp_eq_zero, le_antisymm_iff, and_iff_left (disp_nonneg ..)]

@[fun_prop] lemma continuous_disp {ι : Type*} [TopologicalSpace ι]
    {x : ι → G A} {y : ι → G B} (hx : Continuous x) (hy : Continuous y) :
    Continuous fun i => disp (x i) f (y i) := by unfold disp; fun_prop

lemma disp_le (x' : G A) (y' : G B) :
    disp x f y ≤ disp x' f y' + 2 * (dist x x' + dist y y') :=
  le_trans (Gate.disp_le _ _ (x' ⊗ₑ y'))
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (dist_tensor_le ..) (by norm_num)))

lemma disp_continuous_both : Continuous (fun p : G A × G B => disp p.1 f p.2) := by fun_prop

lemma isClosed_emit :
    IsClosed {p : G A × G B | Emit p.1 f p.2} := by
  simp only [← disp_eq_zero]
  exact isClosed_eq (by fun_prop) continuous_const

@[simp] lemma disp_zero : disp x 0 y = 0 := by
  rw [disp, Gate.shear_zero, Gate.disp, Gate.act_refl, dist_self]

@[simp] lemma emit_zero : Emit x 0 y := (disp_eq_zero ..).mp (disp_zero ..)

lemma disp_add : disp x (f + g) y ≤ disp x f y + disp x g y := by
  rw [disp, Gate.shear_add]; exact Gate.disp_trans ..

@[simp] lemma disp_neg : disp x (-f) y = disp x f y := by
  rw [disp, Gate.shear_neg, Gate.disp_symm]; rfl

lemma disp_sub : disp x (f - g) y ≤ disp x f y + disp x g y := by
  simpa only [sub_eq_add_neg, disp_neg] using disp_add x f (-g) y

@[simp] lemma disp_shift (t : ℝ) : disp (shift x t) f (shift y t) = disp x f y := by
  rw [disp, ← shift_tensor, Gate.disp_shift]; rfl

lemma disp_chord (x' : G A) (y' : G B) (r : I) :
    disp (chord x x' r) f (chord y y' r) ≤ (1 - (r : ℝ)) * disp x f y + r * disp x' f y' := by
  rw [disp, ← chord_tensor]; exact Gate.disp_chord ..

lemma disp_dil [Conical G] {t : ℝ} (ht : 0 ≤ t) :
    disp (dil t x) f (dil t y) = t * disp x f y := by
  rw [disp, ← dil_tensor, Gate.disp_dil _ _ ht]; rfl

end

lemma disp_act (p : Gate A B) (x : G A) (f : Value B C) (z : G C) :
    disp (p.act x) f z = disp x (f ∘ₑ p.val) z :=
  (Gate.disp_congr (.shear (f ∘ₑ p.val)) _ (p.prod (.refl _)) (.shear f) (Gate.ext fun _ _ => rfl)
    _ (by simp)).symm

lemma disp_iso (p : RIso B C) (x : G A) (f : Value A B) (y : G B) :
    disp x (p.hom.val ∘ₑ f) (p.gate.act y) = disp x f y := by
  symm
  apply Gate.disp_congr _ _ ((Gate.refl _).prod p.gate)
  · exact Gate.ext (by simp)
  · simp

section
variable (x : G A) (f : Value A B) (y : G B) (z : G C)

/-- Spectator laws. -/
@[simp] lemma disp_fst :
    disp (x ⊗ₑ z) (f ∘ₑ Value.fst _ _) y = disp x f y := by
  rw [disp, disp, ← Gate.disp_prod_left _ (x ⊗ₑ y) z]
  apply Gate.disp_congr _ _ (.last _ _ _)
  · rfl
  · simp

@[simp] lemma disp_snd :
    disp (z ⊗ₑ x) (f ∘ₑ Value.snd _ _) y = disp x f y := by
  rw [disp, disp, ← Gate.disp_prod_right _ (x ⊗ₑ y) z]
  apply Gate.disp_congr _ _ (.assoc _ _ _)
  · rfl
  · simp

@[simp] lemma disp_inl :
    disp x (Value.inl _ _ ∘ₑ f) (y ⊗ₑ z) = disp x f y := by
  rw [disp, disp, ← Gate.disp_prod_left _ (x ⊗ₑ y) z]
  apply Gate.disp_congr _ _ (Gate.assoc _ _ _).symm
  · exact Gate.ext (by simp)
  · simp

@[simp] lemma disp_inr :
    disp x (Value.inr _ _ ∘ₑ f) (z ⊗ₑ y) = disp x f y := by
  rw [disp, disp, ← Gate.disp_prod_right _ (x ⊗ₑ y) z]
  apply Gate.disp_congr _ _ (.first _ _ _)
  · exact Gate.ext (by simp [Gate.first])
  · simp

lemma disp_row (g : Value C B) :
    disp (x ⊗ₑ z) (f.row g) y ≤ disp x f y + disp z g y := by
  simpa only [disp_fst, disp_snd] using!
    disp_add (x ⊗ₑ z) (f ∘ₑ Value.fst _ _) (g ∘ₑ Value.snd _ _) y

lemma disp_pair (g : Value A C) :
    disp x (f.pair g) (y ⊗ₑ z) ≤ disp x f y + disp x g z := by
  have e : f.pair g = (Value.inl _ _ ∘ₑ f) + (Value.inr _ _ ∘ₑ g) := by
    funext i a; simp
  rw [e]
  apply (disp_add ..).trans
  simp

/-- Commutator. -/
lemma disp_comp (g : Value B C)
    (hg : ∀ i a b, g i (a + b) = g i a + g i b) :
    disp x (g ∘ₑ f) z ≤ 2 * (disp x f y + disp y g z) := by
  -- Work on ((x,z),y)
  apply Trip.strip y
  have u := (Trip.shear x f y).left z
  have v := Trip.assoc ≫ₑ (Trip.shear y g z).right x ≫ₑ .assoc'
  apply (.last ≫ₑ u ≫ₑ v ≫ₑ u.symm ≫ₑ v.symm ≫ₑ .last).finish
  · exact le_of_eq (by ring)
  · apply Gate.ext
    rintro i ⟨⟨a, c⟩, b⟩
    have e : c + (g i b + g i (f i a)) + -g i b = c + g i (f i a) := by abel
    simpa [Gate.last, hg, -Equiv.addRight_add] using e

end

section
variable {x x' : G A} {f g : Value A B} {y y' : G B} {z : G C}
variable (h : Emit x f y)
include h
namespace Emit

lemma disp : Ent.disp x f y = 0 := (disp_eq_zero ..).mpr h

lemma add (h' : Emit x g y) : Emit x (f + g) y :=
  (disp_nonpos ..).mp ((disp_add ..).trans (by rw [h.disp, h'.disp, zero_add]))

lemma neg : Emit x (-f) y :=
  (disp_eq_zero ..).mp ((disp_neg ..).trans h.disp)

lemma sub (h' : Emit x g y) : Emit x (f - g) y := by rw [sub_eq_add_neg]; exact h.add h'.neg

lemma nsmul (n : ℕ) : Emit x (n • f) y := by
  induction n with
  | zero => rw [zero_smul]; exact emit_zero ..
  | succ n ih => rw [succ_nsmul]; exact ih.add h

lemma shift (t : ℝ) : Emit (shift x t) f (shift y t) :=
  (disp_eq_zero ..).mp ((disp_shift ..).trans h.disp)

lemma chord (h' : Emit x' f y') (r : I) :
    Emit (chord x x' r) f (chord y y' r) :=
  (disp_nonpos ..).mp ((disp_chord ..).trans (by simp [h.disp, h'.disp]))

lemma halfChord (h' : Emit x' f y') : Emit (halfChord x x') f (halfChord y y') :=
  h.chord h' _

lemma dil [Conical G] (t : ℝ) : Emit (dil t x) f (dil t y) := by
  rw [← dil_max_zero t x, ← dil_max_zero t y,
    ← disp_eq_zero, disp_dil _ _ _ (le_max_right ..), h.disp, mul_zero]

lemma cadd [Conical G] (h' : Emit x' f y') : Emit (cadd x x') f (cadd y y') :=
  (h.halfChord h').dil _

lemma act (p : Gate A C) : Emit (p.act x) (f ∘ₑ p.symm.val) y := by
  rw [← disp_eq_zero, disp_act,
    show (f ∘ₑ p.symm.val) ∘ₑ p.val = f from by funext; simp]
  exact h.disp

lemma iso (p : RIso B C) : Emit x (p.hom.val ∘ₑ f) (p.gate.act y) :=
  (disp_eq_zero ..).mp ((disp_iso ..).trans h.disp)

lemma fst (z : G C) : Emit (x ⊗ₑ z) (f ∘ₑ Value.fst _ _) y :=
  (disp_eq_zero ..).mp ((disp_fst ..).trans h.disp)

lemma snd (z : G C) : Emit (z ⊗ₑ x) (f ∘ₑ Value.snd _ _) y :=
  (disp_eq_zero ..).mp ((disp_snd ..).trans h.disp)

lemma inl (z : G C) : Emit x (Value.inl _ _ ∘ₑ f) (y ⊗ₑ z) :=
  (disp_eq_zero ..).mp ((disp_inl ..).trans h.disp)

lemma inr (z : G C) : Emit x (Value.inr _ _ ∘ₑ f) (z ⊗ₑ y) :=
  (disp_eq_zero ..).mp ((disp_inr ..).trans h.disp)

lemma row {f' : Value C B} (h' : Emit z f' y) :
    Emit (x ⊗ₑ z) (f.row f') y :=
  (disp_nonpos ..).mp ((disp_row ..).trans (by rw [h.disp, h'.disp, zero_add]))

lemma pair {f' : Value A C} (h' : Emit x f' z) :
    Emit x (f.pair f') (y ⊗ₑ z) :=
  (disp_nonpos ..).mp ((disp_pair ..).trans (by rw [h.disp, h'.disp, zero_add]))

lemma prod {f' : Value C D} {w : G D} (h' : Emit z f' w) :
    Emit (x ⊗ₑ z) (f.prod f') (y ⊗ₑ w) :=
  (h.fst z).pair (h'.snd x)

lemma comp {f' : Value B C} (h' : Emit y f' z)
    (add : ∀ i a b, f' i (a + b) = f' i a + f' i b) :
    Emit x (f' ∘ₑ f) z :=
  (disp_nonpos ..).mp ((disp_comp x f y z f' add).trans (by simp [h.disp, h'.disp]))

lemma trans (h' : Emit y (Value.id _) y') : Emit x f y' :=
  h.comp h' (by intros; rfl)

end Emit

end

@[simp] lemma emit_shift_iff (x : G A) (f : Value A B) (y : G B) (t : ℝ) :
    Emit (shift x t) f (shift y t) ↔ Emit x f y := by
  rw [← disp_eq_zero, disp_shift, disp_eq_zero]

lemma emit_act_iff (p : Gate A B) (x : G A) (f : Value B C) (z : G C) :
    Emit (p.act x) f z ↔ Emit x (f ∘ₑ p.val) z := by
  rw [← disp_eq_zero, disp_act, disp_eq_zero]

@[simp] lemma emit_origin (f : Value A B) : Emit (0 : G A) f 0 := by simp [Emit]

lemma emit_anchor (f : Value A B) {t u : ℝ} (h : u ≤ t) :
    Emit (anch G A t) f (anchor u) := G.control _ h

end OAI.NumberTheory.HeckeWeil.Ent
