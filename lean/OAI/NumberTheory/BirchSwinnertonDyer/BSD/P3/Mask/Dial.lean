module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask.Ambient
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.World
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.WorldLink
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Specialize
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Decompose

/-!
# Reading two scores on a rectangle

Finite coefficient interpolation of tightening scores.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public section

noncomputable section

namespace BSD.P3.Mask
open _root_.CategoryTheory CategoryTheory BSD.P2 Probe

inductive Dial where
  | pole (d : Pole) (pos : 0 < d)

variable (R : Realization) (D : R.Rect) (x : ℝ)

def tighten (d : Pole) (t : ℝ) : R.Rect := D.update x (D x - t⁺ • d)

def field : Dial → ℝ → R.B.up.Privacy
  | .pole d _, t => R.field (tighten R D x d t)

variable (f : Dial)

theorem q_le_field (t) : R.q.up ≤ field R D x f t := by
  cases f
  · exact R.q_le_field _

abbrev chamber (t : ℝ) (M : Type) [AddCommGroup M] :=
  (field R D x f t).group R.q.up M

theorem tighten_le {d} (hd : 0 < d) (t) : tighten R D x d t ≤ D :=
  (Box.update_le_update (le_refl D) x
    (sub_le_self _ (smul_nonneg (posPart_nonneg t) hd.le))).trans_eq (Box.update_eq_self ..)

variable (M : Type) [AddCommGroup M]

theorem chamber_le (t) : chamber R D x f t M ≤ blocks R M D := by
  cases f with
  | pole d hd => exact R.labels_mono (tighten_le R D x hd t)

theorem chamber_anti {s t} (h : s ≤ t) :
    chamber R D x f t M ≤ chamber R D x f s M := by
  cases f with
  | pole d hd =>
    apply R.labels_mono
    exact Box.update_le_update le_rfl x <| sub_le_sub_left
      (smul_le_smul_of_nonneg_right (posPart_mono h) hd.le) _

/-- Dial measuring left depth. -/
def Desk.dial (d : Desk) : Dial :=
  .pole (d.p.width • d.c.left)
    (lt_of_le_of_ne (smul_nonneg d.pos.le d.c.left_nonneg)
      (Ne.symm <| smul_ne_zero d.pos.ne' (by
        intro h; have := d.c.left_width; simp [h] at this)))

theorem dial_chamber (d : Desk) {t} (ht : 0 ≤ t) :
    chamber R (d.full D) d.i d.dial t M = blocks R M (d.high D t) := by
  change blocks R M (tighten _ _ _ _ _) = _
  congr 1
  unfold tighten
  rw [posPart_eq_self.mpr ht, d.full_eq,smul_smul,mul_comm]
  apply Box.ext
  intro i
  by_cases h : i = d.i <;> simp [h,Compass.high]

end BSD.P3.Mask
end
end

noncomputable section
namespace BSD.P3.Mask
open _root_.CategoryTheory CategoryTheory BSD.P2 Probe SharedCat

section
variable {C : Type*} [Category* C] [Abelian C]
  [MonoidalCategory C] [SymmetricCategory C] [TensorExact C]
  [Length C] [Length.Complete C] [Length.Multiplicative C]
  (W : Wire C) (j : ∀ p, JetIndex → Score (Subobject (W.obj p)))
  {ι : Type} [Finite ι]
  (p : ι → Pole) (a : ι)

private def cutScore : Dial → Score (Subobject (W.obj (p a)))
  | .pole d _ => W.depth (p a) d

private abbrev cyl (f : Dial) :=
  (cutScore W p a f).cylinder (fun i => W.obj (p i)) a

private lemma cyl_read (hw : W.Standard) (f : Dial) :
    Readable (W.onRect j p) (cyl W p a f) := by
  cases f with
  | pole => exact Readable.cylinder _ _ _ ((hw.below _).readable_depth _ _)

variable {W j} {R : Realization} (L : R.Link W j) (k : ι ↪ ℝ)

private lemma cyl_field (f : Dial) (t : ℝ) :
    (L.field k p ((cyl W p a f).level t)).up =
      field R (Box.window R.ref k p) (k a) f t := by
  cases f with
  | pole d hd =>
    simp only [cyl,cutScore,Score.level_cylinder,L.depth k p a hd,
      field,tighten,Box.window_hit]

include L in
private lemma interp_window (b : ι) (f g : Dial)
    {a₁ a₂ b₁ b₂ : ℝ} (ha : a₂ < a₁) (hb : b₁ < b₂) (t : ℝ)
    {M : Type} [AddCommGroup M] [Mul M] [Finite M]
    {U} {x y : R.B.up.L U M} :
    let D := Box.window R.ref k p
    (field R D (k a) f a₁).read x → (field R D (k b) g b₁).read x →
    (field R D (k a) f a₂).read y → (field R D (k b) g b₂).read y →
    (chamber R D (k a) f (a₁+t*(a₂-a₁)) M ⊔
      chamber R D (k b) g (b₁+t*(b₂-b₁)) M).part (R.q.up.cls (x*y)) := by
  have e := (L.calibrated k p).up.interpolate_mul (L.restricts.onRect_bounded p)
    (cyl_read W j p a L.standard f) (cyl_read W j p b L.standard g)
    ha hb t (x:=x) (y:=y)
  simp only [cyl_field] at e
  exact e

end

variable (R : Realization) (D : R.Rect)

private lemma as_window (x y : ℝ) :
    ∃ (ι : Type) (_ : Finite ι) (k : ι ↪ ℝ) (p : ι → Pole) (a b : ι),
      k a = x ∧ k b = y ∧ Box.window R.ref k p = D := by
  let S := insert x (insert y D.live)
  have : Finite S := ((D.finite_live.insert y).insert x).to_subtype
  exact ⟨S, this,
    .subtype _, fun i => D i, ⟨x,.inl rfl⟩,⟨y,.inr (.inl rfl)⟩,rfl,rfl,
    Box.window_self _ _ fun _ h => ⟨⟨_,.inr (.inr h)⟩,rfl⟩⟩

variable [R.World]

public theorem field_interp (i j : ℝ) (f g : Dial)
    {a₁ a₂ b₁ b₂ : ℝ} (ha : a₂ < a₁) (hb : b₁ < b₂) (t : ℝ)
    {M : Type} [AddCommGroup M] [Mul M] [Finite M]
    {U} {x y : R.B.up.L U M} :
    (field R D i f a₁).read x → (field R D j g b₁).read x →
    (field R D i f a₂).read y → (field R D j g b₂).read y →
    (chamber R D i f (a₁+t*(a₂-a₁)) M ⊔
      chamber R D j g (b₁+t*(b₂-b₁)) M).part (R.q.up.cls (x*y)) := by
  obtain ⟨_,_,_,⟨L⟩⟩ := R.linked
  obtain ⟨_,_,k,p,a,b,rfl,rfl,rfl⟩ := as_window R D i j
  exact interp_window p a L k b f g ha hb t

end BSD.P3.Mask

end
end OAI.NumberTheory.BirchSwinnertonDyer
