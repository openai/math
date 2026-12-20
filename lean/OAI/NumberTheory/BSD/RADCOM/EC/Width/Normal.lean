module
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.Has
import OAI.NumberTheory.BSD.RADCOM.EC.AG.Frame

/-!
# Normal form

Over a local base and on finite axes, for general lines of width W,
pull along [2] gives the standard line of width 4W plus a Poincaré
twist with a tuple of points. This will handle translations introduced
during induction for RR.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Curve

open AG AG.Space CategoryTheory

variable {A : Type} [CommRing A]

private theorem pic_const [IsLocalRing A] {Y Z : Space A} (L : Line Z) (t : pt A ⟶ Z) :
    (Y.toPt ≫ t).pic L.pic = 0 := by
  obtain ⟨s,h⟩ := (Universal.pt A).ff.line (L.pull t)
  rw [comp_pic, ← Line.pic_pull, Line.pic_eq_zero.mpr ⟨s,h.mem,h.unit⟩, map_zero]

variable (E : Curve) [E.Smooth A] [CubeLaw] (I : OptI A)
  {ι : Type} {c : ι → Color}
  {a : Color} {v : QRow ι}

/-- Transpose a linear form in the Poincaré pairing. -/
theorem row_poincare {Y : Space A} (hv : v.Integral I.isSome (fun _ => a) c)
    (x : Y ⟶ E.powX A c) (t : Y ⟶ (a.curve E).X A) :
    ((a.curve E).poincare (x ≫ E.row I a c v) t).pic =
      E.pairing c x ((Hom.pi (fun _ : Unit => t)) ≫ E.lin I c (fun _ => a) v.adj) := by
  rw [← E.pairing_adjoint I hv, pairing_fintype, Fintype.sum_unique]; rfl

theorem double_theta_row (hv : v.Integral I.isSome (fun _ => a) c) :
    ((((a.curve E).theta A).pull (E.row I a c v)).pull (2 • 𝟙 _)).pic =
      (E.width I c ((4:ℕ) • v.sq)).pic := by
  rw [← Line.pull_comp, (E.row_additive ..).nsmul_comp, Category.id_comp,
      Line.pic_pull, pic_theta_nsmul, ← E.pic_theta_row I hv (show Even (4:ℕ) from ⟨2,rfl⟩),
      map_nsmul, map_nsmul]
  rfl

private theorem double_affine [IsLocalRing A] (hv : v.Integral I.isSome (fun _ => a) c)
    (t : pt A ⟶ (a.curve E).X A) :
    ∃ p : pt A ⟶ E.powX A c,
      ((((a.curve E).theta A).pull (E.row I a c v ≫ translate t)).pull (2 • 𝟙 _)).pic =
        (E.width I c ((4:ℕ) • v.sq)).pic + E.pairing c (𝟙 _) (toPt _ ≫ p) := by
  refine ⟨Hom.pi (fun _ : Unit => 2 • t) ≫ E.lin I c (fun _ => a) v.adj, ?_⟩
  rw [← E.double_theta_row I hv, ← Line.pull_comp, ← Line.pull_comp, ← Category.assoc,
      comp_translate, Line.pic_pull, Line.pic_pull, pic_theta_add, pic_const, add_zero,
      (E.row_additive ..).nsmul_comp, pic_poincare_nsmul_left, ← pic_poincare_nsmul_right,
      E.row_poincare I hv, ← Hom.comp_nsmul]
  rfl

variable {E I} {W : HMat ι}

omit [CubeLaw] in
theorem _root_.OAI.NumberTheory.BSD.RADCOM.HMat.Graded.doubled_four {g : Prop} (h : W.Integral g c) :
    ((4:ℕ) • W).Doubled g c := by
  rw [show (4:ℕ) = 2 * 2 from rfl, mul_smul]
  exact h.doubled.nsmul _

variable [Finite ι]

theorem pairing_add_right {Y : Space A} (x y z : Y ⟶ E.powX A c) :
    E.pairing c x (y+z) = E.pairing c x y + E.pairing c x z := by
  let := Fintype.ofFinite ι
  simp only [pairing_fintype, (E.axis_additive ..).add_comp, pic_poincare_add_right,
    Finset.sum_add_distrib]

theorem pairing_neg_right {Y : Space A} (x y : Y ⟶ E.powX A c) :
    E.pairing c x (-y) = - E.pairing c x y := by
  rw [eq_neg_iff_add_eq_zero, ← pairing_add_right, neg_add_cancel, pairing_zero_right]

theorem HasWidth.normal [IsLocalRing A] {L} (h : E.HasWidth I c L W) :
    ∃ p : pt A ⟶ E.powX A c,
      (L.pull (2 • 𝟙 _)).pic =
        (E.width I c ((4:ℕ) • W)).pic + E.pairing c (𝟙 _) (toPt _ ≫ p) := by
  induction h with
  | zero => exact ⟨0, by simp⟩
  | theta_affine hv t => exact E.double_affine I hv t
  | add h k ih ik =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨q,hq⟩ := ik
    refine ⟨p+q, ?_⟩
    rw [Line.pull_add, map_add, smul_add, E.width_add I k.integral.doubled_four.standard,
      map_add, hp, hq, Hom.comp_add, pairing_add_right]
    exact add_add_add_comm ..
  | neg h ih =>
    obtain ⟨p,hp⟩ := ih
    refine ⟨-p, ?_⟩
    rw [Line.pull_neg, map_neg, smul_neg, E.width_neg I h.integral.doubled_four.standard,
      map_neg, hp, Hom.comp_neg, pairing_neg_right, neg_add]
  | of_pic _ he ih =>
    simp_rw [Line.pic_pull, he] at ih
    simpa only [Line.pic_pull] using ih

end OAI.NumberTheory.BSD.RADCOM.Curve
