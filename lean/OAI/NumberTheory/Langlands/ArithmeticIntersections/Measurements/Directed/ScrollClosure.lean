module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.ScrollAPI
import OAI.NumberTheory.Langlands.SingularEnvelope
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Slope
import OAI.NumberTheory.Langlands.Degree.HNMean
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.ScoreTensorGrid
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SlopesIn
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TiltTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LocalSingularClosure
import OAI.NumberTheory.Langlands.BF.SingularClosure
import OAI.NumberTheory.Langlands.SingularTensor

/-!
# Generic and local scroll laws
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open CategoryTheory.Langlands

open _root_.MeasureTheory Set
open scoped Ac NNReal
open Arith

variable {R : Arith} {W : Set R.Place}

public lemma Dress.hn_l1 [Coherent R] (A : Dress R.B) : (A.hn).L1 := by
  induction A using Dress.ind with
  | one => exact Score.bounded_zero.l2.l1
  | leaf X c => exact (Bundle.degree X).hn_l1.scale _
  | pair A B ih jh => exact ih.tensor_Sb jh

namespace GenLaw

variable [Compatible R]

lemma hn_pair (X Y : R.Bundle) : (X.tensor Y).hn = X.hn.tensor Y.hn := X.hn_tensor Y

lemma band_hn {X : R.Bundle} {s} (h : FitsBand X s) : X.hn.InRange (-s) s :=
  Bundle.slopesIn_iff_inRange.mp h.2

abbrev d (A : Dress (R.boundCat W)) : Score (Sb ((R.bound W).gen A.obj)) :=
  Dress.hn (R := R) A

variable {A B : Dress (R.boundCat W)}

lemma d1 (A : Dress (R.boundCat W)) : (d A).L1 := Dress.hn_l1 (R := R) A

lemma tensor_range {X Y : R.G} {F : Score (Sb X)} {G : Score (Sb Y)}
    {a b c d} (hf : F.InRange a b) (hg : G.InRange c d) :
    (F.tensor G).InRange (a+c) (b+d) :=
  hf.tensor (Sb.pair X Y) hg

variable [BandAPI R]

lemma band {a} (h : A.Band (genKit W) a) : (d A).InRange (-a) a := by
  induction A using Dress.ind generalizing a with
  | one =>
    change 0 ≤ a at h
    exact ⟨Score.constant_mono (neg_nonpos.mpr h), Score.constant_mono h⟩
  | leaf X c =>
    obtain ⟨s, -, hX, hs⟩ := h
    exact ((band_hn hX).scale c.property).mono (by rwa [mul_neg, neg_le_neg_iff]) hs
  | pair A B ih jh =>
    obtain ⟨a, b, ha, hb, h⟩ := h
    exact (tensor_range (ih ha) (jh hb)).mono (by linarith) h

abbrev j {X Y : R.boundCat W} (f : Mor X Y) := (R.bound W).gen.map f

lemma ceiling {a b} (ha : A.Band (genKit W) a) (hb : B.Band (genKit W) b) (f : Mor A.obj B.obj) :
    (j f).ScoreCost (d A) (d B) (a+b) := by
  intro t
  refine ((j f).push_mono ((band ha).2 t)).trans (le_trans ?_ ((band hb).1 _))
  rw [Score.ge_constant, Score.ge_constant]
  split
  · rw [ite_eq_left (by linarith)]; exact le_top
  · rw [Mor.push_bot]; exact bot_le

variable [SingAPI R.G]

omit [BandAPI R] in
lemma clean {f} :
    (genScroll W).clean A B f ↔ (j f).ScoreCost (d A) (d B) 0 :=
  singCall_eq_zero_iff (d1 A) (d1 B) (j f) 0

omit [BandAPI R] in
lemma isom {e : IsoA A.obj B.obj}
    (h : (j e.hom).ScoreCost (d A) (d B) 0 ∧ (j e.inv).ScoreCost (d B) (d A) 0) :
    (genScroll W).isometry A B e :=
  ⟨clean.mpr h.1, clean.mpr h.2⟩

lemma free {X Y : R.boundCat W} {f : Mor X Y} (hf : (genKit W).Free f) (c) :
    (genScroll W).clean (.leaf X c) (.leaf Y c) f := by
  have h : (j f).ScoreCost (Bundle.hn X) (Bundle.hn Y) 0 := by
    intro t
    rw [sub_zero]
    exact (show Bundle.Integral X Y (j f) from hf).hn t
  refine clean.mpr ?_
  simpa only [mul_zero] using! h.scale c.property

omit [BandAPI R] [SingAPI R.G] in
lemma idcost {X : R.G} {F G : Score (Sb X)} (h : F = G) :
    (aid X).ScoreCost F G 0 ∧ (aid X).ScoreCost G F 0 := by
  subst G
  exact ⟨Mor.aid_scoreCost F, Mor.aid_scoreCost F⟩

lemma one (c) :
    (genScroll W).isometry .one (.leaf (tUnit _) c) (.refl _) := by
  have hr := (band_hn (BandAPI.fits_unit (R := R))).scale c.property
  rw [neg_zero, mul_zero] at hr
  exact isom (idcost (le_antisymm hr.1 hr.2))

omit [BandAPI R] [SingAPI R.G] in
lemma pairEq (X Y : R.Bundle) (c : ℝ) :
    (X.hn.scale c).tensor (Y.hn.scale c) = (X.tensor Y).hn.scale c := by
  rw [hn_pair]
  exact (Sb.pair X.gen Y.gen).tensor_scale X.hn Y.hn c

omit [BandAPI R] in
lemma pair (X Y : R.boundCat W) (c) :
    (genScroll W).isometry (.pair (.leaf X c) (.leaf Y c)) (.leaf (X ⊗ₒ Y) c) (.refl _) :=
  isom (idcost (pairEq X Y c))

variable (W) in
lemma law : (genScroll W).Law (genKit W) where
  finite _ _ _ := (inferInstance : IsFiniteMeasure (singLaw _ _ _))
  mass {A B} _ _ _ f g := by
    change (singLaw (d A) (d B) (j f ≫ₐ j g)).real _ ≤ _
    rw [singLaw_mass]
    exact ((len _).rk_seq_le_left ..).trans ((len _).rk_le_tgt _)
  ceiling {A B a b} ha hb _ f _ := by
    change singLaw (d A) (d B) (j f) (Ioi (a+b+0)) = 0
    rw [add_zero, singLaw_ceiling_iff]
    exact ceiling ha hb f
  add {A B} _ _ f g t := singCall_add (d1 A) (d1 B) (j f) (j g) t
  seq {A B D} _ _ _ f g t u := singCall_seq (d1 A) (d1 B) (d1 D) (j f) (j g) t u
  id {A} _ := singLaw_aid (d A)
  tensor {A B D E} _ _ _ _ f g := singLaw_tensor (d A) (d D) (d B) (d E) (j f) (j g)
  free _ _ _ hf c := free hf c
  fuse_one := one
  fuse_pair _ _ := pair _ _
  assoc {A B D} _ _ _ :=
    isom (Mor.scoreCost_iso (IsoA.score_tAssoc (d A) (d B) (d D)))
  braid {A B} _ _ := isom (Mor.scoreCost_iso (IsoA.score_tBraid (d A) (d B)))
  lunit {A} _ := isom (Mor.scoreCost_iso (IsoA.score_tLUnit (d A)))
  runit {A} _ := isom (Mor.scoreCost_iso (IsoA.score_tRUnit (d A)))
  row {A B D} _ _ _ f g l r hl hr _ _ el er t :=
    SingEnv.row (l := j l) (r := j r) (d1 A) (d1 B) (d1 D) (j f) t (j g)
      (clean.mp hl) (clean.mp hr) (congrArg j el) (congrArg j er)
  col {A B D} _ _ _ f g l r hl hr _ _ el er t :=
    SingEnv.col (l := j l) (r := j r) (d1 A) (d1 B) (d1 D) (j f) t (j g)
      (clean.mp hl) (clean.mp hr) (congrArg j el) (congrArg j er)

end GenLaw

public instance genScrollAPI [Compatible R] [BandAPI R] [SingAPI R.G] : GenScrollAPI R where
  genScroll_law W := GenLaw.law W

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

namespace OAI.NumberTheory.Langlands

open _root_.MeasureTheory Set
open scoped Ac

namespace ArithmeticIntersections.Measurements.Directed

open Arith

variable {R : Arith} [SlopeTensor R]

namespace LocLaw

variable {v : R.Place} [v.Central] (e : v.Eval) {A B D E : v.L}

abbrev r (A : v.L) := v.formalF (v.ofL A)
abbrev j (f : Mor A B) : Mor (bd _ (r A)) (bd _ (r B)) := v.bounded.map f
abbrev m (A D : v.L) : IsoA (r A ⊗ₒ r D) (r (A ⊗ₒ D)) := v.formalT.mul _ _
abbrev i (A D : v.L) := (bd _).iso (m A D)

lemma tensor (f : Mor A B) (g : Mor D E) :
    (i A D).hom ≫ₐ j (f ⊗ₐ g) ≫ₐ (i B E).inv = j f ⊗ₐ j g := by
  have eq : j (f ⊗ₐ g) = (i A D).inv ≫ₐ j f ⊗ₐ j g ≫ₐ (i B E).hom :=
    Place.bounded_tensor f g
  rw [eq, Mor.seq_assoc, Mor.seq_assoc, IsoA.hom_inv, Mor.seq_aid, ← Mor.seq_assoc,
    IsoA.hom_inv, Mor.aid_seq]

omit [SlopeTensor R] in
lemma seq (f : Mor A B) (g : Mor B D) : j f ≫ₐ j g = j (f ≫ₐ g) := rfl

variable [BandAPI R]

lemma rank (A : v.L) : evlen e.asLocal (win 1 (r A)) = (localKit v).rank A :=
  Place.LocalSingular.win_rank v e _

lemma left {l : Mor (A ⊗ₒ B) D} (h : (localKit v).Free l) :
    ∃ u, (bd v.Tors).map u = (i A B).hom ≫ₐ j l := by
  obtain ⟨x,rfl⟩ := h
  exact ⟨(m A B).hom ≫ₐ v.formalF.map x, AF.map_seq ..⟩

lemma right {l : Mor D (A ⊗ₒ B)} (h : (localKit v).Free l) :
    ∃ u, (bd v.Tors).map u = j l ≫ₐ (i A B).inv := by
  obtain ⟨x,rfl⟩ := h
  exact ⟨v.formalF.map x ≫ₐ (m A B).inv, AF.map_seq ..⟩

lemma row (f : Mor A B) (g : Mor D (B ⊗ₒ B)) {l k}
    (hl : (localKit v).Free l) (hk : (localKit v).Free k)
    (el : l ≫ₐ g = f ▷ₐ B) (ek : k ≫ₐ g = B ◁ₐ f) (s) :
    (localKit v).rank B ^ 2 - tail (v.singLaw e g) s ≤
      ((localKit v).rank B - tail (v.singLaw e f) s) ^ 2 := by
  obtain ⟨u,hu⟩ := left hl
  obtain ⟨w,hw⟩ := left hk
  have eq : BF.singLaw (evlen e.asLocal) (j g ≫ₐ (i B B).inv) = v.singLaw e g :=
    BF.singLaw_iso _ _ (m B B).symm
  rw [← rank e, ← eq]
  refine BF.rawCall_row (l := u) (r := w)
    (BF.raw_secants _ (j f)) (BF.raw_secants _ (j g ≫ₐ (i B B).inv)) ?_ ?_ s
  · rw [hu, Mor.seq_assoc, ← Mor.seq_assoc (j l), seq, el, tensor]; rfl
  · rw [hw, Mor.seq_assoc, ← Mor.seq_assoc (j k), seq, ek, tensor]; rfl

lemma col (f : Mor A B) (g : Mor (A ⊗ₒ A) D) {l k}
    (hl : (localKit v).Free l) (hk : (localKit v).Free k)
    (el : g ≫ₐ l = f ▷ₐ A) (ek : g ≫ₐ k = A ◁ₐ f) (s) :
    (localKit v).rank A ^ 2 - tail (v.singLaw e g) s ≤
      ((localKit v).rank A - tail (v.singLaw e f) s) ^ 2 := by
  obtain ⟨u,hu⟩ := right hl
  obtain ⟨w,hw⟩ := right hk
  have eq : BF.singLaw (evlen e.asLocal) ((i A A).hom ≫ₐ j g) = v.singLaw e g :=
    BF.singLaw_iso_left _ _ (m A A)
  rw [← rank e, ← eq]
  refine BF.rawCall_col (l := u) (r := w)
    (BF.raw_secants _ (j f)) (BF.raw_secants _ ((i A A).hom ≫ₐ j g)) ?_ ?_ s
  · rw [hu, Mor.seq_assoc, ← Mor.seq_assoc (j g), seq, el, tensor]; rfl
  · rw [hw, Mor.seq_assoc, ← Mor.seq_assoc (j g), seq, ek, tensor]; rfl

lemma band {X : Dress v.L} {a} (h : X.Band (localKit v) a) : 0 ≤ a := by
  induction X using Dress.ind generalizing a with
  | one => exact h
  | leaf X c =>
    obtain ⟨_, hs, -, he⟩ := h
    exact (mul_nonneg c.property hs).trans he
  | pair X Y ih jh =>
    obtain ⟨_, _, hx, hy, he⟩ := h
    exact (add_nonneg (ih hx) (jh hy)).trans he

lemma clean {X Y : Dress v.L} {f : Mor X.obj Y.obj}
    (h : (localKit v).Free f) : (locScroll v e).clean X Y f := by
  obtain ⟨z,rfl⟩ := h
  exact (v.hasBound_iff_singCall ..).mp (v.hasBound_atL z) e

lemma isom {X Y : Dress v.L} {i : IsoA X.obj Y.obj}
    (h : (localKit v).Free i.hom ∧ (localKit v).Free i.inv) :
    (locScroll v e).isometry X Y i :=
  ⟨clean e h.1, clean e h.2⟩

lemma law : (locScroll v e).Law (localKit v) where
  finite _ _ f := (inferInstance : IsFiniteMeasure (v.singLaw e f))
  mass _ _ _ f g := v.singLaw_mass_le e f g
  ceiling ha hb _ _ h := v.singLaw_ceiling e (Place.HasBound.mono h
    (le_add_of_nonneg_left (add_nonneg (band ha) (band hb))))
  add _ _ := v.singCall_add e
  seq _ _ _ := v.singCall_seq e
  id _ := v.singLaw_aid e _
  tensor _ _ _ _ := v.singLaw_tensor e
  free _ _ _ h _ := clean e h
  fuse_one _ := isom e ⟨(localKit v).free_id _, (localKit v).free_id _⟩
  fuse_pair _ _ _ := isom e ⟨(localKit v).free_id _, (localKit v).free_id _⟩
  assoc _ _ _ := isom e ((localKit v).free_assoc ..)
  braid _ _ := isom e ((localKit v).free_braid ..)
  lunit _ := isom e ((localKit v).free_lunit ..)
  runit _ := isom e ((localKit v).free_runit ..)
  row _ _ _ f g _ _ _ _ hl hr := row e f g hl hr
  col _ _ _ f g _ _ _ _ hl hr := col e f g hl hr

end LocLaw

public instance locScrollAPI [BandAPI R] : LocScrollAPI R where
  locScroll_law _ _ e := LocLaw.law e

end ArithmeticIntersections.Measurements.Directed
end OAI.NumberTheory.Langlands
