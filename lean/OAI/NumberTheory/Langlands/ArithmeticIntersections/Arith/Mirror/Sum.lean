module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Mirror.Tag
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Symbols
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GenForm
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormMetricTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormMetricBip
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormStructure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormBip

/-!
# Sums of tags

Characterized by passage of the four leg arrows; constructed on a common pad.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Mirror

open scoped Ac

variable {R : Arith}

open scoped ENNReal

namespace Tag

variable {A B C D : R.Bundle} {x : Tag A} {y : Tag B} {z : Tag C} {w : Tag D}

structure Splits (x : Tag A) (y : Tag B) (s : Tag (A.bip B)) : Prop where
  fst : Pass s x bip.fst
  snd : Pass s y bip.snd
  inl : Pass x s bip.inl
  inr : Pass y s bip.inr

section

variable {X Y I : R.G}

def stack (M : Form (X ⊗ₒ I)) (N : Form (Y ⊗ₒ I)) :
    Form (bip X Y ⊗ₒ I) :=
  (M.bip N).reframe ((tRight I).bipIso X Y).symm

theorem stacking (M : Form (X ⊗ₒ I)) (N : Form (Y ⊗ₒ I)) :
    Fits (stack M N) (M.bip N) ((tRight I).bipIso X Y) :=
  (Fits.of (M.bip N) ((tRight I).bipIso X Y).symm).symm

theorem stack_old (M : Form X) (N : Form Y) (a : Form I) :
    stack (M.tensor a) (N.tensor a) = (M.bip N).tensor a :=
  Fits.symm (Form.reframe_bipTensor M N a)

end

variable [FormScales R]

theorem Splits.eq {s t} (h : Splits x y s) (g : Splits x y t) : s = t :=
  Carries.eq
    ⟨((h.fst.seq g.inl).add (h.snd.seq g.inr)).along (bip.total ..),
      ((g.fst.seq h.inl).add (g.snd.seq h.inr)).along (bip.total ..)⟩

variable {H : Pad R} {M : Form (A.gen ⊗ₒ H.X)} {N : Form (B.gen ⊗ₒ H.X)}

theorem at_stack (m : x.Has H M) (n : y.Has H N) :
    ∃ s, Splits x y s ∧ s.Has H (stack M N) := by
  have h := stacking M N
  have f : Cross H.form (stack M N) H.form M bip.fst :=
    cross_right m.fair (along (h.go.seq (M.integral_fst N)) (AF.bipIso_hom_fst ..))
  have g : Cross H.form (stack M N) H.form N bip.snd :=
    cross_right n.fair (along (h.go.seq (M.integral_snd N)) (AF.bipIso_hom_snd ..))
  have l : Cross H.form M H.form (stack M N) bip.inl :=
    cross_left m.fair (along ((M.integral_inl N).seq h.back)
      (AF.bipIso_inl_inv (tRight H.X) A.gen B.gen))
  have r : Cross H.form N H.form (stack M N) bip.inr :=
    cross_left n.fair (along ((M.integral_inr N).seq h.back)
      (AF.bipIso_inr_inv (tRight H.X) A.gen B.gen))
  have fair := (f.seq H.test l).add (g.seq H.test r)
  rw [bip.total] at fair
  have near : edist (stack M N) ((A.bip B).form.tensor H.form) < ∞ := by
    rw [← Bundle.bip_form, ← stack_old, stack, stack,
      Form.edist_reframe, Form.edist_bip]
    exact ENNReal.add_lt_top.mpr ⟨m.near,n.near⟩
  obtain ⟨s,a⟩ := exists_tag (A := A.bip B) (H := H) fair near
  exact ⟨s, ⟨pass a m f, pass a n g, pass m a l, pass n a r⟩, a⟩

variable [NeutralTensor R]

theorem exists_sum (x : Tag A) (y : Tag B) : ∃ s, Splits x y s := by
  obtain ⟨_,_,_,m,n⟩ := common x y
  obtain ⟨s,h,_⟩ := at_stack m n
  exact ⟨s,h⟩

def sum (x : Tag A) (y : Tag B) : Tag (A.bip B) := (x.exists_sum y).choose

theorem splits (x : Tag A) (y : Tag B) : Splits x y (x.sum y) :=
  (x.exists_sum y).choose_spec

theorem Has.sum (m : x.Has H M) (n : y.Has H N) :
    (x.sum y).Has H (stack M N) := by
  obtain ⟨s,h,l⟩ := at_stack m n
  rw [← h.eq (x.splits y)]
  exact l

theorem sum_base (A B : R.Bundle) :
    (base A).sum (base B) = base (A.bip B) := by
  have h := (has_base A (Pad.unit R)).sum (has_base B _)
  rw [stack_old, Bundle.bip_form] at h
  exact h.eq (has_base ..)

theorem Pass.lift {f g} (h : Pass x y f) (k : Pass x z g) :
    Pass x (y.sum z) (bip.lift f g) :=
  (h.seq (y.splits z).inl).add (k.seq (y.splits z).inr)

theorem Pass.desc {f g} (h : Pass x z f) (k : Pass y z g) :
    Pass (x.sum y) z (bip.desc f g) :=
  ((x.splits y).fst.seq h).add ((x.splits y).snd.seq k)

theorem Pass.sum {f g} (h : Pass x y f) (k : Pass z w g) :
    Pass (x.sum z) (y.sum w) (bip.map f g) :=
  ((x.splits z).fst.seq h).lift ((x.splits z).snd.seq k)

theorem Carries.sum {e d} (h : Carries x y e) (k : Carries z w d) :
    Carries (x.sum z) (y.sum w) (bip.iso e d) :=
  ⟨h.1.sum k.1,h.2.sum k.2⟩

variable (x y z)

theorem swap : Carries (x.sum y) (y.sum x) (bip.swap _ _) :=
  ⟨(x.splits y).snd.lift (x.splits y).fst,
    (y.splits x).snd.lift (y.splits x).fst⟩

theorem assoc : Carries ((x.sum y).sum z) (x.sum (y.sum z)) (bip.assoc _ _ _) := by
  have s := x.splits y
  have l := (x.sum y).splits z
  have t := y.splits z
  have r := x.splits (y.sum z)
  exact ⟨(l.fst.seq s.fst).lift ((l.fst.seq s.snd).lift l.snd),
    (r.fst.lift (r.snd.seq t.fst)).lift (r.snd.seq t.snd)⟩

theorem distr_left : Carries (x.tensor (y.sum z)) ((x.tensor y).sum (x.tensor z))
    ((tLeft A.gen).bipIso B.gen C.gen) := by
  have s := y.splits z
  exact ⟨(x.id.tensor s.fst).lift (x.id.tensor s.snd),
    (x.id.tensor s.inl).desc (x.id.tensor s.inr)⟩

theorem distr_right : Carries ((x.sum y).tensor z) ((x.tensor z).sum (y.tensor z))
    ((tRight C.gen).bipIso A.gen B.gen) := by
  have s := x.splits y
  exact ⟨(s.fst.tensor z.id).lift (s.snd.tensor z.id),
    (s.inl.tensor z.id).desc (s.inr.tensor z.id)⟩

end Tag

open Elim

/-- Form symbol system over old bundles. -/
@[instance_reducible]
def symbols (R : Arith) [NeutralTensor R] [FormScales R] : Symbols R.B where
  sym A := Tag (R.asBundle A)
  base A := Tag.base (R.asBundle A)
  sum := Tag.sum
  tensor := Tag.tensor
  sum_base _ _ := Tag.sum_base ..
  tensor_base _ _ := Tag.tensor_base ..
  Match e x y := x.Carries y (R.gen.iso e)
  match_refl {A} x := by
    rw [show R.gen.iso (.refl A) = .refl _ from IsoA.ext (R.gen.map_aid A)]
    exact x.carries_id
  match_symm h := h.symm
  match_trans {_ _ _ _ _ _ e d} h k := by
    rw [show R.gen.iso (e.trans d) = (R.gen.iso e).trans (R.gen.iso d) from
      IsoA.ext (R.gen.map_seq e.hom d.hom)]
    exact h.trans k
  match_sum h k := by rw [gen_iso_bip]; exact h.sum k
  match_tensor h k := by rw [gen_iso_tensor]; exact h.tensor k
  match_base e := by
    have h := Fits.parts (R.reframe_gen_iso e)
    exact ⟨Tag.base_pass h.1, Tag.base_pass h.2⟩
  match_swap x y := by rw [gen_iso_swap]; exact x.swap y
  match_assoc x y z := by rw [gen_iso_assoc]; exact x.assoc y z
  match_tBraid x y := by rw [gen_iso_tBraid]; exact x.braid y
  match_tAssoc x y z := by rw [gen_iso_tAssoc]; exact x.associate y z
  match_tLUnit x := by rw [gen_iso_tLUnit]; exact x.left
  match_tRUnit x := by rw [gen_iso_tRUnit]; exact x.right
  match_bipIsoLeft x y z := by rw [gen_iso_tensorBip]; exact x.distr_left y z
  match_bipIsoRight x y z := by rw [gen_iso_bipTensor]; exact x.distr_right y z

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Mirror
