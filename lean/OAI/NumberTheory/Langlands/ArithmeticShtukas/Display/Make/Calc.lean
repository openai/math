module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pod
public import OAI.NumberTheory.Langlands.Wires.Up
public import OAI.NumberTheory.Langlands.AF.AFPair
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Raw formula calculus for disk displays

Construction files here under `Make`.
A formula presents a relation as image of a polynomial kernel (joint); the
witness includes everything, at a single large width `w`. Semantics at
an arbitrary compatible evaluation. Two ranks by polynomial
presentation: gross (of joint equation), bill (= gross + relation length,
rank for fiber over zero).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make

open scoped Ac
open Cloud Wires

variable {B : Cloud} {D : DiskChart}

/-- Polynomial matrix. -/
structure Ink (P : Pod B D) (X Y : B.N) where
  atPt : D.Pt → B.W.Mat X Y
  poly : P.Poly atPt

namespace Ink

variable {P : Pod B D} {X Y Z : B.N} (f : Ink P X Y)

def const (m : B.W.Mat X Y) : Ink P X Y := ⟨_, P.poly_const m⟩

def neu (f : Mor X Y) : Ink P X Y := const (B.W.wire.map f)

def zero (X Y : B.N) : Ink P X Y := neu 0

def one (X : B.N) : Ink P X X := neu (aid X)

def sc [B.Central] (t : ℝ) (X : B.N) : Ink P X X := const (B.W.scalar t X)

def seq (g : Ink P Y Z) : Ink P X Z := ⟨_, f.poly.seq g.poly⟩

def add (g : Ink P X Y) : Ink P X Y := ⟨_, f.poly.add g.poly⟩

def sub (g : Ink P X Y) : Ink P X Y := f.add (g.seq (neu (-aid Y)))

def pair (g : Ink P X Z) : Ink P X (bip Y Z) :=
  (f.seq (neu bip.inl)).add (g.seq (neu bip.inr))

end Ink

variable [B.Central] {H : Cloud} [H.Central]

/-- Polynomial evaluation. -/
structure Reading (P : Pod B D) (H : Cloud) [H.Central] (F : AF B.N H.N) where
  mat {X Y} (f : Ink P X Y) : H.W.Mat (F X) (F Y)
  mat_seq {X Y Z} (f : Ink P X Y) (g : Ink P Y Z) :
    mat (f.seq g) = mat f ≫ₐ mat g
  mat_add {X Y} (f g : Ink P X Y) :
    mat (f.add g) = mat f + mat g
  mat_neu {X Y} (f : Mor X Y) :
    mat (.neu f) = H.W.wire.map (F.map f)
  mat_sc (t X) :
    mat (.sc t X) = H.W.scalar t (F X)

def pt (P : Pod B D) (z : D.Pt) : Reading P B (.id _) where
  mat f := f.atPt z
  mat_seq _ _ := rfl
  mat_add _ _ := rfl
  mat_neu _ := rfl
  mat_sc _ _ := rfl

variable {P : Pod B D} {F : AF B.N H.N}
variable {d : ℝ} {X Y Z : B.N}

namespace Reading

variable (r : Reading P H F)

/-- Width reading. -/
def co (d : ℝ) (f : Ink P X Y) : Mor (H.W.eval d (F X)) (H.W.eval d (F Y)) :=
  H.W.coeff (r.mat f) d

variable (d)

lemma co_seq (f : Ink P X Y) (g : Ink P Y Z) :
    r.co d (f.seq g) = r.co d f ≫ₐ r.co d g := by
  rw [co, r.mat_seq, coeff_seq]; rfl

lemma co_add (f g : Ink P X Y) :
    r.co d (f.add g) = r.co d f + r.co d g := by
  rw [co, r.mat_add, coeff_add]; rfl

lemma co_neu (f : Mor X Y) :
    r.co d (.neu f) = (F.seq (H.W.eval d)).map f := by
  rw [co, r.mat_neu]; rfl

lemma co_zero (X Y) : r.co d (.zero X Y) = 0 := by
  rw [Ink.zero, co_neu, AF.map_zero]

lemma co_one (X) : r.co d (.one X) = aid _ := by
  rw [Ink.one, co_neu, AF.map_aid]; rfl

lemma co_sc (t X) : r.co d (.sc t X) = tau t _ := by
  rw [co, r.mat_sc, coeff_scalar]

lemma co_sub (f g : Ink P X Y) :
    r.co d (f.sub g) = r.co d f - r.co d g := by
  erw [Ink.sub, co_add, co_seq, co_neu, AF.map_neg, AF.map_aid,
    Mor.seq_neg, Mor.seq_aid, sub_eq_add_neg]

lemma co_pair (f : Ink P X Y) (g : Ink P X Z) (x) :
    r.co d (f.pair g) x =
      (F.seq (H.W.eval d)).pair (r.co d f x) (r.co d g x) := by
  rw [Ink.pair, co_add, co_seq, co_neu, co_seq, co_neu, Mor.add_apply,
    Mor.seq_apply, Mor.seq_apply]
  rfl

lemma pair_zero (f : Ink P X Y) (g : Ink P X Z) (x) :
    r.co d (f.pair g) x = 0 ↔ r.co d f x = 0 ∧ r.co d g x = 0 := by
  rw [co_pair, ← AF.pair_zero_zero (F.seq (H.W.eval d)), AF.pair_inj]

variable {d}

lemma down {e : ℝ} (h : d ≤ e) (f : Ink P X Y) :
    r.co e f ≫ₐ H.W.down h _ = H.W.down h _ ≫ₐ r.co d f :=
  H.W.coeff_down ..

end Reading

/-- Positive-primitive relation. -/
structure Form (P : Pod B D) (X : B.N) (d : ℝ) where
  w : ℝ
  pos : 0 < w
  width : d ≤ w
  U : B.N
  V : B.N
  M : Ink P U V
  R : Ink P U X

namespace Form

variable (f : Form P X d) (r : Reading P H F)

def eqn : Mor (H.W.eval f.w (F f.U)) (H.W.eval f.w (F f.V)) :=
  r.co f.w f.M

def joint := (f.eqn r).ker

def out : Mor (H.W.eval f.w (F f.U)) (H.W.eval d (F X)) :=
  r.co f.w f.R ≫ₐ H.W.down f.width (F X)

def val : Sb (H.W.eval d (F X)) := (f.out r).push (f.joint r)

def fiber := f.joint r ⊓ (f.out r).ker

def gross : ℝ := (len H.C).rk (f.eqn r)

def bill : ℝ := f.gross r + (len H.C).sb (f.val r)

lemma length : (len H.C).sb (f.val r) = f.bill r - f.gross r :=
  eq_sub_of_add_eq' rfl

lemma len_joint :
    (len H.C).sb (f.joint r) + f.gross r = len H.C (H.W.eval f.w (F f.U)) :=
  Length.ker_add_rk ..

lemma len_fiber :
    (len H.C).sb (f.fiber r) + f.bill r = len H.C (H.W.eval f.w (F f.U)) := by
  rw [bill, add_comm (f.gross r), ← add_assoc,
    add_comm ((len H.C).sb (f.fiber r)), fiber, val, Length.sb_push_add,
    len_joint]

def bottom : Ink P f.U X := f.R.seq (.sc (f.w - d) X)

lemma bottom_co : r.co f.w f.bottom = f.out r ≫ₐ H.W.up f.width (F X) := by
  rw [bottom, Reading.co_seq, Reading.co_sc, out, Mor.seq_assoc, down_up]

def charges : Ink P f.U (bip f.V X) := f.M.pair f.bottom

lemma ker_charges : (r.co f.w f.charges).ker = f.fiber r := by
  ext x
  rw [charges, Mor.mem_ker, Reading.pair_zero, bottom_co, Mor.seq_apply,
    ← (H.W.up f.width (F X)).map_zero,
    Function.Injective.eq_iff (H.W.up_monic f.width (F X))]
  exact Iff.rfl

lemma bill_paid : f.bill r = (len H.C).rk (r.co f.w f.charges) := by
  have h := (len H.C).ker_add_rk (r.co f.w f.charges)
  rw [ker_charges, ← len_fiber] at h
  exact add_left_cancel h.symm

end Form

namespace Form

def post (f : Form P X d) (m : Ink P X Y) : Form P Y d :=
  { f with R := f.R.seq m }

lemma val_post (f : Form P X d) (m : Ink P X Y) (r : Reading P H F) :
    (f.post m).val r = (r.co d m).push (f.val r) := by
  change (r.co f.w (f.R.seq m) ≫ₐ H.W.down f.width _).push (f.joint r) = _
  rw [Reading.co_seq, Mor.seq_assoc, Reading.down, ← Mor.seq_assoc, Mor.seq_push]
  rfl

lemma gross_post (f : Form P X d) (m : Ink P X Y) (r : Reading P H F) :
    (f.post m).gross r = f.gross r := rfl

def short (f : Form P X d) {e : ℝ} (h : e ≤ d) : Form P X e :=
  { f with width := h.trans f.width }

lemma val_short (f : Form P X d) {e : ℝ} (h : e ≤ d) (r : Reading P H F) :
    (f.short h).val r = (H.W.down h (F X)).push (f.val r) := by
  change (r.co f.w f.R ≫ₐ H.W.down (h.trans f.width) _).push (f.joint r) = _
  rw [← H.W.down_seq f.width h, ← Mor.seq_assoc, Mor.seq_push]
  rfl

lemma gross_short (f : Form P X d) {e : ℝ} (h : e ≤ d) (r : Reading P H F) :
    (f.short h).gross r = f.gross r := rfl

/-- Top cut. -/
def full (P : Pod B D) (X : B.N) (d : ℝ) : Form P X d :=
  ⟨max d 1, zero_lt_one.trans_le (le_max_right ..), le_max_left ..,
    X, X, .zero X X, .one X⟩

lemma val_full (X d) (r : Reading P H F) :
    (full P X d).val r = ⊤ := by
  change (r.co _ (.one X) ≫ₐ H.W.down (le_max_left d 1) _).push
    (r.co _ (.zero X X)).ker = _
  rw [Reading.co_zero, Reading.co_one, Mor.ker_zero, Mor.aid_seq,
    Mor.push_top, (H.W.down_epic _ _).range]

lemma gross_full (X d) (r : Reading P H F) :
    (full P X d).gross r = 0 := by
  change (len H.C).rk (r.co (max d 1) (.zero X X)) = _
  rw [Reading.co_zero, Length.rk_zero]

lemma bill_full (X d) (r : Reading P H F) :
    (full P X d).bill r = len H.C (H.W.eval d (F X)) := by
  rw [bill, gross_full, val_full, Length.sb_top, zero_add]

def image (d : ℝ) (m : Ink P X Y) : Form P Y d := (full P X d).post m

lemma val_image (d : ℝ) (m : Ink P X Y) (r : Reading P H F) :
    (image d m).val r = (r.co d m).range := by
  rw [image, val_post, val_full, Mor.push_top]

lemma gross_image (d : ℝ) (m : Ink P X Y) (r : Reading P H F) :
    (image d m).gross r = 0 :=
  gross_full X d r

def graph (d : ℝ) (m : Ink P X Y) : Form P (bip X Y) d :=
  image d ((Ink.one X).pair m)

lemma val_graph (d : ℝ) (m : Ink P X Y) (r : Reading P H F) :
    (graph d m).val r = (F.seq (H.W.eval d)).graphSb (X := X) (Y := Y) (r.co d m) := by
  rw [graph, val_image]
  ext v
  rw [Mor.mem_range]
  constructor
  · rintro ⟨x,rfl⟩
    erw [Reading.co_pair, Reading.co_one, Mor.aid_apply, AF.pair_mem_graphSb]
  · intro hv
    erw [AF.mem_graphSb] at hv
    refine ⟨(F.seq (H.W.eval d)).map (@bip.fst _ X Y) v, ?_⟩
    erw [Reading.co_pair, Reading.co_one, Mor.aid_apply, hv,
      AF.pair_eta]

lemma gross_graph (d : ℝ) (m : Ink P X Y) (r : Reading P H F) :
    (graph d m).gross r = 0 :=
  gross_image d ((Ink.one X).pair m) r

end Form
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make
