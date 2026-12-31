module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Engine
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Bridge
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly.Basic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.WorldScalar
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.WorldSight
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Stripe
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.WorldCut

/-!
# More on valuation of representatives
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Parapet

open Assembly Model Filter _root_.MeasureTheory

variable {p : ℕ} [Fact p.Prime] {N L : Type}
variable {Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L} [∀ n, Finite (Ls n)]

variable [Finite L] {D : Stage p N κ} {M : Model D.rawData}
variable {w v : World D} {a : Apt N} {C : Cell Plane} {t s b : ℝ}
variable {x y : M.A w t} {X Y Z : Raw p Ls}

section

variable [Engine] [Nontrivial N] [Good M]

lemma grade_val (h : w.Live t X) (b) : Grade (M.val w t X) b ↔ w.Val t X b :=
  (Good.grade_val h b).trans (and_iff_right h).symm

lemma val_zero : M.val w t 0 = 0 := by
  rw [← map_zero (algebraMap (Cp p) (M.A w t)),← Good.val_sc,BaseLaw.sc_zero]
lemma val_one : M.val w t 1 = 1 := by
  rw [← map_one (algebraMap (Cp p) (M.A w t)),← Good.val_sc,BaseLaw.sc_one]

lemma val_sub (hx : w.Live t X) (hy : w.Live t Y) :
    M.val w t (X-Y) = M.val w t X - M.val w t Y := by
  rw [eq_sub_iff_add_eq, ← Good.val_add (Data.Live.sub (d := D.rawData) hx hy) hy, sub_add_cancel]

lemma val_congr (hx : w.Live t X) (he : ∀ᶠ n in D.U, X n = Y n) :
    M.val w t X = M.val w t Y := by
  rw [← sub_eq_zero, ← val_sub hx (hx.congr he)]
  have z : ∀ᶠ n in D.U, 0 = (X-Y) n := he.mono fun _ e => (sub_eq_zero.mpr e).symm
  exact eq_zero_of_grade fun _ =>
    (grade_val (World.live_zero.congr z) _).mpr (World.val_zero.congr z)
lemma null_sub (hx : w.Live t X) (hy : w.Live t Y) :
    w.Null t (X-Y) ↔ M.val w t X = M.val w t Y := by
  rw [← sub_eq_zero, ← val_sub hx hy]
  have l := Data.Live.sub (d := D.rawData) hx hy
  exact ⟨fun h => eq_zero_of_grade (fun b => (grade_val l _).mpr (h b)),
    fun e b => (grade_val (M := M) l _).mp (by simp [e])⟩

lemma val_sum {ι : Type*} {f : ι → Raw p Ls} {S : Finset ι}
    (h : ∀ i ∈ S, w.Live t (f i)) :
    w.Live t (∑ i ∈ S, f i) ∧ M.val w t (∑ i ∈ S, f i) = ∑ i ∈ S, M.val w t (f i) := by
  classical
  induction S using Finset.induction with
  | empty => simpa only [Finset.sum_empty] using And.intro World.live_zero val_zero
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    rw [Finset.forall_mem_insert] at h
    obtain ⟨l,e⟩ := ih h.2
    exact ⟨BaseLaw.live_add (d := D.rawData) h.1 l,by rw [Good.val_add h.1 l,e]⟩

end

/-!
# Low, high and compact representatives

This generalizes the Crop results to arbitrary good models (where
we can additionally have total vertical transport).

-/

section

variable {c d : ℝ}

def Low (w : World D) (t b c : ℝ) (Y : Raw p Ls) : Prop :=
  w.Right t Y b c ∧ w.Sight (Set.Ici t) Y

def High (w : World D) (t b c : ℝ) (Y : Raw p Ls) : Prop :=
  w.Left t Y b c ∧ w.Sight (Set.Iic t) Y

variable [Engine] [Nontrivial N] [Good M]

lemma split_half (hx : w.Val t X b) (hc : c ≠ 0) :
    ∃ v, w.Free v ∧ ∃ Y, Low v t b c Y ∧ High v t b c (X-Y) := by
  obtain ⟨_,hv,_,k⟩ := World.vertical_cut hx hc
  exact ⟨_,hv,_,⟨k.right,k.sight_right⟩,k.left,k.sight_left⟩

lemma identify_half (a : Apt N) (hr : w.Right t Y b c)
    (hl : w.Left t (X-Y) b c) (hc : c ≠ 0) :
    (M.cuts w t a).proj (below hc) (M.val w t X) = M.val w t Y ∧
    (M.cuts w t a).proj (above hc) (M.val w t X) = M.val w t (X-Y) := by
  have r := Good.on_right (M := M) hr a hc
  have l := Good.on_left (M := M) hl a hc
  have dj := disjoint_below_above (hc := hc) (hd := hc) le_rfl
  have e := Good.val_add (M := M) hl.val.1 hr.val.1
  rw [sub_add_cancel] at e
  rw [e,map_add,map_add]
  exact ⟨by rw [l.disjoint dj.symm,zero_add]; exact r, by rw [r.disjoint dj,add_zero]; exact l⟩

omit [Good M] in
def Poss (x : M.A w t) (P : World D → Raw p Ls → Prop) : Prop :=
  ∃ v, ∃ h : w.Free v, ∃ Y, P v Y ∧ M.map h.le x = M.val v t Y

lemma possible_proj (a : Apt N) (hx : Grade x b) (hc : c ≠ 0) :
    Poss ((M.cuts w t a).proj (below hc) x) (fun v => Low v t b c) ∧
    Poss ((M.cuts w t a).proj (above hc) x) (fun v => High v t b c) := by
  obtain ⟨u,hu,X,hX,e⟩ := Good.represent x
  change w.Free u at hu
  have g := grade_map hu.le hx
  rw [e] at g
  obtain ⟨v,hv,Y,lo,hi⟩ := split_half (w := u) ⟨hX,(Good.grade_val hX _).mp g⟩ hc
  have eq := identify_half (M := M) a lo.1 hi.1 hc
  rw [← Good.map_val hv.le hX, ← e, Good.map_trans] at eq
  rw [← Good.map_cuts, ← Good.map_cuts] at eq
  exact ⟨⟨v,hu.trans hv,Y,lo,eq.1⟩,v,hu.trans hv,_,hi,eq.2⟩

theorem low_iff (a : Apt N) (hc : c ≠ 0) :
    Poss x (fun v => Low v t b c) ↔ Grade x b ∧ (M.cuts w t a).On (below hc) x := by
  constructor
  · rintro ⟨_,h,_,⟨r,-⟩,e⟩
    rw [← grade_map_iff h, ← on_map_iff h, e]
    exact ⟨(Good.grade_val r.val.1 _).mpr r.val.2,Good.on_right r a hc⟩
  · rintro ⟨g,h⟩
    rw [← h.proj_eq]
    exact (possible_proj a g hc).1

theorem high_iff (a : Apt N) (hc : c ≠ 0) :
    Poss x (fun v => High v t b c) ↔ Grade x b ∧ (M.cuts w t a).On (above hc) x := by
  constructor
  · rintro ⟨_,h,_,⟨r,-⟩,e⟩
    rw [← grade_map_iff h, ← on_map_iff h, e]
    exact ⟨(Good.grade_val r.val.1 _).mpr r.val.2,Good.on_left r a hc⟩
  · rintro ⟨g,h⟩
    rw [← h.proj_eq]
    exact (possible_proj a g hc).2

theorem stripe_poss (g : Grade x b) {hc : c ≠ 0} {hd : d ≠ 0} (hle : c ≤ d)
    (hx : (M.cuts w t a).On (stripe hc hd) x) :
    Poss x (fun v Y => High v t b c Y ∧ Low v t b d Y) := by
  obtain ⟨u,hu,X,⟨l,s⟩,e⟩ := (high_iff a hc).mpr ⟨g,hx.mono inf_le_left⟩
  obtain ⟨v,hv,Y,lo,hi⟩ := split_half l.val hd
  refine ⟨_,hu.trans hv,Y,⟨⟨?_,?_⟩,lo⟩,?_⟩
  · simpa using (l.extend hv.le).sub (hi.1.mono le_rfl hle)
  · simpa using (s.extend hv.le).sub hi.2
  · rw [← (identify_half a lo.1 hi.1 hd).1,
      ← Good.map_val hv.le l.val.1, ← e,Good.map_trans,← Good.map_cuts,
      (hx.mono inf_le_right).proj_eq]

end

end Parapet

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
