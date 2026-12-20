module
public import OAI.NumberTheory.BSD.RADCOM.C11.Variation.Cell
public import OAI.NumberTheory.ShaFiniteness.Flags.Spread
import OAI.NumberTheory.BSD.RADCOM.Pressure.Basic

/-!
# Restricted pressure

Bookkeeping device to integrate the gains in DualVar against flags.
Restricted to cuts below V; its change across the move is controlled by
the change in full pressure for a partial (graded target) move, up to loss (F2).
Both ends of the move use the same V. Take V through the levels of a competitor flag;
the resulting bound (F3) involves both restricted pressure and grading loss terms
in a telescoping shape.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Variation
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness C10 C10.DualVar Filter
open scoped RealInnerProductSpace Topology

variable {L : Type*} [RankLat L] {D : Type}

variable {I : Type*} [Fintype I]

section
variable (H : Deg L ℝ) (p : Pens I L) (t : ℝ)

/-- Restricted to cuts ≤V. -/
def phi (V : L) := (H.restrict (· ≤ V)).P p t

variable {H}

lemma phi_le (h : H.Good) (V) : phi H p t V ≤ H.P p t :=
  h.feasible.P_restrict_le (r := (· ≤ V)) ⟨⊥, h.bot, bot_le⟩ _ _

lemma le_phi (h : H.Good) {U V} (hU : H.Reg U) (le : U ≤ V) :
    H.pObj p t U ≤ phi H p t V :=
  h.feasible.pObj_le_P_restrict p t hU le

lemma phi_top (h : H.Good) : phi H p t ⊤ = H.P p t :=
  le_antisymm (phi_le p t h _) (h.P_le_iff.mpr fun _ hU => le_phi p t h hU le_top)

lemma phi_nonneg (h : H.Good) (V) : 0 ≤ phi H p t V :=
  (h.pObj_bot p t).ge.trans (le_phi p t h h.bot bot_le)

lemma phi_bot (h : H.Good) : phi H p t ⊥ = 0 :=
  le_antisymm ((h.feasible.P_restrict_le_iff (r := (· ≤ ⊥)) ⟨⊥, h.bot, bot_le⟩).mpr
    fun _ _ hU => by rw [le_bot_iff.mp hU, h.pObj_bot]) (phi_nonneg p t h _)

private lemma gap_project {A B V W : L} (h : A ≤ B) :
    gap (V ⊓ B) (A ⊔ (B ⊓ W)) ≤ gap (V ⊓ B) W - gap (V ⊓ A) W := by
  have e {U} (le : U ≤ B) : gap U (B ⊓ W) = gap U W := by
    rw [gap_eq, gap_eq, ← inf_assoc, inf_eq_left.mpr le]
  have le : V ⊓ A ≤ V ⊓ B := inf_le_inf_left _ h
  calc
    _ ≤ gap (V ⊓ B) ((V ⊓ A) ⊔ (B ⊓ W)) :=
      gap_anti_right _ (sup_le_sup_right inf_le_right _)
    _ = gap (V ⊓ B) (B ⊓ W) - gap (V ⊓ A) (B ⊓ W) := by
      simp only [gap_eq_sup]
      rw [← sup_assoc, sup_eq_left.mpr le]; ring
    _ = _ := by rw [e inf_le_right, e (le.trans inf_le_right)]

private lemma gap_move {A B V U W : L} (h : A ≤ B) (hu : U ≤ V) (C) :
    gap (C ⊓ U) A + gap (C ⊔ U) (A ⊔ (B ⊓ W)) ≤
      gap C A + gap U B + (gap (V ⊓ B) W - gap (V ⊓ A) W) := by
  have hs := gap_sort C U A (A ⊔ (B ⊓ W))
  have le : A ≤ A ⊔ (B ⊓ W) := le_sup_left
  rw [inf_eq_left.mpr le, sup_eq_right.mpr le] at hs
  apply hs.trans
  rw [add_assoc]
  apply add_le_add le_rfl
  rw [← gap_inf U B]
  apply (gap_triangle U (U ⊓ B) _).trans
  exact add_le_add le_rfl ((gap_mono_left (inf_le_inf_right B hu) _).trans (gap_project h))

/-- (F2) with telescoping loss. -/
lemma restricted (h : H.Good) (hp : p.Nonneg) {m : ℝ} (hm : 0 ≤ m)
    {A B : L} (hab : A ≤ B) (V W) :
    H.P (p.push m A) t + phi H (p.push m B) t V ≤
      phi H (p.push m A) t V + H.P (p.push m (A ⊔ (B ⊓ W))) t +
      m * (gap (V ⊓ B) W - gap (V ⊓ A) W) := by
  apply (h.feasible.add_P_le_iff
    (h.feasible.restrict (r := (· ≤ V)) ⟨⊥,h.bot,bot_le⟩)).mpr
  rintro C hC U ⟨hU,hUV⟩
  rw [Deg.pObj_restrict]
  refine le_trans ?_ (add_le_add (add_le_add
    (le_phi _ _ h (h.inf hC hU) (inf_le_right.trans hUV))
    (h.pObj_le_P _ _ (h.sup hC hU))) le_rfl)
  simp only [Deg.pObj_push]
  have g := mul_le_mul_of_nonneg_left (gap_move (W := W) hab hUV C) hm
  linarith only [g, h.supermod_pObj hp t hC hU]

end

open MeasureTheory

def gapSlice (f g : F L) (U : L) (r : ℝ) :=
  gap (cut f r ⊓ U) (cut g r)

lemma integrable_gapSlice (f g : F L) (U : L) :
    Integrable (gapSlice f g U) := by
  have m₁ : Antitone (fun r => len (cut f r ⊓ U)) :=
    fun _ _ h => len_mono (inf_le_inf_right _ (antitone_cut _ h))
  have m₂ : Antitone (fun r => len ((cut f r ⊓ U) ⊓ cut g r)) :=
    fun _ _ h => len_mono (inf_le_inf
      (inf_le_inf_right _ (antitone_cut _ h)) (antitone_cut _ h))
  have h : Integrable (fun r => gap (cut f r) (cut g r)) := integrable_gap_cut ..
  refine h.mono
    (m₁.measurable.sub m₂.measurable).aestronglyMeasurable ?_
  exact Eventually.of_forall fun _ => by
    simp only [gapSlice, Real.norm_eq_abs, abs_of_nonneg (gap_nonneg ..)]
    exact gap_mono_left inf_le_left _

def toll (f g : F L) (d : ℝ) (U : L) :=
  ∫ r, gapSlice (shift f (-d)) g U r

lemma toll_call (f g : F L) (d) :
    toll f g d ⊤ - toll f g d ⊥ = call g f d := by
  simp [toll, gapSlice, integral_gap_cut, call_left, gap_of_le bot_le]

variable [LinearOrder I]

/-- Change in pressure for a partial move up to the target (clamped within the step). -/
def part (h : QCol D → Deg L ℝ) (B : I → L) (m : Move I) (p : QCol D × ℝ)
    (W : L) := deltaAt h B m (m.clamp B W) p

omit [LinearOrder I] in
lemma loss_add_w (w w' : I → ℝ) (B : I → L) (x : L) :
    (Pens.mk (w+w') B).loss x = (Pens.mk w B).loss x + (Pens.mk w' B).loss x := by
  simp [Pens.loss, add_mul, Finset.sum_add_distrib]

lemma loss_single_w (i : I) (a : ℝ) (B : I → L) (x : L) :
    (Pens.mk (Pi.single i a) B).loss x = a * gap x (B i) := by
  simp [Pens.loss_eq, Pi.single_apply]

lemma P_move (H : Deg L ℝ) (B : I → L) (m : Move I) (i : I) (t : ℝ) :
    H.P (m.pen B (B i)) t = H.P ⟨m.state i, B⟩ t := by
  apply H.P_loss_congr
  intro x _
  rw [Move.pen, Pens.loss_push, Move.state, loss_add_w, loss_single_w]

variable (h : QCol D → Deg L ℝ) {B : I → L} {m : Move I} {p : QCol D × ℝ}

omit [LinearOrder I] in
lemma part_bot : part h B m p ⊥ = 0 := by simp [part, Move.clamp, deltaAt]

omit [LinearOrder I] in
lemma part_top (le : B m.lo ≤ B m.hi) : part h B m p ⊤ = delta h B m p := by
  simp [part, Move.clamp, delta, sup_eq_right.mpr le]

lemma delta_nonneg (hh : (h p.1).Good) (hb : Monotone B) (hm : m.Ok) :
    0 ≤ delta h B m p :=
  sub_nonneg.mpr (hh.feasible.P_push_mono _ hm.pos.le (hb hm.le) _)

/-- Spread restricted pressure at a state. -/
def account (h : QCol D → Deg L ℝ) (B : I → L) (p : QCol D × ℝ) (f : F L) (w : I → ℝ) :=
  spread (phi (h p.1) ⟨w,B⟩ p.2) f

/-- (F3), here in layer-spread form and with any M majorizing the move mass. -/
lemma layer_move (hh : (h p.1).Good) (hb : Monotone B) (hm : m.Ok)
    {f g : F L} (hf : Simple f) (hg : Simple g) (d : ℝ)
    {M : ℝ} (hM : m.mass ≤ M) :
    account h B p f (m.state m.hi) - account h B p f (m.state m.lo) ≤
      spread (part h B m p) g + d * delta h B m p +
      M * (toll f g d (B m.hi) - toll f g d (B m.lo)) := by
  let a (i : I) := phi (h p.1) (m.pen B (B i)) p.2
  let u := shift f (-d)
  have a0 (i) : a i ⊥ = 0 := phi_bot _ _ hh
  have ap (i) : a i ⊤ = (h p.1).P (m.pen B (B i)) p.2 := phi_top _ _ hh
  have da : delta h B m p = a m.hi ⊤ - a m.lo ⊤ := by rw [ap, ap]; rfl
  have le := hb hm.le
  have au (i) : spread (a i) u = account h B p f (m.state i) + (-d) * a i ⊤ := by
    rw [hf.spread_shift (a0 i)]
    have e : a i = phi (h p.1) ⟨m.state i,B⟩ p.2 := funext fun _ => P_move ..
    rw [e]
    rfl
  suffices spread (a m.hi) u - spread (a m.lo) u ≤
      spread (part h B m p) g +
      M * (toll f g d (B m.hi) - toll f g d (B m.lo)) by
    rw [au, au] at this
    rw [da]
    linarith
  have ia (i) := (hf.shift (-d)).integrable_layer (a0 i)
  have ig := hg.integrable_layer (part_bot h (B := B) (m := m) (p := p))
  have it := ((integrable_gapSlice u g (B m.hi)).sub
    (integrable_gapSlice u g (B m.lo))).const_mul M
  unfold spread toll
  rw [← integral_sub (ia _) (ia _), ← integral_sub
    (integrable_gapSlice ..) (integrable_gapSlice ..),
    ← integral_const_mul, ← integral_add ig (by exact it)]
  apply integral_mono ((ia _).sub (ia _)) (ig.add it)
  intro r
  have r0 :
      a m.hi (cut u r) - a m.lo (cut u r) ≤
      part h B m p (cut g r) + m.mass *
        (gapSlice u g (B m.hi) r - gapSlice u g (B m.lo) r) := by
    simp only [a, part, deltaAt, Move.pen, Move.clamp, gapSlice]
    linarith only [restricted ⟨m.rest, B⟩ p.2 hh hm.nonneg hm.pos.le le
      (cut u r) (cut g r)]
  have r1 := mul_le_mul_of_nonneg_right hM
    (show 0 ≤ gapSlice u g (B m.hi) r - gapSlice u g (B m.lo) r from
      sub_nonneg.mpr (gap_mono_left (inf_le_inf_left _ le) _))
  simp only [Pi.sub_apply, Pi.add_apply, layer, part_top h le, da]
  split <;> linarith

end OAI.NumberTheory.BSD.RADCOM.Variation
