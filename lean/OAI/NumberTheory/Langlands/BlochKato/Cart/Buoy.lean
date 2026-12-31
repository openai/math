module

public import OAI.NumberTheory.Langlands.BlochKato.Cart.Meter.ValveBase
import OAI.NumberTheory.Langlands.CellFrame.FrameSpace
import OAI.NumberTheory.Langlands.BlochKato.Section.Crisp

/-!
# Linearity through split slots, frame case

The even part vanishes for vertical twists on an external line, if
each slot activation splits along the line.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato
open Section Fam ArithmeticIntersections.Packet Descent Trace _root_.Filter _root_.Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {B : Surface G} {F : Fam B.D}
variable {ι : Type} [Fintype ι]
open Scope

namespace Cart

variable [Scene F] [Gates F] (C : Cart F)
open Classical

def beamlet (p : Bank B) (x : Score2 C.Ext) : Money F :=
  fun s => if s = p then C.image (lamp F s) x else 0

def mirrorMint (p : Bank B) (x : Score2 C.Ext) : Mint F :=
  fun s => if s = p then C.ext.flame C.exact (B.far s.1 s.2) x else F.free

namespace Meter

variable {C} (A : C.Meter) [BasicAPI] [AxisAPI] [RRAPI] [F.Sound]
variable (p : Bank B) (q : Dial C.Ext)
include A
lemma mirrorMint_coin {x : Score2 C.Ext} (hx : x.FiniteStep) :
    Coin (C.mirrorMint p x) := fun s => by
  unfold mirrorMint
  split
  · have h := B.far_nonneg s.1 s.2
    have d := hearth_law A.affine (C.ext.crisp A.std A.affine) h
    have g := C.ext.flame_glow C.exact A.std h hx.bounded
    obtain ⟨a,b⟩ := d.patch (x:=x) ⟨hx,g⟩
    have v := d.value (x:=x) ⟨hx,g⟩
    refine ⟨b,a,?_⟩
    rw [← EReal.coe_toReal (F.ax.chi_ne_top _) a.finite]
    change (↑(χ _) : EReal) = 0
    rw [v]
    simp [hearth]
  · exact Coin.base A.affine s

omit [AxisAPI] [RRAPI] in
lemma coin_spot (f : q.ι → ℝ) :
    C.mirrorMint p (q.frame.point f) p =
      (A.wheels q).mix (fun j => twist (f j • B.far p.1 p.2) F.free) := by
  have h := B.far_nonneg p.1 p.2
  have hx : (0 : Score C.Ext).Bounded := by simp
  have e := (C.ext.flame_glow C.exact A.std h hx).unique (Glow.zero h)
  have s t : q.frame.Framed ((0 : Score C.Ext).ge t) := by
    change q.frame.Framed (if t ≤ 0 then ⊤ else ⊥)
    split
    · exact q.frame.framed_top
    · exact q.frame.framed_bot
  have m := C.ext.mix_flame q.frame A.std C.exact h hx s f
  rw [zero_add,e] at m
  rw [mirrorMint,ite_eq_left rfl]; exact m
lemma flux_null (m : F.Model) (h : m.Admissible) (s : (A.wheels q).Splits m)
    (f : q.ι → ℝ) :
    let c := fun g : q.ι → ℝ =>
      χ ((A.wheels q).mix (fun i => twist (g i • B.far p.1 p.2) m))
    c f + c (-f) = χ m + χ m := by
  dsimp only
  have k := A.wheelχ q _ (fun _ => h)
  rw [s.mix] at k
  rw [k, A.wheelχ q _ (fun _ => A.affine.twist h _),
    A.wheelχ q _ (fun _ => A.affine.twist h _),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have r := A.clearWheel (q.frame.cell i)
  have c := F.rr.regular_bot.cell r bot_le
  rw [A.affine.formula h c, A.affine.formula h c]
  simp only [Surface.form_smul,form_far]
  simp only [Pi.neg_apply,neg_smul,map_neg,
    inner_neg_right,polar,Pi.neg_apply]
  ring

variable [OrdinaryAPI] [RoomAPI] [PaintAPI]

set_option backward.isDefEq.respectTransparency.types false in
omit A [BasicAPI] [AxisAPI] [RRAPI] in
lemma mirror_cash {x : Score2 C.Ext} (hx : x.Bounded) :
    cash (C.mirrorMint p x) = C.beamlet p x := by
  funext s
  unfold cash mirrorMint beamlet
  split
  · exact (image_eq (lamp F s) hx).symm
  · exact congrFun cash_free s

variable [Fintype B.Bad] {d : ι → B.D}
variable (t : Tray d) {x : ι → Score2 C.Ext} (hx : Fine x)
include t hx

lemma buoy_raw (s : ∀ i, (A.wheels q).Splits (C.chips d x (fun _ => F.free) i)) :
    C.price d x (C.beamlet p q.up) + C.price d x (C.beamlet p q.down) =
      C.price d x 0 + C.price d x 0 := by
  have hm := Coin.base A.affine
  let z := C.bill d x (fun _ => F.free)
  have k := A.paste t hx hm
  have r : (A.wheels q).Splits z := (A.wheels q).splits_paste k s
  have v (f : q.ι → ℝ) :
      C.price d x (C.beamlet p (q.frame.point f)) =
        χ ((A.wheels q).mix (fun i => twist (f i • B.far p.1 p.2) z)) := by
    have fin : (q.frame.point f).FiniteStep := q.frame.step f
    have n := A.mirrorMint_coin p fin
    rw [← mirror_cash p fin.bounded, A.pay t hx n]
    congr 1
    refine Paste.unique (A.paste t hx n) ?_
    have ps := (A.wheels q).paste_shift (split C t) k s
      (fun i j => if i = .inr p then f j else 0)
    simp only [ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at ps
    convert ps using 1
    · funext i
      by_cases e : i = .inr p
      · subst i
        simp only [ite_true]
        exact A.coin_spot p q f
      simp only [ite_eq_right e,twist_zero,(s i).mix]
      cases i with
      | inl _ => rfl
      | inr l =>
        change C.mirrorMint _ _ l = _
        rw [mirrorMint,ite_eq_right (fun a => e (by rw [a]))]
        rfl
    · rfl
  rw [← cash_free, A.pay t hx hm, Dial.up,Dial.down,v,v]
  exact A.flux_null p q z (A.adm t hx hm) r _

omit hx

omit [Fintype ι] [RRAPI] [Fintype B.Bad] in
lemma split_fit (g : F.Glint) (u : ι → Score2 C.Ext) (fu : Fine u) :
    ∃ y : ι → Score2 C.Ext, Fine y ∧
      (∀ i, C.image g (y i) = A.turn g q (C.image g (u i))) ∧
      ∀ i, (A.wheels q).Splits (C.chips d y (fun _ => F.free) i) := by
  choose y fy e using fun i => A.batch_flame q q.cuts (fu i)
  refine ⟨y,fy,?_,?_⟩
  · intro i
    rw [image_eq g (fy i).bounded,image_eq g (fu i).bounded,
      ← e i g.d g.nonneg,A.turn_pt]
    · rfl
    · exact (C.ext.flame_glow C.exact A.std g.nonneg (fu i).bounded).near g.nonneg A.std (fu i)
  · rintro (i|i)
    · change (A.wheels q).Splits (C.ext.flame _ _ _)
      rw [← e i _ (t.slot i).nonneg]
      exact A.splits_spin q _
    · exact (A.wheels q).splits_free

end Meter
end Cart
end OAI.NumberTheory.Langlands.BlochKato
