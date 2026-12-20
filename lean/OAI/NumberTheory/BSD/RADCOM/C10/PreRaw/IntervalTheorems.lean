module
public import OAI.NumberTheory.BSD.RADCOM.C10.PreRaw.Pressure
import OAI.NumberTheory.BSD.RADCOM.C10.PreRaw.ReplayInside
import OAI.NumberTheory.BSD.RADCOM.C10.PreRaw.Split
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product
import OAI.NumberTheory.BSD.RADCOM.Pressure.Optimizer
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Reg

namespace OAI.NumberTheory.BSD.RADCOM.C10.Transfer
set_option linter.unusedSectionVars false
open Sheet OAI.NumberTheory.HeckeWeil.AR Set
noncomputable section

variable {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length]
  [C.Ab] [C.Biexact] [C.ProductLength] [C.Complete]
  {X Y Z : C.Ob} {f : C.Arr} {D G : Deg C.Cut ℝ} {r : C.Cut → Prop}
  (F : Freezes X Y Z f D r G) {a b u v x y : C.Cut}


namespace Freezes

def lift (f : C.Arr) (u x : C.Cut) := f.comap (x * u)

include F

lemma len_comap {w : C.Cut} (hw : w ≤ (X * Y).full) :
    len (f.comap w) = len w := by
  rw [F.iso.1.len_comap, F.iso.2.im, F.peel.tgt, inf_eq_right.mpr hw]

lemma lift_bot (u : C.Cut) : lift f u ⊥ = ⊥ := by
  simp [lift, F.iso.1.ker]

lemma exact_lift (hu : r u) : Exact D G (lift f u) (len u) where
  nonneg := LenZero.nonneg _
  reg hx := (F.rect hx hu).1
  gap_eq {x y} hx hy := by
    have hx' := Cut.mul_le_full (F.left_le hx) (F.right_le hu)
    simp only [lift, gap_eq, ← Arr.comap_inf]
    rw [F.len_comap hx', F.len_comap (inf_le_left.trans hx'), ← gap_eq,
      Cut.gap_mul_right (F.left_le hx) (F.left_le hy) (F.right_le hu), gap_eq]
  deg_eq hx hy := by rw [lift, lift, (F.rect hx hu).2, (F.rect hy hu).2, sub_mul]

lemma stable : Stable D G (lift f Y.full) (len Y.full) := by
  have e := F.exact_lift F.right_top
  refine ⟨e, F.left.relativeLaw, F.joint.relativeLaw, ?_⟩
  intro ι _ p hp ht t x hx
  have ho := e.pObj_eq ht t hx F.left.bot
  rw [F.lift_bot, F.joint.pObj_bot, F.left.pObj_bot, sub_zero, sub_zero] at ho
  have he : G.P (p.map (lift f Y.full)) t = D.P p t * len Y.full := by
    rw [Ob.len_full]
    exact F.pressure hp ht t
  rw [slack, slack, ho, he, sub_mul]

lemma strip_hi (b : C.Cut) (huv : u ≤ v) :
    strip f b u v b = lift f v b := by
  rw [strip, sup_eq_left.mpr (mul_le_mul' le_rfl huv), lift]

lemma strip_join (b x u v : C.Cut) :
    strip f b u v x = lift f v x ⊔ lift f u b :=
  F.iso.2.comap_sup _ _

lemma strip_len (hb : b ≤ X.full) (hv : v ≤ Y.full) (huv : u ≤ v) (hx : x ≤ b) :
    len (strip f b u v x) = len b * len u + len x * (len v - len u) := by
  have hx' := hx.trans hb
  have hu := huv.trans hv
  rw [strip, F.len_comap (sup_le (Cut.mul_le_full hx' hv) (Cut.mul_le_full hb hu))]
  have h := len_val (x * v) (b * u)
  rw [Cut.mul_inf_mul_cut hx' hb hv hu, inf_eq_left.mpr hx, inf_eq_right.mpr huv,
    Cut.len_mul hx' hu, Cut.len_mul hx' hv, Cut.len_mul hb hu] at h
  linarith only [h]

lemma strip_gap (hb : b ≤ X.full) (hv : v ≤ Y.full) (huv : u ≤ v)
    (hx : x ≤ b) (hy : y ≤ b) :
    gap (strip f b u v x) (strip f b u v y) = gap x y * (len v - len u) := by
  have h : strip f b u v x ⊔ strip f b u v y = strip f b u v (x ⊔ y) := by
    unfold strip
    rw [← F.iso.2.comap_sup, Cut.sup_mul_cut]
    congr 1
    rw [sup_sup_sup_comm, sup_idem]
  rw [gap_eq_sup, h, F.strip_len hb hv huv (sup_le hx hy), F.strip_len hb hv huv hy,
    gap_eq_sup, add_sub_add_left_eq_sub, sub_mul]

def cap (D : Deg C.Cut ℝ) (b : C.Cut) := D.restrict (· ≤ b)

def seg (D : Deg C.Cut ℝ) (a b : C.Cut) := D.restrict (· ∈ Icc a b)

section
omit F

lemma restrict_eq {p q r : C.Cut → Prop} (h : ∀ x, p x ∧ q x ↔ r x) :
    (D.restrict p).restrict q = D.restrict r := by
  unfold Deg.restrict
  congr 1
  funext x
  exact propext (and_assoc.trans (and_congr_right fun _ => h x))

lemma seg_bot (D : Deg C.Cut ℝ) (b : C.Cut) : seg D ⊥ b = cap D b := by
  have he : (· ∈ Icc ⊥ b) = (· ≤ b) := by funext; simp
  rw [seg, he, cap]

lemma cap_lower (hab : a ≤ b) : (cap D b).restrict (· ≤ a) = cap D a :=
  restrict_eq fun _ => ⟨fun h => h.2, fun h => ⟨h.trans hab, h⟩⟩

lemma cap_upper : (cap D b).restrict (a ≤ ·) = seg D a b :=
  restrict_eq fun _ => and_comm

lemma cap_seg : seg (cap D b) a b = seg D a b :=
  restrict_eq fun _ => ⟨fun h => h.2, fun h => ⟨h.2, h⟩⟩

lemma seg_seg (hxa : x ≤ a) : seg (seg D x b) a b = seg D a b :=
  restrict_eq fun _ => ⟨fun h => h.2, fun h => ⟨⟨hxa.trans h.1, h.2⟩, h⟩⟩

end

lemma cap_full (hb : D.Reg b) :
    Stable (cap D b) (cap G (lift f Y.full b)) (lift f Y.full) (len Y.full) := by
  rw [← seg_bot, ← seg_bot, seg, seg]
  simpa only [F.lift_bot] using F.stable.restrict F.left.bot hb bot_le

lemma cap_v (hb : D.Reg b) (hv : r v) :
    Stable (cap D b) (cap G (lift f v b)) (lift f v) (len v) := by
  have he := F.exact_lift hv
  have hl := F.right_le hv
  have hm : lift f v b ≤ lift f Y.full b := f.comap_mono (mul_le_mul' le_rfl hl)
  rw [← cap_lower hm]
  refine (F.cap_full hb).lower ?_ ?_ (b := ⊥) ⟨F.left.bot,bot_le⟩ ?_
  · rw [cap_lower hm]
    exact {
      nonneg := he.nonneg
      reg := fun hx => ⟨he.reg hx.1, he.mono hx.1 hb hx.2⟩
      gap_eq := fun hx hy => he.gap_eq hx.1 hy.1
      deg_eq := fun hx hy => he.deg_eq hx.1 hy.1 }
  · intro x hx
    unfold lift
    rw [← Arr.comap_inf, Cut.mul_inf_mul_cut (F.left_le hx.1) (F.left_le hb) le_rfl hl,
      inf_eq_left.mpr hx.2, inf_eq_right.mpr hl]
  · intro y _
    rw [F.lift_bot]
    exact bot_le

lemma exact_strip (hb : D.Reg b) (hu : r u) (hv : r v) (huv : u ≤ v) :
    Exact (cap D b) (seg G (lift f u b) (lift f v b)) (strip f b u v) (len v - len u) where
  nonneg := sub_nonneg.mpr (len_mono huv)
  reg hx := by
    refine ⟨(F.strips hx.2 huv hx.1 hb hu hv).1, ?_⟩
    rw [F.strip_join]
    exact ⟨le_sup_right, sup_le
      (f.comap_mono (mul_le_mul' hx.2 le_rfl)) (f.comap_mono (mul_le_mul' le_rfl huv))⟩
  gap_eq hx hy := F.strip_gap (F.left_le hb) (F.right_le hv) huv hx.2 hy.2
  deg_eq hx hy := by
    simp only [seg, cap, Deg.deg_restrict]
    rw [(F.strips hx.2 huv hx.1 hb hu hv).2, (F.strips hy.2 huv hy.1 hb hu hv).2,
      add_sub_add_left_eq_sub, sub_mul]

lemma cap_uv (hb : D.Reg b) (hu : r u) (hv : r v) (huv : u ≤ v) :
    Stable (cap D b) (seg G (lift f u b) (lift f v b)) (strip f b u v) (len v - len u) := by
  rw [← cap_upper]
  refine (F.cap_v hb hv).upper ?_ (fun _ _ => F.strip_join ..) (b := b) ⟨hb,le_rfl⟩ ?_
  · rw [cap_upper]
    exact F.exact_strip hb hu hv huv
  · intro y hy
    rw [F.strip_hi _ huv]
    exact hy.1.2

lemma seg_uv (ha : D.Reg a) (hb : D.Reg b) (hu : r u) (hv : r v)
    (hab : a ≤ b) (huv : u ≤ v) :
    Stable (seg D a b) (seg G (strip f b u v a) (lift f v b))
      (strip f b u v) (len v - len u) := by
  have hlo : lift f u b ≤ strip f b u v a := by rw [F.strip_join]; exact le_sup_right
  rw [← cap_seg, ← seg_seg hlo]
  have := (F.cap_uv hb hu hv huv).restrict ⟨ha,hab⟩ ⟨hb,le_rfl⟩ hab
  rw [F.strip_hi b huv] at this
  exact this

lemma inside : FreezesInside f D r G := by
  intro a b u v hab huv ha hb hu hv ι _ p hp ht hi t
  exact (F.seg_uv ha hb hu hv hab huv).slack_eq hp (fun i => ⟨ht i,hi i⟩)
    t (x := a) ⟨ha,le_rfl,hab⟩

end Freezes
end

public theorem intervalTheorems : IntervalTheorems where
  replayInside := Replays.inside
  freezesInside := Freezes.inside

end OAI.NumberTheory.BSD.RADCOM.C10.Transfer
