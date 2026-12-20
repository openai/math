module

public import OAI.NumberTheory.BSD.C15.Mixed.Packet
public import OAI.NumberTheory.BSD.Cat.Grid.CutDefs
import OAI.NumberTheory.BSD.Cat.Grid.CutBasic

/-!
# Multipliers in primal orientation

`depth`: the primal packet at rational depth (origin label). Multiplying
by θ in one marker wall advances depth there; multiplying by other literal
factors preserves depth. Splitting sends depth to cylinders.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.Mixed.Bank

open ShaFiniteness Stage Obj OrderDual Horiz FMat

variable {X : Case} {S : ArithSys} (F : Bank X S)
  {s t r : Shape} {v : MarkRow} {a h : ℚ}

@[expose] def depth (s : Shape) (v : MarkRow) (h : ℚ) : (F.obj s).Cut :=
  ofDual (F.j s v 0 h)

lemma depth_neg (hh : h < 0) : F.depth s v h = ⊤ := by
  rw [depth, F.j_neg hh]; rfl

lemma depth_eq (hh : 0 ≤ h) :
    F.depth s v h = (F.mul (s.dec (h • outer v)) s (tors X.E .E v (0 : Dyad) h)).range := by
  rw [depth, F.j_eq hh, Hom.ofDual_dker, short]


section
variable [MulAPI] [TorsAPI]

lemma depth_anti (hs : s.Valid) (hv : WallRow s.z .E v) (ha : a ≤ h) :
    F.depth s v h ≤ F.depth s v a :=
  F.j_mono hs hv ha

lemma map_depth_mul {d g b} (st : s.Step t d)
    (hg : OK X.E d g b) (hv : WallRow s.z .E v) (a : ℚ) :
    (F.mul s t g).map (F.depth s v a) ≤ F.depth t v a :=
  Hom.dmap_le_iff_le_dcomap.mp (F.dmap_mul_j st hg hv)

lemma map_depth_short (st : s.Step t (h • outer v))
    (hv : WallRow s.z .E v) (hh : 0 ≤ h) (a : ℚ) :
    (F.short s t v 0 h).map (F.depth s v a) ≤ F.depth t v (a+h) := by
  rcases le_total 0 a with ha|ha
  · rw [depth, depth, ←Hom.ofDual_dcomap, F.dcomap_short_j st hv hh ha]
  refine ((F.short ..).map_le_range _).trans ?_
  have hva : a+h ≤ h := add_le_of_nonpos_left ha
  refine Eq.trans_le ?_ (F.depth_anti st.right (st.same.1 ▸ hv) hva)
  rw [depth, ← F.dker_short st hh, Hom.ofDual_dker]

lemma map_depth_mul_pair {d g b}
    (st : s.Step t (h • outer v + d))
    (hv : WallRow s.z .E v) (hh : 0 ≤ h)
    (hg : OK X.E d g b) (a : ℚ) :
    (F.mul s t (tors X.E .E v (0 : Dyad) h * g)).map (F.depth s v a) ≤
      F.depth t v (a+h) := by
  have h₁ := Shape.Step.inc st.left (hv.smul st.left.unif_z.2 h)
  have h₂ := h₁.symm.trans st
  rw [neg_add_cancel_left] at h₂
  rw [←F.mulLaw.comp h₁ h₂ (ok_tors X.E hv.row (0 : Dyad).isOfFinAddOrder hh) hg,
    Hom.comp_map]
  exact ((F.mul ..).map_mono (F.map_depth_short h₁ hv hh a)).trans
    (F.map_depth_mul h₂ hg hv _)

end

variable [SplitAPI]

lemma range_split (h : s.Join t r) : (F.split s t r).fiber.range = ⊤ :=
  (F.splitIso h).fiber.range_hom

lemma map_split_mul_pair {d e f g b c}
    (h : s.Join t r) (hd : GoodWidthIn s.z d) (he : GoodWidthIn t.z e)
    (hf : OK X.E d f b) (hg : OK X.E e g c) :
    (F.split s t r).fiber.map (F.mul (r.dec (d+e)) r (f*g)).range =
      (F.mul (s.dec d) s f).range ⊗ₛ (F.mul (t.dec e) t g).range := by
  have h' := h.dec (hd.mono s.sub_z) (he.mono t.sub_z)
  rw [← Hom.range_comp, F.splitLaw.mul h' h (.dec h.left hd) (.dec h.right he) hf hg,
    Hom.range_comp, F.range_split h', Hom.map_top, Hom.range_tens]

variable [MulAPI] [OKAPI]

lemma map_split_mul_left {d f b}
    (h : s.Join t r) (hd : GoodWidthIn s.z d) (hf : OK X.E d f b) :
    (F.split s t r).fiber.map (F.mul (r.dec d) r f).range =
      (F.mul (s.dec d) s f).range ⊗ₛ ⊤ := by
  have e := F.map_split_mul_pair h hd .zero hf (ok_one X.E)
  rwa [add_zero, mul_one, Shape.dec_zero, F.mulLaw.one h.right, Hom.range_id] at e

lemma map_split_mul_right {d f b}
    (h : s.Join t r) (hd : GoodWidthIn t.z d) (hf : OK X.E d f b) :
    (F.split s t r).fiber.map (F.mul (r.dec d) r f).range =
      ⊤ ⊗ₛ (F.mul (t.dec d) t f).range := by
  have e := F.map_split_mul_pair h .zero hd (ok_one X.E) hf
  rwa [zero_add, one_mul, Shape.dec_zero, F.mulLaw.one h.left, Hom.range_id] at e

variable [TorsAPI]

lemma map_split_depth_cross {w : MarkRow} {b : ℚ}
    (h : s.Join t r) (hv : WallRow s.z .E v) (hw : WallRow t.z .E w)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (F.split s t r).fiber.map (F.depth r v a ⊔ F.depth r w b) =
      (F.depth s v a).cross (F.depth t w b) := by
  rw [Hom.map_sup, F.depth_eq ha, F.depth_eq hb, F.depth_eq ha, F.depth_eq hb,
      F.map_split_mul_left h (hv.smul h.left.unif_z.2 a)
        (ok_tors X.E hv.row (0 : Dyad).isOfFinAddOrder ha),
      F.map_split_mul_right h (hw.smul h.right.unif_z.2 b)
        (ok_tors X.E hw.row (0 : Dyad).isOfFinAddOrder hb)]
  rfl

end OAI.NumberTheory.BSD.Mixed.Bank
