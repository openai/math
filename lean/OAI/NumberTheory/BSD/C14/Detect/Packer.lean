module

public import OAI.NumberTheory.BSD.C15.Mixed.Packet
public import OAI.NumberTheory.BSD.C14.Dual.TensorDefs
import OAI.NumberTheory.BSD.AG.FMat.Spectral

/-!
# Packing into mixed packets

This file isolates the mixed packet input to detection, as `Port`.

In particular, we strengthen the triangle inequality to allow singular
pair residuals. At a valid shape which isn't good, there's nothing to prove
(rank zero). Otherwise scale the input costs by a common factor approaching
one from below, apply triangle (residual now positive definite), and take
the left limit.
-/

noncomputable section
set_option autoImplicit false
open scoped ComplexOrder

namespace OAI.NumberTheory.BSD.C14.Detect
open ShaFiniteness Stage Obj HeckeWeil.AR Filter Mixed FMat Horiz
open scoped HeckeWeil.AR.DualLen

variable {X : Case} {S : ArithSys}

/-- Mixed packet inputs. -/
public structure Port (F : Mixed.Bank X S) : Prop where
  rat {s : Shape} {v} (hs : s.Valid) (hv : WallRow s.z .E v) (P : Dyad) (a : ℚ) :
    F.J s v P a = F.j s v P a
  rank {s : Shape} (hs : s.Valid) (bad : ¬ s.Good) :
    (F.obj s).rank = 0
  tri {s : Shape} {v w} (hs : s.Good) (hv : WallRow s.z .E v) (hw : WallRow s.z .E w)
      (P Q : Dyad) (m n : ℤ) (hout : WallRow s.z .E (m • v + n • w))
      {a b : ℚ} (ha : 0 < a) (hb : 0 < b)
      (pair : (s.dec (a • outer v + b • outer w)).Good) :
    F.j s v P a ⊓ F.j s w Q b ≤ F.j s (m • v + n • w) (m • P + n • Q) (a+b)
  left {s t r : Shape} (h : s.Join t r) {v} (hv : WallRow s.z .E v) (P : Dyad) (a : ℝ) :
    F.J r v P a = (F.split s t r).fiber.dmap (F.J s v P a ⊗ᵈ ⊤)
  right {s t r : Shape} (h : s.Join t r) {v} (hv : WallRow t.z .E v) (P : Dyad) (a : ℝ) :
    F.J r v P a = (F.split s t r).fiber.dmap (⊤ ⊗ᵈ F.J t v P a)
  rotate {s t : Shape} {A} (h : s.Rotates t A) {v} (hv : WallRow s.z .E v)
      (P : Dyad) (a : ℝ) :
    (F.rotate s t A).fiber.dmap (F.J t (A.vecMul v) P a) = F.J s v P a

namespace Port
variable {F : Mixed.Bank X S} (p : Port F) {s : Shape} {v w : MarkRow} {a b c : ℚ}

private abbrev Interval := Set.Ioo (0:ℚ) 1
local instance : Nonempty Interval :=
  (Set.nonempty_coe_sort.mpr (Set.nonempty_Ioo.mpr zero_lt_one))

private lemma tends (F : Mixed.Bank X S) (s : Shape) (v : MarkRow) (P : Dyad)
    (ha : 0 < a) :
    Tendsto (fun t : Interval => F.J s v P (↑(t.val*a))) atTop (nhds (F.J s v P a)) := by
  let f (t : Interval) := F.J s v P (↑(t.val*a))
  have sup : ⨆ t, f t = F.J s v P a := by
    refine le_antisymm (iSup_le fun t => F.J_mono ?_) (F.J_le_iff.mpr fun x hx => ?_)
    · exact_mod_cast (mul_lt_of_lt_one_left ha t.property.2).le
    · have h : max 0 (x/a) < 1 :=
        max_lt (by decide) ((div_lt_one ha).mpr (by exact_mod_cast hx))
      obtain ⟨t,h₁,h₂⟩ := exists_between h
      apply le_iSup_of_le (f := f) ⟨t, (max_lt_iff.mp h₁).1, h₂⟩ (F.j_le_J ?_)
      exact_mod_cast ((div_lt_iff₀ ha).mp (max_lt_iff.mp h₁).2)
  have mono : Monotone f :=
    fun _ _ h => F.J_mono (by
      exact_mod_cast mul_le_mul_of_nonneg_right
        (Subtype.coe_le_coe.mpr h) ha.le)
  exact sup ▸ tendsto_atTop_iSup mono

private lemma good (hs : s.Good)
    (hv : WallRow s.z .E v) (hw : WallRow s.z .E w)
    (pair : a • outer v + b • outer w ≤ s.marker) (t : Interval) :
    (s.dec ((t.val*a) • outer v + (t.val*b) • outer w)).Good := by
  have cost := (hv.smul hs.unif_z.2 (t.val*a)).add (hw.smul hs.unif_z.2 (t.val*b))
  apply hs.good_dec_z cost
  refine (hs.pd.smul (sub_pos.mpr t.property.2)).mono (s.marker_in.sub cost.2) ?_
  rw [sub_smul, one_smul, mul_smul, mul_smul, ← smul_add]
  exact sub_le_sub le_rfl (smul_le_smul_of_nonneg_left pair t.property.1.le)

include p

/-- Triangle up to the positive-semidefinite boundary. -/
public theorem triangle (hs : s.Valid)
    {P Q R : Dyad} (m n : ℤ)
    (hv : WallRow s.z .E v) (hw : WallRow s.z .E w)
    {u} (hout : WallRow s.z .E u)
    (row : m • v + n • w = u) (site : m • P + n • Q = R)
    (ha : 0 < a) (hb : 0 < b) (sum : a + b ≤ c)
    (pair : a • outer v + b • outer w ≤ s.marker) :
    F.J s v P a ⊓ F.J s w Q b ≤ F.J s u R c := by
  subst u R
  by_cases hs' : s.Good
  · apply le_of_tendsto ((tends F s v P ha).inf_nhds (tends F s w Q hb))
    refine .of_forall fun t => ?_
    rw [p.rat hs hv, p.rat hs hw]
    refine (p.tri hs' hv hw P Q m n hout
      (mul_pos t.property.1 ha) (mul_pos t.property.1 hb)
      (good hs' hv hw pair t)).trans (F.j_le_J ?_)
    rw [← mul_add]
    exact_mod_cast (mul_lt_of_lt_one_left (add_pos ha hb) t.property.2).trans_le sum
  · have h : (⊥ : (F.obj s).DCut) = ⊤ :=
      eq_of_len_eq bot_le (by rw [DCut.len_top, DCut.len_bot]; exact (p.rank hs hs').symm)
    exact le_top.trans (h.symm.le.trans bot_le)

end Port
end OAI.NumberTheory.BSD.C14.Detect
