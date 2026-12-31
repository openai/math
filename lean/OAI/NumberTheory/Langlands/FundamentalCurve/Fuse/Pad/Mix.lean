module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.Pad.MixWide
public import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.Crossroad
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid.Basics

/-!
# Extend mix to all eligible widths
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Fuse

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ}
variable {p : Nat.Primes} {u v w : ℝ} {X Y Z : Box L}
variable {A B : Tape P L} {D E : Box L}

open Jet

namespace Pad

variable [Ambient R] (ha : Pad A)
include ha
variable (hb : Pad B)
include hb
local notation:max "Sh" => sheet A B
local notation:max "Q₀" => Q A B D
local notation:max "ep" => q A B D
local notation:max "J" => wall A B D
local notation:max "r₀" => m B D

local notation:max "ra" => radA A B D
local notation:max "rb" => radB A B D
local notation:max "mx" => mix A B D
local notation:max "mw" => mixWide A B D
local notation:max "S" X:arg u:arg => Bundle.obj (A.S X u)
local notation:max "T" v:arg => Bundle.obj (B.T v)
local notation:max "SZ" Z:arg v:arg => Bundle.obj (B.S Z v)


omit ha hb in
lemma high (w d : ℝ) : ∃ z, w ≤ z ∧ d < z := by
  obtain ⟨z,h⟩ := exists_gt (max w d)
  exact ⟨z,(max_lt_iff.mp h).1.le,(max_lt_iff.mp h).2⟩

variable [RectangleTheory] (h : Margin X D Z)
include h

local notation:max "head" p:arg w:arg =>
  (B.radS p Z v w ▷ₐ Bundle.obj (A.S X u) ≫ₐ mixWide A B D X Z u w)

lemma head_pair (p r) {w' z : ℝ} (hv : D.mass < v) (hw : v ≤ w) (hw' : v ≤ w')
    (hz : w-v=z-w') (dw : Z.mass < w) (dw' : Z.mass < w') :
    Tile (head p w) (rb p X u w' z) (head r w') (rb r X u w z) := by
  rw [Tile, Mor.seq_assoc, Mor.seq_assoc,
    (ha.wideB hb h r u (hv.trans_le hw) dw (by linarith)).eq,
    (ha.wideB hb h p u (hv.trans_le hw') dw' (by linarith)).eq,
    ← Mor.seq_assoc, ← Mor.seq_assoc, ← wr_seq, ← wr_seq,
    hb.valid.radS_comm Z (hb.use p) (hb.use r) hw hw' hz]


variable [CostsAPI]

lemma mix_spec (u) (hv : D.mass < v) :
    MixSpec A B D X Z u v (mx X Z u v) := by
  suffices ex : ∃ g, MixSpec A B D X Z u v g by
    rw [mix,dite_eq_left ex]
    exact ex.choose_spec
  obtain ⟨p,hp⟩ := ha.valid.uses_nonempty
  obtain ⟨r,_,ne⟩ := ha.valid.exists_other p
  obtain ⟨w,hw,dw⟩ := high v Z.mass
  obtain ⟨g,hg⟩ := ha.lift_one hb ne.symm hv hw rfl
    (ha.head_pair hb h (u := u) p r hv hw hw (by ring) dw dw)
  refine ⟨g,fun r s hs ds => ?_⟩
  let z := s+(w-v)
  have hz : w-v=z-s := by unfold z; ring
  apply (ha.bmono hb p X u (hv.trans_le hs) (show s ≤ z by linarith)).cancel.mp
  rw [Mor.seq_assoc, ← (ha.bb hb p r X u hv hw hs hz).eq, ← Mor.seq_assoc,hg]
  exact ha.head_pair hb h p r hv hw hs hz dw ds

lemma capture (p u) (hv : D.mass < v) (hw : v ≤ w) (dw : Z.mass < w) :
    Tile (mx X Z u v) (mw X Z u w) (B.radS p Z v w ▷ₐ S X u) (rb p X u v w) :=
  ha.mix_spec hb h u hv p hw dw

lemma ev_mix (u) (hv : D.mass < v) : B.ev Z v ▷ₐ S X u ≫ₐ mx X Z u v = ep X u v := by
  obtain ⟨p,_⟩ := ha.valid.uses_nonempty
  obtain ⟨w,hw,dw⟩ := high v Z.mass

  apply (ha.bmono hb p X u hv hw).cancel.mp
  have t := (hb.ev_tile p Z (D.mass_pos.trans hv).le hw).tensor (Tile.refl (aid (S X u)))
  rw [(t.seq (ha.capture hb h p u hv hw dw)).eq, ha.wide hb h u (hv.trans_le hw) dw,
    ha.q_radB hb p X u hv hw]

lemma mixA (p) (hu : u ≤ w) (hv : D.mass < v) :
    Tile (mx X Z u v) (mx X Z w v) (SZ Z v ◁ₐ A.radS p X u w) (ra p X u w v) := by
  obtain ⟨s,hs,ds⟩ := high v Z.mass
  exact (ha.capture hb h p u hv hs ds).raise (ha.capture hb h p w hv hs ds)
    ((Tile.unit _).tensor (Tile.refl _)) (ha.ab hb p p X hu hv hs)
    (ha.bmono hb p X w hv hs) (ha.wideA hb h p hu (hv.trans_le hs) ds)

lemma mixB (p u) (hv : D.mass < v) (hw : v ≤ w) :
    Tile (mx X Z u v) (mx X Z u w) (B.radS p Z v w ▷ₐ S X u) (rb p X u v w) := by
  obtain ⟨s,hs,ds⟩ := high w Z.mass
  rw [Tile]
  apply (ha.bmono hb p X u (hv.trans_le hw) hs).cancel.mp
  rw [Mor.seq_assoc, ha.b_chain hb p X u hv hw hs, (ha.capture hb h p u hv (hw.trans hs) ds).eq,
    Mor.seq_assoc, (ha.capture hb h p u (hv.trans_le hw) hs ds).eq]
  rw [← hb.valid.radS_trans Z (hb.use p) hw hs, wr_seq, Mor.seq_assoc]


omit h in
lemma mixLaws (D) : MixLaws A B D where
  ev_mix h u _ := ha.ev_mix hb h u
  mix_radA h p _ _ _ := ha.mixA hb h p
  mix_radB h p u _ _ := ha.mixB hb h p u

end Pad

end OAI.NumberTheory.Langlands.FundamentalCurve.Fuse
