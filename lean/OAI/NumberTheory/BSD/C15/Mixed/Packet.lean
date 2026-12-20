module

public import OAI.NumberTheory.BSD.C15.Mixed.Core
public import OAI.NumberTheory.BSD.C07.Horiz.WallRow
public import OAI.NumberTheory.BSD.C07.OK.Tors
public import OAI.NumberTheory.BSD.Dyad
public import OAI.NumberTheory.BSD.C14.Dual.Basic
import OAI.NumberTheory.BSD.C14.Tape.DMap

/-!
# Mixed horizontal packets

Packets in integral wall directions; dyadic labels.
`j` (rational depth) is the kernel of a literal multiplication map
(dual convention; this is its range in primal convention).
`J` (real depth) is the join over smaller depths.

Definitions and elementary laws using the multiplier API. In particular
shortenings, multipliers, section actions preserve packets, directly
from commutation identities.
-/

public section

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section

open OAI.NumberTheory.ShaFiniteness Function
open OAI.NumberTheory.ShaFiniteness.Stage.Obj

namespace OAI.NumberTheory.BSD.Mixed.Bank

open Horiz FMat

variable {X : Case} {S : ArithSys} (F : Bank X S)

/-- Shortening along a torsion wall (in primal convention: *multiply* in). -/
@[expose] def short (s t : Shape) (v : MarkRow) (P : Dyad) (h : ℚ) :
    (F.obj s).fiber ⟶ₒ (F.obj t).fiber :=
  F.mul s t (tors X.E .E v P h)

/-- Packet at rational depth. -/
def j (s : Shape) (v : MarkRow) (P : Dyad) (h : ℚ) : (F.obj s).DCut :=
  if h < 0 then ⊥ else (F.short (s.dec (h • outer v)) s v P h).dker

/-- Packet at real depth. -/
def J (s : Shape) (v : MarkRow) (P : Dyad) (r : ℝ) : (F.obj s).DCut :=
  ⨆ h : ℚ, ⨆ (_ : (h : ℝ) < r), F.j s v P h

variable {s t s' t' r r' : Shape} {v w : MarkRow} {P Q : Dyad} {h k : ℚ} {a b : ℝ}

lemma j_neg (hh : h < 0) : F.j s v P h = ⊥ :=
  ite_eq_left hh

lemma j_eq (hh : 0 ≤ h) :
    F.j s v P h = (F.short (s.dec (h • outer v)) s v P h).dker :=
  ite_eq_right (not_lt_of_ge hh)

lemma dker_short (st : s.Step t (h • outer v)) (hh : 0 ≤ h) :
    (F.short s t v P h).dker = F.j t v P h := by
  rw [F.j_eq hh, st.dec_eq]

lemma J_def (s : Shape) (v : MarkRow) (P : Dyad) (a : ℝ) :
    F.J s v P a = ⨆ h : ℚ, ⨆ (_ : (h : ℝ) < a), F.j s v P h := by
  rfl

lemma J_le_iff {U : (F.obj s).DCut} :
    F.J s v P a ≤ U ↔ ∀ h : ℚ, (h : ℝ) < a → F.j s v P h ≤ U := by
  simp only [J, iSup_le_iff]

lemma j_le_J (hh : (h : ℝ) < a) : F.j s v P h ≤ F.J s v P a :=
  F.J_le_iff.mp le_rfl _ hh

lemma J_mono (hab : a ≤ b) : F.J s v P a ≤ F.J s v P b :=
  F.J_le_iff.mpr fun _ hh => F.j_le_J (hh.trans_le hab)

lemma J_nonpos (ha : a ≤ 0) : F.J s v P a = ⊥ := by
  refine le_bot_iff.mp (F.J_le_iff.mpr fun h hh => ?_)
  rw [F.j_neg (by exact_mod_cast hh.trans_le ha)]

lemma J_zero : F.J s v P 0 = ⊥ :=
  F.J_nonpos le_rfl

lemma J_iSup_lt :
    F.J s v P a = ⨆ b : ℝ, ⨆ (_ : b < a), F.J s v P b := by
  refine le_antisymm (F.J_le_iff.mpr ?_) (iSup₂_le fun _ hb => F.J_mono hb.le)
  intro h hh
  obtain ⟨b, h₁, h₂⟩ := exists_between hh
  exact le_iSup₂_of_le b h₂ (F.j_le_J h₁)

lemma dmap_J_le (f : (F.obj s).fiber ⟶ₒ (F.obj t).fiber)
    (hf : ∀ h, f.dmap (F.j t v P h) ≤ F.j s v P h) :
    f.dmap (F.J t v P a) ≤ F.J s v P a := by
  rw [Hom.dmap_le_iff_le_dcomap, F.J_le_iff]
  intro h hh
  exact Hom.dmap_le_iff_le_dcomap.mp ((hf h).trans (F.j_le_J hh))

variable [MulAPI]

lemma short_zero (hs : s.Valid) :
    F.short s s v P 0 = (F.obj s).fiber.id := by
  rw [short, tors_zero, F.mulLaw.one hs]

lemma j_zero (hs : s.Valid) : F.j s v P 0 = ⊥ := by
  rw [F.j_eq le_rfl, zero_smul, Shape.dec_zero, F.short_zero hs]
  exact Hom.id_dcomap _

lemma mul_commute {d e f g c d'}
    (st : s.Step t d) (h' : s'.Step t' d)
    (hs : s.Step s' e) (ht : t.Step t' e)
    (hf : OK X.E d f c) (hg : OK X.E e g d') :
    F.mul t t' g ∘ₒ F.mul s t f = F.mul s' t' f ∘ₒ F.mul s s' g := by
  rw [F.mulLaw.comp st ht hf hg, F.mulLaw.comp hs h' hg hf, _root_.mul_comm f]

section
variable [TorsAPI]

lemma short_integral (st : s.Step t (h • outer v))
    (hv : WallRow s.z .E v) (hh : 0 ≤ h) :
    (F.obj s).Integral (S.coord.tw ((h : ℝ) • logSlack X.E) (F.obj t))
      (F.short s t v P h) :=
  F.mulLaw.integral st (ok_tors X.E hv.row P.isOfFinAddOrder hh)

lemma short_comp (st : s.Step t (h • outer v)) (tr : t.Step r (k • outer v))
    (hv : WallRow s.z .E v) (hh : 0 ≤ h) (hk : 0 ≤ k) :
    F.short t r v P k ∘ₒ F.short s t v P h = F.short s r v P (h+k) := by
  unfold short
  rw [F.mulLaw.comp st tr (ok_tors X.E hv.row P.isOfFinAddOrder hh)
    (ok_tors X.E hv.row P.isOfFinAddOrder hk)]
  have sr := st.trans tr
  rw [← add_smul] at sr
  exact (F.mulLaw.congr sr (ok_tors X.E hv.row P.isOfFinAddOrder (add_nonneg hh hk))
    (tors_add X.E .E v P.isOfFinAddOrder hh hk)).symm

lemma short_comm
    (st : s.Step t (h • outer v)) (h' : s'.Step t' (h • outer v))
    (hs : s.Step s' (k • outer w)) (ht : t.Step t' (k • outer w))
    (hv : WallRow s.z .E v) (hw : WallRow s.z .E w)
    (hh : 0 ≤ h) (hk : 0 ≤ k) :
    F.short t t' w Q k ∘ₒ F.short s t v P h =
      F.short s' t' v P h ∘ₒ F.short s s' w Q k :=
  F.mul_commute st h' hs ht (ok_tors X.E hv.row P.isOfFinAddOrder hh)
    (ok_tors X.E hw.row Q.isOfFinAddOrder hk)

/-- Adding depths in the same direction and label adds packets by preimage. -/
lemma dcomap_short_j (st : s.Step t (h • outer v))
    (hv : WallRow s.z .E v) (hh : 0 ≤ h) (hk : 0 ≤ k) :
    (F.short s t v P h).dcomap (F.j s v P k) = F.j t v P (k+h) := by
  have m := Shape.Step.dec st.left (hv.smul st.left.unif_z.2 k)
  have z := m.trans st
  rw [← add_smul] at z
  rw [F.j_eq hk, ← Hom.comp_dker, F.short_comp m st hv hk hh,
    F.dker_short z (add_nonneg hk hh)]

lemma j_mono (hs : s.Valid) (hv : WallRow s.z .E v) (hk : h ≤ k) :
    F.j s v P h ≤ F.j s v P k := by
  rcases lt_or_ge h 0 with hh | hh
  · rw [F.j_neg hh]; exact bot_le
  have m := Shape.Step.dec hs (hv.smul hs.unif_z.2 h)
  rw [← sub_add_cancel k h, ← F.dcomap_short_j m hv hh (sub_nonneg.mpr hk),
    F.j_eq hh]
  exact Hom.dker_le_dcomap ..

lemma J_le_j (hs : s.Valid) (hv : WallRow s.z .E v) (ha : a ≤ (h : ℝ)) :
    F.J s v P a ≤ F.j s v P h :=
  F.J_le_iff.mpr fun _ hk => F.j_mono hs hv (by exact_mod_cast (hk.trans_le ha).le)

lemma dmap_mul_j {d f c} (st : s.Step t d) (hf : OK X.E d f c)
    (hv : WallRow s.z .E v) :
    (F.mul s t f).dmap (F.j t v P h) ≤ F.j s v P h := by
  rcases lt_or_ge h 0 with hh | hh
  · rw [F.j_neg hh, Hom.dmap_bot]; exact bot_le
  have hw := hv.smul st.left.unif_z.2 h
  have m := Shape.Step.dec st.left hw
  have n := Shape.Step.dec st.right (st.same.1 ▸ hw)
  have e := F.mul_commute m n (st.unshift (hw.mono s.sub_z)) st
    (ok_tors X.E hv.row P.isOfFinAddOrder hh) hf
  rw [F.j_eq hh, F.j_eq hh]
  have le := Hom.dmap_dcomap_le e ⊥
  rw [Hom.dmap_bot] at le
  exact le

lemma dmap_mul_J {d f c} (st : s.Step t d) (hf : OK X.E d f c)
    (hv : WallRow s.z .E v) :
    (F.mul s t f).dmap (F.J t v P a) ≤ F.J s v P a :=
  F.dmap_J_le _ fun _ => F.dmap_mul_j st hf hv

lemma dmap_short_j (st : s.Step t (h • outer v))
    (hv : WallRow s.z .E v) (hw : WallRow s.z .E w) (hh : 0 ≤ h) :
    (F.short s t v P h).dmap (F.j t w Q k) ≤ F.j s w Q k :=
  F.dmap_mul_j st (ok_tors X.E hv.row P.isOfFinAddOrder hh) hw

lemma dmap_short_J (st : s.Step t (h • outer v))
    (hv : WallRow s.z .E v) (hw : WallRow s.z .E w) (hh : 0 ≤ h) :
    (F.short s t v P h).dmap (F.J t w Q a) ≤ F.J s w Q a :=
  F.dmap_mul_J st (ok_tors X.E hv.row P.isOfFinAddOrder hh) hw

lemma dmap_act_j {d x} (st : s.Diff t d) (hx : x ∈ marks X.E d)
    (hv : WallRow s.z .E v) :
    (F.act s t x).fiber.dmap (F.j t v P h) ≤ F.j s v P h := by
  rcases lt_or_ge h 0 with hh | hh
  · rw [F.j_neg hh, Hom.dmap_bot]; exact bot_le
  have hw := hv.smul st.left.unif_z.2 h
  have m := Shape.Step.dec st.left hw
  have n := Shape.Step.dec st.right (st.same.1 ▸ hw)
  have e := F.mulLaw.act m n (st.unshift (hw.mono s.sub_z))
    (ok_tors X.E hv.row P.isOfFinAddOrder hh) hx
  rw [F.j_eq hh, F.j_eq hh]
  have le := Hom.dmap_dcomap_le e ⊥
  rw [Hom.dmap_bot] at le
  exact le

lemma dmap_act_J {d x} (st : s.Diff t d) (hx : x ∈ marks X.E d)
    (hv : WallRow s.z .E v) :
    (F.act s t x).fiber.dmap (F.J t v P a) ≤ F.J s v P a :=
  F.dmap_J_le _ fun _ => F.dmap_act_j st hx hv

end

/-! Shortening on one tensor factor. -/

variable [OKAPI] [SplitAPI]

lemma split_mul_left
    (hst : s.Join t r) (hst' : s'.Join t r')
    {d f c} (hs : s.Step s' d) (hf : OK X.E d f c) :
    (F.split s' t r').fiber ∘ₒ F.mul r r' f =
      F.mul s s' f ⊗ₕ (F.obj t).fiber.id ∘ₒ (F.split s t r).fiber := by
  simpa only [mul_one, F.mulLaw.one hst.right]
    using F.splitLaw.mul hst hst' hs (.refl hst.right) hf (ok_one X.E)

lemma split_mul_right
    (hst : s.Join t r) (hst' : s.Join t' r')
    {d f c} (ht : t.Step t' d) (hf : OK X.E d f c) :
    (F.split s t' r').fiber ∘ₒ F.mul r r' f =
      (F.obj s).fiber.id ⊗ₕ F.mul t t' f ∘ₒ (F.split s t r).fiber := by
  simpa only [one_mul, F.mulLaw.one hst.left]
    using F.splitLaw.mul hst hst' (.refl hst.left) ht (ok_one X.E) hf

variable [TorsAPI]

lemma split_short_left
    (hst : s.Join t r) (hst' : s'.Join t r')
    (hs : s.Step s' (h • outer v))
    (hv : WallRow s.z .E v) (hh : 0 ≤ h) :
    (F.split s' t r').fiber ∘ₒ F.short r r' v P h =
      F.short s s' v P h ⊗ₕ (F.obj t).fiber.id ∘ₒ (F.split s t r).fiber :=
  F.split_mul_left hst hst' hs (ok_tors X.E hv.row P.isOfFinAddOrder hh)

lemma split_short_right
    (hst : s.Join t r) (hst' : s.Join t' r')
    (ht : t.Step t' (h • outer v))
    (hv : WallRow t.z .E v) (hh : 0 ≤ h) :
    (F.split s t' r').fiber ∘ₒ F.short r r' v P h =
      (F.obj s).fiber.id ⊗ₕ F.short t t' v P h ∘ₒ (F.split s t r).fiber :=
  F.split_mul_right hst hst' ht (ok_tors X.E hv.row P.isOfFinAddOrder hh)

end OAI.NumberTheory.BSD.Mixed.Bank

namespace OAI.NumberTheory.BSD.Mixed
open Horiz FMat

/-- Shortening is monic on primal generic fibers. -/
class ShortAPI : Prop where
  short_injective {X S} (F : Bank X S) {s t : Shape} {v : MarkRow} {h : ℚ}
      (st : s.Step t (h • outer v)) (hv : WallRow s.z .E v)
      (P : Dyad) (hh : 0 ≤ h) :
    Injective (F.short s t v P h)

namespace Bank

export ShortAPI (short_injective)

open HeckeWeil.AR
open scoped HeckeWeil.AR.DualLen

lemma len_j [ShortAPI] {X : Case} {S : ArithSys}
    (F : Bank X S) {s : Shape} {v : MarkRow} {h : ℚ}
    (hs : s.Valid) (hv : WallRow s.z .E v) (P : Dyad) (hh : 0 ≤ h) :
    len (F.j s v P h) =
      (F.obj s).rank - (F.obj (s.dec (h • outer v))).rank := by
  rw [F.j_eq hh, DCut.len_def, Hom.ofDual_dker]
  exact congrArg ((F.obj s).rank - ·)
    (Hom.len_map_of_injective (F.short_injective
      (.dec hs (hv.smul hs.unif_z.2 h)) hv P hh) ⊤)

end Bank
end OAI.NumberTheory.BSD.Mixed
