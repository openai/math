module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.BraidOps
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Replica
public import OAI.NumberTheory.Langlands.FundamentalCurve.RectangleTheory.RectAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.DegreeAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelAPI
import OAI.NumberTheory.Langlands.SatTensor
import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.NumberTheory.Langlands.FundamentalCurve.Slots.Grade
import OAI.NumberTheory.Langlands.Profile.ShadowCover
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Separation.SeparationClips
import OAI.NumberTheory.Langlands.FundamentalCurve.RectGeom
import OAI.NumberTheory.Langlands.TensorSbBasic

/-!
# Transposition

Comparing an evaluation kernel to a braid image, via
the two rectangles with a common intermediate profile.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

open FundamentalCurve Arith Jet
open scoped Ac

/-! An integral containment trick at two restrictions.
A common generic jet `J` restricts to `JB` and `JX`. -/
private theorem two {R : Arith} {S : R.Bundle} {J JB JX X H T U : S.Cut}
    (r : S.Rational J) (r' : S.Rational JX)
    (rx : S.Rational X) (rh : S.Rational H)
    (rt : S.Rational T) (ru : S.Rational U)
    (xh : X ≤ H) (uh : U ≤ H)
    (hb : J ≤ JB) (res : S.sat J ⊔ S.sat X = S.sat JX)
    (left : JB ⊓ H ≤ T) (right : U ≤ JX) :
    S.sat U ≤ S.sat T ⊔ S.sat X := by
  have e := (ru.sat_le_sat r').mpr right
  rw [← res] at e
  have g := le_inf ((ru.sat_le_sat rh).mpr uh) e
  rw [← inf_sup_assoc_of_le _ ((rx.sat_le_sat rh).mpr xh), inf_comm, ← r.sat_inf rh] at g
  exact g.trans (sup_le_sup (((r.inf rh).sat_le_sat rt).mpr
    ((inf_le_inf hb le_rfl).trans left)) le_rfl)

variable {R : Arith} {P : PrimePlaces R}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsCompactLie G]
  {L M : ℝ} {t : Tape P L} {v : Tape P M}
  {l : t.Label G} {k : v.Label G}
  {w u : ℝ} {H A B E X : Profile G}

local notation "S" => t.T w
local notation "C" => v.T u
local notation "SC" => Bundle.tensor C S
local notation "π" => Port.tape (L := L)
local notation "D" F:arg => Port.D π l w F C
private def stalled (k : v.Label G) (l : t.Label G) (u w : ℝ)
    (A E H X B : Profile G) :=
  (k.stall u E).tensor (l.stall w H) ≤
    (k.stall u A).tensor ⊤ ⊔ (⊤ : Sb (v.T u).obj).tensor (l.stall w (H+B)) ⊔
      (⊤ : Sb (v.T u).obj).tensor (l.stall w (H+X))

variable (g : l.Mechanic) (c : k.Mechanic)
include g c

private theorem stall_of_rect [Ambient R] [DegreeAPI] [KernelAPI] [RectangleTheory]
    {s : Sample P G} (hl : Setup l s) (full : t.Full) (hk : Setup k s)
    (ok : l.BraidOK w H X B) (ha : k.StageOK u A) (he : k.Regular E)
    {F : Profile G} (hf : k.Regular F)
    (left : FirstRect B F A) (right : SecondRect X F E) :
    stalled k l u w A E H X B := by
  have y := g.last ok
  have thick : (π).Thick l w (H+B+X) :=
    ⟨g.firm y.regular, y.broad, ⟨_, dist_self _, y.lsc⟩⟩
  have code : s.Code C (k.kernel u F) :=
    ⟨hk.good.sectionLaws.core_ker ha.w0 F, c.rational hf ha.w0⟩
  have j := hl.degreeLaws full
  have thickLaws := j.thick thick code
  have a : H+B ≤ H+B+X := le_self_add
  have x : H+X ≤ H+B+X := add_le_add_left le_self_add _
  have rX := g.ri (g.pre ok)
  have rH := g.ri ok.start
  have rB := g.ri (g.pre ok.sw)
  have rA := c.ri ha
  have rE := c.rational he ha.w0
  have sd (Y) : D Y = (⊤ : (C).Cut).tensor (l.kernel w Y) := (Sb.top_tensor ..).symm
  have sx : (SC).sat (D (H+X)) =
      (⊤ : Sb (C).obj).tensor ((S).sat (l.kernel w (H+X))) := by
    rw [sd, (C).rational_top.sat_tensor rX, Bundle.sat_top]
  unfold stalled stall
  rw [← rE.sat_tensor rH, ← rA.sat_cross rB, ← sx]
  refine two (H := D H) (JB := jet l s π w (H+B) C (k.kernel u F))
    thickLaws.rational (thickLaws.rational_sub x rX) ?_ ?_
    (rA.cross rB) (rE.tensor rH) ?_ ?_ ?_
    (thickLaws.restrict x le_rfl rX (g.ri y)) ?_ ?_
  · rw [sd]; exact (C).rational_top.tensor rX
  · rw [sd]; exact (C).rational_top.tensor rH
  · exact (tLeft _).sub_mono (j.packet.anti thick.fits.valid le_self_add)
  · rw [sd]; exact Sb.tensor_mono le_top le_rfl
  · rw [← (j.lift thick.fits).restrict code.core a]
    exact le_sup_left
  · rw [Sb.tensor_top, Sb.top_tensor]
    exact RectangleTheory.first hl hk (thick.fits.mono a) ha.w0 left
  · rw [Sb.tensor_eq_inf]
    exact RectangleTheory.second hl hk (thick.fits.mono x) ha.w0 right
def markReplica (k : v.Label G) (u : ℝ) (A E : Profile G) : Replica R :=
  ⟨k.slots.slot u A, k.mark u A E⟩

def braidReplica (l : t.Label G) (w : ℝ) (H X B : Profile G) : Replica R :=
  ⟨l.slots.grade w H (H+X), (l.slots.braid w H X B).range⟩

private theorem projectStall
    (ok : l.BraidOK w H X B) (ha : k.StageOK u A)
    (st : stalled k l u w A E H X B) :
    (k.markReplica u A E).Below (l.braidReplica w H X B) := by
  have p := Mor.push_mono (k.eval u A ⊗ₐ l.eval w (H+X)) st
  rw [Mor.push_sup, Mor.push_sup] at p
  simp only [Sb.push_tensor] at p
  rw [g.push ok.start (g.pre ok) le_self_add, ← g.image ok,
    Mor.push_top, Mor.push_top, (c.epic ha).range, ← g.ker (g.pre ok),
    ← c.ker ha, Mor.push_ker, Mor.push_ker, Sb.tensor_bot, Sb.bot_tensor,
    sup_bot_eq, bot_sup_eq] at p
  change (tRight (l.slots.grade w H (H+X)).obj).sub (k.mark u A E) ≤
    (tLeft (k.slots.slot u A).obj).sub (l.slots.braid w H X B).range
  rw [← Sb.tensor_top, ← Sb.top_tensor]
  apply (monic_tensor ((Mor.IsIso.aid (k.slots.slot u A).obj).monic)
    (l.slots.inc_monic w H (H+X))).push_le_push.mp
  rw [Sb.push_tensor, Sb.push_tensor, Mor.aid_push, Mor.aid_push, Mor.push_top]
  exact p
open Profile

/-- Paper2 O8:transpose at arbitrary regular lsc inputs. -/
def Transposes (l : t.Label G) (k : v.Label G) :=
  ∀ {w u H X B A E}, l.BraidOK w H X B →
    k.StageOK u A → k.RegularLsc E → E.Covers (grow A.shadow (upper B X)) →
    (k.markReplica u A E).Below (l.braidReplica w H X B)

theorem Mechanic.transpose
    [Ambient R] [DegreeAPI] [KernelAPI] [RectangleTheory]
    {s : Sample P G} (hl : Setup l s) (full : t.Full) (hk : Setup k s) :
    l.Transposes k := by
  intro w u H X B A E ok ha he h
  rw [upper, ← grow_assoc] at h
  let T := grow A.shadow B.adjoint.shadow
  have ht : IsRoof T := A.isRoof_shadow.grow B.adjoint.isRoof_shadow
  obtain ⟨d,cont,cov,shr⟩ := ht.shrinksTo
  obtain ⟨n,hn⟩ := ((shr.grow (.const _ _) ht.compact X.isRoof_shadow.compact).covers
    he.lsc h).exists
  obtain ⟨ε,hε,hδ⟩ : ∃ ε > 0, ∀ p ∈ T, p.2 < d n p.1 - ε := by
    rcases T.eq_empty_or_nonempty with hz|hz
    · exact ⟨1,one_pos,by rw [hz]; exact fun _ hx => hx.elim⟩
    obtain ⟨x,hx,m⟩ := ht.compact.exists_isMinOn hz
      (((cont n).comp continuous_fst).sub continuous_snd).continuousOn
    obtain ⟨ε,e,e'⟩ := exists_between (sub_pos.mpr (cov n x hx))
    exact ⟨ε,e, fun p hp => lt_sub_comm.mp (e'.trans_le (m hp))⟩
  obtain ⟨F,r,le,lower⟩ := (hk.separation.pleat hk.tape hk.label).approx (cont n) hε
  refine projectStall g c ok ha (stall_of_rect g c hl full hk ok ha he.regular r.1
    (.of_cover fun p hp => (hδ p hp).trans_le (lower p.1)) (.of_cover ?_))
  exact fun p hp => hn _ (grow_mono (shadow_mono le) (by exact fun _ h => h) hp)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label
