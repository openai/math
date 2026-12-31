module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Source
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool.Cup.Taste
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Bleed
public import OAI.NumberTheory.Langlands.FundamentalCurve.Restored
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactHave
import OAI.NumberTheory.Langlands.PlacePt.PivotMass
import OAI.NumberTheory.Langlands.SectorAPI
import OAI.NumberTheory.Langlands.Profile.Translate

/-! Exact crossing via erosion at the contact atom. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool.Cup

open ArithmeticIntersections Arith FundamentalCurve Tower

variable [HaveContact] [HaveRestoration]
variable {B : Base} [B.Valid] {T : Tower B} [T.Valid]


private theorem taste (q : LieQuotient T.K) (p : Nat.Primes) (e : B.P.Eval p)
    (hp : p ∈ (T.motion q).retained) :
    (Level.lie q).contact ((Level.lie q).compactPt (some p) e)
      {((T.motion q).alpha p e)⁻¹} = ENNReal.ofReal (deltaPrime p) := by
  erw [Level.contact_eq_contactOn, PrimeMotion.alpha, T.motion_h_eq q hp]
  have hg := (T.mem_restored q p).mp (T.motion_retained_subset q hp)
  have h := PlacePt.atom_displacement_inv hg (T.rational_primePt p e)
  simpa using! h


variable [RankQuotients.{0}] [EvalRank] [ChamberGrade] [HaveCanSpec]
variable [B.R.GroupingKit]

theorem flows (A : T.Atlas) [A.Valid] (q : LieQuotient T.K) (c : Cup q.G) (E : GField) :
    c.Flows (T.motion q) (A.proj (.lie q)).source E := by
  intro w hw f sip b a i solid
  have ha : (f.right a).mass ≤ w := by simpa using sip.fit
  have hb : (c.poured.right b).mass ≤ w := by simpa using hw
  have hl := A.proj_isTape (.lie q)
  have hs : (posts B i).SectorOf (B.P.place i.1) := B.subsector_prime i.2.property
  apply hs.bleed
  intro e he
  let L : T.Level := .lie q
  obtain ⟨U,hU,hfee⟩ := sip.erode (solid.2 e he) (L.contact (L.compactPt (some i.1) e))
  rw [taste q i.1 e solid.1, ← ENNReal.ofReal_mul (mul_pos a.scale_pos c.pos).le] at hfee
  have pos := (c.due_pos a i).le
  rw [show width 0 (c.due a i) = c.due a i by simp [width,pos]]
  have dim := hl.rankedPackets.codim w (c.mass_pos.le.trans hw) (f.right a)
  rw [min_eq_right ha] at dim
  exact ((L.overlapLaw hl (some i.1) e).erode hU ha hb pos hfee.ge).trans
    (congrArg (_ * ·) dim.symm)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool.Cup
