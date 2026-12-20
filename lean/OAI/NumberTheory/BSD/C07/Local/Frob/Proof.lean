module
import OAI.NumberTheory.BSD.C06.Lex.WidthGrid
import OAI.NumberTheory.BSD.C07.Horiz.Point.Regular
import OAI.NumberTheory.BSD.C07.Local.Frob.Trace
import OAI.NumberTheory.BSD.C07.Local.Frob.Wall
import OAI.NumberTheory.BSD.Central.Point.Basic
public import OAI.NumberTheory.BSD.AG.Curve.Degree
public import OAI.NumberTheory.BSD.AG.Curve.Monomial
public import OAI.NumberTheory.BSD.AG.Curve.Point
public import OAI.NumberTheory.BSD.AG.Deck.API
public import OAI.NumberTheory.BSD.AG.End.Frob
public import OAI.NumberTheory.BSD.AG.Marks.API
public import OAI.NumberTheory.BSD.AG.Marks.Bridge
public import OAI.NumberTheory.BSD.AG.Metric.PointAPI
public import OAI.NumberTheory.BSD.AG.Pos.Diag
public import OAI.NumberTheory.BSD.C03.Coord.Local
public import OAI.NumberTheory.BSD.C06.Lex.Site
public import OAI.NumberTheory.BSD.C06.Poly.EulerAPI
public import OAI.NumberTheory.BSD.C07.Horiz.Packets.Spec
public import OAI.NumberTheory.BSD.C07.Horiz.Point.API
public import OAI.NumberTheory.BSD.C07.Horiz.Wall
public import OAI.NumberTheory.BSD.C07.Local.Frob.API
public import OAI.NumberTheory.BSD.C07.Pair.Plus.VoiceBuild

/-!
# Frobenius two-marker module: proof assembly
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.C07.Frob

open Horiz ShaFiniteness Stage Obj
open RankCircuits.EC (Geo)

variable {S : ArithSys} {E : Geo} {P : S.A.Point} {p : Nat.Primes} {e : Pad p}


private def Correct (S : ArithSys) (E : Geo) (P : S.A.Point) : Prop :=
  ∀ {a b : ℚ}, a ≤ b → ∀ g,
    (P.rhom _ _ (Zshorten S.coord E (tag 0) a b g)).range =
      siteK S E P b g ((b : ℝ)-a)

open HeckeWeil.AR

private lemma germ [TorsAPI] [PktAPI] (h : Correct S E P)
    {g : Dyad} {z : Patch E (RingAt e)} (hz : Wall g z) :
    Germ S P g (pmarkPeriod g) z where
  weight := hz.wt
  anti v hv _ _ le := P.spec_mono _ <|
    pkt_mono _ hv (g.horiz_algebraic E) le
  length v hv t := by
    rw [siteK,P.len_spec]
    have hl := pkt_len S.coord hv (g.horiz_algebraic E) t
    have hv' := (Rat.cast_pos (K:=ℝ)).mpr hv
    have hZ : (Z S.coord v).fiber.vol = v :=
      (P.vol_obj _).symm.trans ((vol_horizontal S P v).trans (max_eq_left hv'.le))
    rw [DCut.len_def,hZ] at hl
    have he : min (v:ℝ) (max t 0) = max (min t v) 0 := by
      rcases le_total t 0 with ht|ht
      · rw [max_eq_right ht, max_eq_right (min_le_of_left_le ht), min_eq_right hv'.le]
      · rw [max_eq_left ht, max_eq_left (le_min ht hv'.le), min_comm]
    rw [he, ← hl, sub_sub_cancel]
  cut {r u v} hr hu hv := by
    have he := (eq_sub_iff_add_eq).mpr hv
    have nn : 0 ≤ (pmarkPeriod g : ℚ)*r := by positivity
    refine ⟨0, _, _, ok_tors E (tag 0).agRow (dyad_order g) nn, hz.form 0 hr.le, ?_⟩
    rw [show (pmarkPeriod g : ℝ)*(r:ℝ) = (v:ℝ)-u by exact_mod_cast he,
      he]
    exact (h (sub_nonneg.mp (he ▸ nn)) g).symm

variable [DeckAPI] [PMarkAPI] [AG.stage.GradeAPI] [AG.Curve.CubeAPI]
  [AG.Curve.ThetaAPI] [AG.EncodeAPI] [AG.Curve.CoordAPI] [AG.Curve.PtAPI]
  [AG.Curve.MonomialAPI] [TorsAPI] [PktAPI]

private lemma matchPacket (F : Frame S E P e) (h : Correct S E P) :
    PacketMatch F := by
  intro v v' hv ev g d
  obtain ⟨z,hz⟩ := wall_exists F.good e (dyadFrob E e g)
  obtain ⟨z',hz'⟩ := wall_exists F.good e g
  have hz1 := germ h hz
  rw [periodFrob] at hz1
  exact F.cut hz1 (germ h hz') (pmarkPeriod_pos (dyad_order g)) (hz.red hz') hv ev d

variable [MarkAPI] [MarkRR] [AG.ToSAPI] [OKAPI] [UnaryAPI] [AG.Curve.PointAPI]
  [EP.EulerAPI] [AG.Curve.FrobLineAPI] [AG.Curve.RRAPI]
  [VoiceBuildAPI] [AC.Coord.LocalAPI] [AG.UnaryBasisAPI]
  [AG.stage.PDDAPI] [LexSiteAPI]

private theorem existsTwin
    (hp : E.Good p) (hs : Supported S P e)
    (hc : Correct S E P) (hv : ChanOK S E P)
    {x y} (hne : tag x ≠ tag y) :
    Nonempty (Twin S E P e (tag x) (tag y)) := by
  have hl : LexStable :=
    ⟨fun Z _ _ _ hu hv hw _ _ => Z.act_mul hu hv hw, fun _ _ _ _ h => h.add_pd⟩
  obtain ⟨F⟩ := frame_exists hp hs
  exact (Built.of_valid (F.valid hv x y) hne).hasTwin hl (matchPacket F hc)

variable [PointVoice] [ZshortAPI]

theorem twinAPI : TwinAPI where
  twin_exists S {E} P hP {_} hp {_} hs {x y} hx hy hxd hyd hne := by
    have hc : Correct S E P := fun h g =>
      P_dker_Zshorten (z:=tag 0) S E P rfl hP h g
    have hv : ChanOK S E P := fun x =>
      ZVoice_valid (z:=tag x) S E P rfl
    rw [show x = tag x.tag from Axis.ext hx hxd rfl,
      show y = tag y.tag from Axis.ext hy hyd rfl] at hne ⊢
    exact existsTwin hp hs hc hv hne

end OAI.NumberTheory.BSD.C07.Frob
