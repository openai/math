module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Camp.Vat.Post
import OAI.NumberTheory.Langlands.FundamentalCurve.PointBasic
import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.NumberTheory.Langlands.FundamentalCurve.HStage.StageClear
import OAI.NumberTheory.Langlands.TensorIsomorphisms

/-!
# The specialized jet pigment
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith
open scoped Ac

section

variable {R : Arith}

theorem PointFunctor.monic_of_sat (p : PointFunctor R) {X Y : R.C} [IsBundle X] [IsBundle Y]
    {f : Mor X Y} (hf : f.SatMono) : (p.F.map f).Monic := by
  have := hf.bundle
  exact (p.short ⟨hf.monic,f.exact_range,f.range.proj_epic⟩).monic

variable [R.NeutralTensor] {W : WireClass R} (S : HStage R W)

/-- Wire simulation under specialization. -/
abbrev HStage.film (x : Point S.H) := S.wires.seq x.rep.F

theorem HStage.film_exact (x : Point S.H) : (S.film x).toAF.Exact := by
  have inst X : IsBundle (S.wires X) := (S.F.bundle X).isBundle
  intro _ _ _ _ _ h
  exact x.rep.short (S.exact_wires h)

theorem HStage.film_size (x : Point S.H) (X) :
    len x.rep.D (S.film x X) = len W.N X :=
  (x.rep.rank_bundle (S.F.bundle X).obj).trans
    (((S.F.bundle X).rank_eq_rk).symm.trans (S.wire_rank X))

end

end OAI.NumberTheory.Langlands.FundamentalCurve

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Camp.Vat

open ArithmeticIntersections Arith WireClass
open scoped Ac

variable {R : Arith} [Ambient R] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] [CompactSpace G]
    {W : WireClass R} {U : R.wires.Sub} {l : t.Label G} {s : Sample P G}
    {w : ℝ} {b : Profile G} (v : Vat W U l s w b)
    {a c : W.book U}

local notation "Q" => W.quill U
local notation "S" => W.deck U

variable (x : W.space U)

abbrev drip := v.jet.c.seq x.rep.F.toAF

theorem drip_monic {X Y : (S).H.C} [IsBundle X] [IsBundle Y]
    {f : Mor X Y} (hf : f.SatMono) : ((v.drip x).map f).Monic :=
  x.rep.monic_of_sat (v.jet.sat_arrow hf)

theorem drip_rightExact : (v.drip x).RightExact :=
  v.jet.exactC.rightExact.seq x.rep.rightExact

theorem drip_bundle (X : (S).H.C) [IsBundle X] :
    len x.rep.D (v.drip x X) = t.mult * b.mass * (S).H.rk X := by
  rw [show v.drip x X = x.rep.F (v.jet.c X) from rfl, x.rep.rank_bundle,
    jet, v.ready.rk, Profile.mass_zero, sub_zero]

def blot : (Q).Pigment ((S).film x) where
  B := x.rep.F v.cell.obj
  L := (Q).U.seq (v.drip x)
  e a := x.rep.F.map (v.dip a) ≫ₐ (x.rep.F.mul _ _).inv
  mono a := by exact (x.rep.monic_of_sat (v.dip_sat a)).seq (x.rep.F.mul ..).inv_monic
  nat {a b} f := by
    change x.rep.F.map (v.jet.c.map ((Q).U.map f)) ≫ₐ
      x.rep.F.map (v.dip b) ≫ₐ (x.rep.F.mul _ _).inv = _
    erw [← Mor.seq_assoc, ← AF.map_seq, dip_nat, AF.map_seq, Mor.seq_assoc, x.rep.F.mul_inv_nat,
      AF.map_aid, Mor.seq_assoc]
    rfl

theorem blot_size (a : W.book U) :
    len x.rep.D ((v.blot x).L a) = t.mult * b.mass * (S).H.rk ((Q).U a) :=
  v.drip_bundle x ((Q).U a)

theorem blot_e (a : W.book U) : (v.blot x).e a =
    x.rep.F.map (v.dip a) ≫ₐ (x.rep.F.mul _ _).inv := rfl

def fill : Quill.Stroke v.ink (v.blot x) where
  give a := x.rep.F.map (v.send a)
  tint := x.rep.F.map v.postage
  stamp a := by
    erw [blot_e, ← Mor.seq_assoc, ← AF.map_seq, send_dip, submit, label, AF.map_seq,
      AF.map_seq, Mor.seq_assoc, x.rep.F.mul_inv_nat, AF.map_aid, Mor.seq_assoc]
    erw [← Mor.seq_assoc (x.rep.F.map (IsoA.inv _))]
    rfl

theorem fill_epic (a : W.book U) {k : ℝ}
    (hk : Jet.SlopeLower (W.sheet U a) (W.printCut U a) k) (km : l.portage b k < w) :
    ((v.fill x).give a).Epic :=
  x.rep.rightExact.map_epic (v.send_epic a hk km)

end OAI.NumberTheory.Langlands.FundamentalCurve.Camp.Vat
