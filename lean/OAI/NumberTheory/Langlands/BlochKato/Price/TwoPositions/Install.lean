module

public import OAI.NumberTheory.Langlands.BlochKato.Price.TwoPositions.Studio.Station
import OAI.NumberTheory.Langlands.BlochKato.Price.Rack
import OAI.NumberTheory.Langlands.BlochKato.Price.Post
import OAI.NumberTheory.Langlands.EquivBasic

/-! # Localization and the thermal room -/

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price.TwoPositions

open scoped Ac

section
variable {O I : Type} [CommRing O] {i j : I}
variable {D : Site O} {u : D.Frame}

namespace Studio.Plan
variable (p : Plan u i j) (v : p.base.Valid) (t : D.Rate)

/-- Full tagged sum in the pre-room has price given by addition of ranks. -/
public lemma full [DecidableEq I] (x y : D.R) :
    t.val ((p.pre v).pair {i, j} x y) = t.val x + t.val y := by
  obtain ⟨X, f, g, rfl, rfl⟩ := Corner.double u x y
  have mono (a b z) :
      (t.val ((p.pre v).gate (input i j) (output i j) a b z) : ℝ) ≤ t.val z :=
    NNReal.coe_le_coe.mpr
      (((p.atSite (input i j)).price t a _).trans ((p.atSite _).price t b z))
  have h := (p.scene v).block_price (fun z => t.val z) mono f g
  exact (NNReal.eq h).symm.trans ((t.rank u).block f g)

end Studio.Plan
end

variable {k I : Type} [NormedField k] [IsUltrametricDist k] {i j : I} {w : ℝ}

namespace Studio.Plan
variable {D : Site (o k)} {u : D.Frame}

/-- Ground the regular bimodule. -/
public theorem realize
    (p : Plan u i j) (v : p.base.Valid) (t : D.Rate)
    (q : Charge (p.pre v)) (eq : ∀ x, q.h x = t.val x)
    (hw : 0 < w) (pay : (t.rank u).Pays w) :
    Nonempty (ThermalRoom (t.rank u) i j w) := by
  have scale (a : o k) (x : (p.pre v).V) :
      q.h (a • x) = ‖(a : k)‖ ^ w⁻¹ * q.h x := by
    rw [eq, eq]
    change (t.val (a • (show D.R from x)) : ℝ) = _
    rw [t.scale u, NNReal.coe_mul, ← pay]
    rfl
  obtain ⟨g⟩ := q.ground hw scale
  exact ⟨{
    R := g.room
    A := p.conf.A
    B := p.conf.B
    linear := p.conf.linear
    linearB := p.conf.linearB
    equiv := p.conf.equiv
    equivB := p.conf.equivB
    m := (p.scene v).toGround g
    price := fun _ _ f => by
      erw [PairMap.val_toGround, g.h, eq]
      rfl
    clears := fun X Y z hz => by
      obtain ⟨a, ha, x, hx⟩ := g.clear z
      change g.lift x = (a : k) • z at hx
      obtain ⟨f, hf⟩ := p.gate_stamp v X Y x
      refine ⟨a, ha, f, ?_⟩
      change g.lift (stamp f) = _
      rw [← hf, g.lift_gate, hx, map_smul]
      exact congrArg ((a:k) • ·) hz
    separates := fun f f' h => by
      obtain ⟨a, ha, e⟩ := g.separates h
      exact ⟨a, ha, stamp_inj e⟩
  }⟩

end Studio.Plan

lemma flip {C D : Ac} [Tensor C] [Tensor D]
    (F : TFun C D) (e : F.IsEquiv) : F.op.IsEquiv where
  full _ _ f := by
    obtain ⟨g, h⟩ := e.full f.unop
    exact ⟨g.op, h⟩
  faithful {_ _ f g} h := e.faithful (f := f.unop) (g := g.unop) h
  essSurj y := by
    obtain ⟨x, ⟨u⟩⟩ := e.essSurj y.unop
    exact ⟨x.op, ⟨u.symm.op⟩⟩

public theorem across
    {C D : Venue (o k)} {r : Rank C} {d : Rank D}
    (F : TFun C D) (l : VLinear F) (e : F.IsEquiv)
    (h : r.Keeps d F) (H : ThermalRoom d i j w) :
    Nonempty (ThermalRoom r i j w) :=
  ⟨{
    R := H.R
    A := F.seq H.A
    B := F.op.seq H.B
    linear := l.seq H.linear
    linearB := l.op.seq H.linearB
    equiv := e.seq H.equiv
    equivB := (flip F e).seq H.equivB
    m := H.m.before F
    price := fun _ _ f => by rw [PairMap.val_before, H.price, h]
    clears := fun X Y z hz => by
      obtain ⟨a, ha, g, hg⟩ := H.clears (F X) (F Y) z hz
      obtain ⟨f, rfl⟩ := e.full g
      exact ⟨a, ha, f, hg⟩
    separates := fun f g h => by
      obtain ⟨a, ha, u⟩ := H.separates (F.map f) (F.map g) h
      exact ⟨a, ha, e.faithful (by rw [l _ _, l _ _, u])⟩
  }⟩

end OAI.NumberTheory.Langlands.BlochKato.Price.TwoPositions
