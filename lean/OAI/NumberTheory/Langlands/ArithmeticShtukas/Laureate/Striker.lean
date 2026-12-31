module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Crown.Tolls.Toll
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Tavern
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Enamel

/-!
# Calibration of unit
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG
attribute [local irreducible] DGCat.Obj.post DGCat.instCategoryObj
set_option backward.isDefEq.lazyProjDelta false

open LatticeModifications Supply Galley Hall

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I J : Type} {U : UFrame I} {V : UFrame J}
  [Serre.Available.{0}] {x : Brine K S U} {y : Brine K S V} {z : Galley.Bow x} {w : Galley.Bow y}
  {F : Face} {L : Layout S}
variable {r : Derby z w F L}
variable {g : SSP.Gate x.W y.W} {base : J → I} {core : S.Region} {Λ : Type}
  (p : SSP.Prize Λ g base core)
variable [Db.Law] {σ : Type} [Fintype σ] {d : σ → ℕ}

variable [Probe.PricingAPI]
variable {p} {b : U.Branch V} {H : Flight z w b g}
open Arch SSP DG.Brand
open scoped Ac


section
omit [Serre.Available] [Db.Law] [Probe.PricingAPI]
variable {A B : Ac.{0}} [Tensor A] [Tensor B] (q : Case A B S)

lemma peel (f : Shelf q.w) :
    (Gate.pull q.w q.wire).send (q.atUnit f) = f := by
  change q.w.F.map q.wire.unit.hom ≫ₐ
    (q.w.F.map q.wire.unit.inv ≫ₐ f ≫ₐ q.w.F.map q.wire.unit.hom) ≫ₐ
      q.w.F.map q.wire.unit.inv = _
  rw [Mor.seq_assoc, Mor.seq_assoc, ← q.w.F.map_seq, q.wire.unit.hom_inv, AF.map_aid,
    Mor.seq_aid, ← Mor.seq_assoc, ← q.w.F.map_seq, q.wire.unit.hom_inv, AF.map_aid, Mor.aid_seq]

lemma husk (f : Shelf q.stock) :
    q.atUnit ((Gate.pull q.w q.wire).send f) = f := by
  change q.w.F.map q.wire.unit.inv ≫ₐ
    (q.w.F.map q.wire.unit.hom ≫ₐ f ≫ₐ q.w.F.map q.wire.unit.inv) ≫ₐ
      q.w.F.map q.wire.unit.hom = _
  erw [Mor.seq_assoc, Mor.seq_assoc, ← q.w.F.map_seq, q.wire.unit.inv_hom, AF.map_aid,
    Mor.seq_aid, ← Mor.seq_assoc, ← q.w.F.map_seq, q.wire.unit.inv_hom, AF.map_aid, Mor.aid_seq]

end


variable (p)

abbrev spiceCase : Case x.Spool x.H (warehouse p) := ⟨x.t,p.Z⟩

abbrev spice (f : Shelf p.Z) : Shelf (rainbow p) := (spiceCase p).atUnit f

omit [Db.Law] [Probe.PricingAPI] in
lemma beach_spice (f : Shelf p.Z) (i) :
    beach p i (Cover.unit g) (Cover.unit g) (spice p f) =
      coil y (p.gate.send ((p.perm i).map f)) := by
  refine (husk (spoolCase y) _).symm.trans (congrArg (spoolCase y).atUnit ?_)
  refine (Ferry.haul_unit (port p i) (spice p f)).trans ?_
  refine ((Gate.pull p.Z x.t).seq_send (kaleido p i) (spice p f)).trans ?_
  exact congrArg (kaleido p i).send (peel (spiceCase p) f)


variable {p} (c : Crown p r d)
  (W : Wake H r.a r.o r.η)

@[instance_reducible] def clasp (a : c.cup.Clear) (i) :
    c.cup.j.h ⋙ (c.cup.u i).h ≅ r.η.h ⋙ c.cup.d.h :=
  NatIso.ofComponents (fun X => ((a.fits i).vertex X).iso) (by
    intro X Y f
    have e := vertex_natural (a.fits i) f
    rw [DGCat.Obj.comp_h_map,DGCat.Obj.comp_h_map,
        ← ((a.fits i).vertex X).sig_iso, ← ((a.fits i).vertex Y).sig_iso, across] at e
    exact e)


variable [S.Pulls] [U.CI] [V.CI] [InkLaw] [PIT.Rollout.Tools] [PrismLaw] [WakeLaw]

omit [Fintype σ] in
theorem tolls {m} (hm : Snug L m)
    {v : Enamel p c.cup} (glo : v.Gleams (lakes p r.a W m)) :
    c.Tolls W hm := by
  have := W.iso ∅ (Cover.unit g)
  refine ⟨(@asIso _ _ _ _ (W.start ∅ (Cover.unit g)) this),rfl,clasp c glo.clear,?_⟩
  intro f
  refine ⟨v.act ∅ (spice p f),?_⟩
  intro i
  dsimp only
  erw [← across, sig_trans]
  erw [show sig ((clasp c glo.clear i).app (bell r.a)) = _ from
    ((glo.clear.fits i).vertex (bell r.a)).sig_iso, sig_map]
  refine ((glo.nods i).across ∅ (spice p f)).trans (Across.push ?_ _)
  have h := beaches p W i ∅ hm (spice p f) (Cover.unit g) (Cover.unit g)
  unfold Seas surf at h
  rw [beach_spice,trail_eq] at h
  rw [chime, W.right.realized, Parcel.arr_pack]
  exact h

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
