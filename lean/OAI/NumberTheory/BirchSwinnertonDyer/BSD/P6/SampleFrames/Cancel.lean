module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleFrames.PanelValue
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.EchoChamber.External
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Session
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Marks
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.EchoChamber.Rings
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CoeffGeo
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.ViaAV
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.GeoMap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Peer
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleFrames.Twist


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.SampleFrames

open Common P4 SampleSeed _root_.CategoryTheory CategoryTheory
open EchoChamber

local notation "Qbar" => AlgebraicClosure ℚ
local notation "bb" => algebraMap ℚ Qbar

private def vacuous (A : AV ℚ) [A.BlochSetup] (h : A.rank = 0) : A.G ≅ A.toGS :=
  GS.isoOfBijective A.projG (fun _ => by
    have : IsEmpty (Fin A.rank) := h ▸ inferInstanceAs (IsEmpty (Fin 0))
    exact ⟨fun _ _ e => FrameGrid.BlochPt.ext e (funext (fun i => isEmptyElim i)),
      fun x => ⟨⟨x, fun i => isEmptyElim i, fun i => isEmptyElim i, fun i => isEmptyElim i⟩, rfl⟩⟩)

private def compat {C : Context} (P : Pool C)
    {X Y : GS ℚ} [X.IsSplitSemiAV] [Y.IsSplitSemiAV] (i : X.bc bb ≅ Y.bc bb) :
    P.J X.primary ≅ P.J Y.primary where
  hom := P.jmap _ _ i.hom.geoCof
  inv := P.jmap _ _ i.inv.geoCof
  hom_inv_id := by
    rw [← P.jmap_comp, ← GS.NatHom.comp_geoCof, Iso.hom_inv_id, GS.NatHom.id_geoCof]
    exact P.jmap_id _
  inv_hom_id := by
    rw [← P.jmap_comp, ← GS.NatHom.comp_geoCof, Iso.inv_hom_id, GS.NatHom.id_geoCof]
    exact P.jmap_id _

public theorem tether [HighOn] (B : Basin) (E : EC ℚ) (hE : E.HasPeer) :
    Tether B.R.W B.R.W (B.R.W.evalA.obj (B.pool.J ((ell E).primary 0))) := by
  obtain ⟨T, ⟨i⟩, r⟩ := hE
  let j := ((GS.baseChange bb).mapIso (vacuous T.toAV r)) ≪≫ i.symm
  have hcard : Fintype.card T.MarkIdx = 1 := by
    simp [AV.MarkIdx, T.dim_eq_one, r]
  obtain ⟨_⟩ := Fintype.card_eq_one_iff_nonempty_unique.mp hcard
  exact (Graph.av_tether B T.toAV).rawIso (compat _ j)

end BSD.P6.SampleFrames

namespace BSD.P6.SampleFrames

open P4 Lambda EchoChamber SampleSeed Common Log

variable {C : Context} (P : Pool C)

public theorem off {X : Raw C.R.A}
    (a : Canvas X Unit P.supp) (h : Tether C.R.W C.R.W (C.R.W.evalA.obj X)) :
    ∃ Q : Pool C, ∃ d : Disjoint P.supp Q.supp,
      ∀ {Y} (b : Canvas Y Unit Q.supp),
        (a.tensor b d).key = a.frame.key + b.frame.key := by
  obtain ⟨s, cs, law⟩ := external X h
  obtain ⟨Q, d⟩ := Pool.exists_disjoint C (P.countable_supp.union cs)
  rw [Set.disjoint_union_right] at d
  let : Unique (Unit × Unit) := ⟨⟨((),())⟩, fun _ => rfl⟩
  refine ⟨Q, d.1.symm, fun b =>
    law (e := .refl _) ?_ a.supp b.supp b.mild d.1.symm d.2.symm⟩
  exact ⟨fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩

variable [HighOn]

/-- Key formula from the two uses of the external factor. Already
enough for elliptic comparison. -/
public theorem cancel (B : Basin) (E : EC ℚ) (n : ℕ) (hE : E.HasPeer) :
    (panel B.pool (ell E) (n+1)).frame.key =
      (panel B.pool tate (n+1)).frame.key + (panel B.pool tate n).frame.key := by
  obtain ⟨Q, d, law⟩ := off B.pool (face _ E) (tether B E hE)
  obtain ⟨X, F, h, k⟩ := polar _ _ d E n
  rw [panel_eq _ Q, panel_eq B.pool Q, panel_eq B.pool Q, h, ← k, law, law, ← add_assoc]
  rw [add_comm F.frame.key]

public theorem same (B : Basin) (E F : EC ℚ) {n : ℕ} (h : 0 < n)
    (hE : E.HasPeer) (hF : F.HasPeer) :
    (panel B.pool (ell E) n).frame.val = (panel B.pool (ell F) n).frame.val := by
  obtain (_|n) := n
  · cases h
  rw [Frame.val_eq_reduce, Frame.val_eq_reduce, cancel _ _ _ hE, cancel _ _ _ hF]

end BSD.P6.SampleFrames

end OAI.NumberTheory.BirchSwinnertonDyer
