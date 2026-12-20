module
public import OAI.NumberTheory.BSD.RADCOM.C04.Join.Construction
public import OAI.NumberTheory.BSD.RADCOM.C04.Join.PairSupply
public import OAI.NumberTheory.BSD.RADCOM.C04.Lift.Receive
public import OAI.NumberTheory.BSD.RADCOM.C04.FA.Assembly
public import OAI.NumberTheory.BSD.RADCOM.C04.Recovery.Theorem
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Transport
public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.Theory
public import OAI.NumberTheory.BSD.RADCOM.Hub.Sat.ReturnTheory
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.CoordTheory
public import OAI.NumberTheory.BSD.RADCOM.C02.SepKeep
public import OAI.NumberTheory.BSD.RADCOM.C02.Book.Keep
import OAI.NumberTheory.BSD.RADCOM.C04.Packet.API
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Map
import OAI.NumberTheory.BSD.RADCOM.C03.Strong.Scaled

namespace OAI.NumberTheory.BSD.RADCOM.C04
open Join FA Lift OAI.NumberTheory.HeckeWeil AR Coh Filter

private lemma readyBay [RecognitionAPI.{1}] {p : Triple} {E : Curve} {t : Tariff E}
    {ι : Type} {U : Ultrafilter ι} {e : ι → Engine} {Λ : ι → ℝ} {W : Coh} [W.Coords]
    (h : Sourced p E t U e Λ)
    (r : ∀ A : ∀ i, (e i).stage.F,
      Receives W U (fun i => (e i).stage.arch (A i)) Λ) :
    ∃ B : Bay, B.Incoming p t ∧ B.Receives W := by
  obtain ⟨A, C,ε, hC, hε, height, L, R, _, _, a,δ, D, Z, d, pair, _, valid, got, hd, tr⟩ := h
  exact ⟨{ L := R, cost := _, good := tr.good, δ := _ },
    ⟨L, _, a, δ, pair, tr.cost, tr.sectors, D, Z, valid, got⟩,
    (r A).receiver C hC ε hε height d hd⟩

public theorem construction
    [Curve.PacketFields] [RecognitionAPI.{1}] [PairSupply]
    [Receive] [Assembly] [Recovery.Theorem]
    [SatTheory] [ReturnTheory.{0}] [CoordTheory] [RestrictionTheory]
    [PacketRF.Transport] [BookData.Keep] [Sep.Keep] :
    Construction where
  simultaneous s ne := by
    have hp : ∀ᶠ p in cofinite, ∀ E ∈ s, E.PGood p :=
      (eventually_all_finite s.finite_toSet).mpr (fun E _ => E.eventually_pgood)
    let P : GoodSet := ⟨{p | ∀ E ∈ s, E.PGood p}, hp⟩
    obtain ⟨D₀, t, valid, supply⟩ := PairSupply.supply
    obtain ⟨W, w, ready, r, hamper⟩ := Assembly.assemble (ι := ↥s) (↑·)
      (fun i => t i) (fun i => valid i) P (fun i p h => h i i.property) D₀ (by
        intro p
        obtain ⟨ι, U, _, e,Λ, ok, hK, hΛ, all⟩ := supply s ne p
        obtain ⟨X, x, hx, rec⟩ := Receive.receive U D₀ _ hK (fun i => (e i).stage)
          (fun i => (ok i).refined) (fun i => (ok i).productive) (fun i => (ok i).book)
          Λ (hΛ.mono fun i hi => zero_lt_one.trans_le hi)
        exact ⟨X, x, hx, fun i => readyBay (all i i.property) rec⟩)
    have := ready.dense
    have := ready.trimmed
    have := ready.scaled
    obtain ⟨V, v, vd, vt, m, F⟩ := SatTheory.exists_sat W
    obtain ⟨F⟩ := F
    have tc := Monster.torComplete V
    have sc := F.scaled
    obtain ⟨d, hd⟩ := CoordTheory.push_coords F
    let := d.coords
    have : F.Coords := hd
    let := W.C.restrictLinear ℚ KB
    let := V.C.restrictLinear ℚ KB
    refine ⟨P, V, d.coords, vd, vt, tc, sc, m, inferInstance, BookData.Keep.strong F ready.bookable,
      ⟨D₀, Sep.Keep.strong F ready.sep⟩, fun E hE => ?_⟩
    obtain ⟨H, h⟩ := hamper ⟨E, hE⟩
    obtain ⟨q, e, K, hK, f⟩ := Recovery.Theorem.recover h
    refine ⟨fun p hp => (hp E hE).1, K, q.map F, hK, fun a => ⟨(f a).map F, ?_⟩⟩
    change ((q.toWallRep.shift (-HMat.diagId a)).map (F.rf P)).Triangle a
    rw [e]
    exact (h a).triangle.map _

end OAI.NumberTheory.BSD.RADCOM.C04
