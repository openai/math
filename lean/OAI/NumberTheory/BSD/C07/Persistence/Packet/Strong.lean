module

public import OAI.NumberTheory.BSD.C07.Persistence.Packet.Transfer
public import OAI.NumberTheory.BSD.C07.Persistence.Strong
import OAI.NumberTheory.BSD.C14.Dual.Sat
import OAI.NumberTheory.BSD.C03.Strong.Sat
import OAI.NumberTheory.BSD.C03.Place.Link

/-!
# Packet transfer/reflect along full links
-/

@[expose] public noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage Obj OrderDual OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.RankCircuits.EC
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen

namespace OAI.NumberTheory.BSD.PlaceEnv.Map

private theorem fee_degree {A A' : AC} {B : A.Bundle} {B' : A'.Bundle}
    {F : AC.Map A A'} {c : ℝ} (d : F.Degree c 0) (l : F.Link B B')
    {U : B.DCut} {u : B'.DCut} (r : l.fiber.relDCut U u) (h : B.DGood U) :
    B'.fee u = c * B.fee U := by
  unfold AC.Bundle.fee
  rw [← r.of_dual.eq, l.price_degree d h.good, l.mass_degree d, mul_sub]
  simp

variable [RFClosed]
  {S T : ArithSys} {E : Geo} {M : (S.goodEnv E).Map (T.goodEnv E)}
  {ι κ : Type} [Finite ι] [Finite κ]
  {X : PacketSys S E ι} {x : PacketSys T E ι}
  (l : M.DPLink X x)
  {L : MarkAlg} {inc : Herm κ ℚ →+ Herm ι ℚ}
  {μ : MarkerAct L inc X.W} {μ' : MarkerAct L inc x.W}
  {m : PktMode} {c b K : ℝ}

namespace DPLink

variable [SlotAPI]

@[implicit_reducible]
def toPLink : M.PLink X x where
  r A := M.rlink (l.d A) (X.pre A) (x.pre A)
  wall p A C _ _ := (l.wall p A C _).fiber
  pkt := l.pkt

theorem Mark.toPLink {l : M.DPLink X x} (hm : l.Mark μ μ') :
    l.toPLink.Mark μ μ' :=
  fun a A C _ _ => (hm a A C _).fiber

include l

omit [SlotAPI] in
theorem mass (hc : M.PacketCompat c) (A B w) :
    (x.slot A B w).mass = c * (X.slot A B w).mass := by
  simpa using ((l.d A).slot B w).mass_degree hc.degree

theorem gain (hc : M.PacketCompat c) (h : X.Base m b) :
    l.toPLink.Gain c m where
  mass := l.mass hc
  gain {A} _ B w _ _ v _ g d := by
    intro U u
    have e : (X.slot A B w).DGood U := (X.slot A B w).dgood_iInf (fun _ => h.good ..)
    exact ⟨((l.d A).slot B w).good e.good,
      (fee_degree hc.degree ((l.d A).slot B w) rfl e).le⟩

theorem base (hc : M.PacketCompat c) (h : X.Base m b) :
    x.Base m (c * b) :=
  l.toPLink.base hc h (l.gain hc h)

theorem valid (hc : M.PacketCompat c) (h : X.Valid m b K) :
    x.Valid m (c * b) K :=
  l.toPLink.valid hc h (l.gain hc h.toBase)

theorem markValid (hc : M.PacketCompat c) (hm : l.Mark μ μ') (h : X.MarkValid μ) :
    x.MarkValid μ' :=
  l.toPLink.markValid hc hm.toPLink h


theorem reflect_base_of_compat (hc : M.PacketCompat 1) (h : x.Base m b)
    (good : ∀ A B w v g d, (X.slot A B w).DGood (X.Y A B w v g d)) :
    X.Base m b := by
  have : M.F.G.Vol := ⟨fun U => by simpa using hc.scales.vol_obj U⟩
  have := hc.degree.faithful one_ne_zero
  exact l.toPLink.reflect_base hc h good

theorem reflect_markValid_of_compat (hc : M.PacketCompat 1)
    (hm : l.Mark μ μ') (h : x.MarkValid μ') :
    X.MarkValid μ := by
  have : M.F.G.Vol := ⟨fun U => by simpa using hc.scales.vol_obj U⟩
  exact l.toPLink.reflect_markValid hc hm.toPLink h

theorem reflect_valid_of_compat (hc : M.PacketCompat 1) (h : x.Valid m b K)
    (good : ∀ A B w v g d, (X.slot A B w).DGood (X.Y A B w v g d)) :
    X.Valid m b K := by
  have : M.F.G.Vol := ⟨fun U => by simpa using hc.scales.vol_obj U⟩
  refine {
    toBase := l.reflect_base_of_compat hc h.toBase good
    nonneg := h.nonneg
    degree A B w := ?_
    grid := ?_
    diagonal {A} hA v hv B w C hC := ?_ }
  · simpa only [l.mass hc, l.toPLink.rho hc, one_mul] using h.degree A B w
  · intro _ _ _ A v hv B n hn g hg
    have r := l.toPLink.rel_cell A B B.m v (fun i => (A.span ((v i).vec ℚ) : ℝ)) n g
    have e := fee_degree hc.degree ((l.d A).slot B B.m) r
      ((X.slot A B B.m).dgood_iInf (fun _ => good ..))
    rw [one_mul] at e
    rw [← e, ← r.len]
    exact h.grid hv B hn g hg
  · obtain ⟨_,P,k,hk⟩ := hc.horiz C hC
    exact (h.diagonal hA hv B w C hC).reflect P _ k
      ((l.toPLink.r A).rel_dageCut B w) (l.toPLink.dpkt A B w v) hk

end DPLink
end OAI.NumberTheory.BSD.PlaceEnv.Map
end

/-!
## Iso closure of packet systems
-/

noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage Obj OrderDual OAI.NumberTheory.RankCircuits.EC

namespace OAI.NumberTheory.BSD.PacketSys

variable {S : ArithSys} {E : Geo}

private def idP (S : ArithSys) (E : Geo) : (S.goodEnv E).Map (S.goodEnv E) where
  F := .id S.A
  place _ := .id _

private theorem idCompat : (idP S E).PacketCompat 1 where
  scales := (AC.Map.id S.A).G.scales_one
  degree := (AC.Map.id S.A).degree
  linear := .id
  spot _ := .id _
  horiz _ _ :=
    ⟨_, (AddFun.id S.A.G).pairing, .id _, fun _ _ => AddFun.Link.id_cut _⟩

variable [RFClosed]

private def rfLink {X x : (S.R E).Obj} (i : X ≅ₒ x) :
    (AC.Map.id S.A).DLink X.rf x.rf :=
  (AC.Map.DLink.id _).relink i.rf

private theorem rel_rf {X Y x y : (S.R E).Obj} {i : X ≅ₒ x} {j : Y ≅ₒ y}
    {f : X ⟶ₒ Y} {g : x ⟶ₒ y} (h : j.hom ∘ₒ f = g ∘ₒ i.hom) :
    (rfLink i).relHom (rfLink j) f.rf g.rf := by
  have h' : j.rf.hom ∘ᴰ f.rf = g.rf ∘ᴰ i.rf.hom := by
    simpa using congrArg Hom.rf h
  intro a
  apply (AddFun.Link.relHom_iff _ _).mpr
  exact congrArg (fun t => (t.app a).obj) h'

variable {ι : Type} [Finite ι] {X x : PacketSys S E ι}
  (i : ∀ A, X.W A ≅ₒ x.W A)
  (hw : ∀ p A C, (i C).hom ∘ₒ (X.D p).run A C = (x.D p).run A C ∘ₒ (i A).hom)
  (hy : ∀ A B w v g d, ((i A).hom.rf.slot B w).fiber.map (ofDual (X.Y A B w v g d)) =
    ofDual (x.Y A B w v g d))

include i hw hy

private def link : (idP S E).DPLink X x := by
  refine  { d := fun A => rfLink (i A)
            wall := fun p A C => rel_rf (hw p A C)
            pkt := ?_ }
  intro A B w v g d
  let e := (i A).rf.app (.slot B w)
  show ((AC.Map.Link.id _).relink e).fiber.cut _ = _
  rw [AC.Map.Link.relink_cut, AC.Map.Link.id_cut]
  exact hy ..

variable [SlotAPI]
variable {m : PktMode} {c K : ℝ}

public theorem Base.iso (h : X.Base m c) : x.Base m c := by
  simpa using (link i hw hy).base idCompat h

public theorem Valid.iso (h : X.Valid m c K) : x.Valid m c K := by
  simpa using (link i hw hy).valid idCompat h

variable {κ : Type} [Finite κ] {L : MarkAlg} {inc : Herm κ ℚ →+ Herm ι ℚ}
  {μ : MarkerAct L inc X.W} {μ' : MarkerAct L inc x.W}

public theorem MarkValid.iso (h : X.MarkValid μ)
    (hm : ∀ a A C, (i C).hom ∘ₒ (μ a).run A C = (μ' a).run A C ∘ₒ (i A).hom) :
    x.MarkValid μ' :=
  (link i hw hy).markValid idCompat (fun a A C => rel_rf (hm a A C)) h

end OAI.NumberTheory.BSD.PacketSys

namespace OAI.NumberTheory.BSD
open PacketSys

/-! ## Iso closure without the full system -/

variable {S : ArithSys} {E : Geo} [SlotAPI]
    {ι : Type*} {R R' : RDiag S.A (goodPrimes E)}
    {a : ι → ℝ} {y : PacketData ι R}

public theorem PacketLaw.iso (h : PacketLaw (S.goodEnv E) (S.relabel E) ι R a y)
    (e : R' ≅ᴰ R) (hx : R.Pre (S.goodEnv E)) :
    PacketLaw (S.goodEnv E) (S.relabel E) ι R' a
      (fun B w i g d => (e.hom.slot B w).fiber.dmap (y B w i g d)) := by
  let M := idP S E
  let k : M.F.DLink R R' := (AC.Map.DLink.id _).relink e.symm
  have hw (B w) (U : (R.slot B w).DCut) : (k.slot B w).fiber.relCut (ofDual U)
      (ofDual ((e.hom.slot B w).fiber.dmap U)) := by
    let j := e.symm.app (.slot B w)
    show ((AC.Map.Link.id _).relink j).fiber.cut _ = _
    rw [AC.Map.Link.relink_cut, AC.Map.Link.id_cut]
    simpa only [Obj.Iso.symm_symm] using!
      congrArg ofDual ((e.app (.slot B w)).fiber.symm.dcomap_eq U)
  refine h.transfer idCompat.scales idCompat.compat
    (M.rlink k hx (hx.of_iso e.symm)) (fun _ _ _ _ _ => hw ..) ?_
  intro B w i g d
  change (R'.slot B w).Good (ofDual (Hom.dmap _ _))
  rw [← (hw ..).eq]
  exact (k.slot B w).good (h.good ..)

public theorem PacketLawOne.iso {a : ℝ} {y}
    (h : PacketLawOne (S.goodEnv E) (S.relabel E) R a y)
    (e : R' ≅ᴰ R) (hx : R.Pre (S.goodEnv E)) :
    PacketLawOne (S.goodEnv E) (S.relabel E) R' a
      (fun B w g d => (e.hom.slot B w).fiber.dmap (y B w g d)) :=
  (h.single.iso e hx).one ()

end OAI.NumberTheory.BSD
