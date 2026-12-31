module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Catalog.BookArrow
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Catalog.InPrint
import OAI.NumberTheory.Langlands.BenchFare
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute
import OAI.NumberTheory.Langlands.MassBasic
import OAI.NumberTheory.Langlands.Price.Compare
import OAI.NumberTheory.Langlands.Price.Mass
import OAI.NumberTheory.Langlands.BenchNear

/-!
# Book arrow utilities
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab

open Langlands
open Langlands.DG CategoryTheory Limits _root_.Filter Topology


variable {I J ι κ : Type} {U : UFrame I} {V : UFrame J}
  {L : Lab ι} {M : Lab κ} {d : ℕ}

theorem Chart.Bench.mass_of_isZero {C : TriCat} {P : L.Chart C} (h : P.Bench d)
    {z} (hz : z ∈ L.ctube) {X} (x : IsZero X) :
    (P.fare z X).m = 0 := by
  have := neBot_tube hz
  exact tendsto_nhds_unique (h.tendsto_fare hz X).fare_m
    (tendsto_const_nhds.congr fun w => ((P.price w).mass_of_isZero x).symm)

namespace Catalog

variable {B : Catalog U L}

theorem InPrint.thin {P : Press B.C} (h : B.InPrint d P) : (B.K P).Thin := by
  intro x a
  apply (h.accepts.neg _ x.2).mpr
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [a, h.stock.lot] with i f g
  rw [bid, Fare.smul_m, g.bench.mass_of_isZero
    (g.safe.maps_closed (L.tube_subset_ctube L.base_mem)) f, mul_zero]

private theorem base_id (X : DGCat.{0}) [Stable X] (P : Price X.triCat)
    {a b x} (h : P.Ioc a b x) : P.Ioc a b (DMap.obj (𝟙 X) x) :=
  ⟨P.high_iso h.1 (DMap.objId X x).symm,P.low_iso h.2 (DMap.objId X x).symm⟩

theorem Stock.along [Finite κ] (h : B.Stock d) {p : Route κ ι} (hp : p.Safe M L) :
    (B.along M p).Stock d :=
  ⟨h.ci,inferInstance,h.lot.mono fun _ b => ⟨b.finite,b.bench,b.safe.comp hp,b.pos⟩⟩

theorem Stock.reindex (h : B.Stock d) (r : V.Reindex U) :
    (B.reindex r).Stock d :=
  ⟨@UFrame.Reindex.ci _ _ _ _ r h.ci,h.finite,(r.tendsto.eventually h.lot).mono fun _ b =>
    ⟨b.finite,b.bench,b.safe,b.pos⟩⟩

theorem family_stock [U.CI] [Finite ι] {A : I → Venue L}
    (a : ∀ᶠ i in U.f, (A i).P.Bench d) : (family U A).Stock d :=
  ⟨inferInstance,inferInstance,a.mono fun _ h =>
    ⟨inferInstanceAs (Finite ι),h,(Route.enters_id L).toSafe,one_pos⟩⟩

theorem single_stock (U : UFrame I) [U.CI] [Finite ι] {A : Venue L}
    (a : A.P.Bench d) : (single U A).Stock d :=
  family_stock (.of_forall fun _ => a)

theorem bid_along (B : Catalog U L) (M : Lab κ) (p : Route κ ι) (z i x) :
    (B.along M p).bid z i x = B.bid (p z) i x := rfl

theorem bid_family (U : UFrame I) (A : I → Venue L) (z i x) :
    (family U A).bid z i x = (A i).P.fare z x := one_smul ℝ _

theorem send_id (B : Catalog U L) (z) :
    B.Send B id (fun i => 𝟙 (B.C i)) z z 1 := by
  refine ⟨one_pos, fun x p t => ?_⟩
  rw [one_smul]
  exact t.congr fun _ => B.bid_iso _ (DMap.objId _ _).symm

theorem band_id (B : Catalog U L) :
    B.SendBand B id (fun i => 𝟙 (B.C i)) := by
  rintro x ⟨a,b,h⟩
  exact ⟨a,b,h.mono fun _ => base_id _ _⟩

theorem send_along (B : Catalog U L) (M : Lab κ) (p : Route κ ι) (z) :
    B.Send (B.along M p) id (fun i => 𝟙 (B.C i)) (p z) z 1 :=
  ⟨one_pos,(B.send_id (p z)).fare⟩

theorem band_along (B : Catalog U L) (M : Lab κ) (p : Route κ ι) :
    B.SendBand (B.along M p) id (fun i => 𝟙 (B.C i)) :=
  B.band_id

theorem send_reindex (B : Catalog U L) (r : V.Reindex U) (z) :
    B.Send (B.reindex r) r (fun j => 𝟙 (B.C (r j))) z z 1 :=
  ⟨one_pos,fun x _ t => ((B.send_id z).fare x t).comp r.tendsto⟩

theorem band_reindex (B : Catalog U L) (r : V.Reindex U) :
    B.SendBand (B.reindex r) r (fun j => 𝟙 (B.C (r j))) := by
  intro x h
  obtain ⟨a,b,g⟩ := B.band_id x h
  exact ⟨a,b,r.tendsto.eventually g⟩

section
variable (U : UFrame I) (A : Venue L)

theorem roll_single (z) : (single U A).Roll A (fun _ => 𝟙 A.C) z z 1 := by
  refine ⟨one_pos, fun x => ?_⟩
  rw [one_smul]
  exact tendsto_const_nhds.congr fun _ =>
    ((bid_family U (fun _ => A) z _ _).trans (A.P.fare_iso z (DMap.objId _ _))).symm

theorem band_single : (single U A).RollBand A (fun _ => 𝟙 A.C) := by
  intro x
  obtain ⟨a,b,g⟩ := (A.P.price L.base).bounded x
  exact ⟨a,b,.of_forall fun _ => base_id A.C (A.P.price L.base) g⟩

variable (M : Lab κ) (p : Route κ ι)

theorem roll_single_along (z) :
    ((single U A).along M p).Roll A (fun _ => 𝟙 A.C) (p z) z 1 :=
  ⟨one_pos,(roll_single U A (p z)).fare⟩

theorem band_single_along :
    ((single U A).along M p).RollBand A (fun _ => 𝟙 A.C) :=
  band_single U A

end

theorem _root_.OAI.NumberTheory.Langlands.Price.fare_ext {C : TriCat} {P Q : Price C}
    (e : ∀ X, P.fare X = Q.fare X) : P = Q := by
  have f (X p) : P.r p X = Q.r p X := congrArg (fun k => Fare.r k p) (e X)
  have g (p X) : P.Low p X ↔ Q.Low p X := by
    simp only [Price.low_iff_r, f]
  exact Price.ext_high (fun p _ =>
    ⟨Price.high_imp_iff_low_imp.mpr (fun X => (g p X).mpr) _,
      Price.high_imp_iff_low_imp.mpr (fun X => (g p X).mp) _⟩)
    (funext fun X => congrArg Fare.Z (e X))

private theorem band_trans {a b : BUP.Prices B.C} {k} {x : ∀ i, (B.C i).Obj}
    (g : ∀ᶠ i in U.f, (a i).Disp (b i) k)
    (r : ∃ l t, ∀ᶠ i in U.f, (a i).Ioc l t (x i)) :
    ∃ l t, ∀ᶠ i in U.f, (b i).Ioc l t (x i) := by
  obtain ⟨l,t,r⟩ := r
  exact ⟨l-k,t+k,(g.and r).mono fun _ ⟨m,h⟩ => ⟨m.high h.1,m.low h.2⟩⟩

@[expose] def lateFare {C : TriCat} (D : DelayedPrice C) (X : C) : Fare :=
  .mk (D.mass X) (D.Z X) (fun t => D.r t X)

structure OffersSeries (B : Catalog U L) (z : ι → ℂ) (s : BUP.Series U B.C) : Prop where
  fare : ∀ᶠ i in U.f, ∀ x, B.bid z i x = lateFare (s.d i) x
  disp : ∃ k, ∀ᶠ i in U.f, (B.basePrice i).Disp (s.d i).base k

namespace OffersSeries

variable {z : ι → ℂ} {s : BUP.Series U B.C} (a : B.OffersSeries z s)
  {x : ∀ i, (B.C i).Obj} {P : Press B.C}

include a

theorem mass : ∀ᶠ i in U.f, (B.bid z i (x i)).m = (s.d i).mass (x i) :=
  a.fare.mono fun _ h => congrArg Fare.m (h _)

theorem bulk : B.Bulk z x ↔ s.Bulk x := by
  obtain ⟨k,g⟩ := a.disp
  constructor
  · rintro ⟨b,c,t⟩
    exact ⟨band_trans g b,c,(a.mass.and t).mono fun _ ⟨e,l⟩ => e ▸ l⟩
  · rintro ⟨b,c,t⟩
    exact ⟨band_trans (g.mono fun _ d => d.symm) b,c,
      (a.mass.and t).mono fun _ ⟨e,l⟩ => e.symm ▸ l⟩

theorem neg : B.Neg z x ↔ s.Neg x :=
  ⟨Tendsto.congr' a.mass,Tendsto.congr' (a.mass.mono fun _ e => e.symm)⟩

variable [Price.InitialAPI] (hz : z ∈ L.tube)
include hz

theorem matched (h : B.InPrint d P) : (B.K P).Matches s :=
  ⟨True.intro,fun _ => (h.bulk hz).trans a.bulk,fun _ b => (h.neg hz b).trans a.neg⟩

theorem accepts (h : B.Stock d) : B.Accepts (Press.ofBUP (.ofSeries s)) :=
  let g := a.matched hz h.inPrint
  ⟨fun x => (g.bulk (X := x)).symm,fun _ b => (g.neg (g.bulk.mpr b)).symm⟩

theorem price [BookLaw] (h : B.InPrint d P) :
    (B.print P).P.price z = (B.K P).price s := by
  have l := h.valid.limit s (a.matched hz h)
  apply Price.fare_ext
  intro X
  obtain ⟨x,⟨i⟩⟩ := h.valid.exists_rep X
  rw [← Price.fare_iso _ i, ← Price.fare_iso ((B.K P).price s) i, ← h.bench.fare_eq hz]
  have t := (h.fare (L.tube_subset_ctube hz) x).congr'
    (a.fare.mono fun i g => g (x.1 i))
  symm
  exact Fare.ext ((l.mass x).trans t.fare_m.limUnder_eq)
    ((l.charge x).trans t.fare_Z.limUnder_eq)
    (fun p => (l.r p x).trans (t.fare_r p).limUnder_eq)

end OffersSeries

section
variable [Price.InitialAPI] {A : I → Venue L} {z : ι → ℂ}

theorem Stock.family_offers (h : (family U A).Stock d) (hz : z ∈ L.tube) :
    (family U A).OffersSeries z (BUP.series U fun i => (A i).P.price z) :=
  ⟨h.lot.mono fun _ l x => (bid_family ..).trans (l.bench.fare_eq hz x),
    4*d,h.lot.mono fun _ l => l.bench.disp L.base_mem hz⟩

variable {P : Press (family U A).C} (h : (family U A).InPrint d P)
include h

theorem InPrint.family_matches (hz : z ∈ L.tube) :
    ((family U A).K P).MatchesNow (fun i => (A i).P.price z) :=
  (h.stock.family_offers hz).matched hz h

theorem InPrint.family_price [BookLaw] (hz : z ∈ L.tube) :
    ((family U A).print P).P.price z =
      ((family U A).K P).nowPrice (fun i => (A i).P.price z) :=
  (h.stock.family_offers hz).price hz h

end
end Catalog
end OAI.NumberTheory.Langlands.LatticeModifications.Lab
