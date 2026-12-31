module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Invitation
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sail
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Swatch.Beam.Chroma
import OAI.NumberTheory.Langlands.BenchFare
import OAI.NumberTheory.Langlands.PriceCuts

/-!
# Wide fiscal exercise
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Supply Emission Lab

variable {F : Type} [Field F] [NumberField F]
    {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
    {I : Type} {U : UFrame I}
    {L : Ac.{0}} [Tensor L]
    [Serre.Available.{0}]
    {R : RGov g K L}

open scoped MotionKit

variable {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]
    {κ : TFun N L} {m : Seal.Mode} {q : Fuel}
    [MotionKit] [BareLaw] [DriveLaw N] [CurtainLaw N]


variable {Ξ : Galaxy g K} {o : Payroll (bareDepot L m) R Ξ}
    {v : Vista g K} {x y : Swatch g} {n : ℕ} {i j : R.Pad mainU} {d : Donor K}

omit [BareLaw] [DriveLaw N] [CurtainLaw N] [MotionKit] in
lemma Aisle.breezy (dossier : Aisle R q (bareDepot L m)) (ok : v.plain.OK) :
    R.Breezy v :=
  ⟨fun hx hy le _ ne sub => (dossier.up.sun ok _).stretch hx hy le ne sub⟩

namespace Payroll

variable (dossier : Aisle R q (bareDepot L m))
    (h : R.year.Hum κ) (fair : o.Fair)
    (ex : R.Exercise v n (x.palette mainU) (y.palette mainU) i j)

include dossier fair ex

open Loop

lemma wideReprise [Fabric N] [SampleMileage N]
    {Q : Service g.setup L d.p} {a : Q.film.Tariff (bareDepot L m)}
    {r : Q.RHitch R}
    (ρ : Q.ROvation d r) (θ : Q.scope.theta = g.frob d.F)
    (l : Q.LagLodge a) (cash : Q.MatchesRange d r a o)
    (good : ∀ w, (Q.film.year w).Hum κ) (rose : Q.Rosette d.p a κ)
    (c hd A) (ha : A ∈ Ξ.invited v d hd) :
    R.Reprise h m v.plain x.shape y i
      (o.wide v c (x.palette mainU) (y.palette mainU) i j d hd A) := by
  have := StandardLaw.main_valid.ci
  have hi : R.Seat v.plain n x j := ex.paid
  have le : x ≤ y := Swatch.flat_le ex.le
  have rg := dossier.up.ringing hi.ok (x := y) ex.eligible hi.canvas.nonempty le.1
  have hj : R.wellSeated v.plain x.shape y j := ex.end_fits (dossier.breezy hi.ok)
  have rep := reprise dossier h fair ρ θ l cash good rose hi c hd A ha
  rw [Gov.Reprise,dossier.up.around_expand hi.ok dossier.law hi.canvas ex.eligible le
    hi.apt hi.canvas.nonempty le_rfl] at rep
  have t := ex.tempo.trans hi.tempo.symm
  exact (cartWalk h m rg ex.apt hj t.le
    ((rg.once.tracks dossier.law.toBasicLaw).iso ex.apt hj t)).pull rep

open _root_.CategoryTheory in
omit dossier fair ex [Serre.Available] [MotionKit] [BareLaw] [DriveLaw N] [CurtainLaw N] in
private lemma funds_jump {ι κ : Type} {L : Lab ι} {M : Lab κ} {V : Venue L} {W : Venue M}
    {F : V.C ⟶ W.C} [IsIso F] {z w p k}
    (quotes : V.P.Quotes W.P F.obj z w 1)
    (c : IsCharge (C := W.C.triCat) p) (h : V.Funds z k (F.pull p)) :
    W.Funds w k p := by
  intro X
  let i := F.h.objObjPreimageIso X
  rw [← c.iso i, ← W.P.fare_iso _ i]
  have e := quotes.fare (F.h.objPreimage X)
  change W.P.fare w (F.h.obj _) = _ at e
  rw [e,one_smul]
  exact h _

open Swatch.Beam

include h
omit [CurtainLaw N] [BareLaw] in
lemma wideFunds
    {b : Spark g} (le : b.swatch ≤ x) (r : Swatch.Beam b x)
    {ht : ℚ} {size : ℕ} (hh : 0 < ht) (hs : 0 < size)
    {c hd A k}
    (src : ∀ z, R.Seat v.plain b.slot b.swatch z →
      (R.hub (bareDepot L m) b.face z).Funds ((unit b).rate ht size) k
        (o.pay v c (b.palette mainU) z d hd A)) :
    (R.hub (bareDepot L m) x.shape i).Funds (r.rate ht size) k
      (o.wide v c (x.palette mainU) (y.palette mainU) i j d hd A) := by
  have hj : R.Seat v.plain n x j := ex.paid
  have gl : b.swatch.Glow v.plain mainU b.slot :=
    ⟨b.slots,b.stars mainU,(Swatch.flat_all _).mpr
      (((Swatch.flat_all (x := x) _).mp hj.pal.all).mono le)⟩
  have sl : b.face.slots ⊆ x.shape.slots := Finset.image_subset_image le.1
  have sx : x.shape.slots = {n} := hj.pal.slots
  rw [b.slots,sx] at sl
  obtain rfl : b.slot = n := Finset.mem_singleton.mp (sl (Finset.mem_singleton_self _))
  obtain ⟨z,hz⟩ := dossier.up.vacant hj.ok gl
  have mat := dossier.matinee hj.ok mainU
  have t := hz.tempo.trans hj.tempo.symm
  have mono := Swatch.mono le mainU
  have pass := mat.inc_passport dossier.law.toBasicLaw hz.toAt hj.toAt mono t.le
  have := mat.inc_iso dossier.law.toBasicLaw dossier.plus hz.toAt hj.toAt mono t
  have mol := src z hz
  erw [← fair.inc hz hj mono c d hd A] at mol
  have target := funds_jump (pass.open_quotes ((unit b).ready hh hs))
    (fair.charge hj ..) mol
  obtain ⟨_,e⟩ := dossier.warmed h hj
  let st := (R.rail h m x.shape j).staffed e
  let := st.finite
  refine o.funds_wide (dossier.breezy hj.ok) dossier.law.toBasicLaw ex
    (Lab.tube_subset_ctube _ (r.ready hh hs)) ?_
  intro X
  rw [← r.fare le st.bench (dossier.nominal hj) hh hs]
  exact target X

end Payroll
end OAI.NumberTheory.Langlands.ArithmeticShtukas
