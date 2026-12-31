module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bidden
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aisle.AisleCart
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.ROvation.Limelight
import OAI.NumberTheory.Langlands.ArithmeticShtukas.GlimmerSwap

/-!
# Called refunds reprise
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


omit [Serre.Available] [MotionKit] [BareLaw] in
private lemma complexify {X : Type} (a : ℝ) (f : X → ℂ) : (a : ℂ) • f = a • f := by
  ext i
  simp

namespace Payroll

variable [Fabric N]
    {Ξ : Galaxy g K} {o : Payroll (bareDepot L m) R Ξ}
    {v : Vista g K} {x : Swatch g} {n : ℕ} {i : R.Pad mainU} {d : Donor K}
    (dossier : Aisle R q (bareDepot L m)) (h : R.year.Hum κ)
    (fair : o.Fair)
include dossier fair

private lemma reprise_inc {y : Swatch g} {j}
    (hi : R.Seat v.plain n x i) (hj : R.Seat v.plain n y j)
    (le : x ≤ y) (c hd A) :
    R.Reprise h m v.plain x.shape x i (o.pay v c (x.palette mainU) i d hd A) ↔
      R.Reprise h m v.plain y.shape y j (o.pay v c (y.palette mainU) j d hd A) := by
  have := StandardLaw.main_valid.ci
  exact (dossier.aisleCart h hi hj le).transfer (fair.charge hj ..)
    (fair.inc hi hj (Swatch.mono le _) ..)

variable [SampleMileage N]
    {Q : Service g.setup L d.p} {a : Q.film.Tariff (bareDepot L m)}
    {r : Q.RHitch R}
    (ρ : Q.ROvation d r) (θ : Q.scope.theta = g.frob d.F)
    (l : Q.LagLodge a) (cash : Q.MatchesRange d r a o)
    (good : ∀ w, (Q.film.year w).Hum κ)
    (rose : Q.Rosette d.p a κ)
include ρ θ l cash good rose

lemma reprise_bidden (hi : R.Seat v.plain n x i) {k} (call : v.Bidden d k) (c hd) :
    R.Reprise h m v.plain x.shape x i
      (o.pay v c (x.palette mainU) i d hd (Ξ.refund d hd k)) := by
  have := StandardLaw.main_valid.ci
  obtain ⟨b,p,rfl,ok,s,hb,pal,disj⟩ := call.guest hi.ok.vista x n
  obtain ⟨j,hj⟩ := dossier.up.vacant ok pal
  have cj := dossier.up.clearSeat hj
  let y := (b.rotated d k).swatch
  obtain ⟨_,tz⟩ := dossier.up.vacant hi.ok
    (Swatch.Glow.join (x := x) (y := y) hi.pal cj.pal)
  rw [reprise_inc dossier h fair hi tz (x.left y),
    ← reprise_inc dossier h fair cj tz (Swatch.right disj)]
  rw [Gov.Reprise, ← dossier.up.around_plain dossier.law hj,
    cash s hj c hd Spark.rotated_view (fun a _ => hb.all_range d a)]
  rw [← complexify]
  exact (ρ.soloReprise θ l dossier.up h good rose hb s hj c).smul _

lemma reprise (hi : R.Seat v.plain n x i)
    (c hd A) (ha : A ∈ Ξ.invited v d hd) :
    R.Reprise h m v.plain x.shape x i
      (o.pay v c (x.palette mainU) i d hd A) := by
  have := StandardLaw.main_valid.ci
  induction ha using Submodule.span_induction with
  | mem _ hm =>
    obtain ⟨k,call,rfl⟩ := hm
    exact reprise_bidden dossier h fair ρ θ l cash good rose hi call c hd
  | zero => rw [map_zero]; exact Venue.Rail.Reprises.zero (dossier.warmed h hi)
  | add _ _ _ _ h₁ h₂ => rw [map_add]; exact h₁.add h₂
  | smul _ _ _ h₁ => rw [map_smul]; exact h₁.smul _

end Payroll
end OAI.NumberTheory.Langlands.ArithmeticShtukas
