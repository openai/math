module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.Print
public import OAI.NumberTheory.Langlands.Buy
public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Audit
public import OAI.NumberTheory.Langlands.TyrolAccount
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Funding

/-!
# Uniform fee configuration

Price caps for a fixed script at **all** booths used for its readings.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol

open LatticeModifications Lab Venue Teller Wall PIT Collapse Chord
open _root_.CategoryTheory _root_.Filter DG

-- Avoid expensive elaborator projection unfolding on DG diagram endpoints
set_option backward.isDefEq.lazyProjDelta false

variable {R : Roster} {S : Wall.Shape R} {σ : Type} [Finite σ]
  {Q : Counter S σ} {I : Type}

open Wedge Peak

class LedgerLaw : Prop where
  valid {R : Roster} {S : Wall.Shape R} {σ : Type} [Finite σ]
    {Q : Counter S σ} {n} {X : Booth Q} (u : X.Valid n) (M : Metal)
    (c : M.price.Complete) (e) :
    (X.cash M e).Valid n
  audit {R : Roster} {S : Wall.Shape R} {σ : Type} [Finite σ]
    {Q : Counter S σ} {n} {X : Booth Q} (u : X.Valid n) {s} (w : Q.dir.Eligible s) :
    (X.branch s).Audit n

structure Budget (Q : Counter S σ) where
  n : ℕ
  s : Q.dir.desk.Script
  z : σ → ℂ
  k : ℝ

namespace Budget

structure Good (b : Budget Q) : Prop where
  eligible : Q.dir.Eligible b.s
  spot : b.z ∈ (orthant σ).tube
  nn : 0 ≤ b.k
  wage {A : Venue (orthant σ)} {X : Stall Q A} (u : X.Certified b.n) :
    (A.P.price b.z).Capped (X.wage b.s) b.k
  seen {A : Ac.{0}} {X : Booth Q} (u : X.Valid b.n) {t : X.Print A} (p : t.Sharp) :
    (t.pattern b.s).Seen b.z b.k t.sight (X.plate b.s b.z)

section

variable [LedgerLaw] [Price.InitialAPI]
    (n : ℕ) {s : Q.dir.desk.Script} (w : Q.dir.Eligible s)
    {z : σ → ℂ} (hz : z ∈ (orthant σ).tube)
include w hz

/-- First bound the tills on all booth branches, via the register. -/
private lemma cap (k : ℝ) (hk : 0 ≤ k) :
    ∃ l ≥ k, ∀ X : Booth Q, X.Valid n → (X.branch s).Cap z l := by
  by_cases g : Q.dir.Valid
  · obtain ⟨t,r,c⟩ := w.reach g (orthant σ).unit_pos
    obtain ⟨j,p,b⟩ := (mem_tube.mp hz).exists_fitsC ((orthant σ).base - z)
    have hb := g.safe.maps_closed ((orthant σ).tube_subset_ctube (orthant σ).base_mem)
    have hz' := g.safe.maps_closed ((orthant σ).tube_subset_ctube hz)
    have l := le_max_right ((tariff n).bill t r) 0
    refine ⟨max (max ((tariff n).bill t r) 0 * Real.exp (6*n*(1+j))) k,
      le_max_right _ _, fun X u => ⟨hz,hk.trans (le_max_right _ _),?_⟩⟩
    intro M mc e
    have v := LedgerLaw.valid u M mc e
    have y : (X.cash M e).home.Funds _ _ _ := v.register.funds c
    have a : Q.dir.old (orthant σ).base = _ :=
      Route.ic_of_zero g.zero (orthant σ).unit
    rw [← a] at y
    have f := (y.mono v.bench hb (le_max_left _ 0)).cost v.bench hz' hb p.le
      (by rw [← Q.dir.old.lin_sub]; exact g.safe.fitsC_im b p.le) l
    let V := Branch.office X.tester M e
    let W (L : Lab Q.ι) : Venue L := { C := V.C, P := ⟨V.P.price,V.P.χ⟩ }
    change (W X.tester.cone).Funds _ _ ((X.cash M e).register.pay s)
    rw [show X.tester.cone = Q.cone from u.on_.bond.accord.cone]
    exact f.mono v.bench hz' (le_max_left _ _)
  · exact ⟨k,le_rfl,fun _ u => (g u.on_.bond.healthy.valid).elim⟩

lemma good [AuditLaw] [OfficeLaw] [BookLaw] [SealLaw] [CastLaw] [RoofLaw] [CoinLaw] [MintLaw] :
    ∃ k, (Budget.mk n s z k).Good := by
  obtain ⟨k,hk,f⟩ := Stall.funds n w hz
  obtain ⟨l,le,c⟩ := cap n w hz k hk
  have nn := hk.trans le
  refine ⟨l,w,hz,nn,?_,?_⟩
  · intro A X u
    exact capped u.wide hz nn (u.charge w)
      ((f u).mono u.wide ((orthant σ).tube_subset_ctube hz) le)
  · intro A X u t p
    have a := LedgerLaw.audit u w
    exact p.seen u hz nn (AuditLaw.tied a (c X u))
      (fun M mc => a.feasible M mc.complete)

end
end Budget
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol
