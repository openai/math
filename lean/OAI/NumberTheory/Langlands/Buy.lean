module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.Office
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.Voyage
import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Passbook.Valid.Issue
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Funding

/-!
# Discount wages

Wage transfer under spoke and spray criteria; uniform bounds.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol

open LatticeModifications Lab Venue Teller Wall PIT Collapse Chord
open _root_.CategoryTheory _root_.Filter DG

-- Avoid expensive elaborator projection unfolding on DG diagram endpoints
set_option backward.isDefEq.lazyProjDelta false

variable {R : Roster} {S : Wall.Shape R} {σ : Type} [Finite σ]
  {Q : Counter S σ} {I : Type}

variable [OfficeLaw] [BookLaw]
  {A B : Venue (orthant σ)} {X : Stall Q A} {Y : Stall Q B}
  {n m : ℕ} {s : Q.dir.desk.Script}

lemma Booth.Valid.charge {X : Booth Q} (u : X.Valid n) (w : Q.dir.Eligible s) :
    IsCharge (C := X.bare.C.triCat) (X.fee s) :=
  let ⟨_,o⟩ := u.office
  o.valid.isCharge w

omit [BookLaw] in
lemma Booth.Valid.bench {X : Booth Q} (u : X.Valid n) :
    X.bare.P.Bench n :=
  let ⟨_,o⟩ := u.office
  o.bareBench

omit [BookLaw] in
lemma Booth.Valid.certified {X : Booth Q} (u : X.Valid n) : X.stall.Certified n :=
  ⟨u,u.bench,inferInstanceAs (IsIso (𝟙 _)),.refl _⟩

namespace Stall

lemma Certified.charge (u : X.Certified n) (w : Q.dir.Eligible s) :
    IsCharge (C := A.C.triCat) (X.wage s) := by
  rw [wage, dite_eq_left u.iso]
  exact (u.toValid.charge w).collect _ _

lemma Certified.collect (u : X.Certified n) (w : Q.dir.Eligible s) :
    X.discount.collect 1 (X.wage s) = X.fee s := by
  have := u.iso
  rw [wage, dite_eq_left u.iso]
  simpa using (u.toValid.charge w).collect_inv X.discount (r := 1) one_ne_zero

variable [Price.InitialAPI]

/-- Uniform budget on wages. -/
lemma funds (n : ℕ) (w : Q.dir.Eligible s)
    {z} (hz : z ∈ (orthant σ).tube) :
    ∃ k, 0 ≤ k ∧ ∀ {A : Venue (orthant σ)} {X : Stall Q A},
      X.Certified n → A.Funds z k (X.wage s) := by
  by_cases g : Q.dir.Valid
  · obtain ⟨t,r,c⟩ := w.reach g (orthant σ).unit_pos
    obtain ⟨j,p,b⟩ := (mem_tube.mp hz).exists_fitsC ((orthant σ).base - z)
    have hb := (orthant σ).tube_subset_ctube (orthant σ).base_mem
    have hz' := (orthant σ).tube_subset_ctube hz
    have k := le_max_right ((tariff n).bill t r) 0
    refine ⟨_ * Real.exp (6*n*(1+j)),mul_nonneg k (Real.exp_pos _).le,?_⟩
    intro A X u
    obtain ⟨_,o⟩ := u.toValid.office
    have := u.iso
    have t := o.valid.funds (staffed o.bareBench) ((orthant σ).unit_pos.nn) c
    have q := (t.mono o.bareBench hb (le_max_left _ 0)).cost o.bareBench hz' hb p.le b k
    rw [wage,dite_eq_left u.iso]
    simpa using q.collect_quotes (u.passport.inv.quotes hz')
  · exact ⟨0,le_rfl,fun u =>
      let ⟨_,o⟩ := u.toValid.office
      (g o.valid.valid.direction).elim⟩


omit [OfficeLaw] [BookLaw] [Price.InitialAPI] in
lemma _root_.OAI.NumberTheory.Langlands.IsCharge.cancelCollect {C D : DGCat.{0}} [Stable D] {p q}
    (a : IsCharge (C := D.triCat) p) (b : IsCharge (C := D.triCat) q)
    (F : C ⟶ D) [IsIso F]
    (e : F.collect 1 p = F.collect 1 q) : p = q := by
  rw [← a.inv_collect F (r := 1) one_ne_zero,e,b.inv_collect F one_ne_zero]

omit [OfficeLaw] [BookLaw] [Price.InitialAPI] in
lemma _root_.OAI.NumberTheory.Langlands.IsCharge.collect_comp_one {C D E : DGCat.{0}} [Stable E] {p}
    (a : IsCharge (C := E.triCat) p) (F : C ⟶ D) (G : D ⟶ E) :
    (F ≫ G).collect 1 p = F.collect 1 (G.collect 1 p) := by
  simpa using a.collect_comp F G 1 1

lemma Spoke.collect [SealLaw] {f} (e : X.Spoke Y f)
    (u : X.Certified n) (v : Y.Certified m) (w : Q.dir.Eligible s) :
    f.collect 1 (Y.wage s) = X.wage s := by
  have := u.iso
  refine ((v.charge w).collect _ _).cancelCollect (u.charge w) X.discount ?_
  rw [← (v.charge w).collect_comp_one,u.collect w]
  rcases e with ⟨_,b,e⟩ | ⟨Z,h,_,⟨_,z⟩,i,a,b,e⟩
  · rw [e,(v.charge w).collect_comp_one,v.collect w,b.collect u.toValid v.toValid w]
  · refine ((v.charge w).collect _ _).cancelCollect (u.toValid.charge w) h ?_
    rw [← (v.charge w).collect_comp_one,e,(v.charge w).collect_comp_one,v.collect w,
      b.collect z v.toValid w,a.collect z u.toValid w]

variable {D : I → Venue (orthant σ)} {U : UFrame I} {W : ∀ i, Stall Q (D i)}
    (ci : U.CI)

lemma purse (v : ∀ᶠ i in U.f, (W i).Certified m) (w : Q.dir.Eligible s) :
    Purse U D (orthant σ).base (fun i => (W i).wage s) :=
  let ⟨k,_,p⟩ := funds m w (orthant σ).base_mem
  ⟨v.mono fun _ u => u.charge w,k,v.mono fun _ u => p u⟩

include ci

lemma Spray.collect [SealLaw] {f} (e : X.Spray U W f) (u : X.Certified n)
    (v : ∀ᶠ i in U.f, (W i).Certified m) (w : Q.dir.Eligible s) :
    f.collect 1 (pool U D fun i => (W i).wage s) = X.wage s := by
  have T : PoolLeg U (fun i => (W i).bare) D (.id _) (fun i => (W i).discount) 1 := {
    source := ⟨ci,inferInstance,m,v.mono fun _ a => a.toValid.bench⟩
    target := ⟨ci,inferInstance,m,v.mono fun _ a => a.wide⟩
    safe := u.passport.safe
    eventually := v.mono fun _ a _ h => a.passport.quotes h
  }
  have p := purse v w
  have c := (p.pool T.target ((orthant σ).tube_subset_ctube (orthant σ).base_mem)).isCharge
  have tc := T.collect (x := fun i => (W i).fee s) p (v.mono fun _ a => a.collect w)
  have valid := v.mono fun _ a => a.toValid
  have := u.iso
  refine (c.collect _ _).cancelCollect (u.charge w) X.discount ?_
  rw [← c.collect_comp_one,u.collect w]
  rcases e with ⟨_,b,e⟩ | ⟨Z,h,_,⟨_,z⟩,i,a,b,e⟩
  · rw [e,c.collect_comp_one,discountMix,tc,b.collect ci u.toValid valid w]
  · refine (c.collect _ _).cancelCollect (u.toValid.charge w) h ?_
    rw [← c.collect_comp_one,e,c.collect_comp_one,discountMix,tc,
      b.collect ci z valid w,a.collect z u.toValid w]

end Stall

lemma Booth.Valid.wage {X : Booth Q} (u : X.Valid n) (w : Q.dir.Eligible s) :
    X.stall.wage s = X.fee s :=
  (u.certified.charge w).collect_id.symm.trans (u.certified.collect w)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol
