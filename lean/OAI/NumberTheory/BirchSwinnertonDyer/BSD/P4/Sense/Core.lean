module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.LiftEta
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Lifts.LiftRed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.RefineFan
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Global
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Path

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.APDFan


public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
open _root_.CategoryTheory CategoryTheory SharedCat P2 P3 Patch
variable {R : Realization} [R.World] {p : Nat.Primes}

section
variable {I : Type} [Finite I] [LinearOrder I] (S : Sense R p I)
variable (i : I) {d e : Pole}

omit [LinearOrder I] in
private theorem recast_laws {τ σ : Pole → SBase p I}
    {g : ∀ {d}, R.OSat (S.B.k i).val d → Sat S.mat S.mat (τ d)}
    (h : Sat.Transfer.Laws (τ := τ) g) (e : ∀ d, τ d = σ d) :
    Sat.Transfer.Laws (τ := σ) (fun {d} (f : R.OSat _ d) => (g f).relax (e d).le) := by
  cases funext e
  exact h

/-- Fee for a unary operation transported to a refined sensor. -/
@[expose] def windFee (p : Nat.Primes) (i : I) : Pole →+o SBase p I :=
  (SBase.ofOrd p).comp (Twist.unaryHom i)

omit [LinearOrder I] [Finite I] in
lemma windFee_apply (d) :
    windFee p i d = Twist.unary i (ordinary _ d) :=
  SBase.ofOrd_unary p i d

def gust (f : R.OSat (S.B.k i).val d) : Sat S.mat S.mat (windFee p i d) :=
  ((R.refine p).fan f S.n S.B i).relax (windFee_apply i d).ge

lemma gust_apply' (f : R.OSat (S.B.k i).val d) (h : _) :
    S.gust i f = ((R.refine p).fan f S.n S.B i).relax h := by rfl

lemma gust_apply (f : R.OSat (S.B.k i).val d) :
    S.gust i f = ((R.refine p).fan f S.n S.B i).relax (windFee_apply i d).ge := by rfl

lemma gust_laws : Sat.Transfer.Laws (τ := windFee p i) (S.gust i) :=
  S.recast_laws i ((R.refine p).fan_laws S.n rfl) fun d => (windFee_apply i d).symm

lemma gust_agree (f : R.OSat (S.B.k i).val d) :
    ((R.refine p).agreeTxn S.n S.B).Rel ((R.refine p).agreeTxn S.n S.B)
      (R.fan f (p.val^S.n) S.B.ord i) (S.gust i f) := by
  have hv := (windFee_apply (p := p) i d).ge
  simp only [gust_apply' _ _ _ hv]
  revert hv
  rw [windFee_apply]
  intro
  exact (R.refine p).fan_agree f S.n rfl

lemma gust_red (f : R.OSat (S.B.k i).val d) {n} (h : n ≤ S.n) :
    (S.matRed h).Rel (S.matRed h) (S.gust i f) ((S.withN n).gust i f) := by
  have hv := (windFee_apply (p := p) i d).ge
  simp only [gust_apply' _ _ _ hv]
  revert hv
  rw [windFee_apply]
  intro
  exact (R.refine p).fan_red f h rfl

lemma gust_respects_all (f : R.OSat (S.B.k i).val d) :
    S.scalar.Respects S.scalar (S.gust i f) := by
  have hv := (windFee_apply (p := p) i d).ge
  simp only [gust_apply' _ _ _ hv]
  revert hv
  rw [windFee_apply]
  intro _ j n x
  exact ((R.refine p).phase_fan_all S.n S.B j f (j := i) rfl x _
    (.level _ _ n)).symm

end
variable {d e : Pole}
variable (S : Sense R p Unit) (w : Wrd Unit)

/-- Lift on a unary word. -/
def breezeOp (f : R.OSat S.dir d) : Sat (S.X w) (S.X w) (STw.path p d) :=
  (S.exists_lifts w (S.gust_respects_all () f)).choose

lemma breezeOp_lifts (f : R.OSat S.dir d) :
    S.Lifts w (S.gust () f) (S.breezeOp w f) :=
  (S.exists_lifts w (S.gust_respects_all () f)).choose_spec

lemma breezeOp_sky (f : R.OSat S.dir d) :
    (S.sky w).Respects (S.sky w) (S.breezeOp w f) :=
  (S.breezeOp_lifts w f).respects (S.gust_respects_all () f)

lemma breezeOp_id :
    S.breezeOp w (Sat.id _) = (Sat.id _).relax (map_zero (STw.path p)).ge := by
  apply (S.breezeOp_lifts w (Sat.id _)).unique
  rw [(S.gust_laws ()).id]
  exact (Lifts.id S w).relax _

lemma breezeOp_add (f g : R.OSat S.dir d) :
    S.breezeOp w (f+g) = S.breezeOp w f + S.breezeOp w g := by
  apply (S.breezeOp_lifts w (f+g)).unique
  rw [(S.gust_laws ()).add]
  exact (S.breezeOp_lifts w f).add (S.breezeOp_lifts w g)

lemma breezeOp_relax (f : R.OSat S.dir d) (h : d ≤ e) :
    S.breezeOp w (f.relax h) = (S.breezeOp w f).relax ((STw.path p).monotone' h) := by
  apply (S.breezeOp_lifts w (f.relax h)).unique
  rw [(S.gust_laws ()).relax]
  exact (S.breezeOp_lifts w f).relax _

lemma breezeOp_comp (f : R.OSat S.dir d) (g : R.OSat S.dir e) :
    S.breezeOp w (f.comp g) =
      ((S.breezeOp w f).comp (S.breezeOp w g)).relax (map_add (STw.path p) d e).ge := by
  apply (S.breezeOp_lifts w (f.comp g)).unique
  rw [(S.gust_laws ()).comp]
  exact ((S.breezeOp_lifts w f).comp (S.breezeOp_lifts w g)).relax _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
