module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Wallet
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Reel.Iridescent
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric

/-! Cancellation of sector fees on weight-homogeneous cuts. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Arith Shutter Filter
variable {B : Base} {G : Type} [Fintype G] [Coherent B.R]
variable {A T : B.R.Bundle} {S : SectorRay B G} [∀ i, (S.v i).canSpec.Good]
  {f : Mor A.gen T.gen} {ι : Type} [Fintype ι]

def SectorRay.rate (S : SectorRay B G) (c : ι → ℝ) (i) (z : ι → ℝ) :=
  ∑ j, S.fee (c j) (z j) i

omit [Fintype G] [Coherent B.R] [∀ i, (S.v i).canSpec.Good] in
lemma SectorRay.rate_add (c : ι → ℝ) (i) (w z : ι → ℝ) :
    S.rate c i (w + z) = S.rate c i w + S.rate c i z := by
  simp [rate,fee,mul_add,Finset.sum_add_distrib]

omit [Coherent B.R] [∀ i, (S.v i).canSpec.Good] in
lemma SectorRay.Good.rate_zero (q : S.Good) (c : ι → ℝ) (z : ι → ℝ) :
    ∑ i, S.rate c i z = 0 := by
  unfold SectorRay.rate
  rw [Finset.sum_comm]
  simp [fee, ←Finset.sum_mul,←Finset.mul_sum,q.balance]

variable {b : BaseGeo A.gen} {σ : Type*}
  (w : Warp b σ ι) (p : σ) (u : Tuck S A T f)

structure Radiance (c : ι → ℝ) (loss : ℝ) : Prop where
  band x : Stays S (b.band.pre x)
  vert j y : Stays S ((w.pair j).v.pre p y)
  hori j z : Stays S ((w.pair j).h.pre p z)
  localPay {l : Glimpse A.gen} {x} {y z : ι → ℝ}
    (bx : l.Value b.band.pre x)
    (vy : ∀ j, l.Value ((w.pair j).v.pre p) (y j))
    (hz : ∀ j, l.Value ((w.pair j).h.pre p) (z j))
    (read : ∀ j y, l.Reads ((w.pair j).v.pre p y))
    {i t} (ht : t < S.rate c i (fun j => x * y j + z j) - loss) :
    ∀ᶠ V in l.f, u.Pays i V t

private lemma exists_line {C : Ac} [Abel C] {Y : C}
    {l : Glimpse Y} {s} (L : Line Y s) (k : ∀ x, l.Reads (L.pre x)) :
    ∃ x, l.Value L.pre x :=
  Glimpse.exists_value L.mono _ _ L.bot L.top k

variable {w p u} {c : ι → ℝ} {loss : ℝ} [Complete B.R] [Nonempty ι]

lemma Radiance.earns (h : Radiance w p u c loss)
    (q : S.Good) {X : A.Cut}
    (k : ∀ j t, ((w.pair j).weight p t).Keeps X)
    {e} (he : loss < e) : u.Earns X (-e) := by
  let chart := {a : Shutter A.gen |
    Stays S a ∧ ∃ j, ((w.pair j).wall p).allows a}
  let support := {a | ∃ j t, a = (w.pair j).weight p t}
  apply Tuck.earns_local (c := chart) (d := support)
  · rintro b ⟨_,j,bj⟩ a ⟨_,i,ai⟩
    by_cases e : i = j
    · subst i
      exact Reel.wall_compat ai bj
    · exact w.across e (Reel.wall_panel ai) (Reel.wall_panel bj)
  · exact fun _ a => a.1
  · rintro _ ⟨j,t,rfl⟩
    refine ⟨?_,_,(w.pair j).weight_wall p t⟩
    intro i a d r
    exact (w.pair j).persists p (fun _ => h.band _ i a d r)
      (fun _ => h.vert _ _ i a d r) (fun _ => h.hori _ _ i a d r) _
  · rintro _ ⟨j,t,rfl⟩
    exact k ..
  · intro g read
    choose m mg using fun j => (w.pair j).exists_value p
      (g := g) (fun t => read _ ⟨j,t,rfl⟩)
    refine ⟨fun i => S.rate c i m - e, ?_, ?_⟩
    · rw [Finset.sum_sub_distrib,q.rate_zero]
      simp [Nat.card_eq_fintype_card,mul_comm]
    intro i l r read
    obtain ⟨x,bx⟩ := exists_line (l := l) b.band (fun t =>
      read _ ⟨h.band _,Classical.ofNonempty, fun _ a => a.2.2 t⟩)
    choose y vy using fun j => exists_line (l := l)
      ((w.pair j).v.line p) (fun t => read _ ⟨h.vert _ _, j, fun _ a => a.1 t⟩)
    choose z hz using fun j => exists_line (l := l)
      ((w.pair j).h.line p) (fun t => read _ ⟨h.hori _ _, j, fun _ a => a.2.1 t⟩)
    have e' : m = fun j => x * y j + z j :=
      funext fun j => ((mg j).refine r).unique ((w.pair j).value p bx (vy j) (hz j))
    exact h.localPay bx vy hz
      (fun j t => read _ ⟨h.vert _ _, j, fun _ a => a.1 t⟩)
      (by rw [←e']; exact sub_lt_sub_left he _)

lemma Radiance.degree [Nonempty G] [Excess B.R] (h : Radiance w p u c loss)
    (q : S.Good) {X : A.Cut} (hx : A.Rational X) (m : f.Monic)
    (k : ∀ j t, ((w.pair j).weight p t).Keeps X) :
    (A.d X).toReal - loss * rk X ≤ (T.d (f.push X)).toReal := by
  open _root_.Topology in
    have lim : Tendsto (fun e => (A.d X).toReal + -e * rk X)
        (𝓝[>] loss) (𝓝 ((A.d X).toReal + -loss * rk X)) :=
      ((show Continuous (fun e => (A.d X).toReal + -e * rk X) by fun_prop).tendsto _
        ).mono_left nhdsWithin_le_nhds
  rw [sub_eq_add_neg,←neg_mul]
  exact le_of_tendsto lim <| eventually_nhdsWithin_of_forall
    (fun _ e => (h.earns q k e).degree q m hx)

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp
