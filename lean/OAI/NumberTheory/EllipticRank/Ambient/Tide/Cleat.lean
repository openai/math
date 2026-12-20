module

public import OAI.NumberTheory.EllipticRank.Ambient.Tide.Siren
public import OAI.NumberTheory.EllipticRank.Ambient.Marina.Sounding
public import OAI.NumberTheory.RankCircuits.Rectangle.Deck.Ink
public import OAI.NumberTheory.RankCircuits.Rectangle.Probe.Digit

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open NumberField WPrism DeskTheory Gate Gems FQ
open Flow (Test)

namespace Scenery
variable (z : Scenery) {p : Nat.Primes} (A : z.Port p)
  {I T : Type} [Finite I] [Finite T]

omit [Finite I] in
lemma quay_crates (j : ℕ) (v) :
    z.quay A (A.crates j I) v =
      (z.horn A v).pad j (I × Arch z.K) := by
  funext i
  let c : A.Chip := ⟨v,i⟩
  rw [quay, Atlas.crates, c.P.trace_crate ⟨j,c.D.d⟩, Pane.flat_plinth]
  rfl

variable [Laws z.theater.P]

lemma cleat {w : ℝ} {j : ℕ} (hj : j ≤ A.k) (bw : w+2 ≤ j * ell p)
    {s c x} (h : z.Focus (T := T) (I := I) s w c x)
    {α : Type} (g : c.Ω → α) (v : FinEmb z.K p) :
    Pays c v (z.klaxon A (A.crates j I) v z.scanTime x)
      (Test.exact z.scanTime g) 0 := by
  let := Fintype.ofFinite T
  let := Fintype.ofFinite I
  rw [klaxon_eq, z.quay_crates]
  let t (a : T) : Sheet z.scene p c.Ω :=
    Test.exact z.scanTime (digit p j ∘ (fun i => x i a))
  have nn : 0 ≤ z.scanTime := by
    unfold scanTime
    have := z.depth_fit.1; positivity
  refine Pays.smaller (Pays.gratis (f := t) (fun a => ?_) Finset.univ) (Test.exact_le.mpr ?_)
  · apply ((z.horn A v).pad_free (A.fits v _) nn (fun i => x i a) hj).enlarge
    exact Test.le_total (fun b => (z.horn A v).scan _ (fun i => x i b) _) _
  · intro i k ag
    refine congrArg g (h.inj (funext fun a => funext fun r => Tin.mod_inj ?_
      (congrFun (ag.eq (Test.le_total t a)) r)))
    apply (abs_sub _ _).trans_lt
    apply (add_le_add (h.box i a r) (h.box k a r)).trans_lt
    suffices Real.exp (w+2) ≤ (↑(p.val^j : ℕ) : ℝ) by
      refine lt_of_lt_of_le ?_ this
      rw [Real.exp_add]; nlinarith [Real.exp_pos w,Real.add_one_le_exp 2]
    apply (Real.exp_le_exp.mpr bw).trans
    rw [Real.exp_nat_mul,WPrism.ell, Real.exp_log (prime_pos p), Nat.cast_pow]

end Scenery

namespace Production
variable (P : Production) {p : Nat.Primes} {R : P.Shape} {r : Voice R}

lemma tap_heard (hp : p ∈ P.primes) {S} (g : R.Hom S) (x : P.Ore R)
    (v : FinEmb P.K p) :
    P.earshot x (P.frame.tap r g) v = Test.exact P.scanTime (P.hear x g) := by
  simp [earshot, hp]
  rw [Frame.tap,Test.exact_shift,Test.exact_retime,
    Test.exact_pull,zero_add,mul_comm]
  apply congrArg (Test.exact _)
  funext i a
  change g (r.cast (r.code (P.call x i)) a) = _
  rw [Voice.cast_code]

variable [Laws P.theater.P]

lemma siren_cleat (hp : p ∈ P.primes) {A : P.Port p}
    {T I : Type} [Finite I] [Finite T]
    {x : P.Ore R} {f : P.BandRead T I r} {j : ℕ} {w}
    (hj : j ≤ A.k) (bw : w+2 ≤ j * ell p)
    {s} (h : P.Focus s w (P.floor x) (P.broadcast x f)) :
    P.Bonus x p (P.siren A f (A.crates j I)) (P.frame.tap r LinearMap.id) := by
  intro v
  rw [P.tap_heard hp,P.siren_heard _ _ _ hp]
  exact P.cleat _ hj bw h _ v

end Production

end OAI.NumberTheory.EllipticRank.Casting
