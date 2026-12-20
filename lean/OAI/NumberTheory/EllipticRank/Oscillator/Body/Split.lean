module
public import OAI.NumberTheory.EllipticRank.Oscillator.Body.Wick

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

open Arena.Pt

variable {A : Arena topS} {E : EC.Env} {V : A.Obj}
variable {B C D : Obj.{0}}

variable {I : Obj.{0}} {a b : Vec I}

open Classical in
@[internal] private def restrict (a : Vec I) (s : IPred I) : Vec I :=
  ★(fun i => if s i then a i else 0)

private theorem InBox.restrict (h : InBox a) (s : IPred I) : InBox (restrict a s) := by
  standardize with h; intro i; beta_reduce; split
  · apply h
  · rw [abs_zero]; exact (abs_nonneg _).trans (h i)

namespace Quarry

open IPred
variable [f : HFinite I] {q : Quarry E V}
variable {X : Source E ⟶ᵢ I ⟶ᵢ B} {Y : Source E ⟶ᵢ C} {r s : V.Pt}

theorem Warm.cross_ge (k : q.Warm Y r) (w : Wick q.toGourd X Y) (h : InBox a) :
    0 ≤ r.pair (w.run a) := by
  have := w.small_type
  let f' (s : IPred I) := -r.pair (w.run (restrict a s))
  have e (s : IPred I) (i : I) (hi : i ∉ s) : f' (plus i s) ≤ f' s := by
    let u : IPred I := ★(fun j => j = i)
    have wi := w.i; have wx := w.x; have wb := w.key
    have ci : Broad i := by
      apply broad_info wi
      have p := w.small
      have : info I ≤ hcard I := by
        standardize; cases Nat.card I <;> simp; exact Real.log_le_self (by positivity)
      trop [info_nonneg I]

    have pos : 0 ≤ r.pair (w.run (bulb u)) := by
      rw [w.bulb]
      exact k.pos (by brief)
    have neg : 0 ≤ r.pair (w.run (minus (bulb u))) :=
      k _ (fun _ _ d z => by rw [pair_comm]; exact w.ortho u d z)
    unfold f'
    rw [neg_le_neg_iff]
    have step (p : ℝˢ) (hp : 0 ≤ p) (mp : topS.Mod p) (d : Vec I)
        (hd : InBox d) (ge : 0 ≤ r.pair (w.run d))
        (comb : ∀ j, restrict a (plus i s) j = 1*restrict a s j + p*d j) :
        r.pair (w.run (restrict a s)) ≤ r.pair (w.run (restrict a (plus i s))) := by
      rw [w.combine (h.restrict s) hd (h.restrict _) comb,Scale.res_one,one_smul_pt]
      apply le_trans _ (pair_superadd_right ..)
      apply le_add_of_nonneg_right
      rw [pair_smul]
      exact mul_nonneg (le_max_right ..) ge
    rcases le_total 0 (a i) with p | p
    · apply step _ p (by trop [h i]) _ (bulb_inBox u) pos
      standardize with hi; intro j; by_cases h : j = i <;> simp [h,hi]; split <;> split <;> grind
    · apply step _ (neg_nonneg_of_nonpos p) (by trop [h i]) _ (bulb_inBox u).minus neg
      standardize with hi; intro j; by_cases h : j = i <;> simp [h,hi]; split <;> split <;> grind
  have t := ipred_telescope f' e

  unfold f' at t
  rw [show restrict a fullP = a from by standardize; funext; simp,
    w.zero (a:=restrict a emptyP) (by standardize; simp)] at t
  simpa using t

theorem Warm.split (k : q.Warm Y r) (w : Wick q.toGourd X Y) (h : InBox a) :
    Split (w.run a) (w.run (minus a)) r :=
  (w.antipode h).split (add_nonneg (k.cross_ge w h) (k.cross_ge w h.minus))

theorem Warm.cross (k : q.Warm Y r) (w : Wick q.toGourd X Y) (h : InBox a) :
    r.pair (w.run a) = 0 := by
  cash [(k.split w h).score,k.cross_ge w h,k.cross_ge w h.minus]

theorem span_pos {X : Source E ⟶ᵢ B} (h : hIndep X Y)
    (x : WideArrow X) (y : WideArrow Y) :
    ∃ v, Poles (q.pos X) v ∧ ∀ r, q.Warm Y r →
      Split (q.pos X) v r ∧ r.pair (q.pos X) = 0 := by
  let J : Obj := fixed Unit
  let z : Source E ⟶ᵢ J ⟶ᵢ B := ★(fun p _ => X p)
  have m : hMutual z := by
    standardize
    exact (Mutual.of_uniform (Uniform.equiv (Equiv.funUnique Unit _).symm)).of
      (fun _ _ _ e => congrArg X e)
  obtain ⟨w⟩ := q.gold.wick (I:=J)
    (by have : (hcard J : ℝˢ) = 1 := by standardize; simp
        trop)
    (by brief) (h.of (by standardize; exact fun _ _ e => funext fun _ => e) (.refl _))
    m (by brief) y (by brief)
  have f := w.bulb fullP
  have j : hSame (face z fullP) X := by
    standardize; exact ⟨fun _ _ e => funext fun _ => e,fun _ _ e => congrFun e ⟨(),trivial⟩⟩
  rw [← q.pos_same j, ← f]
  have t := bulb_inBox (I:=J) fullP
  exact ⟨_,w.antipode t, fun _ k => ⟨k.split w t,k.cross w t⟩⟩
