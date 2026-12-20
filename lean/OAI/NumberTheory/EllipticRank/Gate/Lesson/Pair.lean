module
public import OAI.NumberTheory.EllipticRank.LEX.Deploy
public import OAI.NumberTheory.EllipticRank.LEX.Skim

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open scoped Classical
variable {E : Env} {τ : E.Trace} {A B : Exact E.Ω}
variable {F G : Type} {f : E.Ω → F} {g : E.Ω → G}

lemma tap_pair_lo (d) : tap f d + tap g d ≤ tap (fun t => (f t,g t)) d :=
  Test.both (Test.exact_le.mpr fun _ _ a => congrArg Prod.fst (a.eq le_rfl))
    (Test.exact_le.mpr fun _ _ a => congrArg Prod.snd (a.eq le_rfl))

lemma tap_pair_hi (d) : tap (fun t => (f t,g t)) d ≤ tap f d + tap g d :=
  Test.exact_le.mpr fun _ _ a => Prod.ext (a.eq Test.fst_le) (a.eq Test.snd_le)

lemma H_taps (h : τ.Good A) (l : τ.Live A f) (m : τ.Live A g) :
    τ.H A (fun t => (f t,g t)) = τ.p (A.stamp 0 + (tap f 1 + tap g 1)) :=
  (h.read (l.pair m) 1).p_congr (add_le_add le_rfl (tap_pair_hi 1))
    (add_le_add le_rfl (tap_pair_lo 1))

lemma H_pair_eq {s : Finset E.Root}
    (h : τ.Good A) (j : (start s).Good B) (d : Disjoint τ.roots s)
    (l : τ.Live A f) (m : (start s).Live B g) :
    (τ.enlarge s).H (A+B) (fun t => (f t,g t)) = τ.H A f + (start s).H B g := by
  rw [H_taps (h.enlarge j d) (l.enlarge_left _ _) (m.enlarge_right _ _),
    Test.add_stamp, add_add_add_comm]
  exact (h.read l 1).enlarge_p (j.read m 1) d

variable {p : Station E.C G} (w : E.Seat p)

lemma H_self : (start {w.root}).H (tap w.sym) w.sym = E.rate p :=
  ((w.good 0).read .refl 1).p_congr
    (Test.both (Test.exact_mono zero_le_one) le_rfl) Test.snd_le
    |>.trans ((w.p_start 1).trans (one_mul _))

lemma H_fresh (h : τ.Good A) (n : w.root ∉ τ.roots) (l : τ.Live A f) :
    (τ.enlarge {w.root}).H (A + tap w.sym) (fun t => (f t,w.sym t)) = τ.H A f + E.rate p := by
  rw [H_pair_eq h (w.good 0) (by simpa) l .refl, H_self]
