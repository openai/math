module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Canopy.Valid
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Simplex.Thread

/-!
# Prism and cup commutator are arithmetic boundaries

Apply the acyclic-models homotopy (`Thread`) at each fiber. Relatedness for
path-families of vertices, and for pairs matched by an arithmetic turn,
is preserved. Thus the fiberwise primitives directly give global arithmetic
cochains. This works even for noncontinuous turns and requires no
choice/decomposition into geometric connected components.
-/

section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray

open Plate

namespace Canopy

open CategoryTheory Common
open scoped Analytic

variable {k l : Type} [Field k] [Field l] {B : Vista k} {C : Vista l}
variable {X X' X'' : QP k}
variable {P : Canopy B X} {Q : Canopy B X'} {R : Canopy B X''}
variable {f : X ⟶ X'} {f' : X' ⟶ X''}
variable {A : Type} [CommRing A]
variable {τ σ : GalAbs k →* A} {m n : ℕ}

open Simplex

private abbrev Fbr (P : Canopy B X) (x) := {y // P.map y = x}

private def strand (P : Canopy B X) (a : P.net A) (n : ℕ) (x) :
    Strand A (Fbr P x) (n+1) :=
  fun v => Net.val a n (.over x v)

private def Walk (P : Canopy B X) {x y} (γ : Path x y) (a : Fbr P x) (b : Fbr P y) :=
  ∃ w : Path a.val b.val, ∀ t, P.map (w t) = γ t

private def Bent (P : Canopy B X) (t : B.Turn) {x y} (a : Fbr P x) (b : Fbr P y) :=
  t.on _ a.val = b.val

private lemma splice_walk (a : P.net A) (n) {x y} (γ : Path x y) :
    Splice (Walk P γ) 1 (strand P a n x) (strand P a n y) := by
  intro v v' h
  choose w hw using h
  rw [one_mul]
  symm
  apply Net.steady
  exact ⟨{
    toFun := fun t => ⟨γ t,fun i => w i t,fun i => hw i t⟩
    continuous_toFun := Arrayed.continuous_iff.mpr
      ⟨γ.continuous,fun i => (w i).continuous⟩
    source' := Arrayed.ext γ.source (funext fun i => (w i).source)
    target' := Arrayed.ext γ.target (funext fun i => (w i).target)
  }⟩

private lemma splice_bent {a : P.net A} (h : P.Respects τ a) (n) (t : B.Turn) {x y} :
    Splice (Bent P t) (τ t.res) (strand P a n x) (strand P a n y) := by
  intro v v' e
  have eq : P.turn t (.over x v) = .over y v' := Arrayed.ext_v e
  unfold strand
  rw [← eq,h]

private lemma strand_closed {a : P.net A} (h : P.Valid n τ a) (x) :
    δ (strand P a n x) = 0 :=
  funext fun v => Net.cycle_iff.mp h.cycle n (.over x v)

private lemma strand_ext {a b : P.net A} (ha : (P.net A).Deg n a) (hb : (P.net A).Deg n b)
    (e : ∀ x, strand P a n x = strand P b n x) : a = b :=
  Net.ext_deg n ha hb (fun t => congrFun (e t.x) t.fiber)

private lemma of_strands (a : ∀ x, Strand A (Fbr P x) (n+1))
    (hs : ∀ x y (γ : Path x y), Splice (Walk P γ) 1 (a x) (a y))
    (ht : ∀ x y (t : B.Turn), Splice (Bent P t) (τ t.res) (a x) (a y)) :
    ∃ c : P.net A, (P.net A).Deg n c ∧ P.Respects τ c ∧ ∀ x, strand P c n x = a x := by
  let g (v : Tuple P.map n) := a v.x v.fiber
  have hg : Steady g := by
    rintro v v' ⟨γ⟩
    exact ((hs _ _ (γ.map Arrayed.continuous_x)
      (v := v.fiber) (v' := v'.fiber) (fun i =>
        ⟨γ.map (Arrayed.continuous_v i), fun t => (γ t).w i⟩)).trans (one_mul _)).symm
  refine ⟨Net.single n g hg, Net.deg_single ..,
    .of_deg n (Net.deg_single ..) (fun t v => ?_),
    fun x => funext fun i => Net.val_single_apply ..⟩
  rw [Net.val_single_apply, Net.val_single_apply]
  exact ht v.x (t.on X v.x) t (v := v.fiber) (v' := (P.turn t v).fiber) (fun _ => rfl)

private lemma thread_fuse (f : X ⟶ X')
    (T : ∀ x, Thread A (Fbr Q (B.map f x)) (Fbr P x) m)
    (hw : ∀ x y (γ : Path x y), (T x).Ties (T y)
      (Walk Q (γ.map (f.hom.continuous_app _))) (Walk P γ) 1 1)
    (hb : ∀ x y (t : B.Turn), (T x).Ties (T y)
      (Bent Q t) (Bent P t) (τ t.res) (σ t.res))
    {a : Q.net A} (ha : Q.Valid n τ a)
    {b c : P.net A} (hd : (P.net A).Deg (m+n : ℕ) (b-c))
    (e : ∀ x, strand P (b-c) (m+n) x = (T x).D n (strand Q a n _)) :
    P.Fuse σ b c := by
  cases n with
  | zero =>
    refine ⟨0,.zero,?_⟩
    rw [map_zero]
    symm
    exact strand_ext hd (DG.deg_zero ..) fun x =>
      (e x).trans ((T x).D_zero _ (strand_closed ha _))
  | succ n =>
    obtain ⟨u,hu,ht,eu⟩ := of_strands (n := m+n) (τ := σ)
      (fun x => (T x).H (n+1) (strand Q a (n+1) _))
      (fun x y γ => (T x).splice_H _ (hw x y γ).foot (hw x y γ).op _ (splice_walk ..))
      (fun x y t => (T x).splice_H _ (hb x y t).foot (hb x y t).op _ (splice_bent ha.respects ..))
    refine ⟨u,ht,strand_ext (hu.d.cast (by omega)) hd fun x => ?_⟩
    rw [e]
    change δ (strand P u (m+n) x) = _
    rw [eu, Thread.delta_H _ _ _ (strand_closed ha _)]

private def step (u : P.Lift Q f) (x) (y : Fbr P x) : Fbr Q (B.map f x) :=
  ⟨u.g y.val, (u.w _).trans (congrArg _ y.prop)⟩

private lemma step_walk (u : P.Lift Q f) {x y} (γ : Path x y) {v : Fbr P x} {w : Fbr P y}
    (h : Walk P γ v w) :
    Walk Q (γ.map (f.hom.continuous_app _)) (step u x v) (step u y w) := by
  obtain ⟨p,h⟩ := h
  exact ⟨p.map u.continuous,fun t => (u.w _).trans (congrArg _ (h t))⟩

private lemma step_bent (u : P.Lift Q f) (t : B.Turn) {x y} {v : Fbr P x} {w : Fbr P y}
    (h : Bent P t v w) :
    Bent Q t (step u x v) (step u y w) :=
  (u.turn _ _).trans (congrArg _ h)

private lemma strand_diff (u v : P.Lift Q f) (a : Q.net A) (e : n=m) (x) :
    strand P (u.pull A a - v.pull A a) m x =
      Thread.diff (step u x) (step v x) (congrArg Nat.succ e) (strand Q a n _) := by
  subst m
  funext w
  unfold strand Lift.pull
  rw [Net.val_sub,Net.val_pull,Net.val_pull]
  rfl

public lemma Valid.prism {a : Q.net A} (ha : Q.Valid n τ a) (u v : P.Lift Q f) :
    P.Fuse τ (u.pull A a) (v.pull A a) :=
  thread_fuse f (fun x => Thread.prism (step u x) (step v x))
    (fun _ _ γ => Thread.ties_prism (fun _ _ => step_walk u γ) (fun _ _ => step_walk v γ))
    (fun _ _ t => Thread.ties_prism (fun _ _ => step_bent u t) (fun _ _ => step_bent v t))
    ha (((ha.pull u).deg.sub (ha.pull v).deg).cast (by omega))
    (strand_diff u v a (by omega))

public lemma Valid.skew {a b : P.net A} (ha : P.Valid n τ a) (hb : P.Valid m σ b) :
    P.Fuse (τ * σ) (P.cup A a b) (tw (n*m : ℕ) (P.cup A b a)) := by
  refine thread_fuse (𝟙 X) (fun x => Thread.skew _ (strand_closed hb x))
    ?_ (fun _ _ t => Thread.ties_skew _ _ (splice_bent hb.respects ..))
    ha (((ha.cup hb).deg.cast (by omega)).sub ((hb.cup ha).deg.tw _))
    (fun x => ?_)
  · intro x y γ
    have h := Thread.ties_skew (c := 1) (strand_closed hb x) (strand_closed hb y)
      (splice_walk b m γ)
    rw [one_mul] at h
    exact h
  · funext v
    unfold strand Canopy.cup
    rw [Net.val_sub,Net.val_tw,Net.val_cup (Nat.add_comm n m) ha.deg,
      Net.val_cup rfl hb.deg,Net.tw_nat]
    rfl

end Canopy
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray
