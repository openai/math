module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge.Lace
public import OAI.NumberTheory.Langlands.BUP.UltraAPI
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge.Stripe.StripeLaw
import OAI.NumberTheory.Langlands.DG.DMap.DMapExact

/-!
# Verification of the stripe pricing laws
-/

-- Avoid expensive elaborator projection unfolding on DG diagram endpoints
set_option backward.isDefEq.lazyProjDelta false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge
open _root_.CategoryTheory DG LatticeModifications Peak Filter Topology

namespace Stripe

variable (s : Stripe)

lemma fare {F G : Knot} {k r : ℝ}
    (g : G.Good k) {a : F.C ⟶ G.C} (p : F.Offers G a r)
    {X Y} (i : a.obj X ≅ Y) : s.read G Y = r • s.read F X :=
  (s.iso g.capped.charge i.symm).trans (s.shows g.capped.charge p.shows
    (fun X => by rw [p.pay, Complex.real_smul]) _)

lemma stitch {F G : Knot} {k : ℝ}
    {X Y} (e : Knot.Match k F X G Y) : s.read F X = s.read G Y := by
  induction e with
  | step _ h _ a _ _ i => rw [s.fare h a i, one_smul]
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh

variable [BUP.Law]

lemma joint {I : Type} {U : UFrame I} [U.CI] {k : ℝ}
    {F : I → Knot} (g : ∀ᶠ i in U.f, (F i).Good k) {G : Knot}
    {x y} (j : Knot.Joint U k F x G y) :
    Tendsto (fun i => s.read (F i) (x i)) U.f (𝓝 (s.read G y)) := by
  obtain ⟨L,m,V,h,p,w,i,e⟩ := j
  rw [← s.stitch e]
  refine (s.limit (W := fun i => (F i).pay)
    (g.mono (fun _ a => a.capped)) m h.capped p w).congr' ?_
  exact g.mono fun l a => s.iso a.capped.charge (i l).some.symm

open Limits in
omit [BUP.Law] in
lemma pair_map {A B : DGCat.{0}} [Stable A] [Stable B] (F : A ⟶ B) (X Y : A.Obj) :
    Nonempty (F.obj (X ⊞ Y) ≅ F.obj X ⊞ F.obj Y) := by
  have := preservesBinaryBiproducts_of_preservesBinaryProducts F.h
  exact ⟨F.h.mapBiprod X Y⟩

lemma ok {ι σ : Type} {S : Test ι} {L : Lab σ}
    {b : Branch S L} {z : σ → ℂ} {k : ℝ} (nn : 0 ≤ k) (t : b.Tied z k) (f) :
    (s.marker b z f).OK k (s.c k) where
  k_nn := nn
  c_nn := s.enn nn
  nn _ _ _ := s.nn _
  iso M g _ _ i :=
    s.iso (t.good M g.complete (f M g)).capped.charge
      ((b.showRep M _).h.mapIso i)
  bip M g X Y := by
    have h := (t.good M g.complete (f M g)).capped
    exact (s.iso h.charge (pair_map (b.showRep M (f M g)) X Y).some).trans (s.bip h _ _)
  tri M g _ _ _ _ _ a :=
    s.tri (t.good M g.complete (f M g)).capped
      ((b.showRep M (f M g)).exact a).ext
  display M g N h F u d X := by
    obtain ⟨_,o,i⟩ := t.display M N g.complete h.complete F u d (f M g) (f N h)
    exact s.fare (t.good N h.complete _) o (i X).some
  limit M g K m h X :=
    s.joint (Eventually.of_forall (fun i => t.good (M i) (g i).complete _))
      (t.joint M (fun i => (g i).complete) K m (fun i => f _ (g i)) (f _ h) X)

end Stripe

public theorem stripeLaw [BUP.Law] : StripeLaw where
  fare := Stripe.fare
  stitch := Stripe.stitch
  joint s := s.joint
  ok s := s.ok

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge
