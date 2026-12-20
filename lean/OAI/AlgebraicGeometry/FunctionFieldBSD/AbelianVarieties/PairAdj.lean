module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.Slice
public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.Kernel

/-!
# Pair adjunction
-/

@[expose] public noncomputable section

open CategoryTheory _root_.AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp

open OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods

variable {S : Scheme.{0}} {A D B E C F : AGp S}

structure PairAdj (P : Bi A D) (Q : Bi B E) (f : A ⟶ B) (g : E ⟶ D) : Prop where
  eval {X : Scheme} {s : X ⟶ S} (x : Sec A s) (y : Sec E s) :
    P.eval x (Sec.map g y) = Q.eval (Sec.map f x) y

namespace PairAdj

variable {P : Bi A D} {Q : Bi B E} {R : Bi C F} {f : A ⟶ B} {g : E ⟶ D}

lemma iff_pull :
    PairAdj P Q f g ↔ P.pull (𝟙 _) g = Q.pull f (𝟙 _) := by
  constructor
  · intro h
    exact Bi.ext fun x y => by rw [Bi.eval_pull,Bi.eval_pull,Sec.map_id,Sec.map_id,h.eval]
  · intro h
    refine ⟨fun x y => ?_⟩
    simpa using congrArg (fun T => Bi.eval T x y) h

lemma comp (h : PairAdj P Q f g) {i : B ⟶ C} {j : F ⟶ E} (k : PairAdj Q R i j) :
    PairAdj P R (f ≫ i) (j ≫ g) where
  eval x y := by rw [Sec.map_comp,h.eval,k.eval,Sec.map_comp]

lemma killed (h : PairAdj P Q f g) (p : IsBi A D P)
    {H : AGp S} {j : H ⟶ E} (hj : IsKernel j g) :
    (Q.pull (𝟙 _) j).pull f (𝟙 _) = 0 :=
  Bi.ext fun x y => by
    rw [Bi.eval_pull,Bi.eval_pull,Sec.map_id,Sec.map_id, ← h.eval, ← Sec.map_comp, hj.comp,
      Sec.map_zeroHom,p.zero_right,Bi.eval_zero]

lemma adj_n (p : IsBi A D P) (n : ℕ) :
    PairAdj P P (n • 𝟙 _) (n • 𝟙 _) where
  eval x y := by simp only [Sec.map_nsmulHom,Sec.map_id,p.nsmul_left,p.nsmul_right]

lemma base {T : Scheme} {u : T ⟶ S} {A' D' B' E' : AGp T} {f' : A' ⟶ B'} {g' : E' ⟶ D'}
    {a : Cart u A' A} {d : Cart u D' D} {b : Cart u B' B} {e : Cart u E' E}
    (h : PairAdj P Q f g) (hf : a.Comm b f' f) (hg : e.Comm d g' g) :
    PairAdj (P.base a d) (Q.base b e) f' g' where
  eval x y := by
    rw [Bi.eval_base _ _ _ rfl, Bi.eval_base _ _ _ rfl, Sec.cart_natural _ _ _ _ _ hf,
      Sec.cart_natural _ _ _ _ _ hg, h.eval]

end PairAdj

lemma Bi.Faithful.hom_ext {P : Bi A D} (p : P.Faithful) {f g : B ⟶ D}
    (h : ∀ {X : Scheme} {s : X ⟶ S} (x : Sec A s) (y : Sec B s),
      P.eval x (Sec.map f y) = P.eval x (Sec.map g y)) :
    f = g := by
  have e : Sec.map f (Sec.identity B) = Sec.map g (Sec.identity B) :=
    p _ _ fun t w x => by rw [Sec.pull_map,Sec.pull_map,h]
  exact alg_injective (SFT.Hom.ext (by simpa using congrArg Sec.hom e))

lemma PairAdj.unique {P : Bi A D} (p : P.Faithful) {Q : Bi B E} {f : A ⟶ B} {g j : E ⟶ D}
    (h : PairAdj P Q f g) (k : PairAdj P Q f j) : g = j :=
  p.hom_ext (fun x y => by rw [h.eval,k.eval])

lemma Cart.Comm.natural_multiple {T : Scheme} {A' B' : AGp T} {u : T ⟶ S}
    {a : Cart u A' A} {b : Cart u B' B} {f' : A' ⟶ B'} {f : A ⟶ B} (h : a.Comm b f' f)
    (n : ℕ) : a.Comm b (n • f') (n • f) := by
  rw [← h.liftMap_eq, ← show a.liftMap b (n • f) = n • a.liftMap b f from map_nsmul (a.liftHom b) n f]
  exact a.comm_liftMap ..

end OAI.NumberTheory.Transcendence.AGp
