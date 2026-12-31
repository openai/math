module

public import OAI.NumberTheory.Langlands.DG.Cell.Move

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Cell

open Shape

variable {K : Shape}


open Filter

/-! Cell solver engine for (possibly nonlinear) pairs of equations.

Each pair of cochains p, q has two error cochains R, T we want to
make zero. Iteratively correct p,q. At ready edges (where the error already
vanishes on d and the reduced diagonal factors), one linear step should suffice:

* "variation": the effect of changing values on errors is computed
  by local linear maps P, when no change where no error.
* "feasible": local corrections killing errors exist.

Then a solution exists, respecting prescribed values and coefficient
constraints. Each iteration uses a global linear choice of local
corrections, by degreewise pseudoinverses of P. Convergence is
finite at each edge by conilpotence.
-/

variable {C : DGCat} {D : DGCat} {x y : K.Obj → C.Obj} {w z : K.Obj → D.Obj}

structure Problem (B : Base K) (U : Band x y) (V : Band w z) (m n : ℤ)
    (o : K.Co C x y) (l : K.Co D w z)
    (R : K.Co C x y → K.Co D w z → K.Co C x y)
    (T : K.Co C x y → K.Co D w z → K.Co D w z)
    (P : Coeff x y w z) : Prop where
  cont {p q p' q'} : Arrives m p p' → Arrives n q q' →
    Arrives (m+1) (fun i => R (p i) (q i)) (R p' q') ∧
    Arrives (n+1) (fun i => T (p i) (q i)) (T p' q')
  fixed {p q} : Holds B U m o p → Holds B V n l q →
    B.In (both (R p q) (T p q))
  feasible {p q} : Holds B U m o p → Holds B V n l q →
    Feasible U V m n P (R p q) (T p q)
  variation {p q u v} : Holds B U m o p → Holds B V n l q → Deg m u → Deg n v →

    ∀ {S}, Null S u → Null S v → ∀ {i j t} {a : K.edge i j}, Ready S t a →
    (val (R p q) a - val (R (p-u) (q-v)) a, val (T p q) a - val (T (p-u) (q-v)) a) =
    P i j (val u a,val v a)

variable {B : Base K} {U : Band x y} {V : Band w z} {m n : ℤ}
    {o : K.Co C x y} {l : K.Co D w z}
    {R : K.Co C x y → K.Co D w z → K.Co C x y}
    {T : K.Co C x y → K.Co D w z → K.Co D w z}
    {P : Coeff x y w z} (H : Problem B U V m n o l R T P)
include H

theorem Problem.step {p q} (hp : Holds B U m o p) (hq : Holds B V n l q) :
    let S := both (R p q) (T p q)
    ∃ p' q', Holds B U m o p' ∧ Holds B V n l q' ∧
      Null S (p-p') ∧ Null S (q-q') ∧ Advance S (both (R p' q') (T p' q')) := by
  intro S
  have d := H.cont (.const hp.deg) (.const hq.deg)
  obtain ⟨u,v,du,dv,bu,bv,nu,nv,e⟩ := move (H.feasible hp hq) d.1.deg d.2.deg
  refine ⟨p-u,q-v,hp.sub (H.fixed hp hq) du nu bu,hq.sub (H.fixed hp hq) dv nv bv,
    by simpa using nu, by simpa using nv, ?_⟩

  intro i j t a ha
  have h := (H.variation hp hq du dv nu nv ha).trans (e ha)
  rw [Prod.mk.injEq,sub_eq_self,sub_eq_self] at h
  exact h

theorem Problem.solve (ho : Deg m o) (hl : Deg n l) :
    ∃ p q, Holds B U m o p ∧ Holds B V n l q ∧ R p q = 0 ∧ T p q = 0 := by
  let A := {p // Holds B U m o p} × {q // Holds B V n l q}
  let s : A := (⟨o,.start ho⟩, ⟨l,.start hl⟩)
  let S (b : A) := both (R b.1.1 b.2.1) (T b.1.1 b.2.1)
  have hs (b : A) : ∃ c : A, Advance (S b) (S c) ∧
      Null (S b) (b.1.1-c.1.1) ∧ Null (S b) (b.2.1-c.2.1) := by
    obtain ⟨p,q,hp,hq,np,nq,a⟩ := H.step b.1.2 b.2.2
    exact ⟨(⟨p,hp⟩, ⟨q,hq⟩),a,np,nq⟩
  choose f hf using hs
  let b : ℕ → A := Nat.rec s (fun _ => f)
  have e {i j} (a : K.edge i j) := eventually_mem (fun i => S (b i))
    (fun _ k => H.fixed (b _).1.2 (b _).2.2 (B.point k))
    (fun i => (hf (b i)).1) a
  obtain ⟨p,hp⟩ := exists_limit (fun i => (b i).1.1) (fun _ => (b _).1.2.deg)
    (fun a => (e a).mono fun i hi => by

      have t := (hf (b i)).2.1 hi
      rw [map_sub, LinearMap.sub_apply,sub_eq_zero] at t
      exact t.symm)
  obtain ⟨q,hq⟩ := exists_limit (fun i => (b i).2.1) (fun _ => (b _).2.2.deg)
    (fun a => (e a).mono fun i hi => by
      have t := (hf (b i)).2.2 hi
      rw [map_sub, LinearMap.sub_apply,sub_eq_zero] at t
      exact t.symm)
  exact ⟨p,q, hp.holds (fun i => (b i).1.2), hq.holds (fun i => (b i).2.2),
    (H.cont hp hq).1.zero (fun a => (e a).mono fun _ h => h.1),
    (H.cont hp hq).2.zero (fun a => (e a).mono fun _ h => h.2)⟩

end Cell
end OAI.NumberTheory.Langlands.DG
