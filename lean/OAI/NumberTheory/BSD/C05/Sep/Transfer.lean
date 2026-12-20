module

public import OAI.NumberTheory.BSD.C05.Sep.Tests
public import OAI.NumberTheory.BSD.Cat.Link
public import OAI.NumberTheory.BSD.Cat.Ultra.Link
import OAI.NumberTheory.BSD.Cat.Ultra.Limit
import OAI.NumberTheory.BSD.Cat.Ultra.Single
import OAI.NumberTheory.BSD.Cat.Ultra.Matrix

/-!
# Permanence of separation

Good stages transport through exact rank-preserving functors. Also through
rank limits provided the schedule is uniform, and the transport admits
families of unit-volume objects.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.Sep

open C02 (Slot)
open ShaFiniteness HeckeWeil.AR ShaFiniteness.Stage ShaFiniteness.Stage.Obj
open Filter Topology

variable {A : Slot} {s : Schedule} {n : ℕ}

section Transport

variable {ι : Type*} {C : ι → Stage} {D : Stage}
variable [∀ i, (C i).Rational] [D.Rational]
variable {P : Transport C D} {u : Ultrafilter ι}
variable {X : ∀ i, (C i).Obj} {x : D.Obj}

open Transport.Link

theorem Gate.rel_act (g : Gate A) (l : P.Link X x) :
    let L := pi (fun _ : g.k => pi (fun _ : A => l))
    L.relHom L (fun i => g.act (X i)) (g.act x) := by
  dsimp only [Gate.act, matrix]
  apply rel_matrix
  intro _ _
  apply rel_matrix
  intro _ _
  exact rel_rat l _

variable [P.Exact]

theorem Gate.tendsto_disp (g : Gate A) (h : P.Limit u) (l : P.Link X x)
    {U : ∀ i, Fin n → ((C i).copies A (X i)).Cut} {V : Fin n → (D.copies A x).Cut}
    (k : ∀ j, (pi (fun _ : A => l)).relCut (fun i => U i j) (V j)) :
    Tendsto (fun i => g.disp s (U i)) (u : Filter ι) (𝓝 (g.disp s V)) := by
  dsimp only [Gate.disp]
  apply tendsto_const_nhds.mul
  apply Tendsto.sqrt
  apply Tendsto.div_const
  apply tendsto_const_nhds.mul
  apply tendsto_finsetSum
  intro j _
  apply tendsto_finsetSum
  intro j' _
  have K (a) := rel_pi_cut (fun _ : g.k => k a)
  apply Tendsto.sub
  · simpa only [Pi.one_apply, one_mul] using h.tendsto_len ((K j).inf (K j'))
  · simpa only [Pi.one_apply, one_mul] using
      h.tendsto_len ((K j).inf ((g.rel_act l).map (K j')))

theorem Good.transport (h : P.Limit u)
    (ha : ∀ (X : ∀ i, (C i).Obj), (∀ i, (X i).vol = 1) → P.adm X)
    (hG : ∀ i, Good (C i) s) : Good D s := by
  intro r hr n hn
  choose X U vol anti low up using fun i => hG i r hr n hn
  let a := ha X vol
  let l := P.root a
  let L := pi (fun _ : r.D => l)
  let V := fun j => L.cut (fun i => U i j)
  have k (j) : L.relCut (fun i => U i j) (V j) := rfl
  have kt (g : Gate r.D) := g.tendsto_disp (s := s) h l k
  refine ⟨P.obj a, V, ?_, fun j j' hj => L.cut_mono (fun i => anti i hj), ?_, ?_⟩
  · exact tendsto_nhds_unique (h.tendsto_obj a) (by
      simp only [Pi.one_apply, one_mul, vol]; exact tendsto_const_nhds)
  · exact ge_of_tendsto' ((kt _).add tendsto_const_nhds) low
  · intro j
    exact le_of_tendsto' (kt _) (fun i => up i j)

end Transport

section AddFun

variable {C D : Stage}

private theorem transport_pi {F : AddFun C D} {I : Type} [Finite I]
    {X : I → C.Obj} {Y : I → D.Obj} (k : ∀ i, F.Link (X i) (Y i)) :
    (AddFun.Link.pi k).transport = Transport.Link.pi (fun i => (k i).transport) :=
  Transport.Link.eq_pi _ (fun i => AddFun.Link.rel_eval k i)

variable [C.Rational] [D.Rational]

theorem Gate.disp_map (g : Gate A) {F : AddFun C D} [F.Exact] [F.Vol]
    {X : C.Obj} {Y : D.Obj} (l : F.Link X Y)
    {U : Fin n → (C.copies A X).Cut} {V : Fin n → (D.copies A Y).Cut}
    (h : ∀ i, (AddFun.Link.pi (fun _ : A => l)).relCut (U i) (V i)) :
    g.disp s V = g.disp s U :=
  tendsto_nhds_unique
    (g.tendsto_disp (F.transport_limit (pure ())) l.transport (U := fun _ => U)
      (fun i => by rw [← transport_pi (fun _ : A => l)]; exact h i))
    tendsto_const_nhds

theorem Good.map (F : AddFun C D) [F.Exact]
    (hvol : ∀ X, (F.obj X).vol = X.vol) (h : Good C s) :
    Good D s :=
  letI : F.Vol := ⟨hvol⟩
  Good.transport (F.transport_limit (pure ())) (fun _ _ => trivial) (fun _ => h)

theorem Admissible.map (F : AddFun C D) [F.Exact]
    (hvol : ∀ X, (F.obj X).vol = X.vol) (h : Admissible C) :
    Admissible D :=
  let ⟨_, g⟩ := h
  (g.map F hvol).admissible

end AddFun

end OAI.NumberTheory.BSD.Sep
