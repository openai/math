module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Bay.Lake
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Surf.Wave
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Surf.Turn

/-!
# A WalkOffice

A paid transport on the Lake has the right degree and is natural
across tests on account of the defining tile rule. Hence like any
other such Flow, it descends to Sat on each pond. The equations follow
by realization from the equations on the Lake.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open _root_.CategoryTheory CategoryTheory P3 P2 SharedCat Surf Disk Common Hodge
open scoped SharedCat.Cut

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]

variable {R : Realization} [R.World] {I : Type} [Finite I] [LinearOrder I]
variable {S : Sense R p I} {x y : I} {E E' : Cut Seam}
variable {ps qs : List (Cut (SBase p I))} {P P' : Cut (SBase p I)}

namespace Sense
open Patch Space

variable {j : Job p ι}

lemma Walk.bay (w : S.Walk x y E ps j P) : S.Bay x y E :=
  ⟨w.ne,w.compact⟩

namespace Bay

variable (b : S.Bay x y E)

/-- The paid transport as a Flow. -/
def step (j : Job p ι) (P : Cut (SBase p I)) : Matrix ι ι b.Flow :=
  .of fun i k r => (b.sh r).M j P i k

lemma ready (w : S.Walk x y E ps j P) (r) : (b.sh r).Ready j P :=
  ⟨w.valid,w.budget⟩

lemma natural_step (w : S.Walk x y E ps j P) (i k) :
    b.Natural (b.step j P i k) := by
  intro r t h v
  have event (u v : b.Lake t)
      (eq : ∀ᶠ s in tiles Set.univ, (b.sh t).ops.proj s u = (b.sh t).ops.proj s v) : u = v := by
    have c := event_glue (b.sh t).ops.proj .univ (fun x => x u = x v) rfl
      (fun _ _ a b => congrArg₂ (·+·) a b) eq
    simpa using c
  obtain ⟨_,paid,-⟩ := w.budget
  change b.leMap h ((b.sh r).M j P i k v) = (b.sh t).M j P i k _
  apply event
  filter_upwards [tiles_table b.compact w.valid paid Set.univ,tiles_basic Set.univ]
  rintro s ⟨g⟩ ⟨m,-⟩
  apply (b.sh t).xPow_injective g.r
  rw [← leMap_proj,← leMap_xPow,← Map.mul_apply ((b.sh r).ops.proj s),
    ← Map.mul_apply,(b.ready w r).rule m g,Map.mul_apply,Map.map_shift,leMap_roof]
  exact Map.congr_fun ((b.ready w t).rule m g i k).symm _

structure Executes (w : S.Walk x y E ps j P)
    (M : Matrix ι ι (Sat (S.pond ps) (S.pond ps) P.val)) : Prop where
  step (i k) : b.Realizes w.toWade (b.step j P i k) (M i k)

lemma exists_executes (w : S.Walk x y E ps j P) :
    ∃ M, b.Executes w M := by
  choose A hA using fun i k =>
    Natural.exists_realizes (b.natural_step w i k) (fun r => (b.ready w r).degree i k) w.toWade
  exact ⟨.of A,⟨hA⟩⟩

def drift (j : Job p ι) (P : Cut (SBase p I)) (u v : ι → Spume p S.n) (i : ι) : b.Flow :=
  fun r => (b.sh r).drift j P u v i

lemma drift_eq (u v : ι → Spume p S.n) (i : ι) :
    b.drift j P u v i =
      (∑ k, b.step j P i k * j.o.src (b.west (u k)) (b.east (v k))) -
        b.shift P * j.o.dest (b.west (u i)) (b.east (v i)) := by
  funext r
  rw [drift,Shallows.drift,Pi.sub_apply,Finset.sum_apply]
  cases j.o <;> rfl

namespace Executes

variable {b} {w : S.Walk x y E ps j P}
variable {M : Matrix ι ι (Sat (S.pond ps) (S.pond ps) P.val)}

lemma drift (h : b.Executes w M) (u v : ι → Spume p S.n) (i : ι) :
    b.Realizes w.toWade (b.drift j P u v i)
      ((∑ k, (M i k).prepend (j.o.src (S.pondAct x w.left (u k)) (S.pondAct y w.right (v k)))) -
        (Sat.ofNat (j.o.dest (S.pondAct x w.left (u i)) (S.pondAct y w.right (v i)))).relax P.2) := by
  rw [drift_eq]
  exact Realizes.sub
    (Realizes.sum (fun k => (h.step i k).prepend (b.src_models _ _ _ _)))
    (Realizes.fee (b.dest_models _ _ _ _) P)

lemma follows (h : b.Executes w M) {s} {u v : ι → Spume p S.n}
    (e : ∀ i r z, b.out r w.toWade
      ((((b.sh r).ops.proj s) * (b.sh r).drift j P u v i) z) = 0) :
    w.Follows s M u v := by
  intro i
  have aux (f g : Sat (S.pond ps) (S.pond ps) P.val) (a : End (S.pond ps)) :
      (f-g).append a = f.append a - g.append a :=
    Sat.ext fun _ _ _ => Preadditive.sub_comp ..
  rw [← sub_eq_zero,← aux]
  exact ((h.drift u v i).append (b.proj_models _ s)).eq_of_out Realizes.zero
    (fun r z => (e i r z).trans (map_zero _).symm)

lemma spec (h : b.Executes w M) : w.Spec M where
  x_comm i k a := (h.step i k).append_comm (b.west_models _ a)
    (funext fun r => (b.ready w r).x i k a)
  y_comm i k a := (h.step i k).append_comm (b.east_models _ a)
    (funext fun r => (b.ready w r).y i k a)
  proj_comm i k s := (h.step i k).append_comm (b.proj_models _ s)
    (funext fun r => (b.ready w r).proj i k s)
  glaze m _ _ g := h.follows fun i r z => by
    rw [(b.ready w r).glaze m g i,Map.zero_apply,map_zero]
  shines kd hz _ _ _ m u _ _ xa yb := h.follows fun i r z => by
    obtain ⟨q,hq⟩ := (b.ready w r).shines m hz u xa yb i
    rw [hq,Map.mul_apply,Map.map_shift]
    exact Map.congr_fun (test_shift_zero _ (Obj.eval r) _ kd) _

lemma raise (h : b.Executes w M) (l : P ≤ P') {M'} (h' : b.Executes (w.raise l) M')
    (i k) :
    (M i k).relax (show P.val ≤ P'.val from l) = M' i k := by
  apply ((h.step i k).relax l).eq (h'.step i k)
  funext r
  exact ((b.ready w r).shift (Cut.diff l) i k).trans (by rw [Cut.add_diff]; rfl)

lemma restrict (h : b.Executes w M) (l : E' ≤ E) (kl : QSlot.Killed (S.pond ps) (seamCut x y E'))
    {M'} {a : S.Bay x y E'} (h' : a.Executes (w.restrict l kl) M') :
    M = M' :=
  Matrix.ext fun i k =>
    (h.step i k).restrict (h'.step i k) l (fun r =>
      (b.respects_sub r a l).M (b.ready w r) i k)

end Executes
end Bay

variable (S x y)

def officeOp (j : Job p ι) (E : Cut Seam) (ps) (P : Cut (SBase p I)) :
    Matrix ι ι (Sat (S.pond ps) (S.pond ps) P.val) :=
  Classical.epsilon (fun M => ∀ w : S.Walk x y E ps j P, w.bay.Executes w M)

variable {S x y} in
lemma Walk.officeOp_exec (w : S.Walk x y E ps j P) :
    w.bay.Executes w (S.officeOp x y j E ps P) := by
  have h : ∃ M, ∀ w : S.Walk x y E ps j P, w.bay.Executes w M :=
    let ⟨M,hM⟩ := w.bay.exists_executes w
    ⟨M,fun _ => hM⟩
  exact Classical.epsilon_spec h w

def officeImpl (j : Job p ι) : S.WalkOffice x y j where
  op := S.officeOp x y j
  res w e i k := (w.officeOp_exec.step i k).res e ((w.res e).officeOp_exec.step i k)
  raise w l := w.officeOp_exec.raise l (w.raise l).officeOp_exec
  restrict w l k := w.officeOp_exec.restrict l k (w.restrict l k).officeOp_exec
  spec w := w.officeOp_exec.spec

end Sense
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
