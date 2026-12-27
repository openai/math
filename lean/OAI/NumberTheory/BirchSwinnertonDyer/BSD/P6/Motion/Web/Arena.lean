module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Web.Test
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Coil
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Sums
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.MatrixPiWeight

/-!
# Ambient edge bimodule

Quotient all families by the zero test. Precision compatibility
in the vertex arrows will be only on a sub-bimodule.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion
open _root_.CategoryTheory CategoryTheory P3.Vol Ban Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {P : Probe.{0}} [P.Saturated]
variable {I K D : Type} {W : Ban ℝ P}
variable {A : Base W I} {X Y Z : A.FCat D}

namespace Web

abbrev field (X : A.FCat D) (p : I × D) := W.pow (X.n p)

def run (f : X ⟶ Y) : VH (field X) (field Y) :=
  fun p => matrixPi (f.mat p)

lemma run_wt (f : X ⟶ Y) : vwt A.u 0 (run f) :=
  f.good.wt.matrixPi Y.size X.size

abbrev rate (A : Base W I) : Rate I := ⟨-A.prec,A.strict⟩

lemma run_small (f : X ⟶ Y) (h : (A.arch D).Small f.mat) :
    vCheap A.u (rate A) (run f) := by
  refine ⟨h.wt.matrixPi Y.size X.size,fun hs => ?_⟩
  funext
  rw [run,h.zero hs]
  exact matrixPi_zero

lemma run_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    run (f ≫ g) = fun i => run f i ≫ run g i :=
  funext fun _ => matrixPi_mul ..

lemma run_id : run (𝟙 X) = fun _ => 𝟙 _ := funext fun _ => matrixPi_one

lemma run_add (f g : X ⟶ Y) : run (f+g) = run f + run g := funext fun _ => matrixPi_add ..

lemma run_sub (f g : X ⟶ Y) : run (f-g) = run f - run g := funext fun _ => matrixPi_sub ..

variable (G : Web P D)

abbrev Arrow (X Y : A.FCat D) := G.EOp (field X) (field Y)

@[instance_reducible]
def full (A : Base W I) : Bimod (A.FCat D) where
  Hom := G.Arrow
  pre f := G.pre (run f)
  post a f := G.post a (run f)
  id_pre _ := by rw [run_id, pre_id]
  post_id _ := by rw [run_id, post_id]
  comp_pre _ _ _ := by rw [run_comp,pre_comp]
  pre_post _ _ _ := G.pre_post ..
  post_post _ _ _ := by rw [run_comp,post_comp]
  add_pre _ _ _ := by rw [run_add,pre_add_v]
  pre_add _ _ _ := G.pre_add_e
  post_add _ _ _ := by rw [run_add,post_add_v]
  add_post _ _ _ := G.post_add_e

@[instance_reducible]
def noise (A : Base W I) : (G.full A).Sub where
  group _ _ := {
    carrier := {f | G.Quiet A.u (rate A) f}
    zero_mem' := Quiet.zero
    add_mem' := Quiet.add
    neg_mem' := Quiet.neg
  }
  pre ha f := Quiet.pre ha (run_wt f)
  post ha f := Quiet.post ha (run_wt f)

abbrev ambient (A : Base W I) := (G.noise A).quotient

def mark : G.Arrow X Y →+ (G.ambient A).Hom X Y := (G.noise A).π

lemma mark_zero (a : G.Arrow X Y) : G.mark a = 0 ↔ G.Quiet A.u (rate A) a :=
  (G.noise A).π_eq_zero _

lemma mark_eq (a b : G.Arrow X Y) :
    G.mark a = G.mark b ↔ G.Quiet A.u (rate A) (a-b) :=
  (G.noise A).π_eq ..

lemma pre_mark (f : X ⟶ Y) (a : G.Arrow Y Z) :
    (G.ambient A).pre f (G.mark a) = G.mark (X := X) (G.pre (run f) a) := rfl

lemma post_mark (a : G.Arrow X Y) (f : Y ⟶ Z) :
    (G.ambient A).post (G.mark a) f = G.mark (Y := Z) (G.post a (run f)) := rfl

lemma pre_rel {f g : X ⟶ Y} (h : (A.arch D).ctrl.Rel f.mat g.mat)
    (a : G.Arrow Y Z) (ha : G.wt A.u 0 a) :
    (G.ambient A).pre f (G.mark a) = (G.ambient A).pre g (G.mark a) := by
  rw [←sub_eq_zero, ←Bimod.sub_pre, pre_mark,mark_zero]
  exact (run_small (f-g) h).pre ha

lemma post_rel {f g : Y ⟶ Z} (h : (A.arch D).ctrl.Rel f.mat g.mat)
    (a : G.Arrow X Y) (ha : G.wt A.u 0 a) :
    (G.ambient A).post (G.mark a) f = (G.ambient A).post (G.mark a) g := by
  rw [←sub_eq_zero, ←Bimod.post_sub, post_mark,mark_zero]
  exact (run_small (f-g) h).post ha

lemma square_mark {L : A.FCat D} (a : G.Arrow X Y) (b : G.Arrow Z L)
    (f : X ⟶ Z) (f' : Y ⟶ L) :
    (G.ambient A).Square (G.mark a) (G.mark b) f f' ↔
      G.Quiet A.u (rate A) (G.defect a b (run f) (run f')) := by
  rw [Bimod.Square,post_mark,pre_mark,mark_eq]
  rfl

abbrev bring {B : Base W K} {r : K → I} (h : A.Change r B) (a : G.Arrow X Y) :
    G.Arrow ((h.F D).obj X) ((h.F D).obj Y) :=
  G.pull r a

lemma bring_eq {B : Base W K} {r : K → I} (h : A.Change r B) (a b : G.Arrow X Y)
    (eq : G.mark a = G.mark b) :
    G.mark (G.bring h a) = G.mark (G.bring h b) := by
  rw [mark_eq] at eq ⊢
  have hh := eq.pull r h.poly
  exact hh.mono fun hs => ⟨(h.precision hs).1,fun i => neg_le_neg ((h.precision hs).2 i)⟩

lemma reflect {S} (h : A.S ≤ S) (a b : G.Arrow X Y)
    (eq : G.mark (G.bring (A.changeSupport h) a) = G.mark (G.bring (A.changeSupport h) b)) :
    G.mark a = G.mark b := by
  rw [mark_eq] at eq ⊢
  exact eq

section
variable (β : I → Type) [∀ i, Fintype (β i)] (hβ : Moderate A.u (fun i => Fintype.card (β i)))

abbrev batchRun (g : (A.sigRaw β).obj X ⟶ (A.sigRaw β).obj Y) : VH (field X) (field Y) :=
  vBatch β (run g)

lemma batchRun_apply (g : (A.sigRaw β).obj X ⟶ (A.sigRaw β).obj Y) (p) :
    batchRun β g p = matrixPi (sigmaSum β Y.n X.n g.mat p) :=
  (matrixPi_sum (W := W) (m := Y.n p) (n := X.n p) Finset.univ (fun j : β p.1 => g.mat (⟨p.1,j⟩,p.2))).symm

lemma vcheap_batch {f : X ⟶ Y} {g : (A.sigRaw β).obj X ⟶ (A.sigRaw β).obj Y}
    (h : A.IsSumRaw β f g) : vCheap A.u (rate A) (run f - batchRun β g) := by
  let a : X ⟶ Y := ⟨_,h.good⟩
  have eq : run f - batchRun β g = run a := by
    funext i
    rw [Pi.sub_apply, batchRun_apply]
    exact (matrixPi_sub ..).symm
  rw [eq]
  exact run_small a h

include hβ in
lemma square_batch {L : A.FCat D} (a : G.Arrow X Y) (b : G.Arrow Z L)
    (ha : G.wt A.u 0 a) (hb : G.wt A.u 0 b)
    {f : X ⟶ Z} {f' : Y ⟶ L}
    {g : (A.sigRaw β).obj X ⟶ (A.sigRaw β).obj Z}
    {g' : (A.sigRaw β).obj Y ⟶ (A.sigRaw β).obj L}
    (hf : A.IsSumRaw β f g) (hf' : A.IsSumRaw β f' g')
    (sq : (G.ambient (A.sig β)).Square
      (G.mark (G.bring (A.changePull _) a)) (G.mark (G.bring (A.changePull _) b)) g g') :
    (G.ambient A).Square (G.mark a) (G.mark b) f f' := by
  rw [square_mark] at sq ⊢
  apply Quiet.weaken_defect ha hb (vcheap_batch β hf) (vcheap_batch β hf')
  exact Quiet.batch_of_defect β hβ sq

lemma pre_batch (a : G.Arrow Y Z) (f : (A.sigRaw β).obj X ⟶ (A.sigRaw β).obj Y) :
    G.batch β (G.pre (run f) (G.pull Sigma.fst a)) =
      G.pre (batchRun β f) a := by
  funext x
  rw [pre, batchRun, vBatch, sum_over, Preadditive.sum_comp]
  rfl

include hβ in
lemma detect (a b : G.Arrow X Y)
    (p : (A.sigRaw β).obj X ⟶ (A.sigRaw β).obj X)
    (id : sigmaSum β X.n X.n p.mat = 1)
    (eq : (G.ambient (A.sig β)).pre p (G.mark (G.bring (A.changePull _) a)) =
      (G.ambient (A.sig β)).pre p (G.mark (G.bring (A.changePull _) b))) :
    G.mark a = G.mark b := by
  rw [pre_mark,pre_mark, mark_eq, ←pre_sub_e] at eq
  have hv : batchRun β p = fun _ => 𝟙 _ := by
    funext
    rw [batchRun_apply,id]
    exact matrixPi_one
  rw [mark_eq, ←pre_id G (a-b), ← hv, ←pre_batch]
  apply Quiet.batch β hβ
  exact eq

end

end Web
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion
