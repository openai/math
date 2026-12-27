module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Settle
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Route

/-!
# Triangular toll inversion

Given a polynomial chain of stages `Z` mapping by `r` to a fixed
object `Y`, starting with zero and ending with a split epi.
At each stage assume we can pay toll `q` and lift `r` through
`m : X ⟶ Y`, up to a residual coming from the previous
stage. Then `m` admits a right inverse up to toll `q^(length)`.

Here the stages along such polynomial paths need *not* have
split transitions or even any forward maps between them. Lifting
a right inverse modulo the image of the previous stage suffices.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open _root_.CategoryTheory CategoryTheory Limits Preadditive Log BSD.Bound P2 P4 Rail Route

variable {I α : Type}
variable {R : Realization} [R.World] {b : Budget α} {B : α → AxBlock ℝ I}
variable {n : α → ℕ}

namespace Log.Toll

variable (q : Toll b) (hn : Poly b.v (fun i => n i))

include hn

/-- Power with polynomial exponent. -/
def powBy : Toll b :=
  ⟨fun i => q.val i ^ n i,
    (ScaledModerate.prod (fun i (_ : Fin (n i)) => q.val i) (by simpa)
      (q.scaled.comp Sigma.fst)).congr (fun i => by simp)⟩

@[simp] lemma powBy_val (i : α) : (q.powBy hn).val i = q.val i ^ n i := rfl

@[simp] lemma one_powBy : (1 : Toll b).powBy hn = 1 := by ext; simp

omit hn in
abbrev edges (n : α → ℕ) : Toll (eb b n) := q.pull Sigma.fst .rfl

def partialPow : Toll (nb b n) :=
  (q.pull Sigma.fst .rfl).powBy (n := fun j => j.2.val)
    ((hn.comp Sigma.fst).of_le' fun j => by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact Nat.cast_le.mpr (Nat.le_of_lt_succ j.2.isLt))

@[simp] lemma partialPow_val (j : Node n) :
    (q.partialPow hn).val j = q.val j.1 ^ j.2.val := rfl

end Log.Toll

namespace P4.Rig

variable {X Y A Z : Seen R b B}
variable (x : Rig (saw ..) X) (a : Rig (saw ..) A) (z : Rig (saw ..) Z)

/-- Pay toll to lift through the first leg (`m`), modulo
the second (`l`, will be a previous stage). Arrows go to a
common target; the lifts are for rigging. -/
def Drain (q : Toll b) (m : X ⟶ Y) (l : A ⟶ Y) (r : Z ⟶ Y) :=
  ∃ c d, z.Lift x c ∧ z.Lift a d ∧ (c ≫ m) + (d ≫ l) = r ≫ q.seen.app Y


variable {x a z} {q : Toll b} {m : X ⟶ Y} {l : A ⟶ Y} {r : Z ⟶ Y}

lemma Drain.replace {x' a' z'}
    (hx : x.LIso x' (.refl _)) (ha : a.LIso a' (.refl _)) (hz : z.LIso z' (.refl _))
    (h : x.Drain a z q m l r) :
    x'.Drain a' z' q m l r :=
  let ⟨_,_,hc,hd,e⟩ := h
  ⟨_,_,hc.replace hz hx,hd.replace hz ha,e⟩

lemma Drain.square {s : X ⟶ Z} {j : A ⟶ Z}
    {X' : Seen R b B} {x' : Rig (saw ..) X'} {m' : X' ⟶ Y} {f : X ⟶ X'}
    (hf : x.Lift x' f)
    (sq : f ≫ m' = s ≫ r)
    (sq' : j ≫ r = l)
    (h : x.Drain a z q s j (𝟙 Z)) :
    x'.Drain a z q m' l r := by
  obtain ⟨c,d,hc,hd,e⟩ := h
  refine ⟨_,_,hc.comp hf,hd,?_⟩
  rw [Category.assoc, sq, ← sq', ← Category.assoc, ← Category.assoc,
    ← add_comp, e, Category.id_comp, q.seen.naturality]

end P4.Rig

namespace P4.Rig

variable {X Y : Seen R b B} {Z : Nodes R b B n}
variable (hn : Poly b.v (fun i => n i))
variable (q : Toll b) (m : X ⟶ Y) (r : Z ⟶ (constN n).obj Y)

private lemma calc_edge {C : Type*} [Category* C] [Preadditive C]
    {A Z X Y : C} (m : X ⟶ Y) (r : A ⟶ Y) (r' : Z ⟶ Y) (g : A ⟶ X)
    (c : Z ⟶ X) (d : Z ⟶ A) (p : ℤ) (k : ℕ)
    (hg : g ≫ m = r ≫ (p^k • 𝟙 Y))
    (edge : (c ≫ m) + (d ≫ r) = r' ≫ (p • 𝟙 Y)) :
    ((c ≫ (p^k • 𝟙 X)) + (d ≫ g)) ≫ m = r' ≫ (p^(k+1) • 𝟙 Y) := by
  simp at edge
  simp [add_comp, hg, pow_succ, mul_smul, ← smul_add, edge]

private lemma solve_eq (g : Z ⟶ (constN n).obj X)
    (c : step.obj Z ⟶ (constE n).obj X) (d : step.obj Z ⟶ earlier.obj Z)
    (hg : begin.map g = 0)
    (hr : begin.map r = 0)
    (recurr : step.map g =
      (c ≫ earlier.map ((q.partialPow hn).seen.app ((constN n).obj X))) + (d ≫ earlier.map g))
    (edge : (c ≫ (constE n).map m) + (d ≫ earlier.map r : step.obj Z ⟶ (constE n).obj Y) =
      step.map r ≫ (q.edges n).seen.app ((constE n).obj Y)) :
    g ≫ (constN n).map m = r ≫ (q.partialPow hn).seen.app ((constN n).obj Y) := by
  apply path_ext
  · simp [hg, hr]
  intro s h
  rw [Functor.map_comp, recurr]

  exact calc_edge ((constE n).map m s) (earlier.map r s) (step.map r s)
    (earlier.map g s) (c s) (d s) (q.val s.i.1) s.i.2.val h (congrFun edge s)

lemma drain_path {x : Rig (saw ..) X} {y : Rig (saw ..) Y} {z : InRoute Z}
    (hx : x.Represented) (hz : z.Represented)
    (start : begin.map r = 0)
    (halt : z.endN.LSE y (finish.map r))
    (edge : (x.edgeConst n).Drain z.preN z.stepN (q.edges n)
      ((constE n).map m) (earlier.map r) (step.map r)) :
    x.Settles y (q.powBy hn) m := by
  obtain ⟨c,d,hc,hd,he⟩ := edge
  have k : z.stepN.Lift (x.pathConst n).stepN
      (c ≫ earlier.map ((q.partialPow hn).seen.app ((constN n).obj X))) := by
    rw [stepN_pathConst]
    exact hc.comp ((x.edgeConst n).lift_toll ((q.partialPow hn).pull prev .rfl))
  have j : (x.pathConst n).preN.Lift (x.pathConst n).stepN (𝟙 ((constE n).obj X)) := by
    rw [preN_pathConst, stepN_pathConst]
    exact lift_id _
  obtain ⟨g,hg,hb,e⟩ := affine_exists (v := x.pathConst n) hn hz (hx.pull _ _) (lift_zero ..) k hd j
  have sol := solve_eq hn q m r g c d hb start (by erw [e, Category.comp_id]) he
  have sol' : finish.map g ≫ m = finish.map r ≫ (q.powBy hn).seen.app Y :=
    congrArg finish.map sol
  obtain ⟨a,ha,ea⟩ := halt.exists_sec
  exact ⟨_,ha.comp hg.endN_of_pathConst_right,by
    erw [Category.assoc,sol',← Category.assoc,ea,Category.id_comp]⟩

end P4.Rig
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
