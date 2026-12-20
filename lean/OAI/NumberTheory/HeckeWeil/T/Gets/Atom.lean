module
public import OAI.NumberTheory.HeckeWeil.T.Gets.Product
public import OAI.NumberTheory.HeckeWeil.T.Score.Slot

/-!
# One-site operation
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open scoped Classical

variable {K R X Y : Type} [Field K] [Finite R] [Finite X] [Finite Y]

namespace Gen

variable {C : Tariff K} {r : ℝ} {s : Finset Plane} {g h : Gen K R} {c : ℝ}

namespace Ctx

/-- Generator with just one leg. -/
def atom (a : Plane) (w : X → ℝ) (T : Matrix R X K) : Gen K R where
  X := X
  view := View.atom a X
  sep := View.separates_atom ..
  s := w
  hs := .site a fun _ _ e => congrArg _ (e rfl)
  T := T

omit [Field K] [Finite R] in
lemma atomIn {a} (ha : a ∈ live s) (w : X → ℝ) (T : Matrix R X K) :
    (atom a w T).In s := by
  rintro b ⟨x, y, n⟩
  have e : b = a := by_contra fun k => n (fun he => (k he).elim)
  rw [e]; exact ha

/-- Unit for testing optional leg. -/
def flag := wire K Unit 0

lemma flagIn : (flag (K := K)).In s := in_wire (by simp)

/-- Test tensor, copying activity flag. -/
def liveArr (A : Matrix X R K) (B : X → K) (g : Gen K R)
    (i : (X × Option Unit) × Option g.X) :=
  if i.1.2 = i.2.map (fun _ => ()) then arr A B g (i.1.1, i.2) else 0

lemma test_atom (P : Price Site C) (r : ℝ) (s : Finset Plane)
    (V : View Site X) u A B {a} (ha : a ∈ live s) (w : Y → ℝ) (T : Matrix R Y K) c :
    test P r s V u A B (atom a w T) c =
      P.score ((vw r s V (flag (K := K))).prod (View.atom (cloud r a) (Option Y)))
        (pairScore (wgt u (flag (K := K)) 0) (opWgt w c)) (liveArr A B (atom a w T)) := by
  rw [test_eq]
  refine P.sc_embed (fun i => ((i.1, i.2.map (fun _ => ())), i.2))
    (Function.LeftInverse.injective (g := fun i => (i.1.1, i.2)) (fun _ => rfl))
    ?_ ?_ (fun _ => (ite_eq_left rfl).symm) ?_
  · rintro b ⟨_, _ | x⟩ ⟨_, _ | y⟩
    · simp [vw]
    · exact ⟨fun h => ⟨h, fun e => False.elim (opt_rel.mp (h.2 a e.symm) ha)⟩,
        fun h => h.1⟩
    · exact ⟨fun h => ⟨h, fun e => False.elim (opt_rel.mp (h.2 a e.symm) ha)⟩,
        fun h => h.1⟩
    · constructor
      · rintro ⟨e, h⟩
        exact ⟨⟨e, fun _ _ _ _ => rfl⟩,
          fun f => congrArg some (opt_rel.mp (h a f.symm) ha rfl)⟩
      · rintro ⟨⟨e, _⟩, h⟩
        refine ⟨e, ?_⟩
        rintro _ f _ rfl
        exact Option.some.inj (h f.symm)
  · rintro ⟨_, _ | _⟩ <;> simp [wgt, pairScore, atom, flag, wire, opWgt]
  · rintro ⟨⟨z, f⟩, y⟩ ne
    have e : f = y.map (fun _ => ()) := by_contra fun n => ne (ite_eq_right n)
    subst f; exact ⟨(z, y), rfl⟩

lemma slotScore (a : Site) (w : X → ℝ) :
    (Layout.atom a X).view.Score w :=
  .site a fun _ _ e => congrArg _ (e rfl)

end Ctx

open Ctx

namespace Gets

lemma k_atom {a} (ha : a ∈ live s)
    {u : X → ℝ} {v : Y → ℝ} {T : Matrix R X K} {U : Matrix R Y K}
    {M : Matrix Y X K} (h : C.toll u v M ≤ ↑c)
    (get : ∀ i y, U i y = mv M (T i) y) :
    Gets C r s c (atom a v U) (atom a u T) := by
  refine ⟨atomIn ha .., atomIn ha .., ?_⟩
  intro P Z _ V w hv hw A B t ht d
  replace ha := live_mono ht ha
  rw [test_atom _ _ _ _ _ _ _ ha, test_atom _ _ _ _ _ _ _ ha]
  refine (P.sc_slot (Ctx.sep hv flagIn _) (hwgt hw flagIn ..)
    (slotScore _ (opWgt u d)) (slotScore (cloud r a) _)
    (IsLocal.atom _ (opMat M)) (T := liveArr A B (atom a u T)) ?_).trans
      (add_le_of_nonpos_right (C.toll_op h d))
  rintro ⟨z, f⟩ (_ | y)
  · rw [op_none]; rfl
  · let := Fintype.ofFinite R
    let := Fintype.ofFinite X
    rw [op_some]
    cases f
    · simp [liveArr, atom, Function.comp_def, mv_apply]
    · rename_i flagVal
      cases flagVal
      suffices ∑ j, ∑ x, A z j * (M y x * T j x) =
          ∑ x, ∑ j, M y x * (A z j * T j x) from by
        simpa [liveArr, flag, wire, atom, arr, get, finsum_eq_sum_of_fintype, mv_apply,
          Finset.mul_sum] using this
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
      exact mul_left_comm ..

lemma k_scale (hg : g.In s) (a : K) (hc : C.scalar a ≤ ↑c) :
    Gets C r s c (g.set (a • g.T)) g := by
  let f (a : K) := atom 0 0 (Matrix.of fun _ _ : Unit => a)
  have h := (C.feeOp_diagonal (fun _ : Unit => hc))
  rw [C.feeOp_eq] at h
  have p : Gets C r s c (f a) (f 1) :=
    k_atom (zero_live _) h (by intro i y; rw [mv_diagonal]; exact (mul_one _).symm)
  refine ((p.k_prodL hg).k_rows (fun i => ((), i))).k_recog
    (Equiv.uniqueProd g.X Unit).symm (Equiv.uniqueProd g.X Unit).symm ?_ ?_
  · exact ⟨fun _ _ _ => (and_iff_right (by exact fun _ => rfl)).symm,
      fun _ => (zero_add _).symm, fun _ _ => rfl⟩
  · exact ⟨fun _ _ _ => (and_iff_right (by exact fun _ => rfl)).symm,
      fun _ => (zero_add _).symm, fun _ _ => (one_mul _).symm⟩

lemma k_piece (hg : g.In s) (hh : h.In s)
    {Z : Type} (x : Z → g.X) (y : Z → h.X) (a : K)
    (rel : ∀ t i j, g.view.rel t (x i) (x j) ↔ h.view.rel t (y i) (y j))
    (cost : ∀ i, C.scalar a + ↑(g.s (x i)) ≤ ↑(h.s (y i) + c))
    (get : ∀ j i, g.T j (x i) = a * h.T j (y i))
    (cover : ∀ j i, g.T j i ≠ 0 → i ∈ Set.range x)
    (box : ∀ j i, h.T j i ≠ 0 → (∀ t, ∃ z, h.view.rel t i (y z)) → i ∈ Set.range y) :
    Gets C r s c g h := by
  cases hd : C.scalar a with
  | bot =>
      refine k_zero hg hh ?_ _
      ext j i
      by_contra n
      obtain ⟨i, rfl⟩ := cover j i n
      exact n ((get ..).trans (by rw [(C.scalar_eq_bot).mp hd, zero_mul]; rfl))
  | coe d =>
      rw [← sub_add_cancel c d]
      refine k_trans ?_ (k_scale hh a hd.le)
      refine k_piece1 hg ?_ x y rel ?_ get cover ?_
      · exact hh
      · intro j i _
        specialize cost i
        rw [hd, ← WithBot.coe_add, WithBot.coe_le_coe] at cost
        change _ ≤ h.s (y i) + _
        linarith
      · exact fun j i ne => box j i (right_ne_zero_of_mul (show a * h.T j i ≠ 0 from ne))

end Gets
end Gen

end OAI.NumberTheory.HeckeWeil.T
