module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.RefineFan
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.API
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TowerEnd.Sat
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.Tester
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.Results
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Slot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SatHigh
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Quot

/-!
# Descent from larger blocks
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement

open _root_.CategoryTheory CategoryTheory SharedCat QSlot TowerEnd P2 Log Filter

namespace Descent

variable {I J : Type} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
variable {T : Type} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {U : Type} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable {A B : Type}
variable [AddCommGroup A] [PartialOrder A] [IsOrderedAddMonoid A] [IsDirectedOrder A]
variable [AddCommGroup B] [PartialOrder B] [IsOrderedAddMonoid B] [IsDirectedOrder B]
variable {r : RayData I A T} {s : RayData J B U}

variable {P Q : Type*} [Category.{0} P] [Category.{0} Q] [Preadditive P] [Preadditive Q]
variable {X : Sh I T (Obj P)} {Y : Sh J U (Obj Q)}
variable {τ : TMap T U} {F : P ⥤ Q} [F.Additive] [F.Faithful]
variable {S : Txn (Obj.change F) τ X Y}

lemma detects {X Y : Obj P} (hx : (reps P).essImage X) (hy : (reps P).essImage Y)
    {f g : X ⟶ Y} (e : (Obj.change F).map f = (Obj.change F).map g) : f = g := by
  obtain ⟨_,⟨a⟩⟩ := hx
  obtain ⟨_,⟨b⟩⟩ := hy
  obtain ⟨f',ef⟩ := (reps P).map_surjective (a.hom ≫ f ≫ b.inv)
  obtain ⟨g',eg⟩ := (reps P).map_surjective (a.hom ≫ g ≫ b.inv)
  rw [← cancel_mono b.inv, ← cancel_epi a.hom, ← ef, ← eg]
  congr 1
  apply (F ⋙ reps Q).map_injective
  change (Obj.change F).map ((reps P).map f') = (Obj.change F).map ((reps P).map g')
  rw [ef, eg]
  simp only [Functor.map_comp, e]

variable {d : T} {e : U} {f : Sat X X d} {g : Sat Y Y e}

lemma reflects (hx : IsPMat r X) {f' : Sat X X d} (h : S.Rel S f g) (h' : S.Rel S f' g) : f = f' := by
  apply Sat.ext_Γ_high hx.toIsSheaf hx.toIsSheaf
  filter_upwards [hx.repr_high, (r.high_shift d).eventually hx.repr_high] with x ha hb
  apply detects (F := F) ha hb
  rw [← cancel_mono (S.app (x+d)).hom, h.comm, h'.comm]

lemma reflects_comm [IsIdempotentComplete P] [IsIdempotentComplete Q]
    {ps qs} {a : TowerEnd X ps} {b : TowerEnd Y qs}
    (hx : IsPMat r X) (hy : IsPMat s Y) (rays : τ.Rays r s)
    (reg₁ : ∀ n, Regular X (level ps n)) (reg₂ : ∀ n, Regular Y (level qs n))
    (cut : ∀ n, level qs n = (level ps n).map τ.cut)
    (hr : S.Rel S f g) (htr : S.TowerRel a b) (h : CommSat b g) :
    CommSat a f := by
  apply CommSat.of_levels
  intro n
  specialize reg₁ n
  specialize reg₂ n
  obtain ⟨S',proj⟩ := S.descends rays hx.toIsWeak hy.toIsWeak hx.conc_high reg₁ reg₂ (by rw [cut]; simp)
  have comm₁ : (f.qslot _).prepend (π X (level ps n)) = f.append (π X _) :=
    Sat.ext (f.π_qslot _)
  have comm₂ : (g.qslot _).prepend (π Y (level qs n)) = g.append (π Y _) :=
    Sat.ext (g.π_qslot _)
  have hr' : S'.Rel S' (f.qslot _) (g.qslot _) := by
    apply Txn.rel_high rays (hy.qslot reg₂).toIsWeak hr.fee
    filter_upwards [reg₁.epi_high hx.conc_high] with x hx'
    have u := hr.append proj
    rw [← comm₁, ← comm₂] at u
    have t := u.comm x _ le_rfl
    simp only [Sat.Γ_prepend, Sat.prepend_app] at t
    rw [← cancel_epi ((Obj.change F).map ((Γmap (π X (level ps n))).app x)),
      ← Functor.map_comp_assoc, t, proj.comm_assoc]
  have r := htr reg₁ reg₂ (.level _ _ n) (.level _ _ n) proj
  have e₁ := hr'.append r
  rw [h _ (.level _ _ n)] at e₁
  exact reflects (hx.qslot reg₁) e₁ (hr'.prepend r)

end Descent

variable {R : Realization} [R.World] {z : ℝ} {p : Nat.Primes}
    (M : Refinement R z p p) (n : ℕ)
    {I : Type} [Finite I] [LinearOrder I] (B : AxBlock (Axis z) I)

private lemma regular_level (i : I) (k) :
    Regular ((M.fplus n).mat B) (level [expPin p i 1] k) :=
  ((M.fplus n).frame B).regular_single ((M.fplus n).isSheaf B) _

omit [Finite I] [LinearOrder I] in
private lemma cut_level (i : I) {J : Type} (a : I ↪ J) (r : RefinedPole p) (k : ℕ) :
    level [expPin p (a i) 1] k =
      (level [expPin p i 1] k).map (Twist.inflateMap (S := Seam) r a).cut := by
  have h : (Twist.inflateMap (S := Seam) r a).cut (expPin p i 1) = expPin p (a i) 1 := by
    apply Subtype.ext
    exact Twist.extend_unary _ _ _
  simp only [level, List.map_cons, List.map_nil, map_nsmul, h]

/-- Grown blocks detect phase commutation with unary operators. Any operator;
no lower bound on the number of axes. -/
public lemma phase_fan_all (i : I) {x : ℝ} {d} (f : R.OSat x d)
    {j} (hj : (B.k j).val = x) (b) :
    CommSat ((M.phaseActions n B).act i b) (M.fan f n B j) := by
  let u : Axis z := ⟨z+1, by linarith⟩
  let v : Axis z := ⟨z+2, by linarith⟩
  let s := insert u (insert v (Set.range B.k))
  let a : I ↪ s :=
    ⟨fun i => ⟨B.k i, by simp [s]⟩, fun _ _ h => B.k.injective (congrArg Subtype.val h)⟩
  have : Finite s := ((Set.finite_range _).insert _ |>.insert _).to_subtype
  have : Nontrivial s := by
    refine ⟨⟨u, by simp [s]⟩, ⟨v, by simp [s]⟩, fun e => ?_⟩
    have : z+1 = z+2 := congrArg (fun w : s => w.val.val) e
    linarith
  let C : AxBlock (Axis z) s := ⟨.subtype _, Set.univ, by simp⟩
  have k : B.Sub a C := ⟨Set.subset_univ _, fun _ => rfl⟩
  exact Descent.reflects_comm (S := (M.fplus n).grow a k)
    ((M.fplus n).isPMat B) ((M.fplus n).isPMat C)
    (Twist.inflateMap_rays _ _ _) (regular_level _ _ _ _) (regular_level _ _ _ _) (cut_level _ _ _)
    (M.fan_grow f n a k hj) ((M.phase_grow n a k).act i b)
    (M.phase_central n C (a i) _ b)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement
