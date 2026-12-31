module

public import OAI.NumberTheory.Langlands.AG.Mass
import OAI.NumberTheory.Langlands.AG.SpaceOpen

/-!
# The degree functional on point cycles
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Mass

open _root_.CategoryTheory Space

variable {k : Type} [Field k]
variable {X Y Z : Space k}
variable [ChowBM k] [Biv (Space k)] [ChowModelAPI k] [CycleAPI k]
variable [Orientation k] [FlatBasic k]
variable [Good X] [Good Y]
variable {f : X ⟶ Y}

lemma mass_vanish (α : Op f) {x : pt k ⟶ X} (hx : IsOpen ({bpt x} : Set X.Pt))
    (t : Y.Pt) (h : bpt (x ≫ f) ∉ closure {t}) :
    massAt (bpt x) (α.eval (cl Y t)) = 0 := by
  let i := locus.incl (closure {t})
  have p : BProper i := locus.proper isClosed_closure
  have s := pb.isPullback f i
  have j := p.base s.flip
  have := j.rep.source
  have := p.rep.source
  rw [cl, Op.eval, Op.natural _ s _ p (Category.comp_id _) (Category.comp_id _) s.w]
  refine massAt_push_miss j hx (fun a e => h ?_) _
  rw [bpt_comp, ← e, ← ptMap_comp, s.w, ptMap_comp]
  exact locus.mem _

variable [Good (pt k)]

lemma mass_bpt (α : Op f) (x : pt k ⟶ X) (hx : IsOpen ({bpt x} : Set X.Pt)) :
    pushWeight (x ≫ f) (basePt k) * massAt (bpt x) (α.eval (cl Y (bpt (x ≫ f)))) =
    α.localDegree x := by
  rw [← degree_push _ _ hx, ptClass, push_cl (proper_pt _), map_smul, map_smul]; rfl

lemma mass_eval (α : Op f) {x : pt k ⟶ X} (hx : IsOpen ({bpt x} : Set X.Pt))
    (hy : IsOpen ({bpt (x ≫ f)} : Set Y.Pt)) (b : CH Y) :
    massAt (bpt x) (α.eval b) = α.localDegree x * massAt (bpt (x ≫ f)) b := by
  induction b using ch_induction with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha,hb,mul_add]
  | smul r a ha => rw [map_smul,map_smul,map_smul,ha]; simp [mul_left_comm]
  | cl t =>
    by_cases e : t = bpt (x ≫ f)
    · subst t
      have h := mass_one _ hy
      rw [ptClass, push_cl (proper_pt _), map_smul, smul_eq_mul] at h
      rw [← mass_bpt _ _ hx, mul_comm (pushWeight ..), mul_assoc]
      unfold bpt at h ⊢
      rw [h,mul_one]
    · have off : bpt (x ≫ f) ∉ closure {t} :=
        fun h => e ((specializes_iff_mem_closure.mpr h).mem_open hy rfl)
      rw [mass_vanish _ hx _ off, cl, massAt_push_miss (locus.proper isClosed_closure) hy, mul_zero]
      intro a e; apply off; rw [← e]; exact locus.mem a

/-- Residual topological movement statement. -/
def Tracks (k : Type) [Field k] [ChowBM k] [Biv (Space k)] [Orientation k] [Good (pt k)] : Prop :=
  ∀ {X Y : Space k} [Good X] [Good Y] {f : X ⟶ Y} (α : Op f) (x : pt k ⟶ X),
    IsOpen ({bpt x} : Set X.Pt) → α.localDegree x ≠ 0 →
    IsOpen ({bpt (x ≫ f)} : Set Y.Pt)

omit [ChowBM k] [Biv (Space k)] [ChowModelAPI k] [CycleAPI k] [Orientation k]
    [FlatBasic k] [Good X] [Good Y] [Good (pt k)] in
lemma open_iso {x : pt k ⟶ X} (h : IsOpen ({bpt x} : Set X.Pt)) : IsolatedAt f x :=
  ⟨_,h,rfl,fun _ e _ => e⟩

lemma comp (tr : Tracks k) [Good Z] {g : Y ⟶ Z} (α : Op f) (β : Op g)
    (x : pt k ⟶ X) (h : IsolatedAt (f ≫ g) x) :
    (α.localDegree x ≠ 0 → IsolatedAt g (x ≫ f)) ∧
    (IsolatedAt g (x ≫ f) →
      (β.thenOp α).localDegree x = α.localDegree x * β.localDegree (x ≫ f)) := by
  let y := x ≫ f
  let z := y ≫ g
  let i := pb.fst g z
  have s := pb.isPullback g z
  have t := pb.isPullback f i
  let b := fiberBpt g y
  let a := pb.lift x b (show x ≫ f = b ≫ i from (pb.lift_fst ..).symm)
  have ax : a ≫ _ = x := pb.lift_fst ..
  have ab : a ≫ pb.snd .. = b := pb.lift_snd ..
  have by' : b ≫ i = x ≫ f := pb.lift_fst ..
  have := ((BRep.of_good _).base s).source
  have := ((BRep.of_good _).base t).source
  have oa := (isolated_iff (t.paste_vert s) a).mp (by rwa [ax])
  have da := degree_base t α (open_iso oa)
  rw [ax] at da
  rw [← da, ← by', isolated_iff s b, ← ab]
  constructor
  · exact tr _ _ oa
  intro ob
  have ec := degree_eq (t.paste_vert s) (β.thenOp α) _ oa
  rw [ax, Op.thenOp_act _ _ (.of_good _) (.of_good _) s t, ← Op.base_eval α,
    mass_eval _ oa ob] at ec
  rw [ec, degree_eq s _ _ ob]

theorem proof (tr : Tracks k) : LocalDegreeAPI k where
  isolated_base := isolated_base
  degree_base := degree_base
  isolated_descent h := (comp tr _ 0 _ h).1
  degree_comp α β _ hx hy := (comp tr α β _ (hx.comp hy)).2 hy
  degree_open := degree_open
  degree_unit x := by rw [← flatOp_id]; exact degree_open (.of_isIso _) x
  mass_eval := mass_eval

end OAI.NumberTheory.Langlands.AG.Mass
