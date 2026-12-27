module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Character.Space.Hyper
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CharacterSteps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.MCup
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.TheoryFiber
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.FiniteType.FiniteCoeffs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.QPFinite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.High

/-!
Ascending compatible atlas of generators. Descent via isomorphism
in low degrees.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Plate.Dia

theorem bq_bddAbove (D : Dia (QP ℚ)) : D.BQ.BddAbove := by
  choose a ha using fun i => ((D.X i).finiteType_pt archQ).bddAbove ℚ
  obtain ⟨m,hm⟩ := (Set.finite_range fun i => a i + D.deg i).bddAbove
  refine ⟨m,(D.pt archQ).ev_le (Sing ℚ) m (fun i => (ha i).mono ?_)⟩
  exact le_sub_iff_add_le.mpr (hm ⟨i,rfl⟩)

theorem bq_bddBelow (D : Dia (QP ℚ)) : D.BQ.BddBelow := by
  obtain ⟨m,hm⟩ := (Set.finite_range D.deg).bddBelow
  refine ⟨m,(D.pt archQ).ev_ge (Sing ℚ) m (fun i =>
    (Sing.Betti_GE ((D.X i).pt archQ) ℚ).mono ?_)⟩
  exact sub_nonpos.mpr (hm ⟨i,rfl⟩)

end BSD.Plate.Dia

namespace BSD.P6.PathMark.Character

open BSD.Plate Dia

universe u v u' v'
variable {C : Type u} [Category.{v} C] {J : Type u'} [Category.{v'} J]
variable {X Y Z : C ⥤ QP ℚ}

structure Mast (X : C ⥤ QP ℚ) where
  stage (n : ℕ) : C ⥤ QP ℚ
  deck (n) : stage n ⟶ X
  chart (n) : stage n ⟶ (Functor.const C).obj (Space n)
  next (n) : stage n ⟶ stage (n+1)
  deck_next (n) : next n ≫ deck (n+1) = deck n
  chart_next (n) : next n ≫ chart (n+1) =
    chart n ≫ (Functor.const C).map (Space.last n)
  high (n i) : Sing.High (((deck n).app i).pt archQ).hom.continuous (2*n)

namespace Mast
variable (a : Mast X) (D : Dia C)


private theorem low :
    ∃ t m, (D.map X).BQ.LE (m-2) ∧ ∀ n ≥ t, M.Low (D.nat (a.deck n)) m := by
  obtain ⟨p,hp⟩ := (D.map X).bq_bddAbove
  obtain ⟨j,hj⟩ := (Set.finite_range D.deg).bddBelow
  refine ⟨(p+4-j).toNat,p+2,by simpa,fun n hn => ⟨hp.mono (by omega),fun i hi => ?_⟩⟩
  -- Evaluate the natural transformation as a map of theories, comparing
  -- the fiber before and after.
  let α := ((Sing ℚ).pre (QP.ptFunctor archQ)).nat (a.deck n)
  have ge : ((α.eval D).Fiber.H).GE (p+4) := by
    refine DG.GE.of_surjective (D.ev_ge α.fiber _ (fun l => ?_)) (α.fiberCmp D).H
      ((α.fiberCmp D).qi_of_bijective (α.fiberCmp_bijective D)).2
    have : j ≤ D.deg l := hj ⟨l,rfl⟩
    exact (a.high n (D.X l)).mono (by omega)
  obtain ⟨inj,sur⟩ := (α.eval D).fiber_ge_iff.mp ge
  exact ⟨inj i (by omega),sur i (by omega)⟩

theorem exists_epi : ∃ n, (D.mStep (a.deck n)).Epi := by
  obtain ⟨t,_,_,h⟩ := a.low D
  exact ⟨t,(h _ le_rfl).epi⟩


abbrev localOp (n : ℕ) : M (D.map (a.stage n)) (D.map (a.stage n)) :=
  (D.land (a.chart n)).act (Space.hyper n)

private theorem local_nat {D E : Dia C} {k} (f : D.Hom E k) (n : ℕ) :
    (f.map (a.stage n)).m.Sync (a.localOp D n) (a.localOp E n) :=
  (land_map (a.chart n) f).act_par (Space.pure_hyper n).kDeg.par_k

private theorem local_next (n : ℕ) :
    (D.mStep (a.next n)).Sync (a.localOp D n) (a.localOp D (n+1)) := by
  have over : ((D.land (a.chart n)).post (Space.last n)).Over (D.land (a.chart _))
      (D.nat (a.next n)) :=
    D.land_nat _ (fun i => NatTrans.congr_app (a.chart_next n) (D.X i))
  have h := over.act (Space.hyper (n+1))
  rw [Land.post_act,Space.step_hyper] at h
  exact h

private theorem down {g : M (D.map X) (D.map X)} {n l : ℕ} (hn : n ≤ l)
    (hl : (D.mStep (a.deck l)).Sync (a.localOp D l) g) :
    (D.mStep (a.deck n)).Sync (a.localOp D n) g := by
  induction l, hn using Nat.le_induction with
  | base => exact hl
  | succ l _ ih =>
    apply ih
    rw [← a.deck_next,D.step_comp]
    exact (a.local_next D l).chain hl


theorem descends : ∃ g : M (D.map X) (D.map X),
    g.Pure 2 1 ∧ ∀ n, (D.mStep (a.deck n)).Sync (a.localOp D n) g := by
  obtain ⟨t,m,b,h⟩ := a.low D
  have ex (n) (hn : t ≤ n) : ∃ g : M (D.map X) (D.map X),
      g.Pure 2 1 ∧ (D.mStep (a.deck n)).Sync (a.localOp D n) g := by
    have p : (a.localOp D n ≫ᵐ D.mStep (a.deck n)).Pure 2 1 :=
      ((Space.pure_hyper n).act _).comp (D.pure_step _)
    exact (h n hn).descend p b
  obtain ⟨g,p,k⟩ := ex t le_rfl
  refine ⟨g,p,fun n => ?_⟩
  rcases le_total n t with hnt|htn
  · exact a.down D hnt k
  obtain ⟨g',_,k'⟩ := ex n htn
  rwa [k.left_cancel (h t le_rfl).epi (a.down D htn k')]

def staff : Staff X where
  op D := (a.descends D).choose
  natural {D E _} f := by
    obtain ⟨n,e⟩ := a.exists_epi D
    apply e
    rw [M.Moves.after (D.step_nat f (a.deck n)).flip,
      ((a.descends E).choose_spec.2 n).eq,(a.local_nat f n).after,
      ((a.descends D).choose_spec.2 n).after, (D.step_nat f (a.deck n)).eq]


theorem pure_op : (a.staff.op D).Pure 2 1 :=
  (a.descends D).choose_spec.1

theorem deck_op (n : ℕ) :
    (D.mStep (a.deck n)).Sync (a.localOp D n) (a.staff.op D) :=
  (a.descends D).choose_spec.2 n

open Functor

/-- Compute on a family with a section. -/
theorem section_op (K : J ⥤ C) {n : ℕ}
    (u : K ⋙ X ⟶ (const J).obj (Space n))
    (s : K ⋙ X ⟶ K ⋙ a.stage n)
    (d : s ≫ whiskerLeft K (a.deck n) = 𝟙 _)
    (h : s ≫ whiskerLeft K (a.chart n) = u)
    (E : Dia J) :
    a.staff.op (E.map K) = (E.land u).act (Space.hyper n) := by
  have over : (E.land u).Over ((E.map K).land (a.chart n)) (E.nat s) :=
    E.land_nat s (fun i => NatTrans.congr_app h (E.X i))
  have k : (E.mStep s).Sync ((E.land u).act (Space.hyper n)) (a.localOp (E.map K) n) :=
    over.act _
  have e := k.chain (a.deck_op (E.map K) n)
  have t : E.mStep s ≫ᵐ (E.map K).mStep (a.deck n) = M.id _ := by
    rw [← step_left,← step_comp,d,step_id]
  rw [t] at e
  exact (M.id_comp _).symm.trans (e.eq.trans (M.comp_id _))

end Mast

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Character
