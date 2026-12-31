module

public import OAI.NumberTheory.Langlands.DG.Db.IntegerVehicle
public import OAI.NumberTheory.Langlands.DG.Db.IntegerStep
public import OAI.NumberTheory.Langlands.UFrame.RankedRelay
public import OAI.NumberTheory.Langlands.BUP.Map
import OAI.NumberTheory.Langlands.BUP.Tempo
import OAI.NumberTheory.Langlands.BUP.ViaWeave

/-! Transport between steps, and compatibility with the hearts. -/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.DG.Db
open _root_.CategoryTheory Functor Filter
open scoped Ac

variable [Law] {I : Type} (U : UFrame I)
  {A B : I → Ac.{0}} [∀ i, Abel (A i)] [∀ i, Abel (B i)]
  [∀ i, QLinear (A i)] [∀ i, QLinear (B i)]
  [∀ i, Measured (A i)] [∀ i, Measured (B i)]
  (f : ∀ i, AF (A i) (B i)) {r : ℝ} (h : ∀ i, (f i).Scales r)

/-- Send by the family. Useful for positive r. -/
def stepRelay : (step U A).cat ⟶ (step U B).cat :=
  (step U A).send (step U B) id (fun i ↦ drive (f i) (h i).exact)

variable [U.CI] [BUP.Law]

omit [U.CI] [BUP.Law] in
private theorem nowMatch (C : I → Ac.{0}) [∀ i, Abel (C i)] [∀ i, QLinear (C i)]
    [∀ i, Measured (C i)] : (step U C).MatchesNow (run C) :=
  (step_match U C).toMatches

theorem step_via (r0 : 0 < r) : (step U A).Via (step U B) id
    (fun i ↦ drive (f i) (h i).exact) (stepRelay U f h) := by
  refine (nowMatch U A).via_times (nowMatch U B) (r := r) tendsto_id ?_
  exact DSeries.times_of_shows_const (.of_forall fun i ↦ drive_shows _ (h i) r0)


theorem step_shows (r0 : 0 < r) :
    (stepRelay U f h).Shows (stepPrice U A) (stepPrice U B) r :=
  (nowMatch U A).send_shows (nowMatch U B) tendsto_id
    (.of_forall fun i ↦ drive_shows _ (h i) r0)


section hearts
variable [Serre.Available.{0}]

abbrev stepUp (A : I → Ac.{0}) [∀ i, Abel (A i)]
    [∀ i, QLinear (A i)] [∀ i, Measured (A i)] :=
  Cuts.into (stepUnit U A)

local notation "P" => U.ranked A

omit [U.CI] [BUP.Law] [Law] [∀ i, QLinear (A i)] in
private theorem natural {T : Type} [Category T] (F G : (P).cat ⥤ T)
    (t : ∀ X, F.obj X ≅ G.obj X)
    (n : ∀ X Y m, F.map ((P).map X Y m).cat ≫ (t Y).hom =
      (t X).hom ≫ G.map ((P).map X Y m).cat)
    {X Y} (g : X ⟶ Y) : F.map g ≫ (t Y).hom = (t X).hom ≫ G.map g := by
  obtain ⟨W, s, f, hs, he⟩ := (P).roof (show Mor X Y from g)
  let w := ((P).map W X s).cat
  have : IsIso w := ⟨hs⟩
  have e : w ≫ g = _ := congrArg Mor.cat he
  rw [← cancel_epi (F.map w), ← Category.assoc, ← map_comp, e, n, ← e, map_comp,
    ← Category.assoc, ← n, Category.assoc]


theorem stepUp_map (X Y) (u) :
    (stepUp U A).map ((P).map X Y u).cat =
      (step U A).q.h.map ((stepBend U A).liftMap X Y u) :=
  (stepBend U A).bridge_map X Y u

local notation "g" => U.relay f h

theorem step_up (r0 : 0 < r) :
    Nonempty (stepUp U A ⋙ (stepRelay U f h).h ≅ (g).cat ⋙ stepUp U B) := by
  obtain ⟨t, n⟩ := (step_via U f h r0).weave
    (stepBend U A).lift (fun X ↦ (stepBend U B).lift (g X))
    (fun X i ↦ (driveUp (f i) (h i).exact).app (X.rep i))
  refine ⟨NatIso.ofComponents t (natural U
    (stepUp U A ⋙ (stepRelay U f h).h) ((g).cat ⋙ stepUp U B) t ?_)⟩
  intro X Y u
  have hmap : (g).cat.map ((P).map X Y u).cat = _ :=
    congrArg Mor.cat (U.relay_map f h X Y u)
  rw [Functor.comp_map, Functor.comp_map, stepUp_map, hmap]
  erw [stepUp_map]
  apply n
  intro i
  rw [(stepBend U A).eval_liftMap, (stepBend U B).eval_liftMap]
  exact (driveUp (f i) (h i).exact).hom.naturality (u i).cat


end hearts

theorem step_eq {F} (e : (step U A).Via (step U B) id
    (fun i ↦ drive (f i) (h i).exact) F) : stepRelay U f h = F :=
  (nowMatch U A).valid.send_eq e

omit [U.CI] [BUP.Law] in
theorem step_congr {g : ∀ i, AF (A i) (B i)} {s : ℝ} (k : ∀ i, (g i).Scales s)
    (e : ∀ i, AI (f i) (g i)) :
    stepRelay U f h = stepRelay U g k :=
  congrArg ((step U A).send (step U B) id) (funext fun i ↦ drive_congr _ _ _ (e i))

theorem step_id (l : ∀ i, (AF.id (A i)).Scales r) :
    stepRelay U (fun i ↦ AF.id (A i)) l = 𝟙 (step U A).cat := by
  apply step_eq
  erw [funext fun i ↦ drive_id (l i).exact]
  exact .id _

variable {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, QLinear (C i)] [∀ i, Measured (C i)]

theorem step_seq (g : ∀ i, AF (B i) (C i)) {s t : ℝ} (k : ∀ i, (g i).Scales s)
    (l : ∀ i, ((f i).seq (g i)).Scales t)
    (r0 : 0 < r) (s0 : 0 < s) :
    stepRelay U (fun i ↦ (f i).seq (g i)) l = stepRelay U f h ≫ stepRelay U g k := by
  apply step_eq
  erw [funext fun i ↦ drive_seq _ (h i).exact _ (k i).exact]
  exact (step_via U f h r0).trans (step_via U g k s0)
end OAI.NumberTheory.Langlands.DG.Db
