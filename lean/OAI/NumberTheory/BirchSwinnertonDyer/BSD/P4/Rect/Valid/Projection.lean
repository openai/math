module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Retape
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Valid.Cascade
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Valid.Full
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.PaneSteady

/-!
# Higher floors: the common stage calculation

Square on compact stages → square on full stages → comparison on cohomology.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Valid

open _root_.CategoryTheory CategoryTheory Limits Category
open SharedCat

variable {p : Cfg} {C : Type*} [Category* C] [Abelian C]
    {X : Raw p C} (x : Valid X)
    {f g : Flooring p} (h : f ≤ g) {i : Finset ℝ}

/-- Compact comparison: kill what the new stages no longer see (`retape`). -/
def raiseR (h : f ≤ g) : x.R (fl := f) ⟶ x.R (fl := g) where
  app i := (x.retape f g i (fun a _ => h a)).choose
  naturality i j e := by
    have := x.GR_epi (fl := f) i
    have w (i) := (x.retape f g i (fun a _ => h a)).choose_spec
    rw [← cancel_epi ((x.GR (fl := f)).app i), ← assoc,
      ← NatTrans.naturality, assoc, w, NatTrans.naturality, ← assoc, w]

@[reassoc] lemma GR_raiseR :
    x.GR (fl := f) ≫ x.raiseR h = x.GR (fl := g) :=
  NatTrans.ext (funext fun i => (x.retape f g i (fun a _ => h a)).choose_spec)

@[reassoc] lemma GR_raiseR_app (i) :
    (x.GR (fl := f)).app i ≫ (x.raiseR h).app i = (x.GR (fl := g)).app i :=
  NatTrans.congr_app (x.GR_raiseR h) i

lemma raiseR_iso (e : Set.EqOn f.level g.level i) :
    IsIso ((x.raiseR h).app i) := by
  obtain ⟨q, w⟩ := x.retape g f i (fun a ha => (e ha).ge)
  have := x.GR_epi (fl := f) i
  have := x.GR_epi (fl := g) i
  refine ⟨q, ?_, ?_⟩
  · rw [← cancel_epi ((x.GR (fl := f)).app i), GR_raiseR_app_assoc, w, comp_id]
  · rw [← cancel_epi ((x.GR (fl := g)).app i), ← assoc, w, GR_raiseR_app, comp_id]

variable (d : @Tableau p g i)

/-- Identical projections to every compact stage at the new floor. -/
lemma raiseR_pc :
    (x.raiseR h).app i ≫ x.pc (fl := g) d =
      x.pc (fl := f) (d.atLower f (fun a _ => h a)) := by
  have := x.GR_epi (fl := f) i
  rw [← cancel_epi ((x.GR (fl := f)).app i), GR_raiseR_app_assoc]
  exact (x.GR_lower_pc (f := f) d (fun a _ => h a)).symm

lemma KR_raiseR :
    x.KR (fl := f) ≫ x.raiseR h = x.KR (fl := g) := by
  refine NatTrans.ext (funext fun i => (x.pc_reel (fl := g) i).joint fun d => ?_)
  rw [NatTrans.comp_app, assoc, x.KR_pc (fl := g) d, raiseR_pc,
    x.KR_pc (fl := f) (d.atLower f _)]
  rfl

/-- Compare full residues by combining the compact and germ data. -/
def raiseF (h : f ≤ g) : x.F (fl := f) ⟶ x.F (fl := g) :=
  pushout.desc (x.raiseR h ≫ x.RF) x.ΓF (by rw [← assoc, KR_raiseR]; exact pushout.condition)

@[reassoc] lemma RF_raiseF :
    x.RF (fl := f) ≫ x.raiseF h = x.raiseR h ≫ x.RF (fl := g) :=
  pushout.inl_desc ..

@[reassoc] lemma ΓF_raiseF :
    x.ΓF (fl := f) ≫ x.raiseF h = x.ΓF (fl := g) :=
  pushout.inr_desc ..

/-- Unchanged quotient by compact residues. -/
lemma raiseF_FZ :
    x.raiseF h ≫ x.FZ (fl := g) = x.FZ (fl := f) := by
  refine (x.F_square (fl := f)).hom_ext ?_ ?_
  · rw [RF_raiseF_assoc, (x.R_F_Z (fl := f)).zero, (x.R_F_Z (fl := g)).zero, comp_zero]
  · rw [ΓF_raiseF_assoc, x.ΓF_FZ (fl := g), x.ΓF_FZ (fl := f)]

@[reassoc] lemma RF_raiseF_app (i) :
    (x.RF (fl := f)).app i ≫ (x.raiseF h).app i =
      (x.raiseR h).app i ≫ (x.RF (fl := g)).app i :=
  NatTrans.congr_app (x.RF_raiseF h) i

@[reassoc] lemma plusF_raiseF_app (i) :
    (x.plusF (fl := f)).app i ≫ (x.raiseF h).app i =
      (x.plusF (fl := g)).app i := by
  have w : x.plusF (fl := f) ≫ x.raiseF h = x.plusF (fl := g) := by
    rw [plusF, assoc, ΓF_raiseF]
  exact NatTrans.congr_app w i

lemma RF_pf :
    (x.RF (fl := g)).app i ≫ x.pf (fl := g) d =
      x.pc (fl := g) d ≫ x.calf (fl := g) d :=
  (x.plusPush_app (fl := g) i).inl_desc ..

/-- Identical projections to every full stage at the new floor. -/
lemma raiseF_pf :
    (x.raiseF h).app i ≫ x.pf (fl := g) d =
      x.pf (fl := f) (d.atLower f (fun a _ => h a)) := by
  refine (x.plusPush_app (fl := f) i).hom_ext ?_ ?_
  · rw [x.RF_pf (d.atLower f _), RF_raiseF_app_assoc, RF_pf,
      ← assoc, raiseR_pc]
    rfl
  · rw [plusF_raiseF_app_assoc, x.plusF_pf (fl := g) d,
      x.plusF_pf (fl := f) (d.atLower f _)]
    rfl

section Stage

open Gem
variable [fl : Flooring p]

lemma plusF_FA_app (i) : x.plusF.app i ≫ x.FA.app i = 0 := by
  have w : x.plusF ≫ x.FA = 0 := by rw [plusF, assoc, x.Γ_F_A.zero, comp_zero]
  exact NatTrans.congr_app w i

/-- Projection through the first cell coordinate of the full stage. -/
lemma pf_cell (d : Tableau p i) :
    x.pf d ≫ (x.castStage d).fst ≫ biprod.fst =
      x.FA.app i ≫ x.cell d.D d.above d.here.ge := by
  refine (x.plusPush_app i).hom_ext ?_ ?_
  · have e : x.calf d ≫ (x.castStage d).fst = biprod.fst := by
      rw [calf, BinSum.map_fst, comp_id, BinSum.std_fst]
    have w : x.RF.app i ≫ x.FA.app i = x.RA.app i := NatTrans.congr_app x.RF_FA i
    rw [← assoc, RF_pf, assoc, reassoc_of% e, reassoc_of% w, pc,
      biprod.lift_fst_assoc, biprod.lift_fst]
  · have e : embed.map (x.γpf d) ≫ (x.castStage d).fst = 0 := by
      have q : (x.castStage d).inr = embed.map (x.fullStage d).inr := id_comp _
      rw [γpf, embed.map_comp, ← q, assoc, BinaryBicone.inr_fst, comp_zero]
    rw [← assoc, plusF_pf, assoc, reassoc_of% e, zero_comp, comp_zero,
      ← assoc, plusF_FA_app, zero_comp]

end Stage

/-- Comparison respects each common plate projection:
go through the common full stage, then activate its first cell coordinate. -/
lemma raiseF_cell (hi : i.Nonempty) (B : Plate) (l : i ⊆ B.face)
    (a : B.Above f.level) (b : B.Above g.level) :
    (x.raiseF h).app i ≫ (x.FA (fl := g)).app i ≫ x.cell (fl := g) B b l =
      (x.FA (fl := f)).app i ≫ x.cell (fl := f) B a l := by
  obtain ⟨d, k⟩ := Tableau.hit_plate (fl := g) hi B l b
  let d' := d.atLower f (fun j _ => h j)
  have k' : (@Tableau.D p f i d') ≤ B := k
  rw [← x.cell_act (fl := g) k d.above b d.here.ge,
    ← x.cell_act (fl := f) k' (@Tableau.above p f i d') a (@Tableau.here p f i d').ge,
    ← reassoc_of% (x.pf_cell (fl := g) d),
    ← reassoc_of% (x.pf_cell (fl := f) d'),
    ← assoc, raiseF_pf]
  rfl

attribute [local instance] Abelian.hasFiniteBiproducts

lemma raiseF_pane (J : Finset ℝ) {U : Slabs} (a : f.level ≤ U.lo) (b : g.level ≤ U.lo) :
    (co J).map (x.raiseF h) ≫ (co J).map (x.FA (fl := g)) ≫ x.pnπ (fl := g) J b =
      (co J).map (x.FA (fl := f)) ≫ x.pnπ (fl := f) J a := by
  have w : (faceIncl J).whiskerLeft (x.raiseF h) ≫
      (faceIncl J).whiskerLeft (x.FA (fl := g)) ≫ x.paneπ (fl := g) J b =
        (faceIncl J).whiskerLeft (x.FA (fl := f)) ≫ x.paneπ (fl := f) J a :=
    NatTrans.ext (funext fun s => x.raiseF_cell h s.property.2
      (U.plate s.val s.property.2) le_rfl (fun i _ => a i) (fun i _ => b i))
  have e := congrArg ((simplex J).cochainFunctor.map) w
  simp only [Functor.map_comp] at e
  exact e

variable {r : Rate p} {J : Finset ℝ}

lemma F_pane_quasi [fl : Flooring p] (s : StableOn X r ↑J) (m : 3 ≤ J.card)
    (n : ℤ) (hn : n + 2 ≤ J.card) {U : Slabs} (u : p.Broad U) (a : p.level ≤ U.lo) :
    QuasiIsoAt ((co J).map x.FA ≫ x.pnπ J a) n := by
  have := x.pn_quasi s m (n := n) (by omega) u a
  rw [quasiIsoAt_iff_comp_right, quasiIsoAt_iff_isIso_homologyMap]
  exact x.FA_iso s n hn

/-- In the stable range, both floors identify with the same broad pane. -/
lemma raiseF_quasi (s : StableOn X r ↑J) (m : 3 ≤ J.card)
    (n : ℤ) (hn : n + 2 ≤ J.card) :
    QuasiIsoAt ((co J).map (x.raiseF h)) n := by
  obtain ⟨U, u, b⟩ := p.exists_broad (fl := g)
  have a : f.level ≤ U.lo := fun i => (h i).trans (b i)
  have := x.F_pane_quasi (fl := g) s m n hn u b
  rw [← quasiIsoAt_iff_comp_right _ ((co J).map (x.FA (fl := g)) ≫ x.pnπ (fl := g) J b),
    x.raiseF_pane h J a b]
  exact x.F_pane_quasi (fl := f) s m n hn u a

lemma raiseR_quasi (s : StableOn X r ↑J) (m : 3 ≤ J.card)
    (n : ℤ) (hn : n + 2 ≤ J.card) :
    QuasiIsoAt ((co J).map (x.raiseR h)) n := by
  have w := (co_ses (x.R_F_Z (fl := f)) J).ladder
    (co_ses (x.R_F_Z (fl := g)) J) ((co J).map (x.raiseR h))
    ((co J).map (x.raiseF h)) (𝟙 _)
    (by rw [← Functor.map_comp, ← Functor.map_comp, RF_raiseF])
    (by rw [← Functor.map_comp, raiseF_FZ, comp_id])
  exact w.quasiIsoAt₁ n (x.raiseF_quasi h s m _ (by omega)) inferInstance
    (x.raiseF_quasi h s m n hn) inferInstance

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Valid
