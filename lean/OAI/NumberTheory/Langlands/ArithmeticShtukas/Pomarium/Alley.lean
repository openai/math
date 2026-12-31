module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Wind
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Promotes.Knot
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Sap.Drop
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Nick
public import OAI.NumberTheory.Langlands.Price.IsIntegral.IntegralHeart
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.BranchGoal
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Ladder
import OAI.NumberTheory.Langlands.LatticeModifications.Tree.Generation
import OAI.NumberTheory.Langlands.Price.Complete
import OAI.NumberTheory.Langlands.Cuts.LayerCut
import OAI.NumberTheory.Langlands.Price.IsIntegral.HeartLength
import OAI.NumberTheory.Langlands.DG.Exact

/-!
# Interchange on a price ray

Assemble ingredients for the two-edge crossing via trees, including
promotion of the raw splitting. Do the interchange at generators and
promote the crossing.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium

open _root_.CategoryTheory

open DG LatticeModifications Tree Cache PIT UpperHalfPlane

set_option autoImplicit false

/-- The stage for interchange: priced category C, evaluations E, raw seeds A,
and a high crate B of seeds. -/
structure Alley (A B : Type) [Category.{0} A] [Category.{0} B]
    (C : DGCat.{0}) [Stable C] where
  D : Metal
  P : ℍ → Price C.triCat
  E : ℚ → (C.Obj ⥤ D.C.Obj)
  L : ℚ
  J : A ⥤ C.Obj
  width : A → Qty
  W : B ⥤ A
  Hot : ℚ → A → Prop
  Seed : ℝ → C.Obj → Prop

namespace Alley

open ArithmeticGeometry.Langlands

variable {A B : Type} [Category.{0} A] [Category.{0} B]
    {C : DGCat.{0}} [Stable C] {M : Type} (s : Alley A B C)

abbrev node : Node ((↑) : ℚ → ℝ) s.D.heart where
  Act := C.triCat
  P := s.P
  Coef := s.D.C.triCat
  Q := s.D.price
  Γ := s.E
  H := s.D.price.coh (-1/2)

/-- Hypotheses. In particular: node foundation, and promotion from the crate. -/
structure Good : Prop where
  metal : s.D.Good
  tail : 1 ≤ s.L
  enhanced (r) : ∃ F : Enh C s.D.C, F.h = s.E r
  basis :
    letI := metal.integral.iMeasured
    ∃ g, s.node.Basis s.Seed g
  polar : Polar s.L s.node
  promotes : Promotes (s.W ⋙ s.J) (s.P I)
  hot {r a X} : s.L - 1 ≤ r → s.Seed a X → 0 < a → ∃ v, s.Hot r v ∧ X = s.J.obj v
  seed (i) : s.Seed 1 (s.J.obj (s.W.obj i))
  ripe {r} (hr : -1 < (r : ℚ)) (i) : s.Hot r (s.W.obj i)
  full {i v} : s.width v = s.width (s.W.obj i) → ∃ j, v = s.W.obj j

/-- Price hypothesis on an operation. -/
structure Breezy (P : ℍ → Price C.triCat) (a : Nick M C C) : Prop where
  source : (P I).MapBounded (P I) a.src.h
  target (z w) : (P w).MapBounded (P z) a.tgt.h
  wind : Wind P a.tgt.ob

abbrev row (a : Nick M C C) (m : M) := natH (a.cash m)

variable {s} {r : ℚ} {a : Nick M C C}

private lemma nonneg (h : s.Good) (hr : s.L - 1 ≤ r) : 0 ≤ r :=
  (sub_nonneg.mpr h.tail).trans hr

private lemma prices (h : s.Good) (ha : Breezy s.P a) (hr : s.L - 1 ≤ r) :
    Edge.Prices s.node s.node a.tgt.h r 0 := by
  let := h.metal.integral.iMeasured
  obtain ⟨_, basis⟩ := h.basis
  obtain ⟨_, box⟩ := basis.boxes
  have hx : (0 : ℝ) ≤ r := by exact_mod_cast nonneg h hr
  exact ⟨fun ht => Wind.lower ha.wind box ha.target (ht.le.trans hx),
    Wind.upper ha.wind box r⟩

private lemma bounded (h : s.Good) (r) : (s.P I).MapBounded s.D.price (s.E r) := by
  let := h.metal.integral.iMeasured
  obtain ⟨d, basis⟩ := h.basis
  obtain ⟨_, box⟩ := basis.boxes
  obtain ⟨c, _, hc⟩ := box.eval_cost I r
  refine ⟨⟨max (d * Slot.angle I r) (d * (1 - Slot.angle I r)), ⟨?_, ?_⟩⟩, c, hc⟩
  · exact fun _ _ hp _ hq => box.eval_ge r hp
      (lt_of_lt_of_le hq (sub_le_sub_left (le_max_left _ _) _))
  · exact fun _ _ hp => s.D.price.low_mono (box.eval_low r hp)
      (add_le_add_right (le_max_right _ _) _)

private lemma heart {D : Metal} {X} (hx : D.price.Icc 0 0 X) :
    D.price.Ioc (-1/2) (-1/2+1) X :=
  ⟨hx.1 (by norm_num), D.price.low_mono hx.2 (by norm_num)⟩

private lemma noNeg {D : Metal} {X Y}
    (hx : D.price.Icc 0 0 X) (hy : D.price.Icc 0 0 Y) :
    D.C.NoNeg X Y :=
  D.price.noNeg (heart hx).1 (heart hy).2

-- Passing to degree-zero heart by cohomology preserves generation here.
open scoped Ac in
private lemma generates {D : Metal} (h : D.Good) {X Y} {f : M → (X ⟶ Y)}
    (b : Sap.Bright D f) : Generates (fun m => D.price.Hmap (-1/2) (f m)) := by
  let X' : D.heart := ⟨X, heart b.src⟩
  let Y' : D.heart := ⟨Y, heart b.tgt⟩
  apply Generates.of_zero
  intro Z g hg
  apply (D.price.Hiso _ Y').hom_epic.cancel.mp
  rw [Mor.seq_zero]
  apply Mor.unheart_inj
  refine b.det (h.integral.pure_iHeart Z) _ fun m => ?_
  suffices (Mor.heart (f m) : Mor X' Y') ≫ₐ (D.price.Hiso _ Y').hom ≫ₐ g = 0
    from congrArg Mor.unheart this
  rw [← Mor.seq_assoc, D.price.Hiso_nat, Mor.seq_assoc]
  exact (congrArg (fun w => (D.price.Hiso _ X').hom ≫ₐ w) (hg m)).trans (Mor.seq_zero _ _)

abbrev Drops (s : Alley A B C) (a : Nick M C C) (r) :=
  Sap.Drops s.J (row a) s.D (s.E r) (s.Hot r)

abbrev Base (s : Alley A B C) (a : Nick M C C) :=
  Sap.Base s.J a.src.h s.width

abbrev Twist (s : Alley A B C) (b a : Nick M C C) :=
  Sap.Twist s.J b.src.h a.src.h

private lemma good (h : s.Good)
    (d : s.Drops a r)
    {v} (hv : s.Hot r v) :
    s.node.Good (fun m => (row a m).app (s.J.obj v)) r :=
  ⟨(d.bright hv).src, (d.bright hv).tgt, generates h.metal (d.bright hv)⟩

private lemma splitter (h : s.Good) (ha : Breezy s.P a) (hr : -1 < r)
    (d : s.Drops a r) :
    ∃ sp : Split d.n (a.src.h ⋙ s.E r) (s.E r),
      ∀ {v : A} (hv : s.Hot r v), (∃ i, v = s.W.obj i) →
        (∀ k, d.up hv k = (sp.up k).app (s.J.obj v)) ∧
        (∀ k, d.down hv k = (sp.down k).app (s.J.obj v)) := by
  let raw : Split d.n ((s.W ⋙ s.J) ⋙ a.src.h ⋙ s.E r) ((s.W ⋙ s.J) ⋙ s.E r) :=
    { up k :=
        { app i := d.up (h.ripe hr i) k
          naturality _ _ f := d.upNatural _ _ k (s.W.map f) }
      down k :=
        { app i := d.down (h.ripe hr i) k
          naturality _ _ f := d.downNatural _ _ k (s.W.map f) }
      total i := d.total (h.ripe hr i) }

  -- Degree zero on the crate; so the no-negative-Ext needed for promotion.
  have eg := h.enhanced r
  have ef : ∃ F : Enh C s.D.C, F.h = a.src.h ⋙ s.E r := by
    obtain ⟨G, hG⟩ := eg
    exact ⟨G.comp a.src, by rw [DGCat.Obj.comp_h, hG]⟩
  have pf (i) := (d.bright (h.ripe hr i)).src
  have pg (i) : s.D.price.Icc 0 0 ((s.E r).obj (s.J.obj (s.W.obj i))) := by
    let := h.metal.integral.iMeasured
    obtain ⟨_, basis⟩ := h.basis
    exact basis.positive r (h.seed i) (neg_lt_iff_pos_add'.mp (by exact_mod_cast hr))
  have b := bounded h r
  obtain ⟨sp, u, v⟩ := h.promotes.split h.metal.complete.directComplete
    ef eg (ha.source.trans b) b
    (fun i j => noNeg (pf i) (pf j)) (fun i j => noNeg (pf i) (pg j))
    (fun i j => noNeg (pg i) (pf j)) raw
  exact ⟨sp, by rintro _ hv ⟨i, rfl⟩; exact ⟨fun k => (u k i).symm, fun k => (v k i).symm⟩⟩

-- Transport a splitting along an isomorphism; naturality.
private lemma up_iso {C D : Type} [Category.{0} C] [Category.{0} D]
    {S : C ⥤ C} {E : C ⥤ D} (n : S ⋙ E ⟶ E)
    {X Y : C} (i : X ≅ Y) {f : E.obj (S.obj Y) ⟶ E.obj Y} (h : f = n.app Y) :
    E.map (S.map i.hom) ≫ f ≫ E.map i.inv = n.app X := by
  subst f
  change (S ⋙ E).map i.hom ≫ n.app Y ≫ _ = _
  rw [n.naturality_assoc, ← E.map_comp, i.hom_inv_id, E.map_id, Category.comp_id]

private lemma down_iso {C D : Type} [Category.{0} C] [Category.{0} D]
    {S : C ⥤ C} {E : C ⥤ D} (n : E ⟶ S ⋙ E)
    {X Y : C} (i : X ≅ Y) {f : E.obj Y ⟶ E.obj (S.obj Y)} (h : f = n.app Y)
    {Z} (g : E.obj (S.obj X) ⟶ Z) :
    E.map i.hom ≫ f ≫ E.map (S.map i.inv) ≫ g = n.app X ≫ g := by
  subst f
  change E.map i.hom ≫ n.app Y ≫ (S ⋙ E).map i.inv ≫ g = _
  rw [← n.naturality_assoc, ← E.map_comp_assoc, i.hom_inv_id, E.map_id, Category.id_comp]

variable {b : Nick M C C}

/-- Promote the splitter for a; verify travel through b. -/
private lemma travels (h : s.Good) (ha : Breezy s.P a) (hr : -1 < r)
    {d : s.Drops a r} {lb : s.Base b} {t : s.Twist b a}
    (e : Sap.Carries lb t (row b) d) :
    ∃ (n : ℕ) (sp : Split n (a.src.h ⋙ s.E r) (s.E r)),
      ∀ i, Travels (row b) sp (s.J.obj (s.W.obj i)) (t.b (s.W.obj i)) := by
  obtain ⟨sp, agree⟩ := splitter h ha hr d
  refine ⟨_, sp, fun i => ?_⟩
  let v := s.W.obj i
  have hv : s.Hot r v := h.ripe hr i
  have mem := h.full (lb.same v)
  have hl : s.Hot r (lb.load v) := mem.elim fun j e => e.symm ▸ h.ripe hr j
  obtain ⟨up, down⟩ := agree hl mem
  refine ⟨fun k => ?_, fun k => ?_⟩
  · obtain ⟨g, hg⟩ := e.ridesUp hv hl k
    refine ⟨g, fun m => (hg m).trans ?_⟩
    rw [up_iso _ _ (up k), Category.assoc]
  · obtain ⟨g, hg⟩ := e.ridesDown hv hl k
    refine ⟨g, fun m => (hg m).trans ?_⟩
    rw [down_iso _ _ (down k), Category.assoc]

private lemma calm (h : s.Good) {X Y}
    (hx : Bright s.L s.node X) (hy : Bright s.L s.node Y) :
    C.NoNeg X Y := by
  rw [C.noNeg_shift]
  intro n hn
  have f := h.polar.calm hx hy n hn
  exact ⟨fun x y => (f x).trans (f y).symm⟩

private lemma branch (h : s.Good) (ha : Breezy s.P a)
    {lb : s.Base b} (t : s.Twist b a)
    (drops : ∀ r, ∃ d : s.Drops a r, Sap.Carries lb t (row b) d) :
    BranchHyp s.node s.Seed (row a) (row b)
      (fun i => s.J.obj (s.W.obj i)) (fun i => t.b (s.W.obj i)) s.L := by
  refine ⟨a.src.exact, a.tgt.exact, ?_, ?_⟩
  · intro i r hr
    obtain ⟨d, _⟩ := drops r
    exact good h d (h.ripe (by exact_mod_cast hr) i)
  · intro r hr
    have high : -1 < r := (by decide : (-1 : ℚ) < 0).trans_le (nonneg h hr)
    obtain ⟨d, hd⟩ := drops r
    refine ⟨?_, prices h ha hr, travels h ha high hd⟩
    intro c X hx hc
    obtain ⟨_, hv, rfl⟩ := h.hot hr hx hc
    exact good h d hv

/-- Cross operations on the priced active category. -/
theorem interchange [BranchLaw] (h : s.Good) (ha : Breezy s.P a) (hb : Breezy s.P b)
    {lb : s.Base b} {la : s.Base a} (t : s.Twist b a)
    (drops : ∀ r, ∃ (d : s.Drops b r) (d' : s.Drops a r),
      Sap.Carries lb t (row b) d' ∧ Sap.Carries la t.symm (row a) d)
    (m : M) :
    ∃ x : ∀ X, Adder a.src.h a.tgt.h (row a m) b.tgt.h X,
      ∀ (X Y) (f : X ⟶ Y), Adder.Motion f (x X) (x Y) := by
  -- First cross on the generating crate.
  let := h.metal.integral.iMeasured
  have := h.metal.integral.iMeasured_complete h.metal.complete
  obtain ⟨_, basis⟩ := h.basis
  obtain ⟨cross, bright⟩ := BranchLaw.flip s.node (row a) (row b) (fun i => s.J.obj (s.W.obj i))
    (fun i => t.b (s.W.obj i)) h.tail h.polar basis
    (branch (lb := lb) h ha t (by
      intro r
      obtain ⟨_, _, e, _⟩ := drops r
      exact ⟨_, e⟩))
    (branch (lb := la) h hb t.symm (by
      intro r
      obtain ⟨_, _, _, e⟩ := drops r
      exact ⟨_, e⟩))

  -- Then promote the crossing.
  obtain ⟨x, motion⟩ := cross m
  exact h.promotes.cross (a.cash m) ha.source (ha.target I I) (hb.target I I)
    (fun i j => calm h (bright i).1 (bright j).2.1)
    (fun i j => calm h (bright i).1 (bright j).2.2.2)
    (fun i j => calm h (bright i).2.2.1 (bright j).2.2.2)
    x (fun f => motion _ _ _ (t.natural (s.W.map f)))

end Alley

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium
