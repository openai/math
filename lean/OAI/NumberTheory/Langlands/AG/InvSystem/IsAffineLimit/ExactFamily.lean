module

public import OAI.NumberTheory.Langlands.AG.InvSystem.IsAffineLimit.Universal
public import OAI.NumberTheory.Langlands.AG.InvSystem.IsAffineLimit.Short
import OAI.NumberTheory.Langlands.AG.BShortOps

/-! # Finite diagrams, linearity and exactness -/

open CategoryTheory Filter
noncomputable section
namespace OAI.NumberTheory.Langlands.AG.InvSystem.IsAffineLimit

section
variable [AffineLimitLaw] {k : Type} [CommRing k] {ι : Type} [Preorder ι] [Nonempty ι]
  [IsDirectedOrder ι] {s : InvSystem k ι} {L : Space k} {π : ∀ i, L ⟶ s.obj i}
  (h : s.IsAffineLimit π)

lemma eventually_read {i} {A B : Bund (s.obj i)}
    (f : (h.pullFamily.F i).obj A ⟶ (h.pullFamily.F i).obj B) :
    ∀ᶠ j in atTop, ∀ a : i ≤ j, ∃ x, h.pullFamily.read a a x = f := by
  obtain ⟨m, a, x, rfl⟩ := h.lift_same f
  exact (eventually_ge_atTop m).mono fun _ b _ => ⟨_, h.pullFamily.read_advance a a b x⟩

/-- A finite diagram is defined at a common level. Relations are detected
at a possibly higher common level by `eq_hom`. -/
public lemma eventually_diagram {V E : Type*} [Finite V] [Finite E] (p q : E → V)
    (X : V → Bund L) (f : ∀ e, X (p e) ⟶ X (q e)) :
    ∀ᶠ i in atTop, ∃ (A : V → Bund (s.obj i)) (t : ∀ v, X v ≅ (h.pullFamily.F i).obj (A v)),
      ∀ e, ∃ x, f e = (t (p e)).hom ≫ (h.pullFamily.F i).map x ≫ (t (q e)).inv := by
  have r (v) : ∀ᶠ i in atTop, ∃ A, Nonempty (X v ≅ (h.pullFamily.F i).obj A) := by
    obtain ⟨j, A, ⟨e⟩⟩ := h.represents (X v)
    exact (eventually_ge_atTop j).mono fun _ a => ⟨_, ⟨e.symm ≪≫ h.pullFamily.step a _⟩⟩
  obtain ⟨i, hi⟩ := (eventually_all.mpr r).exists
  choose A t using hi
  let u v := (t v).some
  filter_upwards [eventually_ge_atTop i, eventually_all.mpr
    (fun e => h.eventually_read ((u _).inv ≫ f e ≫ (u _).hom))] with j a hj
  refine ⟨_, fun v => u v ≪≫ h.pullFamily.step a _, fun e => ?_⟩
  obtain ⟨x, b⟩ := hj e a
  refine ⟨x, ?_⟩
  simpa only [BundleFamily.read, Iso.trans_hom, Iso.trans_inv, Category.assoc,
    Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id] using
    (u (p e)).hom ≫= b.symm =≫ (u (q e)).inv

lemma chain {X Y Z : Bund L} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ∃ (i : ι) (A B D : Bund (s.obj i)) (x : A ⟶ B) (y : B ⟶ D)
      (u : X ≅ (h.pullFamily.F i).obj A) (v : Y ≅ (h.pullFamily.F i).obj B)
      (w : Z ≅ (h.pullFamily.F i).obj D),
      f = u.hom ≫ (h.pullFamily.F i).map x ≫ v.inv ∧
      g = v.hom ≫ (h.pullFamily.F i).map y ≫ w.inv := by
  obtain ⟨i, A, t, b⟩ := (h.eventually_diagram
    (Bool.rec none (some false)) (Bool.rec (some false) (some true))
    (Option.rec X (Bool.rec Y Z)) (Bool.rec f g)).exists
  obtain ⟨x, hx⟩ := b false
  obtain ⟨y, hy⟩ := b true
  exact ⟨i, _, _, _, x, y, t none, t (some false), t (some true), hx, hy⟩

lemma parallel {X Y : Bund L} (f g : X ⟶ Y) :
    ∃ (i : ι) (A B : Bund (s.obj i)) (x y : A ⟶ B)
      (u : X ≅ (h.pullFamily.F i).obj A) (v : Y ≅ (h.pullFamily.F i).obj B),
      f = u.hom ≫ (h.pullFamily.F i).map x ≫ v.inv ∧
      g = u.hom ≫ (h.pullFamily.F i).map y ≫ v.inv := by
  obtain ⟨i, A, t, b⟩ := (h.eventually_diagram
    (fun _ => false) (fun _ => true)
    (Bool.rec X Y) (Bool.rec f g)).exists
  obtain ⟨x, hx⟩ := b false
  obtain ⟨y, hy⟩ := b true
  exact ⟨i, _, _, x, y, t false, t true, hx, hy⟩

end

public section

variable {C : Type*} [Category* C]

/-- Iso-invariant predicate of short exact sequences. -/
structure ExactTest (C : Type*) [Category* C] where
  short : ∀ {A B D : C}, (A ⟶ B) → (B ⟶ D) → Prop
  of_iso {A B D A' B' D' : C} {f : A ⟶ B} {g : B ⟶ D} {x : A' ⟶ B'} {y : B' ⟶ D'}
    (u : A ≅ A') (v : B ≅ B') (w : D ≅ D') :
    f ≫ v.hom = u.hom ≫ x → g ≫ w.hom = v.hom ≫ y → short f g → short x y

variable {k : Type} [CommRing k] {L : Space k}
  [Preadditive C] [Linear k C] (T : ExactTest C)

/-- Linearity and exactness for functors out of bundles. -/
structure ExactLinear (G : Bund L ⥤ C) : Prop where
  additive : G.Additive
  linear : G.Linear k
  short {A B D : Bund L} {f : A ⟶ B} {g : B ⟶ D} :
    QC.BShort f.hom g.hom → T.short (G.map f) (G.map g)

lemma ExactLinear.of_iso {G H : Bund L ⥤ C}
    (hg : ExactLinear T G) (e : G ≅ H) : ExactLinear T H where
  additive := have := hg.additive; Functor.additive_of_iso e
  linear := have := hg.linear; Functor.linear_of_iso k e
  short h := T.of_iso (e.app _) (e.app _) (e.app _) (e.hom.naturality _) (e.hom.naturality _)
    (hg.short h)

variable {ι : Type} [Preorder ι] {s : InvSystem k ι} {π : ∀ i, L ⟶ s.obj i}

local instance add (h : s.IsAffineLimit π) (i) : (h.pullFamily.F i).Additive where
  map_add := by intros; rfl

local instance lin (h : s.IsAffineLimit π) (i) : (h.pullFamily.F i).Linear k where
  map_smul := by intros; rfl

omit [Preadditive C] [Linear k C] in
private lemma move (G : Bund L ⥤ C)
    {A B D A' B' D' : Bund L} {f : A ⟶ B} {g : B ⟶ D} {x : A' ⟶ B'} {y : B' ⟶ D'}
    (u : A ≅ A') (v : B ≅ B') (w : D ≅ D')
    (p : u.hom ≫ x = f ≫ v.hom) (q : v.hom ≫ y = g ≫ w.hom)
    (h : T.short (G.map x) (G.map y)) : T.short (G.map f) (G.map g) := by
  refine T.of_iso (G.mapIso u.symm) (G.mapIso v.symm) (G.mapIso w.symm) ?_ ?_ h
  · simp only [Functor.mapIso_hom, Iso.symm_hom, ← G.map_comp]
    congr 1
    rw [← cancel_epi u.hom, ← Category.assoc, p]; simp
  · simp only [Functor.mapIso_hom, Iso.symm_hom, ← G.map_comp]
    congr 1
    rw [← cancel_epi v.hom, ← Category.assoc, q]; simp

variable [AffineLimitLaw] [Nonempty ι] [IsDirectedOrder ι]

/-- Exactness and linearity detected on restrictions. -/
theorem detect (h : s.IsAffineLimit π) (G : Bund L ⥤ C) :
    ExactLinear T G ↔ ∀ i, ExactLinear T ((h.legs G).F i) := by
  change _ ↔ ∀ i, ExactLinear T (h.pullFamily.F i ⋙ G)
  constructor
  · intro e i
    have := e.additive
    have := e.linear
    exact ⟨inferInstance, inferInstance, fun b => e.short (b.pull _)⟩
  intro e
  constructor
  · constructor
    intro _ _ f g
    obtain ⟨i, A, B, x, y, u, v, rfl, rfl⟩ := h.parallel f g
    have m : G.map ((h.pullFamily.F i).map (x + y)) =
        G.map ((h.pullFamily.F i).map x) + G.map ((h.pullFamily.F i).map y) :=
      (e i).additive.map_add (f := x) (g := y)
    rw [← Preadditive.comp_add, ← Preadditive.add_comp, ← (h.pullFamily.F i).map_add]
    simp only [G.map_comp, m, Preadditive.add_comp, Preadditive.comp_add]
  · constructor
    intro _ _ f r
    obtain ⟨i, A, B, x, y, u, v, rfl, _⟩ := h.parallel f f
    have m : G.map ((h.pullFamily.F i).map (r • x)) = r • G.map ((h.pullFamily.F i).map x) :=
      (e i).linear.map_smul x r
    rw [← Linear.comp_smul, ← Linear.smul_comp, ← (h.pullFamily.F i).map_smul]
    simp only [G.map_comp, m, Linear.smul_comp, Linear.comp_smul]
  intro _ _ _ f g b
  obtain ⟨i, A, B, D, x, y, u, v, w, hx, hy⟩ := h.chain f g
  have p : u.hom ≫ (h.pullFamily.F i).map x = f ≫ v.hom := by simp [hx]
  have q : v.hom ≫ (h.pullFamily.F i).map y = g ≫ w.hom := by simp [hy]
  apply move T G u v w p q
  obtain ⟨j, a, z⟩ := (h.bShort_iff A.property B.property D.property x.hom y.hom).mp
    (b.of_iso ((Bund.ι L).mapIso u) ((Bund.ι L).mapIso v) ((Bund.ι L).mapIso w)
      (congrArg (·.hom) p) (congrArg (·.hom) q))
  apply move T G _ _ _ (h.pullFamily.natural a x) (h.pullFamily.natural a y)
  exact (e j).short (f := (s.vb a).map x) (g := (s.vb a).map y) z

end
end OAI.NumberTheory.Langlands.AG.InvSystem.IsAffineLimit
