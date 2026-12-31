module

public import OAI.NumberTheory.Langlands.AG.Picked

/-!
# Palette tints and field-point construction
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG.palette

open Set CategoryTheory AG Space

variable {k : Type} [CommRing k] {A B : CommAlgCat.{0} k}
  {X Z : Space k} {f : Z ⟶ X} {α : Type}

lemma Picked.unique (hA : IsField A) {x : palette f α A} {z w : Z A} {i j : α}
    (h : Picked x z i) (h' : Picked x w j) : z = w ∧ i = j := by
  let := hA.toField
  rcases h with ⟨e,he⟩
  rcases h' with ⟨d,hd⟩
  have eq := single x (𝟙 A) ⊥ z w e d (by rw [he]; simp) (by rw [hd]; simp)
  obtain ⟨ψ,hψ⟩ := exists_liftResidue ⊥ (𝟙 A) hA ⊥ (by simp)
  replace eq := congrArg (Z.map ψ) eq
  rw [← Z.map_comp,← Z.map_comp,hψ,Z.map_id,Z.map_id] at eq
  subst w
  exact ⟨rfl, Option.some.inj ((he ⊥).symm.trans (hd ⊥))⟩

lemma Picked.ext {x y : palette f α A} {z : Z A} {i : α}
    (h : Picked x z i) (h' : Picked y z i) : x = y := by
  refine ext_picked (h.over.trans h'.over.symm) ?_
  intro B hB φ w j
  constructor
  · intro hw
    obtain ⟨rfl,rfl⟩ := hw.unique hB (h.map φ)
    exact h'.map _
  · intro hw
    obtain ⟨rfl,rfl⟩ := hw.unique hB (h'.map φ)
    exact h.map _

def tint (x : palette f α A) (z : Z A) (e : (proj f α).app x = f.app z) :=
  (read x).color (𝟙 A) z ((X.map_id _).trans e)

lemma lc_tint (x : palette f α A) (z : Z A) (e) :
    IsLocallyConstant (tint x z e) := (read x).lc _ _ _

lemma picked_tint {x : palette f α A} {z : Z A} {a : α}
    (hA : IsField A) (p : PrimeSpectrum A) (e) :
    Picked x z a ↔ tint x z e p = some a :=
  picked_iff hA _ _

lemma tint_map (φ : A ⟶ B) (x : palette f α A) (z : Z A) (e e') (p) :
    tint x z e (primeMap φ p) =
    tint ((palette f α).map φ x) (Z.map φ z) e' p := by
  rw [tint, Coloring.naturality]
  exact congrFun ((Coloring.congr rfl (Category.id_comp φ) rfl).trans
    (color_eq_map x φ _ (by rw [f.naturality,←e]; rfl))) _

lemma tint_congr {x x' : palette f α A} {z z' : Z A}
    (hx : x = x') (hz : z = z') {e e'} {p} :
    tint x z e p = tint x' z' e' p := by subst x'; subst z'; rfl

variable {Y : Space k}

/-- Lift a compatible locally constant tint on all sheets to a palette
map. Uniqueness of selection need only be checked at field points. -/
lemma exists_paint (cf : Colorable f) (g : Y ⟶ X)
    (c : ∀ {A : CommAlgCat.{0} k} (y : Y A) (z : Z A),
      g.app y = f.app z → PrimeSpectrum A → Option α)
    (lc : ∀ {A} (y : Y A) z e, IsLocallyConstant (c y z e))
    (maps : ∀ {A B} (φ : A ⟶ B) y z e e' p,
      c y z e (primeMap φ p) = c (Y.map φ y) (Z.map φ z) e' p)
    (uniq : ∀ {A : CommAlgCat.{0} k}, IsField A → ∀ (p : PrimeSpectrum A) y z z' e e' i j,
      c y z e p = some i → c y z' e' p = some j → z = z') :
    ∃ a : Y ⟶ palette f α, a ≫ proj f α = g ∧
      ∀ {A : CommAlgCat.{0} k}, IsField A → ∀ (p : PrimeSpectrum A) y z e i,
        Picked (a.app y) z i ↔ c y z e p = some i := by
  have congr {A} {y y' : Y A} {z} (hy : y=y') {e e'} :
      c y z e = c y' z e' := by subst y'; rfl
  let v {A} (y : Y A) : Coloring f (Option α) A :=
    { base := g.app y
      color := fun φ z e => c (Y.map φ y) z ((g.naturality ..).trans e)
      lc := fun _ _ _ => lc _ _ _
      naturality := fun φ ψ z e p =>
        (maps ψ _ _ _ (by rw [g.naturality,f.naturality,g.naturality,e]) p).trans
          (congrFun (congr (Y.map_comp ..).symm) _) }
  have vn {A B} (φ : A ⟶ B) y : v (Y.map φ y) = (v y).map φ :=
    Coloring.ext (g.naturality ..) fun _ _ _ _ _ => congrFun (congr (Y.map_comp ..).symm)
  have vs {A} (y : Y A) : (v y).Single := by
    intro B φ p z z' e e' h h'
    rw [← primeMap_toResidue p ⊥,Coloring.naturality] at h h'
    obtain ⟨_,h⟩ := Option.ne_none_iff_exists'.mp h
    obtain ⟨_,h'⟩ := Option.ne_none_iff_exists'.mp h'
    exact uniq (show IsField (residueAlg p) from Field.toIsField p.asIdeal.ResidueField)
      ⊥ _ _ _ _ _ _ _ h h'
  let a := lift cf v vn vs
  have ra {A} (y : Y A) : read (a.app y) = v y := read_write cf _ (vs y)
  refine ⟨a,hom_ext fun _ y => congrArg Coloring.base (ra y),?_⟩
  intro A hA p y z e i
  have ee : X.map (𝟙 A) (read (a.app y)).base = f.app z := by
    rw [X.map_id,ra]
    exact e
  rw [picked_iff hA p ee]
  simp only [ra]
  rw [show (v y).color (𝟙 A) z ((X.map_id _).trans e) = c y z e from congr (Y.map_id _)]

open Filter

/-- Combine the hits in several unit palettes, optionally reindexing
sheets. -/
lemma exists_mix [Finite α] (cf : Colorable f) (g : Y ⟶ X)
    {W : Space k} {q : W ⟶ X} (u : α → (Z ⟶ W)) (hu : ∀ i, u i ≫ q = f)
    (a : α → (Y ⟶ palette q Unit)) (ha : ∀ i, a i ≫ proj q Unit = g)
    (uniq : ∀ {A : CommAlgCat.{0} k}, IsField A → ∀ (y : Y A) z z' i j,
      Picked ((a i).app y) ((u i).app z) () →
      Picked ((a j).app y) ((u j).app z') () → z = z' ∧ i = j) :
    ∃ b : Y ⟶ palette f α, b ≫ proj f α = g ∧
      ∀ {A : CommAlgCat.{0} k}, IsField A → ∀ (y : Y A) z i,
        Picked (b.app y) z i ↔ Picked ((a i).app y) ((u i).app z) () := by
  classical
  have eu {A} (y : Y A) (z : Z A) (i : α) :
      (proj q Unit).app ((a i).app y) = q.app ((u i).app z) ↔
      g.app y = f.app z := by rw [←comp_app,←comp_app,ha,hu]
  let c {A} (y : Y A) z (e) p i := tint _ _ ((eu y z i).mpr e) p
  let choose (s : α → Option Unit) :=
    if h : ∃ i, s i = some () then some h.choose else none
  have ok {A : CommAlgCat.{0} k} (hA : IsField A) p (y : Y A) z e i :
      choose (c y z e p) = some i ↔ Picked ((a i).app y) ((u i).app z) () := by
    have eq j := (picked_tint (a := ()) hA p ((eu y z j).mpr e))
    unfold choose
    split
    next h =>
      rw [Option.some.injEq]
      have hc := (eq _).mpr h.choose_spec
      exact ⟨fun he => he ▸ hc, fun hi => (uniq hA _ _ _ _ _ hc hi).2⟩
    next h =>
      exact iff_of_false (by simp) (fun hi => h ⟨i,(eq _).mp hi⟩)
  refine Exists.elim (exists_paint cf g (fun y z e p => choose (c y z e p)) ?_ ?_ ?_) ?_
  · intro A y z e s
    refine isOpen_iff_mem_nhds.mpr fun p hp => ?_
    have : ∀ᶠ p' in nhds p, ∀ i, c y z e p' i = c y z e p i :=
      eventually_all.mpr fun _ => (lc_tint _ _ _).eventually_eq _
    exact mem_of_superset this (by
      intro p' h
      change choose (c y z e p') ∈ s
      rw [funext h]
      exact hp)
  · intro A B φ y z e e' p
    refine congrArg choose (funext fun i => ?_)
    exact (tint_map φ _ _ _ (by rw [(proj ..).naturality,q.naturality,(eu y z i).mpr e]) p).trans
      (tint_congr ((a i).naturality ..).symm ((u i).naturality ..).symm)
  · intro A hA p y z z' e e' i j h h'
    exact (uniq hA _ _ _ _ _ ((ok hA p y z e i).mp h) ((ok hA p y z' e' j).mp h')).1
  · rintro b ⟨hb,h⟩
    refine ⟨b,hb,?_⟩
    intro A hA y z i
    let := hA.toField
    by_cases e : g.app y = f.app z
    · exact (h hA ⊥ y z e i).trans (ok hA _ _ _ e _)
    · exact iff_of_false (fun hx => e (by rw [←hb]; exact hx.over))
        (fun hx => e ((eu y z i).mp hx.over))

end OAI.NumberTheory.Langlands.AG.palette
