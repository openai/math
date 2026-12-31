module

public import OAI.NumberTheory.Langlands.AG.InvSystem.BundleFamily

/-! # Bundles as a filtered colimit -/

open CategoryTheory
noncomputable section
namespace OAI.NumberTheory.Langlands.AG.InvSystem.IsAffineLimit
open BundleFamily

variable [AffineLimitLaw] {k : Type} [CommRing k] {ι : Type} [Preorder ι] [Nonempty ι]
  [IsDirectedOrder ι] {s : InvSystem k ι} {L : Space k} {π : ∀ i, L ⟶ s.obj i}
  (h : s.IsAffineLimit π)
  {i j m : ι} {M : Bund (s.obj i)} {N : Bund (s.obj j)}
  {C : Type*} [Category* C]

omit [AffineLimitLaw] [Nonempty ι] [IsDirectedOrder ι] in
private lemma eqTo_hom {X Y : Space k} {f g : X ⟶ Y} (e : f = g) (A : Bund Y) :
    (eqToHom (congrArg (fun f => (Bund.pull f).obj A) e)).hom =
      (QC.pullEq e A.obj).hom := by cases e; rfl

public lemma represents (B : Bund L) :
    ∃ i A, Nonempty ((h.pullFamily.F i).obj A ≅ B) := by
  obtain ⟨i, M, b, ⟨e⟩⟩ := h.law.lift_bundle B.property
  exact ⟨i, ⟨M, b⟩, ⟨ObjectProperty.isoMk _ e⟩⟩

public lemma lift_same {M N : Bund (s.obj i)}
    (f : (h.pullFamily.F i).obj M ⟶ (h.pullFamily.F i).obj N) :
    ∃ (m : ι) (a : i ≤ m) (x : (s.vb a).obj M ⟶ (s.vb a).obj N),
      h.pullFamily.read a a x = f := by
  obtain ⟨m, a, x, e⟩ := h.law.lift_hom (N := N.obj) M.property f.hom
  refine ⟨m, a, ⟨x⟩, ?_⟩
  rw [QC.res_eq, QC.pullEq_inv, ← eqTo_hom _ M, ← eqTo_hom _ N] at e
  exact ObjectProperty.hom_ext _ e

public lemma presents (f : (h.pullFamily.F i).obj M ⟶ (h.pullFamily.F j).obj N) :
    ∃ (m : ι) (a : i ≤ m) (b : j ≤ m) (x : (s.vb a).obj M ⟶ (s.vb b).obj N),
      h.pullFamily.read a b x = f := by
  obtain ⟨m, a, b⟩ := exists_ge_ge i j
  obtain ⟨l, c, x, e⟩ := h.lift_same
    ((h.pullFamily.step a M).inv ≫ f ≫ (h.pullFamily.step b N).hom)
  refine ⟨l, _, _, joined a b c x, ?_⟩
  rw [read_joined, e]
  simp

variable (U : BundleFamily s C)

lemma agree (a : i ≤ m) (b : j ≤ m) {x y : (s.vb a).obj M ⟶ (s.vb b).obj N}
    (e : h.pullFamily.read a b x = h.pullFamily.read a b y) :
    U.read a b x = U.read a b y := by
  simp only [BundleFamily.read, cancel_epi, cancel_mono] at e
  obtain ⟨l, c, z⟩ := h.law.eq_hom ((s.vb a).obj M).property (f := x.hom) (g := y.hom)
    (congrArg (·.hom) e)
  have p : (s.vb c).map x = (s.vb c).map y := ObjectProperty.hom_ext _ z
  rw [← U.read_advance a b c, p, U.read_advance]

lemma value (f : (h.pullFamily.F i).obj M ⟶ (h.pullFamily.F j).obj N) :
    ∃ g : (U.F i).obj M ⟶ (U.F j).obj N,
      ∀ {m} (a : i ≤ m) (b : j ≤ m) x, h.pullFamily.read a b x = f → g = U.read a b x := by
  obtain ⟨m, a, b, x, rfl⟩ := h.presents f
  refine ⟨U.read a b x, ?_⟩
  intro l a' b' y e
  obtain ⟨n, c, d⟩ := exists_ge_ge m l
  rw [← U.read_advance a b c, ← U.read_advance a' b' d]
  exact h.agree _ _ _ (by rw [read_advance, read_advance]; exact e.symm)

def out (f : (h.pullFamily.F i).obj M ⟶ (h.pullFamily.F j).obj N) :=
  (h.value U f).choose

lemma out_read (a : i ≤ m) (b : j ≤ m) (x : (s.vb a).obj M ⟶ (s.vb b).obj N) :
    h.out U (h.pullFamily.read a b x) = U.read a b x :=
  (h.value U _).choose_spec a b x rfl

abbrev Representatives := InducedCategory (Bund L)
  (fun p : Σ i, Bund (s.obj i) => (h.pullFamily.F p.1).obj p.2)

abbrev realize : h.Representatives ⥤ Bund L := inducedFunctor _

lemma realize_equiv : h.realize.IsEquivalence where
  essSurj := ⟨fun B => by
    obtain ⟨i, M, e⟩ := h.represents B
    exact ⟨⟨i, M⟩, e⟩⟩

lemma out_id : h.out U (𝟙 ((h.pullFamily.F i).obj M)) = 𝟙 _ := by
  rw [← h.pullFamily.read_id (le_refl i), out_read, read_id]

lemma out_comp {l} {P : Bund (s.obj l)}
    (f : (h.pullFamily.F i).obj M ⟶ (h.pullFamily.F j).obj N)
    (g : (h.pullFamily.F j).obj N ⟶ (h.pullFamily.F l).obj P) :
    h.out U (f ≫ g) = h.out U f ≫ h.out U g := by
  obtain ⟨m, a, b, x, rfl⟩ := h.presents f
  obtain ⟨n, c, d, y, rfl⟩ := h.presents g
  obtain ⟨_, r, t⟩ := exists_ge_ge m n
  rw [← h.pullFamily.read_advance a b r, ← h.pullFamily.read_advance c d t, ← read_comp,
    out_read, out_read, out_read, U.read_comp _ _ _]

def through : h.Representatives ⥤ C where
  obj p := (U.F p.1).obj p.2
  map f := h.out U f.hom
  map_id _ := h.out_id U
  map_comp f g := h.out_comp U f.hom g.hom

open Functor

lemma out_map {M N : Bund (s.obj i)} (x : M ⟶ N) :
    h.out U ((h.pullFamily.F i).map x) = (U.F i).map x := by
  rw [← h.pullFamily.read_map (le_refl i), out_read, read_map]

lemma out_step (a : i ≤ j) :
    h.out U (h.pullFamily.step a M).hom = (U.step a M).hom := by
  rw [← h.pullFamily.read_step a (le_refl j), out_read, read_step]

lemma realize_natural (G : Bund L ⥤ C) (v : h.through U ⟶ h.realize ⋙ G)
    (f : (h.pullFamily.F i).obj M ⟶ (h.pullFamily.F j).obj N) :
    h.out U f ≫ v.app ⟨j, N⟩ = v.app ⟨i, M⟩ ≫ G.map f :=
  v.naturality (X := ⟨i, M⟩) (Y := ⟨j, N⟩) ⟨f⟩

lemma lift_family :
    ∃ (G : Bund L ⥤ C) (e : ∀ i, U.F i ≅ (h.legs G).F i),
      U.Squares (h.legs G) (fun i => (e i).hom) := by
  have := h.realize_equiv
  obtain ⟨G, ⟨v⟩⟩ := EssSurj.mem_essImage (F := (whiskeringLeft _ _ C).obj h.realize)
    (h.through U)
  let e (i : ι) : U.F i ≅ (h.legs G).F i := NatIso.ofComponents
    (fun M => v.symm.app ⟨i, M⟩)
    (fun x => by rw [← h.out_map U]; exact h.realize_natural U G v.inv _)
  refine ⟨G, e, ?_⟩
  intro i j a M
  rw [← h.out_step]
  exact h.realize_natural U G v.inv _

public theorem universal (h : s.IsAffineLimit π) (C : Type*) [Category* C] :
    h.Universal C where
  essential := h.lift_family
  unique {G H} e he := by
    have := h.realize_equiv
    let v : h.realize ⋙ G ⟶ h.realize ⋙ H :=
      { app := fun p => (e p.1).app p.2
        naturality := by
          rintro ⟨i, M⟩ ⟨j, N⟩ ⟨f⟩
          obtain ⟨m, a, b, x, rfl⟩ := h.presents f
          have q := he.read a b x
          rw [legs_read, legs_read] at q
          exact q }
    let R := (whiskeringLeft _ _ C).obj h.realize
    obtain ⟨u, w⟩ := R.map_surjective (X := G) (Y := H) v
    refine ⟨u, fun i => NatTrans.ext (funext fun M => NatTrans.congr_app w ⟨i, M⟩), ?_⟩
    intro z hz
    apply R.map_injective
    rw [w]
    exact NatTrans.ext (funext fun p => NatTrans.congr_app (hz p.1) p.2)

end OAI.NumberTheory.Langlands.AG.InvSystem.IsAffineLimit
