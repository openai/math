module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.CellParts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.IsClass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Tail.Cell
import OAI.NumberTheory.BirchSwinnertonDyer.Brutal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Parts.PartsShrink

/-!
# Realizing the complex of cell cohomology

Suppose all cells have cohomology concentrated in degree p. On this
cohomology form the cellular cochain complex. A realization maps
this cochain complex into the total complex with leading symbols given
by cohomology representatives.

If the cohomology objects are projective, realizations exist, are
unique up to homotopy, and are quasi-isomorphisms.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Category Limits _root_.HomologicalComplex HomologicalComplex

namespace BSD.SharedCat.Cell

variable {I : Type*} [Preorder I]
  {C : Type*} [Category* C] [Abelian C]
  (c : Cell I) (X : ChDiagram I C) (p : ℤ)

@[expose] public section

def SingleRow : Prop := ∀ i q, q ≠ p → IsZero ((X.obj i).homology q)

abbrev Spots (n : ℤ) := {i : I // c.deg i + p = n}

/-- Presentation of the cellular cochain complex on cohomology,
degree-offset by p; horizontal-degree first convention. -/
structure Crest (V : CochainComplex C ℤ) where
  parts (n) : Parts (fun i : c.Spots p n => (X.obj i).homology p) (V.X n)
  entry (n i j) :
    (parts n).ι i ≫ V.d n (n+1) ≫ (parts (n+1)).π j =
      homologyMap (c.edge X i j) p

variable [Finite I]

/-- Leading symbols. -/
structure Leading {P : C} (n : ℤ) (x : P ⟶ (c.total X).X n)
    (a : ∀ i : c.Spots p n, P ⟶ (X.obj i).homology p) : Prop where
  low (i q) (h : p < q) : x ≫ c.totalπ X n q i = 0
  top (i : c.Spots p n) : IsClass (x ≫ c.totalπ X n p i) (a i)

variable {c X p}

/-- Realization of the crest complex. -/
def Crest.Realizes {V} (s : c.Crest X p V) (f : V ⟶ c.total X) : Prop :=
  ∀ n, c.Leading X p n (f.f n) (s.parts n).π

lemma Leading.pre {P Q : C} {n x a} (h : c.Leading X p (P := P) n x a)
    (g : Q ⟶ P) :
    c.Leading X p n (g ≫ x) (fun i => g ≫ a i) where
  low i q hq := by rw [assoc, h.low i q hq, comp_zero]
  top i := by rw [assoc]; exact (h.top i).pre _

end

namespace Existence

variable [Finite I]

/-- A convenient filtration for constructing realizations. -/
structure Band (T : Tail X) : Prop where
  quiet : T.Quiet c
  jump (i) : (T.atObj i).Jump (c.deg i+p)
  pure : (T.total c).Pure

omit [Finite I] in
private lemma vanish (sr : SingleRow X p)
    (T : Tail X) (i) (h : (T.atObj i).Jump (c.deg i+p))
    (n q) (hne : c.deg i + q ≠ n) : IsZero (((T.G n).obj i).homology q) := by
  by_cases e : n = c.deg i + p
  · exact (sr i q (by omega)).of_iso
      ((homologyFunctor _ _ q).mapIso (h.iso _ e).symm)
  · exact (homologyFunctor _ _ q).map_isZero (h.zero _ e)

private lemma exists_band (mono : Monotone c.deg) (sr : SingleRow X p) :
    ∃ T : Tail X, Band c X p T := by
  let A := Tail.spike X 0
  let T := A.diagonal (fun i => c.deg i+p)
    (fun f => add_le_add_left (mono (leOfHom f)) _)
  have hj (i) : (T.atObj i).Jump (c.deg i+p) := by
    have h := ((Tail.spike_jump X 0).map ((evaluation _ _).obj i)).offset (c.deg i+p)
    rwa [add_zero] at h
  have quiet : T.Quiet c := A.diagonal_quiet c p mono
  exact ⟨T, quiet, hj, quiet.pure (Tail.finite_of_at _ (fun i => (hj i).finite))
    (fun n q i => vanish c X p sr T i (hj i) n q)⟩

namespace Band

variable {c X p} {T : Tail X} (b : Band c X p T)

set_option backward.isDefEq.respectTransparency false

def restore {n} (i : c.Spots p n) :
    (T.G n).obj i ≅ X.obj i :=
  ((b.jump i).iso n i.prop.symm).symm

lemma proj_restore {n} (i : c.Spots p n) :
    (T.proj n).app i ≫ (b.restore i).hom = (T.inc n).app i := by
  rw [← Iso.eq_comp_inv]
  exact ((b.jump i).inc_iso n i.prop.symm).symm

def parts (n) :
    Parts (fun i : c.Spots p n => (X.obj i).homology p) ((T.total c).term n) :=
  ((b.quiet.parts n).shrink
    (fun i : c.Spots p n => ⟨i,p,by have := i.prop; omega⟩)
    (fun _ _ h => Subtype.ext (congrArg Term.i h))
    (fun t h => by
      have ne : n ≠ c.deg t.i+p := by
        intro e
        exact h ⟨⟨t.i,e.symm⟩, Term.ext rfl (by have := t.ok; dsimp; omega)⟩
      exact (homologyFunctor _ _ _).map_isZero ((b.jump _).zero n ne))).replace
    (fun i => (homologyFunctor _ _ p).mapIso (b.restore i))

lemma parts_π (n) (i : c.Spots p n) :
    (b.parts n).π i =
      b.quiet.π n p i (by have := i.prop; omega) ≫
        homologyMap (b.restore i).hom p := rfl

variable {P : C} {n : ℤ}

lemma local_spot (i : c.Spots p n) (x : P ⟶ (X.obj i).X p) (a) :
    T.Local n p i x a ↔ IsClass x (a ≫ homologyMap (b.restore i).hom p) := by
  constructor
  · rintro ⟨y, rfl, hy⟩
    rw [← b.proj_restore i, comp_f, ← assoc]
    exact hy.map _
  · intro h
    have : IsIso ((T.inc n).app i) := (b.jump i).top n i.prop.ge
    let y := x ≫ inv (((T.inc n).app i).f p)
    have hy : y ≫ ((T.inc n).app i).f p = x := by simp [y]
    refine ⟨y, hy, ?_⟩
    rw [← hy, ← b.proj_restore i, comp_f] at h
    clear_value y
    have hh := h.map (b.restore i).inv
    rw [assoc, assoc, assoc, ← homologyMap_comp, ← comp_f, Iso.hom_inv_id,
      homologyMap_id, id_f, comp_id, comp_id] at hh
    exact hh

lemma symbol_iff (x : P ⟶ (c.total X).X n) (a : P ⟶ (T.total c).term n) :
    (T.total c).Symbol x a ↔ c.Leading X p n x (fun i => a ≫ (b.parts n).π i) := by
  rw [b.quiet.symbol_iff]
  constructor
  · intro hx
    constructor
    · intro i q hq
      by_cases hi : n - c.deg i = q
      · obtain ⟨y, hy, _⟩ := hx q i hi
        have z : IsZero (((T.F n).obj i).X q) :=
          (eval _ _ q).map_isZero ((b.jump i).bot n (by omega))
        rw [← hy, z.eq_of_tgt y 0, zero_comp]
      rw [totalπ_zero _ _ hi, comp_zero]
    · intro i
      rw [parts_π, ← assoc, ← local_spot]
      exact hx _ _ _
  · intro hx q i hi
    by_cases h : n = c.deg i+p
    · have e : q = p := by omega
      cases e
      have := hx.top ⟨i,h.symm⟩
      rw [parts_π, ← assoc, ← local_spot] at this
      exact this
    have z : IsZero ((T.G n).obj i) := (b.jump i).zero n h
    rcases lt_or_gt_of_ne h with hlt | hgt
    · have : IsIso ((T.inc n).app i) := (b.jump i).top n hlt.le
      refine ⟨(x ≫ c.totalπ X n q i) ≫ inv (((T.inc n).app i).f q), ?_, ?_⟩
      · exact (assoc ..).trans ((congrArg (fun g => _ ≫ g) (IsIso.inv_hom_id _)).trans (comp_id _))
      · exact ⟨((opcyclesFunctor _ _ q).map_isZero z).eq_of_tgt _ _⟩
    · exact ⟨0, by rw [hx.low i q (by omega), zero_comp],
        ⟨((opcyclesFunctor _ _ q).map_isZero z).eq_of_tgt _ _⟩⟩

lemma one (i : c.Spots p n) {x : P ⟶ (X.obj i).X p} {a}
    (ha : IsClass x a) :
    (T.total c).Symbol (x ≫ c.totalι X n p i) (a ≫ (b.parts n).ι i) := by
  rw [b.symbol_iff]
  constructor
  · intro j q hq
    rw [assoc, totalι_totalπ_ne' _ _ _ (by omega), comp_zero]
  · intro j
    rw [assoc, assoc]
    by_cases h : i = j
    · subst j
      rw [totalι_totalπ _ _ (show n - c.deg i = p by have := i.prop; omega),
        Parts.ι_π, comp_id, comp_id]
      exact ha
    rw [totalι_totalπ_ne _ _ _ _ _ (Subtype.coe_injective.ne h),
      Parts.ι_π_ne _ h, comp_zero, comp_zero]
    exact IsClass.zero ..

lemma entry (i : c.Spots p n) (j : c.Spots p (n+1)) :
    (b.parts n).ι i ≫ (T.total c).boundary n ≫ (b.parts (n+1)).π j =
      homologyMap (c.edge X i j) p := by
  obtain ⟨_, a, _, x, ha⟩ := IsClass.cover (𝟙 ((X.obj i).X p))
  rw [comp_id] at ha
  have w := ((b.symbol_iff _ _).mp (b.one i ha).d).top j
  rw [assoc, assoc, c.totalι_d_totalπ_horiz X
    (show n - c.deg i = p by have := i.prop; omega), assoc, assoc] at w
  exact (cancel_epi a).mp (w.unique (ha.map _))

variable {V : CochainComplex C ℤ} (s : c.Crest X p V)

def key (n) : V.X n ≅ (T.total c).term n :=
  (s.parts n).diagIso (b.parts n) (fun _ => Iso.refl _)

@[reassoc]
lemma key_π (n i) :
    (b.key s n).hom ≫ (b.parts n).π i = (s.parts n).π i := by
  simp [key, Parts.diag_π]

lemma compat (n) :
    (b.key s n).hom ≫ (T.total c).boundary n =
      V.d n (n+1) ≫ (b.key s (n+1)).hom := by
  have h (i) : (s.parts n).ι i ≫ (b.key s n).hom = (b.parts n).ι i := by
    simp [key]
  refine (s.parts n).ι_ext (fun i => (b.parts _).π_ext (fun j => ?_))
  rw [← assoc, h, assoc, b.entry, assoc, assoc, key_π, s.entry]

lemma iff_realizes (f : V ⟶ c.total X) :
    (T.total c).HasSymbol f (fun n => (b.key s n).hom) ↔ s.Realizes f :=
  forall_congr' (fun n => by simp [b.symbol_iff, key_π])

end Band
end Existence

public section
variable {c X p}
variable [Finite I]

/-- A pair of maps into the total with same leading symbols are homotopic. -/
theorem Leading.homotopy (mono : Monotone c.deg) (sr : SingleRow X p)
    {V : CochainComplex C ℤ} [∀ n, Projective (V.X n)]
    {f g : V ⟶ c.total X} {a : ∀ n (i : c.Spots p n), V.X n ⟶ (X.obj i).homology p}
    (hf : ∀ n, c.Leading X p n (f.f n) (a n))
    (hg : ∀ n, c.Leading X p n (g.f n) (a n)) :
    Nonempty (Homotopy f g) := by
  obtain ⟨_, b⟩ := Existence.exists_band c X p mono sr
  apply b.pure.homotopy (s := fun n => (b.parts n).lift (a n))
  · intro n; simpa [b.symbol_iff] using hf n
  · intro n; simpa [b.symbol_iff] using hg n

variable {V : CochainComplex C ℤ}

/-- Realizations exist for projective terms. -/
theorem Crest.exists_realizes (mono : Monotone c.deg) (sr : SingleRow X p)
    [∀ n, Projective (V.X n)] (s : c.Crest X p V) :
    ∃ f : V ⟶ c.total X, s.Realizes f := by
  obtain ⟨_, b⟩ := Existence.exists_band c X p mono sr
  obtain ⟨f, hf⟩ := b.pure.lift _ (b.compat s)
  exact ⟨f, (b.iff_realizes s _).mp hf⟩

/-- Any realization is a quasi-isomorphism. -/
theorem Crest.Realizes.qi (mono : Monotone c.deg) (sr : SingleRow X p)
    {s : c.Crest X p V} {f : V ⟶ c.total X} (h : s.Realizes f) :
    QuasiIso f := by
  obtain ⟨_, b⟩ := Existence.exists_band c X p mono sr
  exact ((b.iff_realizes s _).mpr h).qi b.pure (fun _ => Iso.isIso_hom _)

end
end BSD.SharedCat.Cell

end OAI.NumberTheory.BirchSwinnertonDyer
