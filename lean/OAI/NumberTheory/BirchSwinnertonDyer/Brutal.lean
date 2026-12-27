module
public import OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.Brutal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Tail.Pure
import OAI.NumberTheory.BirchSwinnertonDyer.LongExact

/-!
# Graded quasi-isomorphisms and realization

A symbol-correct cellular model is a *filtered* quasi-isomorphism:
equip the model complex with the brutal filtration.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Category Limits _root_.HomologicalComplex HomologicalComplex BSD.SharedCat

variable {C : Type*} [Category* C] [Abelian C]

namespace CochainComplex
open _root_.CochainComplex

variable (K : CochainComplex C ℤ) (i j : ℤ)

private lemma sesL {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hx : IsZero X) (hg : IsIso g) : IsSES f g := by
  refine ⟨⟨hx.eq_of_src _ _, ?_⟩, ⟨fun _ _ _ => hx.eq_of_tgt _ _⟩, inferInstance⟩
  exact (ShortComplex.exact_iff_mono _ (hx.eq_of_src ..)).mpr (inferInstanceAs (Mono g))

private lemma sesR {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : IsIso f) (hz : IsZero Z) : IsSES f g := by
  refine ⟨⟨hz.eq_of_tgt _ _, ?_⟩, inferInstance, ⟨fun _ _ _ => hz.eq_of_src _ _⟩⟩
  exact (ShortComplex.exact_iff_epi _ (hz.eq_of_tgt ..)).mpr (inferInstanceAs (Epi f))

lemma brutalSES : IsSES (K.ιBrutalGE i) (K.πBrutalLT i) := by
  refine .of_f (fun j => ?_)
  by_cases h : i ≤ j
  · exact sesR (K.isIso_ιBrutalGE_f i j h)
      (K.isZero_brutal (· < i) j (by omega))
  exact sesL (K.isZero_brutal _ _ h) (K.isIso_πBrutalLT_f i j (by omega))

lemma brutal_zero_of_le (h : i ≤ j) :
    K.ιBrutalGE j ≫ K.πBrutalLT i = 0 := by
  ext n
  by_cases w : j ≤ n
  · exact (K.isZero_brutal (· < i) n (by omega)).eq_of_tgt _ _
  exact (K.isZero_brutal _ _ w).eq_of_src _ _

def brutalWeak (h : i ≤ j) : K.brutalGE j ⟶ K.brutalGE i :=
  (K.brutalSES i).lift _ (K.brutal_zero_of_le _ _ h)

lemma brutalWeak_ι (h : i ≤ j) :
    K.brutalWeak i j h ≫ K.ιBrutalGE i = K.ιBrutalGE j :=
  (K.brutalSES i).lift_f _ _

instance (h : i ≤ j) : Mono (K.brutalWeak i j h) :=
  mono_of_mono_fac (K.brutalWeak_ι i j h)

def brutalTail : Tail K where
  F := K.brutalGE
  inc := K.ιBrutalGE
  weak h := K.brutalWeak _ _ h
  weak_inc h := K.brutalWeak_ι _ _ h
  G i := cokernel (K.brutalWeak i (i+1) (by omega))
  proj i := cokernel.π _
  ses i := .cokernel _
  R := K.brutalLT
  π := K.πBrutalLT
  row := K.brutalSES

lemma brutalTail_inc_f_iso (h : i ≤ j) :
    IsIso ((K.brutalTail.inc i).f j) := K.isIso_ιBrutalGE_f _ _ h

lemma brutalTail_F_zero (h : j < i) :
    IsZero ((K.brutalTail.F i).X j) := K.isZero_brutal _ _ h.not_ge

lemma brutalTail_gr_zero (h : j ≠ i) :
    IsZero ((K.brutalTail.G i).X j) := by
  rcases lt_or_gt_of_ne h with h | h
  · exact .of_epi_eq_zero ((K.brutalTail.proj i).f j)
      ((K.brutalTail_F_zero i j h).eq_of_src _ _)
  apply ((K.brutalTail.ses i).f j).isIso_f_iff.mp
  have := K.brutalTail_inc_f_iso i j h.le
  rw [← isIso_comp_right_iff _ ((K.brutalTail.inc i).f j),
    Tail.weak_inc_f]
  exact K.brutalTail_inc_f_iso _ _ (by omega)

instance brutalTail_proj_f_iso : IsIso ((K.brutalTail.proj i).f i) :=
  ((K.brutalTail.ses i).f i).isIso_g_iff.mpr (K.brutalTail_F_zero _ _ (by omega))

lemma brutal_zero_homology (h : j ≠ i) :
    IsZero ((K.brutalTail.G i).homology j) := by
  let Y := K.brutalTail.G i
  have z : IsZero (Y.cycles j) :=
    .of_mono_eq_zero (Y.iCycles j) ((K.brutalTail_gr_zero i j h).eq_of_tgt _ _)
  exact .of_epi_eq_zero (Y.homologyπ j) (z.eq_of_src _ _)

lemma brutalPure (hl : ∃ n, ∀ j < n, IsZero (K.X j))
    (hr : ∃ n, ∀ j ≥ n, IsZero (K.X j)) :
    K.brutalTail.Pure where
  vanish := K.brutal_zero_homology
  low := by
    obtain ⟨n, hn⟩ := hl
    refine ⟨n, fun i h => (K.brutalTail.row i).isIso_f_iff.mpr ?_⟩
    apply IsZero.of_epi_eq_zero (K.brutalTail.π i)
    ext j
    by_cases hj : j < i
    · exact (hn j (by omega)).eq_of_src _ _
    exact (K.isZero_brutal (· < i) j hj).eq_of_tgt _ _
  high := by
    obtain ⟨n, hn⟩ := hr
    refine ⟨n, fun i h => ?_⟩
    apply IsZero.of_mono_eq_zero (K.brutalTail.inc i)
    ext j
    by_cases hj : j < i
    · exact (K.brutalTail_F_zero i j hj).eq_of_src _ _
    exact (hn j (by omega)).eq_of_tgt _ _

end CochainComplex

namespace BSD.SharedCat.Tail

variable {K L X : CochainComplex C ℤ} {T : Tail K} {U : Tail L}

lemma Map.qi_level {f : K ⟶ L} (m : T.Map U f)
    (t : T.Finite) (u : U.Finite) (h : ∀ i, QuasiIso (m.gr i)) (i) :
    QuasiIso (m.level i) := by
  obtain ⟨n, hn⟩ := t.high
  obtain ⟨r, hr⟩ := u.high
  let k := max i (max n r)
  have base : QuasiIso (m.level k) := by
    have := (hn k (by unfold k; omega)).isIso
      (hr k (by unfold k; omega)) (m.level k)
    infer_instance
  have hi : i ≤ k := le_max_left _ _
  clear_value k
  induction i, hi using Int.leInductionDown with
  | base => exact base
  | @pred i _ ih =>
    apply ((T.ses (i-1)).ladder (U.ses (i-1)) _ _ _
      (m.weak _).symm (m.proj_gr _).symm).quasiIso₂ _ (h _)
    rwa [sub_add_cancel]

lemma Map.qi {f : K ⟶ L} (m : T.Map U f)
    (t : T.Finite) (u : U.Finite) (h : ∀ i, QuasiIso (m.gr i)) :
    QuasiIso f := by
  obtain ⟨n, hn⟩ := t.low
  obtain ⟨r, hr⟩ := u.low
  have := hn _ (min_le_left n r)
  have := hr _ (min_le_right n r)
  have := m.qi_level t u h (min n r)
  have : QuasiIso (T.inc (min n r) ≫ f) := by rw [← m.level_inc]; infer_instance
  exact quasiIso_of_comp_left (T.inc (min n r)) f

lemma Map.qi_rem {f : K ⟶ L} (m : T.Map U f)
    (t : T.Finite) (u : U.Finite) (h : ∀ i, QuasiIso (m.gr i)) (i) :
    QuasiIso (m.rem i) :=
  ((T.row i).ladder (U.row i) _ _ _ (m.level_inc i) (m.π_rem i).symm).quasiIso₃
    (m.qi t u h) (m.qi_level t u h i)

variable {f : X ⟶ K} {s : ∀ i, X.X i ⟶ T.term i}
    (h : T.HasSymbol f s)

namespace HasSymbol
include h

lemma zero (i) :
    (X.brutalTail.inc i ≫ f) ≫ T.π i = 0 := by
  ext j
  by_cases hij : i ≤ j
  · obtain ⟨w, hw, _⟩ := h j
    rw [zero_f, comp_f, comp_f, assoc, ← hw, ← T.weak_inc_f hij,
      assoc, assoc, ((T.row _).f _).zero]
    simp
  exact (X.brutalTail_F_zero i j (by omega)).eq_of_src _ _

/-- A map with prescribed symbol, as filtered morphism. -/
def filtered : X.brutalTail.Map T f where
  level i := (T.row i).lift _ (h.zero i)
  level_inc i := (T.row i).lift_f _ _

lemma class_level (i) :
    IsClass ((h.filtered.level i).f i ≫ (T.proj i).f i)
      ((X.brutalTail.inc i).f i ≫ s i) :=
  ((h i).pre _).isClass _ (by rw [← comp_f, h.filtered.level_inc, comp_f])

lemma class_rem (i) :
    IsClass ((X.brutalTail.π (i+1)).f i ≫ (h.filtered.rem (i+1)).f i)
      (s i ≫ homologyMap (T.edge i) i) := by
  obtain ⟨w, hw, hz⟩ := h i
  have := hz.map (T.edge i)
  rw [assoc, ← comp_f, T.proj_edge, comp_f, ← assoc, hw] at this
  rw [← comp_f, h.filtered.π_rem, comp_f]
  exact this

variable (t : T.Pure) (hs : ∀ i, IsIso (s i))
include t hs

lemma qi_gr (i) : QuasiIso (h.filtered.gr i) := by
  refine ⟨fun j => (quasiIsoAt_iff_isIso_homologyMap _ j).mpr ?_⟩
  by_cases hj : j = i
  · subst j
    obtain ⟨a, ha⟩ := IsClass.exists_class (x := (X.brutalTail.proj i).f i)
      ((X.brutalTail_gr_zero i (i+1) (by omega)).eq_of_tgt _ _)
    have e : a ≫ homologyMap (h.filtered.gr i) i = (X.brutalTail.inc i).f i ≫ s i :=
      (ha.map _).congr (h.class_level i) (by rw [← comp_f, h.filtered.proj_gr, comp_f])
    have := ha.isIso (X.brutalTail_proj_f_iso i)
      ((X.brutalTail_gr_zero i (i-1) (by omega)).eq_of_src _ _)
    have := X.brutalTail_inc_f_iso i i le_rfl
    rw [← isIso_comp_left_iff a, e]
    infer_instance
  exact (X.brutal_zero_homology _ _ hj).isIso (t.vanish _ _ hj) _

omit h in
lemma finite : X.brutalTail.Finite := by
  have aux (i) (z : IsZero (T.G i)) : IsZero (X.X i) := by
    have q : IsZero (T.term i) := (homologyFunctor C _ i).map_isZero z
    exact q.of_iso (asIso (s i))
  obtain ⟨n, hn⟩ := t.low
  obtain ⟨r, hr⟩ := t.high
  exact (X.brutalPure ⟨n, fun i hi => aux i (T.isZero_G_low _ (hn _ (by omega)))⟩
    ⟨r, fun i hi => aux i (T.isZero_G _ (hr i hi))⟩).toFinite

/-- A chain map with isomorphism symbol is a quasi-isomorphism. -/
lemma qi : QuasiIso f :=
  h.filtered.qi (finite t hs) t.toFinite (h.qi_gr t hs)

lemma qi_level (i) : QuasiIso (h.filtered.level i) :=
  h.filtered.qi_level (finite t hs) t.toFinite (h.qi_gr t hs) i

lemma qi_rem (i) : QuasiIso (h.filtered.rem i) :=
  h.filtered.qi_rem (finite t hs) t.toFinite (h.qi_gr t hs) i

end HasSymbol

end BSD.SharedCat.Tail

end OAI.NumberTheory.BirchSwinnertonDyer
