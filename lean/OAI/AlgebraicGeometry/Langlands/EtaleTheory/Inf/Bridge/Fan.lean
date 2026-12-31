module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann.Compact

/-!
# Orientation and cube decks
-/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Bridge

open Riemann Deck Filter
open scoped Classical

variable {Ω : Type} [Field Ω] (R : Subring Ω)

/-! ## Orientation compactness -/

-- ULift for large colimits.
abbrev Cut (Ω : Type) := ULift.{1} (Finset Ω)


def Faces (D : Subring Ω) (s : Cut Ω) :=
  ∀ x ∈ s.down, x ∈ D ∨ x⁻¹ ∈ D

lemma orient_test (P : Subring Ω → Prop)
    (h : ∀ V : ValuationSubring Ω, R ≤ V.toSubring →
      ∃ E ≤ V.toSubring, FG R E ∧ ∀ D ≥ E, P D) :
    ∀ᶠ s : Cut Ω in atTop, ∀ D ≥ R, Faces D s → P D := by
  rw [eventually_atTop]
  by_contra! hc
  choose t ht D r o bad using hc
  obtain ⟨f,hf⟩ := Ultrafilter.exists_le (atTop : Filter (Cut Ω))
  let V : ValuationSubring Ω := {
    toSubring := limit (f : Filter (Cut Ω)) D
    mem_or_inv_mem' x := Ultrafilter.eventually_or.mp <|
      ((eventually_ge_atTop (⟨{x}⟩ : Cut Ω)).filter_mono hf).mono fun s hs =>
        o s x ((show (⟨{x}⟩ : Cut Ω) ≤ t s from hs.trans (ht s)) (by simp)) }
  obtain ⟨E,m,g,p⟩ := h V (fun _ hx => Eventually.of_forall fun _ => r _ hx)
  obtain ⟨s,e⟩ := (g.late r m).exists
  exact bad s (p _ e)

/-! ## Cubes -/

abbrev Sign (s : Cut Ω) := s.down → Bool

def tilted (s : Cut Ω) (i : Sign s) (x : s.down) : Ω :=
  if i x then x.val else x.val⁻¹

@[instance_reducible]
def fan (s : Cut Ω) : Deck Ω :=
  ⟨Sign s,fun i ↦ adj R (Set.range (tilted s i))⟩

lemma fan_cover (s : Cut Ω) : (fan R s).Covers R where
  fg _ := FG.refl.adjoin (Set.finite_range _)
  hit v h := by
    refine ⟨fun x ↦ decide (x.val ∈ v), adj_le h ?_⟩
    rintro _ ⟨x,rfl⟩
    simp only [tilted,decide_eq_true_eq]
    split
    · assumption
    · exact (v.mem_or_inv_mem _).resolve_left (by assumption)

variable {R} {s t : Cut Ω}

abbrev restrict (h : s ≤ t) (i : Sign t) : Sign s :=
  fun x ↦ i ⟨x.val,h x.property⟩

lemma restrict_sub (h : s ≤ t) : Sub (fan R s) (fan R t) (restrict h) := by
  intro i
  apply adj_le adj_base
  rintro _ ⟨x,rfl⟩
  exact adj_gens ⟨⟨_,h x.property⟩,rfl⟩

variable (R)
lemma fan_faces (i : Sign s) : Faces (fan R s i) s := by
  intro x hx
  have m : tilted s i ⟨x,hx⟩ ∈ fan R s i := adj_gens ⟨_,rfl⟩
  unfold tilted at m
  split at m
  · exact .inl m
  · exact .inr m

lemma fan_refine {A : Deck Ω} (h : A.Covers R) :
    ∀ᶠ s : Cut Ω in atTop, ∃ f, Sub A (fan R s) f := by
  refine (orient_test R (fun D ↦ ∃ j, A j ≤ D) ?_).mono ?_
  · intro V m
    obtain ⟨i,l⟩ := h.hit V m
    exact ⟨A i,l,h.fg i,fun _ d ↦ ⟨i,d⟩⟩
  · intro s k
    choose f h using fun i ↦ k _ ((fan_cover R s).base i) (fan_faces R i)
    exact ⟨f,h⟩

/-- Ambient index for coefficient rings. -/
abbrev Patch := {D // R ≤ D}
abbrev root : Patch R := ⟨R,le_rfl⟩

abbrev Word (s : Cut Ω) (n : ℕ) := W (Sign s) n

variable {n m : ℕ}

abbrev tile (w : Word s n) : Patch R := ⟨(fan R s).join R w,Deck.base⟩

lemma tile_faces (w : Word s (n+1)) : Faces (tile R w).val s :=
  fun x hx ↦ (fan_faces R (w 0) x hx).imp
    (fun g ↦ patch_le (A := fan R s) (R := R) w 0 g)
    (fun g ↦ patch_le (A := fan R s) (R := R) w 0 g)

lemma tile_take (w : Word s n) (f : Δ m n) : tile R (w.take f) ≤ tile R w :=
  take_le _ _

lemma tile_restrict (h : s ≤ t) (w : Word t n) :
    tile R (w.map (restrict h)) ≤ tile R w :=
  (restrict_sub h).ring w

lemma tile_fg (w : Word s n) : FG R (tile R w).val := by
  let A := fan R s
  let gens := ⋃ i : Fin n, Set.range (tilted s (w i))
  have fg : FG R (adj R gens) := FG.refl.adjoin
    (Set.finite_iUnion (fun _ ↦ Set.finite_range _))
  have e : A.join R w = adj R gens := by
    refine le_antisymm (join_le adj_base (fun i ↦ adj_le adj_base ?_))
      (adj_le Deck.base ?_)
    · exact fun _ g ↦ adj_gens (Set.mem_iUnion.mpr ⟨i,g⟩)
    · exact Set.iUnion_subset (fun i _ h ↦ patch_le (A := A) (R := R) w i (adj_gens h))
  rw [← e] at fg
  exact fg



/-- A test on the rings containing a word ring. -/
lemma tile_test
    (P : ∀ (w : Word s (n+1)) (D : Patch R), tile R w ≤ D → Prop)
    (mono : ∀ w D h, P w D h → ∀ E (k : D ≤ E), P w E (h.trans k))
    (test : ∀ w (V : ValuationSubring Ω), (tile R w).val ≤ V.toSubring →
      ∃ E : Patch R, E.val ≤ V.toSubring ∧ FG R E.val ∧ ∃ h, P w E h) :
    ∃ t, ∃ h : s ≤ t, ∀ w, P _ _ (tile_restrict R h w) := by
  have late (w) : ∀ᶠ t in atTop, ∀ D h, Faces D.val t → P w D h := by
    let A := tile R w
    refine (orient_test A.val
      (fun E ↦ ∀ h : A.val ≤ E, P w ⟨E,A.property.trans h⟩ h) ?_).mono
        (fun t g D h o ↦ g D.val h o h)
    intro V m
    obtain ⟨E,e,⟨g,f,hg⟩,k,p⟩ := test w V m
    refine ⟨E.val,e,⟨g,f,?_⟩,fun _ d _ ↦ mono _ _ _ p _ d⟩
    calc adj A.val g
      _ = A.val ⊔ adj R g := by rw [adj,adj,← sup_assoc,sup_eq_left.mpr A.property]
      _ = E.val := by rw [hg,sup_eq_right.mpr (show A.val ≤ E.val from k)]
  obtain ⟨t,h,p⟩ := ((eventually_ge_atTop s).and (eventually_all.mpr late)).exists
  exact ⟨t,h,fun w ↦ p _ _ _ (tile_faces R w)⟩

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Bridge

