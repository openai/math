module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera.Planar
public import OAI.NumberTheory.Langlands.Price.Rank
public import OAI.NumberTheory.Langlands.RankBand
public import OAI.NumberTheory.Langlands.Price.D
public import OAI.NumberTheory.Langlands.PriceCuts

/-!
# Resolution supplies

A cell will have positive cell-complex approximants for every dry
object in our supply, with error disappearing in rank. The complexes
can be taken from plain years; take the last two cells of such a complex
to meet a Replay requirement. We include a uniformity trick: if the
family carried is portable by finite meshes, we need use only finitely
many raw terms.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera

open CategoryTheory Limits Filter UpperHalfPlane
open LatticeModifications Replay ArithmeticGeometry.Langlands.Slot
open scoped Ac ZeroObject


open Topology

variable {C D : TriCat.{0}}

inductive Shelled (raw : C → Prop) : C → Prop
  | zero {Z} (h : IsZero Z) : Shelled raw Z
  | step {A V X} : Shelled raw A → raw V → C.ext A V X → Shelled raw X

def Fades (P : Price C) (errors : ℕ → C) : Prop :=
  ∀ p, Tendsto (fun n => P.r p (errors n)) atTop (𝓝 0)

/-- Positive resolution. -/
def Stocked (P : Price C) (raw : C → Prop) (X : C) : Prop :=
  ∃ errors : ℕ → C, Fades P errors ∧
    ∀ n, ∃ V, Shelled raw V ∧ C.ext V X (errors n)

/-- Preserves rapid decrease in rank. -/
def Wash (P : Price C) (Q : Price D) (F : C ⥤ D) : Prop :=
  ∀ errors, Fades P errors → Fades Q (fun n => F.obj (errors n))

/-- Meshable by a class of objects. -/
def Meshed (P : Price C) (B : Set C) (good : C → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ s : Finset C, (∀ V ∈ s, good V) ∧
      ∀ U ∈ B, ∃ V ∈ s, ∃ W, C.ext V U W ∧ P.mass W ≤ ε

lemma Meshed.mono {P : Price C} {B : Set C} {good new : C → Prop}
    (m : Meshed P B good) (h : ∀ X, good X → new X) : Meshed P B new := by
  intro ε pos
  obtain ⟨s,a,b⟩ := m ε pos
  exact ⟨s, fun V hv => h V (a V hv), b⟩

lemma Shelled.ge {raw : C → Prop} {X} (h : Shelled raw X)
    {Q : Price D} {F : C ⥤ D} (e : TriCat.Exact F) {p : ℝ}
    (r : ∀ V, raw V → Q.High p (F.obj V)) : Q.High p (F.obj X) := by
  induction h with
  | zero z =>
    have := e.additive
    exact Q.high_zero _ (F.map_isZero z)
  | step _ b t ih =>
    exact Q.high_right (t.map e) (r _ b) ih (by linarith)

lemma Shelled.unroll {raw : C → Prop} (z : raw 0)
    {X : C} (h : Shelled raw X) :
    ∃ A V, Shelled raw A ∧ raw V ∧ C.ext A V X := by
  cases h with
  | zero h =>
    exact ⟨0, 0, .zero (isZero_zero _), z,
      (C.id₁ 0).ext.of_iso (.refl _) (.refl _) ((isZero_zero _).iso h)⟩
  | step a b t => exact ⟨_,_,a,b,t⟩

lemma Meshed.shell {P : Price C} {B : Set C} {raw : C → Prop}
    (m : Meshed P B (Stocked P raw))
    {small ok : C → Prop}
    (van : ∀ errors, Fades P errors → ∀ᶠ n in atTop, small (errors n))
    (add : ∀ ⦃A X B⦄, C.ext A X B → small A → small B → ok X) :
    ∃ s : Set C, s.Finite ∧ (∀ V ∈ s, Shelled raw V) ∧
      ∀ U ∈ B, ∃ V ∈ s, ∃ W, C.ext V U W ∧ ok W := by
  obtain ⟨δ,pos,fit⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ X, P.mass X ≤ δ → small X := by
    by_contra! neg
    choose X bound fail using fun n : ℕ => neg (1 / (n+1)) (by positivity)
    have f : Fades P X :=
      fun p => squeeze_zero (fun n => P.r_nonneg ..)
        (fun n => (P.r_le_mass_any p _).trans (bound n)) tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨n,h⟩ := (van X f).exists
    exact fail n h
  obtain ⟨s,hs,net⟩ := m δ pos
  have key (i : s) : ∃ V, Shelled raw V ∧ ∃ W, C.ext V i W ∧ small W := by
    obtain ⟨errors,f,k⟩ := hs i i.property
    obtain ⟨n,b⟩ := (van errors f).exists
    obtain ⟨V,v,t⟩ := k n
    exact ⟨V,v,_,t,b⟩
  choose V sh e using key
  refine ⟨Set.range V, Set.finite_range _, by rintro _ ⟨i,rfl⟩; exact sh i, fun U u => ?_⟩
  obtain ⟨A,hA,W,⟨g,_,t⟩,b⟩ := net U u
  obtain ⟨Z,⟨f,_,t'⟩,a⟩ := e ⟨A,hA⟩
  obtain ⟨Y,_,k⟩ := C.cone (f ≫ g)
  exact ⟨_, Set.mem_range_self _, Y, k.ext, add (t'.oct_ext t k) a (fit _ b)⟩

-- Variant of Replay.defect
private lemma defect (P : Price C) {p η : ℝ} {A B D T U W V₁ : C}
    {f : A ⟶ V₁} {g : V₁ ⟶ T} {h : T ⟶ B} {k : B ⟶ D}
    {d : D ⟶ U} {b : U ⟶ W}
    (t : C.tri f g) (s : C.tri h k) (u : C.tri d b)
    (x : P.High p A) (y : P.High p T)
    (cone : P.r p W ≤ η ∧ P.r (p+1) W ≤ η) :
    P.r p B ≤ P.rk p (g ≫ h) + P.rk p (k ≫ d) + η ∧
    P.r p U ≤ P.rk p (k ≫ d) + η := by
  rw [P.rk_comp_of_high t x, P.rk_comp_of_high s y]
  constructor
  · obtain ⟨_,a,v⟩ := C.fiber d
    have e := v.susp u
    have le := P.rk_le_source p a
    rw [← P.r_susp e] at le
    linarith [le.trans cone.2,
      P.rk_add p s, P.rk_le_target p k, P.rk_add p v]
  · rw [← P.rk_add p u]
    gcongr
    exact (P.rk_le_target p b).trans cone.1


/-- Positive supply for a rank test. -/
structure Checks (P : Price C) (cells : C → Prop)
    (Q : Price D) (F : C ⥤ D) (p : ℝ) : Prop where
  exact : TriCat.Exact F
  high : ∀ V, cells V → Q.High p (F.obj V)
  wash : Wash P Q F

lemma Checks.raw {P : Price C} {cells} {Q : Price D} {F} {p}
    (h : Checks P cells Q F p) (X) (r : IsRaw cells X) : Q.High p (F.obj X) := by
  have := h.exact.additive
  obtain ⟨J,_,pack,hs⟩ := r
  refine Q.high_of_orth fun Y hy f => ?_
  rw [← Category.id_comp f, ← F.map_id, ← pack.total, F.map_sum, Preadditive.sum_comp]
  exact Finset.sum_eq_zero fun j _ => by
    rw [F.map_comp, Category.assoc, Q.orth (h.high _ (hs j)) hy (_ ≫ f), comp_zero]

lemma isRaw_zero (cells : C → Prop) : IsRaw cells 0 := by
  refine ⟨Empty, inferInstance, ?_, fun j => j.elim⟩
  exact ⟨fun _ => 0, fun j => j.elim, fun j => j.elim, fun j => j.elim,
    fun {j} => j.elim, (isZero_zero _).eq_of_src _ _⟩

private lemma cheap (P : Price C) {X Y Z : C} (t : C.ext X Y Z)
    {p η : ℝ} (a : P.r p X ≤ η/2) (b : P.r p Z ≤ η/2) :
    P.r p Y ≤ η := by
  obtain ⟨f,g,t⟩ := t
  linarith [P.rk_add p t, P.rk_le_source p f, P.rk_le_target p g]

theorem canCover_of_stocked {G : Sweep.Grid} {X Y : RatSlot} {E : Edge G X Y 0}
    {cells : X.Act → Prop} {carry : Carry X} {f : ℝ} {P : Price X.Act}
    (m : ∀ B, carry B → (∀ U ∈ B, Dry G X U) → Meshed P B (Stocked P (IsRaw cells)))
    (s : Checks P cells (Y.P I) E.S f)
    (l : Checks P cells X.Q (lens G X 0) (-1/2)) :
    CanCover E f cells carry where
  data {B} h dry η pos := by
    let Q := Y.P I
    let L := lens G X 0
    let tiny (ε : ℝ) W :=
      (Q.r f (E.S.obj W) ≤ ε ∧ Q.r (f+1) (E.S.obj W) ≤ ε) ∧ X.Q.r (-1/2) (L.obj W) ≤ ε
    have van errors (e : Fades P errors) : ∀ᶠ n in atTop, tiny (η/2) (errors n) :=
      (((s.wash _ e f).eventually (ge_mem_nhds (half_pos pos))).and
        ((s.wash _ e (f+1)).eventually (ge_mem_nhds (half_pos pos)))).and
        ((l.wash _ e _).eventually (ge_mem_nhds (half_pos pos)))
    obtain ⟨S,fin,sh,net⟩ := (m B h dry).shell (ok := tiny η) van fun _ _ _ t a b =>
      ⟨⟨cheap _ (t.map s.exact) a.1.1 b.1.1, cheap _ (t.map s.exact) a.1.2 b.1.2⟩,
        cheap _ (t.map l.exact) a.2 b.2⟩
    have : Finite S := fin
    choose T V₀ sht raw₀ t using fun D : S =>
      (sh D D.property).unroll (isRaw_zero _)
    choose A V₁ sha raw₁ u using fun i => (sht i).unroll (isRaw_zero _)
    refine ⟨Set.range V₀ ∪ Set.range V₁, (Set.finite_range _).union (Set.finite_range _), ?_,
      fun U hu => ?_⟩
    · rintro _ (⟨i,rfl⟩ | ⟨i,rfl⟩)
      exacts [raw₀ i,raw₁ i]
    obtain ⟨D,d,W,⟨k,b,z⟩,err⟩ := net U hu
    let i : S := ⟨D,d⟩
    obtain ⟨_,g,t₁⟩ := u i
    obtain ⟨v,j,t₀⟩ := t i
    refine ⟨V₀ i, .inl ⟨_,rfl⟩, V₁ i, .inr ⟨_,rfl⟩, g ≫ v, j ≫ k, ?_, ?_⟩
    · rw [Category.assoc, ← Category.assoc v, t₀.comp, zero_comp, comp_zero]
    obtain ⟨a,e⟩ := defect Q (s.exact t₁) (s.exact t₀) (s.exact z)
      ((sha i).ge s.exact s.raw) ((sht i).ge s.exact s.raw) err.1
    rw [Functor.map_comp, Functor.map_comp]
    refine ⟨a,e,?_⟩
    rw [Functor.map_comp, X.Q.rk_comp_of_high (l.exact t₀) ((sht i).ge l.exact l.raw),
      ← X.Q.rk_add _ (l.exact z)]
    exact add_le_add le_rfl ((X.Q.rk_le_target ..).trans err.2)

lemma Shelled.map {raw : C → Prop} {cells : D → Prop} {F : C ⥤ D}
    {X} (h : Shelled raw X) (e : TriCat.Exact F)
    (map : ∀ Y, raw Y → cells (F.obj Y)) :
    Shelled cells (F.obj X) := by
  induction h with
  | zero z => exact .zero (e.isZero z)
  | step _ r t ih => exact .step ih (map _ r) (t.map e)

lemma Stocked.map {raw : C → Prop} {cells : D → Prop} {F : C ⥤ D}
    {P : Price C} {Q : Price D} {X} {Y}
    (h : Stocked P raw X) (e : TriCat.Exact F) (wash : Wash P Q F)
    (map : ∀ Z, raw Z → cells (F.obj Z)) (i : F.obj X ≅ Y) :
    Stocked Q cells Y := by
  obtain ⟨errors,f,k⟩ := h
  refine ⟨_,wash errors f,fun n => ?_⟩
  obtain ⟨V,v,t⟩ := k n
  exact ⟨_,v.map e map,(t.map e).of_iso (.refl _) i (.refl _)⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera
