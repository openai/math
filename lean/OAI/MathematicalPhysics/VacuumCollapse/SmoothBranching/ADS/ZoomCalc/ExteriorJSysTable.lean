module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationDefs
public import Mathlib.Data.Finset.Sum

/-!
# Tables: discrete types presented by finite sets of moderate size

At a given zoom of the reflecting construction we use (hyper)finite combinatorics:
for instance in ADS one solves systems on large finite catalogs of waves.

* `DiscreteZ A`: representatives in `Raw A` unique up to eventual equality.
  Ordinary discrete types can use the standard representation (constant sequences).
  Equality is liftable. In particular we allow liftable predicates (`A → Prop`).
* `Tabular A`: discrete, with a table of all values of moderate size.
  `Row` constructs the type directly from the table by taking a quotient.
  Do not confuse tabularity and ordinary `Finite`. In particular, functions on a
  tabular type need not lift!
* `Tablet`: bundled tabular type, also ensuring the raw type is nonempty.
* `tabCard A : K`, `tabZ A : MeasureZ A`: table size and counting measure.

For the subtype representation use `open scoped Tablet`. The raw type for the
subtype is that for the ambient type. Other instances here are global.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc

set_option autoImplicit false

public section

noncomputable section

open Ultra

/-! ## Discreteness and tabularity -/

variable {A R B S C T : Type} [Reps A R] [Reps B S] [Reps C T]
variable {a a' : A} {x y : Hy R}

class DiscreteZ (A : Type) {R : Type} [Reps A R] : Prop where
  ev_eq {a : A} {x y : Hy R} : Reads a x → Reads a y → Ev (x = y)

theorem Reads.ev_eq [DiscreteZ A] (h : Reads a x) (g : Reads a y) :
    Ev (x = y) := DiscreteZ.ev_eq h g

theorem Reads.eq_iff [DiscreteZ A] (h : Reads a x) (g : Reads a' y) :
    a = a' ↔ Ev (x = y) := ⟨by rintro rfl; exact h.ev_eq g, h.eq g⟩

theorem Reads.reads_iff [DiscreteZ A] (h : Reads a x) :
    Reads a y ↔ Ev (x = y) := ⟨h.ev_eq,h.congr⟩

theorem DiscreteZ.inject [DiscreteZ A] {D : Type} (f : D → A) (hf : Function.Injective f) :
    @DiscreteZ D _ (Reps.inject f hf) :=
  letI := Reps.inject f hf
  ⟨fun {a _ _} => Reads.ev_eq (a := f a)⟩

structure Tabulates [Zoom] (A : Type) {R : Type} [Reps A R] (t : Hy (Finset R)) : Prop where
  sound {x : Hy R} : Ev (x ∈ t) → ∃ a : A, Reads a x
  complete {a : A} {x : Hy R} : Reads a x → Ev (x ∈ t)
  moderate : Moderate (↑t.card)

class Tabular [Zoom] (A : Type) {R : Type} [Reps A R] : Prop extends DiscreteZ A where
  table : ∃ t : Hy (Finset R), Tabulates A t

attribute [instance low] Tabular.toDiscreteZ

structure Tablet [Zoom] where
  Ty : Type
  R : Type
  [reps : Reps Ty R]
  [tab : Tabular Ty]
  [nonempty : Nonempty R]

attribute [instance] Tablet.reps Tablet.tab Tablet.nonempty

section
variable [Zoom]

instance : CoeSort Tablet Type := ⟨Tablet.Ty⟩

/-- Convenience constructor. This is reducible: best used for types which are
already tabular by global instance, or under a named (not reducible)
definition of a tablet. E.g. when bundling a `Row` type, where the table
depends on a proof of moderateness, use `def` for the resulting tablet. Then
the `Tabular` instance for the coerced type can be found via the projection. -/
abbrev Tablet.of (A : Type) {R : Type} [Reps A R] [Tabular A] [Nonempty R] : Tablet := ⟨A,R⟩

theorem Tabulates.tabular [DiscreteZ A] {t : Hy (Finset R)} (h : Tabulates A t) : Tabular A := ⟨⟨_,h⟩⟩

def tableZ (A : Type) {R : Type} [Reps A R] [Tabular A] : Hy (Finset R) :=
  Tabular.table (A := A) |>.choose

theorem tabulates (A : Type) {R : Type} [Reps A R] [Tabular A] :
    Tabulates A (tableZ A) := (Tabular.table (A := A)).choose_spec

theorem Reads.mem_tableZ [Tabular A] (h : Reads a x) :
    Ev (x ∈ tableZ A) := (tabulates A).complete h

variable {t t' : Hy (Finset R)}

theorem Tabulates.mem_iff (h : Tabulates A t) :
    Ev (x ∈ t) ↔ ∃ a : A, Reads a x := ⟨h.sound,fun ⟨_,g⟩ => h.complete g⟩

theorem Tabulates.ev_eq (h : Tabulates A t) (g : Tabulates A t') :
    Ev (t = t') := by
  simp only [Finset.ext_iff, ev_forall, ev_iff, h.mem_iff, g.mem_iff, iff_self, implies_true]

def tabCard (A : Type) {R : Type} [Reps A R] [Tabular A] : K :=
  K.of (↑(tableZ A).card)

theorem reads_tabCard (A : Type) {R : Type} [Reps A R] [Tabular A] :
    Reads (tabCard A) (↑(tableZ A).card) :=
  (tabulates A).moderate.reads

theorem Tabulates.reads_tabCard [Tabular A] (h : Tabulates A t) :
    Reads (tabCard A) (↑t.card) :=
  (ZoomCalc.reads_tabCard A).congr (((tabulates A).ev_eq h).mono fun e => by simp only [e])

@[expose] def tableRule {R : Type} (t : Finset R) : Rule R where
  Index := R
  indices := t
  x := id
  weight _ := 1

@[expose] def tabZ (A : Type) {R : Type} [Reps A R] [Tabular A] : MeasureZ A :=
  MeasureZ.ofRule Set.univ (tableRule (tableZ A))

@[simp] theorem set_tabZ (A : Type) {R : Type} [Reps A R] [Tabular A] :
    (tabZ A).set = Set.univ := rfl

theorem compactZ_tabular [Tabular A] : CompactZ (Set.univ : Set A) := by
  refine ⟨↑(tableZ A),⟨fun {x} hx => ?_,fun {a} _ => ⟨_,(Reads.rep a).mem_tableZ,.rep a⟩⟩⟩
  obtain ⟨a,g⟩ := (tabulates A).sound hx
  exact ⟨a,Set.mem_univ _,g⟩

end

/-! ## Constructing the type of rows -/

/-- Semantic type of rows of the given table. -/
def Row {R : Type} (t : Hy (Finset R)) : Type :=
  { p : Hy R → Prop // ∃ x : Hy R, Ev (x ∈ t) ∧ ∀ y : Hy R, p y ↔ Ev (x = y) }

namespace Row
variable {t : Hy (Finset R)}

@[instance_reducible] def reps : Reps (Row t) R where
  Reads p x := p.1 x
  exists_reads p :=
    let ⟨_,_,h⟩ := p.2
    ⟨_,(h _).mpr (.of_forall rfl)⟩
  unique {x p q} hp hq := by
    obtain ⟨a,_,f⟩ := p.2
    obtain ⟨b,_,g⟩ := q.2
    refine Subtype.ext (funext fun y => propext ?_)
    rw [f, g, ← ev_iff]
    exact (((f x).mp hp).and ((g x).mp hq)).mono fun h => by rw [h.1,h.2]
  congr {x y p} hx e :=
    let ⟨_,_,f⟩ := p.2
    (f y).mpr ((((f x).mp hx).and e).mono fun h => h.1.trans h.2)

instance : Reps (Row t) R := reps

instance : DiscreteZ (Row t) where
  ev_eq {p x y} hx hy :=
    let ⟨_,_,f⟩ := p.2
    (((f x).mp hx).and ((f y).mp hy)).mono fun h => h.1.symm.trans h.2

def mk (hx : Ev (x ∈ t)) : Row t :=
  ⟨fun y => Ev (x = y),x,hx,fun _ => Iff.rfl⟩

theorem reads_mk (hx : Ev (x ∈ t)) : Reads (mk hx) x := Ev.of_forall rfl

theorem mem {a : Row t} (h : Reads a x) : Ev (x ∈ t) :=
  let ⟨_,hy,f⟩ := a.2
  (hy.and ((f x).mp h)).mono fun h => h.2 ▸ h.1

theorem tabulates [Zoom] (h : Moderate (↑t.card)) : Tabulates (Row t) t where
  sound hx := ⟨_,reads_mk hx⟩
  complete := mem
  moderate := h

theorem tabular [Zoom] (h : Moderate (↑t.card)) : Tabular (Row t) := (tabulates h).tabular

end Row

/-! ## Standard types -/

class StandardZ (A : Type) [Reps A A] : Prop where
  reads_iff {a : A} {x : Hy A} : Reads a x ↔ Ev (x = a)

theorem StandardZ.ofStandard (A : Type) :
    @StandardZ A (Reps.standard A) :=
  letI := Reps.standard A
  ⟨Iff.rfl⟩

section Standard

variable {D : Type} [Reps D D] [StandardZ D]

theorem Reads.ev_standard {d : D} {x : Hy D} (h : Reads d x) :
    Ev (x = d) := StandardZ.reads_iff.mp h

theorem Reads.standard (d : D) : Reads d d :=
  StandardZ.reads_iff.mpr (.of_forall rfl)

theorem DiscreteZ.standard : DiscreteZ D :=
  ⟨fun h g => (h.ev_standard.and g.ev_standard).mono fun e => e.1.trans e.2.symm⟩

theorem lifts_standard (f : D → B) : Lifts f :=
  ⟨fun x => rep (f x), fun d _ _ h =>
    (.rep (f d) : Reads _ _).congr (h.ev_standard.mono fun e => by rw [e])⟩

theorem LiftsOn.standard {f : A → D} {U : Set A} (h : LiftsOn f U) (g : D → B) :
    LiftsOn (fun a => g (f a)) U :=
  h.post (lifts_standard g)

end Standard

instance : Reps Prop Prop := .standard _
instance : Reps ℕ ℕ := .standard _
instance : Reps ℤ ℤ := .standard _
instance : Reps ℤˣ ℤˣ := .standard _

instance : StandardZ Unit := ⟨iff_of_true Reads.unit (.of_forall rfl)⟩
instance : StandardZ Prop := .ofStandard _
instance : StandardZ ℕ := .ofStandard _
instance : StandardZ ℤ := .ofStandard _
instance : StandardZ ℤˣ := .ofStandard _
instance : StandardZ Bool := .ofStandard _
instance {n : ℕ} : StandardZ (Fin n) := .ofStandard _

instance : DiscreteZ Unit := .standard
instance : DiscreteZ Prop := .standard
instance : DiscreteZ ℕ := .standard
instance : DiscreteZ ℤ := .standard
instance : DiscreteZ ℤˣ := .standard
instance : DiscreteZ Bool := .standard
instance {n : ℕ} : DiscreteZ (Fin n) := .standard

/-! ## Images and finite tables -/

section
variable [Zoom] {t : Hy (Finset R)} {f : A → B} {g : Hy (R → S)}

theorem Moderate.of_nat_le {m n : Hy ℕ} (hn : Moderate (↑n)) (h : Ev (m ≤ n)) :
    Moderate (↑m) :=
  hn.of_bound (.of_le (.of_forall (Nat.cast_nonneg _)) (h.mono Nat.cast_le.mpr))

theorem Tabulates.image [DecidableEq S] [DiscreteZ B]
    (h : Tabulates A t) (hg : Models f g) (hf : Function.Surjective f) :
    Tabulates B (t.image g) where
  sound hy := by
    simp only [Finset.mem_image, ev_exists] at hy
    obtain ⟨x,hx⟩ := hy
    obtain ⟨a,ha⟩ := h.sound hx.left
    exact ⟨f a,(hg.reads_univ ha).congr hx.right⟩
  complete {b} _ hy :=
    let ⟨a,hfa⟩ := hf b
    have hga := hg.reads_univ (.rep a)
    have e := (hga.eq_iff hy).mp hfa
    ((h.complete (.rep a)).and e).mono fun h => Finset.mem_image.mpr ⟨_,h⟩
  moderate := h.moderate.of_nat_le (.of_forall Finset.card_image_le)

theorem Tabular.of_surjective [Tabular A] [DiscreteZ B]
    (h : Lifts f) (hf : Function.Surjective f) :
    Tabular B := by
  classical
  exact ((tabulates A).image h.models hf).tabular

end

open Filter in
theorem ev_const_of_finite {D : Type} [Finite D] (x : Hy D) : ∃ d, Ev (x = d) := by
  by_contra! hn
  have h : Ev (∀ d, x ≠ d) := eventually_all.mpr fun d => ev_not.mpr (hn d)
  obtain ⟨_,g⟩ := h.exists_point
  exact g _ rfl

section
variable [Zoom]

theorem tabulates_fin (n : ℕ) : Tabulates (Fin n) Finset.univ where
  sound {x} _ := ev_const_of_finite x
  complete _ := .of_forall (Finset.mem_univ _)
  moderate := .const _

instance {n : ℕ} : Tabular (Fin n) := (tabulates_fin n).tabular

theorem Tabular.finite [Finite A] [DiscreteZ A] : Tabular A :=
  letI := Fintype.ofFinite A
  .of_surjective (lifts_standard _) (Fintype.equivFin A).symm.surjective

instance : Tabular Unit := .finite
instance : Tabular Prop := .finite
instance : Tabular Bool := .finite
instance : Tabular ℤˣ := .finite

end

/-! ## Products -/

instance [DiscreteZ A] [DiscreteZ B] : DiscreteZ (A × B) where
  ev_eq h g := ((h.fst.ev_eq g.fst).and (h.snd.ev_eq g.snd)).mono fun e => Prod.ext e.1 e.2

instance {D E : Type} [Reps D D] [Reps E E] [StandardZ D] [StandardZ E] :
    StandardZ (D × E) where
  reads_iff :=
    letI : DiscreteZ D := .standard
    letI : DiscreteZ E := .standard
    have h : ∀ p : D × E, Reads p p := fun p => (.standard p.1 : Reads _ _).pair (.standard _)
    ⟨fun g => g.ev_eq (h _),fun g => (h _).congr (g.mono Eq.symm)⟩

theorem Tabulates.prod [Zoom] {t : Hy (Finset R)} {u : Hy (Finset S)}
    (h : Tabulates A t) (g : Tabulates B u) :
    Tabulates (A × B) (t ×ˢ u) where
  sound hx :=
    let hy := hx.mono Finset.mem_product.mp
    let ⟨_,ha⟩ := h.sound hy.left
    let ⟨_,hb⟩ := g.sound hy.right
    ⟨_,ha.pair hb⟩
  complete hx := ((h.complete hx.fst).and (g.complete hx.snd)).mono Finset.mem_product.mpr
  moderate := by
    simp only [Finset.card_product, Nat.cast_mul]
    exact h.moderate.mul g.moderate

instance [Zoom] [Tabular A] [Tabular B] : Tabular (A × B) :=
  ((tabulates A).prod (tabulates B)).tabular

abbrev Tablet.prod [Zoom] (a b : Tablet) : Tablet := .of (a × b)

/-! ## Liftable predicates -/

variable {p : Prop} {q : Hy Prop}

theorem reads_prop_iff : Reads p q ↔ (p ↔ Ev q) := by
  change Ev (q = p) ↔ _
  simp only [eq_iff_iff, ev_iff, ev_const]
  exact iff_comm

theorem Reads.prop_iff (h : Reads p q) : p ↔ Ev q := reads_prop_iff.mp h

theorem Reads.ev (h : Reads p q) : p → Ev q := h.prop_iff.mp

theorem Reads.of_ev (h : Reads p q) : Ev q → p := h.prop_iff.mpr

theorem Reads.eq_prop [DiscreteZ A] (h : Reads a x) (g : Reads a' y) :
    Reads (a = a') (x = y) := reads_prop_iff.mpr (h.eq_iff g)

variable {U : Set A} {P Q : A → Prop} {f f' : A → B}

namespace LiftsOn

theorem eq [DiscreteZ B] (h : LiftsOn f U) (g : LiftsOn f' U) :
    LiftsOn (fun a => f a = f' a) U :=
  ⟨fun x => h.model x = g.model x,fun _ ha _ hx => (h.models ha hx).eq_prop (g.models ha hx)⟩

theorem not (h : LiftsOn P U) : LiftsOn (fun a => ¬ P a) U :=
  h.standard Not

theorem and (h : LiftsOn P U) (g : LiftsOn Q U) :
    LiftsOn (fun a => P a ∧ Q a) U :=
  (h.pair g).standard (fun p => p.1 ∧ p.2)

theorem or (h : LiftsOn P U) (g : LiftsOn Q U) :
    LiftsOn (fun a => P a ∨ Q a) U :=
  (h.pair g).standard (fun p => p.1 ∨ p.2)

theorem imp (h : LiftsOn P U) (g : LiftsOn Q U) :
    LiftsOn (fun a => P a → Q a) U :=
  (h.pair g).standard (fun p => p.1 → p.2)

theorem ne [DiscreteZ B] (h : LiftsOn f U) (g : LiftsOn f' U) :
    LiftsOn (fun a => f a ≠ f' a) U :=
  (h.eq g).not

theorem detect (h : LiftsOn P U) : DetectOn U P :=
  ⟨fun _ => h.model, fun _ ha _ hx =>
    (h.models ha hx).prop_iff.trans (exists_const _).symm⟩

theorem split (h : LiftsOn P U) (g : LiftsOn f {a ∈ U | P a})
    (j : LiftsOn f {a ∈ U | ¬ P a}) : LiftsOn f U :=
  glue₂ h.detect h.not.detect (fun _ _ => Classical.em _) g j

theorem if_then_else [DecidablePred P] (h : LiftsOn P U) (g : LiftsOn f U) (j : LiftsOn f' U) :
    LiftsOn (fun a => if P a then f a else f' a) U :=
  h.split ((g.mono fun _ ha => ha.1).congr fun _ ha => (ite_eq_left ha.2).symm)
    ((j.mono fun _ ha => ha.1).congr fun _ ha => (ite_eq_right ha.2).symm)

end LiftsOn

theorem liftsOn_iff_detect_both :
    LiftsOn P U ↔ DetectOn U P ∧ DetectOn U (fun a => ¬ P a) :=
  ⟨fun h => ⟨h.detect,h.not.detect⟩,fun ⟨h,g⟩ =>
    .glue₂ h g (fun _ _ => Classical.em _)
      ((LiftsOn.const True).congr fun _ ha => (eq_true ha.2).symm)
      ((LiftsOn.const False).congr fun _ ha => (eq_false ha.2).symm)⟩

/-! ## Quantifying over tables -/

section
variable [Zoom] [Tabular B]
variable {P : A × B → Prop} {g : Hy (R × S → Prop)}

theorem ModelsOn.ex_iff
    (h : ModelsOn P g (U ×ˢ Set.univ)) (ha : a ∈ U) (hx : Reads a x) :
    (∃ b, P (a,b)) ↔ Ev (∃ y ∈ tableZ B, g (x,y)) := by
  rw [ev_exists]
  constructor
  · rintro ⟨b,hb⟩
    exact ⟨_,(Reads.rep b).mem_tableZ.and
      ((h ⟨ha,Set.mem_univ _⟩ (hx.pair (.rep b))).ev hb)⟩
  · rintro ⟨y,hy⟩
    obtain ⟨b,hb⟩ := (tabulates B).sound hy.left
    exact ⟨b,(h ⟨ha,Set.mem_univ _⟩ (hx.pair hb)).of_ev hy.right⟩

theorem LiftsOn.ex_tab (h : LiftsOn P (U ×ˢ Set.univ)) :
    LiftsOn (fun a => ∃ b, P (a,b)) U :=
  ⟨fun x => ∃ y ∈ tableZ B, h.model (x,y),
    fun _ ha _ hx => reads_prop_iff.mpr (h.models.ex_iff ha hx)⟩

theorem LiftsOn.all_tab (h : LiftsOn P (U ×ˢ Set.univ)) :
    LiftsOn (fun a => ∀ b, P (a,b)) U :=
  h.not.ex_tab.not.congr fun _ _ => propext not_exists_not

/-- Uniform choice of tabular witnesses. The input type `A` need not be discrete:
if `x` and `x'` represent the same input, the entire set of candidate outputs must
agree eventually. -/
theorem LiftsOn.skolem_tab [Nonempty B] (h : LiftsOn P (U ×ˢ Set.univ)) :
    ∃ f : A → B, LiftsOn f U ∧ ∀ a ∈ U, (∃ b, P (a,b)) → P (a,f a) := by
  classical
  let b₀ : B := Classical.ofNonempty
  let pick : Hy ((S → Prop) → S) :=
    fun p => if h : ∃ y, p y then h.choose else rep b₀
  let q : Hy (R → S → Prop) :=
    fun x y => y ∈ tableZ B ∧ h.model (x,y)
  let g : Hy (R → S) := fun x => pick (q x)
  have chosen (a : A) :
      ∃ b, a ∈ U → Reads b (g (rep a)) ∧ ((∃ b, P (a,b)) → P (a,b)) := by
    by_cases ha : a ∈ U
    · have iff : (∃ b, P (a,b)) ↔ Ev (∃ y, q (rep a) y) :=
        h.models.ex_iff ha (.rep a)
      by_cases hex : ∃ b, P (a,b)
      · have hg : Ev (q (rep a) (g (rep a))) := by
          filter_upwards [iff.mp hex] with i hi
          simpa only [g, pick, dite_eq_left hi] using hi.choose_spec
        obtain ⟨b,hb⟩ := (tabulates B).sound hg.left
        exact ⟨b,fun _ => ⟨hb,fun _ =>
          (h.models ⟨ha,Set.mem_univ _⟩ ((Reads.rep a).pair hb)).of_ev hg.right⟩⟩
      · have hn := ev_not.mpr (iff.not.mp hex)
        refine ⟨b₀,fun _ => ⟨(Reads.rep b₀).congr ?_,fun h => (hex h).elim⟩⟩
        exact hn.mono fun hi => by simp only [g,pick,dite_eq_right hi]
    · exact ⟨b₀,fun h => (ha h).elim⟩
  choose f hf using chosen
  refine ⟨f,⟨g,fun a ha x hx => (hf a ha).1.congr ?_⟩,fun a ha => (hf a ha).2⟩
  have : Ev (∀ y ∈ tableZ B, h.model (rep a,y) = h.model (x,y)) := by
    refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
    obtain ⟨b,hb⟩ := (tabulates B).sound hy
    exact (h.models ⟨ha,Set.mem_univ _⟩ ((Reads.rep a).pair hb)).ev_eq
      (h.models ⟨ha,Set.mem_univ _⟩ (hx.pair hb))
  filter_upwards [this] with i hi
  exact congrArg pick (funext fun y => propext (and_congr_right (fun hy => (hi y hy).to_iff)))

end

/-! ## Subtypes -/

namespace Tablet
scoped instance (P : A → Prop) : Reps (Subtype P) R := .subtype P
scoped instance (P : A → Prop) [DiscreteZ A] : DiscreteZ (Subtype P) :=
  .inject _ Subtype.val_injective
end Tablet

section
open scoped Tablet

theorem Reads.val {a : Subtype P} (h : Reads a x) : Reads a.val x := h

theorem Reads.subtype_mk (h : Reads a x) (hp : P a) :
    Reads (Subtype.mk a hp) x := h

theorem LiftsOn.val {Q : B → Prop} {f : A → Subtype Q} (h : LiftsOn f U) :
    LiftsOn (fun a => (f a).val) U := h

theorem LiftsOn.subtype_mk {Q : B → Prop} (h : LiftsOn f U) (g : ∀ a, Q (f a)) :
    LiftsOn (fun a => Subtype.mk _ (g a)) U := h

theorem liftsOn_iff_restrict : LiftsOn f U ↔ Lifts (fun a : U => f a) :=
  ⟨fun ⟨_,h⟩ => ⟨_,fun a _ => h a.2⟩,
   fun ⟨_,h⟩ => ⟨_,fun a ha => h (Set.mem_univ ⟨a,ha⟩)⟩⟩

open Classical in
theorem Tabulates.filter [Zoom] {t : Hy (Finset R)} {q : Hy (R → Prop)}
    (h : Tabulates A t) (g : Models P q) :
    Tabulates (Subtype P) (t.filter q) where
  sound hx :=
    let hx := hx.mono Finset.mem_filter.mp
    let ⟨a,ha⟩ := h.sound hx.left
    ⟨⟨a,(g.reads_univ ha).of_ev hx.right⟩,ha⟩
  complete {a} _ hx :=
    ((h.complete hx.val).and ((g.reads_univ hx.val).ev a.2)).mono Finset.mem_filter.mpr
  moderate := h.moderate.of_nat_le (.of_forall (Finset.card_filter_le ..))

theorem Tabular.subtype [Zoom] [Tabular A] (h : Lifts P) :
    Tabular (Subtype P) :=
  ((tabulates A).filter h.models).tabular

@[expose] def Tablet.filter [Zoom] (a : Tablet) (P : a → Prop) (h : Lifts P) : Tablet :=
  letI := Tabular.subtype h
  .of (Subtype P)

@[expose] def Tablet.empty [Zoom] : Tablet :=
  (Tablet.of Unit).filter (fun _ => False) (.const _)

instance [Zoom] : IsEmpty Tablet.empty := ⟨fun x => x.2⟩

end

/-! ## Sums -/

section

variable {z z' : Hy (R ⊕ S)}

@[expose] def sumReads : A ⊕ B → Hy (R ⊕ S) → Prop
  | .inl a,z => ∃ x : Hy R, Reads a x ∧ Ev (z = .inl x)
  | .inr b,z => ∃ y : Hy S, Reads b y ∧ Ev (z = .inr y)

theorem sumCross {x : Hy R} {y : Hy S}
    (h : Ev (z = .inl x)) (g : Ev (z = .inr y)) : False :=
  let ⟨_,hx,hy⟩ := (h.and g).exists_point
  Sum.inl_ne_inr (hx.symm.trans hy)

instance : Reps (A ⊕ B) (R ⊕ S) where
  Reads := sumReads
  exists_reads
    | .inl a => ⟨.inl (rep a),_,Reads.rep a,.of_forall rfl⟩
    | .inr b => ⟨.inr (rep b),_,Reads.rep b,.of_forall rfl⟩
  unique := by
    rintro z (a|b) (a'|b') ⟨_,h,e⟩ ⟨_,g,f⟩
    · exact congrArg _ (h.eq g ((e.and f).mono fun t => Sum.inl.inj (t.1.symm.trans t.2)))
    · exact (sumCross e f).elim
    · exact (sumCross f e).elim
    · exact congrArg _ (h.eq g ((e.and f).mono fun t => Sum.inr.inj (t.1.symm.trans t.2)))
  congr := by
    rintro z z' (a|b) ⟨_,h,e⟩ f
    all_goals exact ⟨_,h,(e.and f).mono fun t => t.2.symm.trans t.1⟩

theorem reads_inl_iff :
    Reads (Sum.inl (β := B) a) z ↔ ∃ x : Hy R, Reads a x ∧ Ev (z = .inl x) := Iff.rfl

theorem reads_inr_iff {b : B} :
    Reads (Sum.inr (α := A) b) z ↔ ∃ y : Hy S, Reads b y ∧ Ev (z = .inr y) := Iff.rfl

theorem Reads.inl (h : Reads a x) :
    Reads (Sum.inl (β := B) a) (.inl x) := ⟨_,h,.of_forall rfl⟩

theorem Reads.inr (h : Reads a x) :
    Reads (Sum.inr (α := B) a) (.inr x) := ⟨_,h,.of_forall rfl⟩

instance [DiscreteZ A] [DiscreteZ B] : DiscreteZ (A ⊕ B) where
  ev_eq := by
    rintro (a|b) _ _ ⟨_,h,e⟩ ⟨_,g,f⟩
    all_goals filter_upwards [h.ev_eq g,e,f] with _ hx e f using (by rw [e,f,hx])

theorem LiftsOn.inl (h : LiftsOn f U) :
    LiftsOn (fun a => Sum.inl (β := C) (f a)) U :=
  ⟨fun x => .inl (h.model x),fun _ ha _ hx => (h.models ha hx).inl⟩

theorem LiftsOn.inr (h : LiftsOn f U) :
    LiftsOn (fun a => Sum.inr (α := C) (f a)) U :=
  ⟨fun x => .inr (h.model x),fun _ ha _ hx => (h.models ha hx).inr⟩

theorem LiftsOn.sum_cases {V : Set (A ⊕ B)} {g : A ⊕ B → C}
    (hl : LiftsOn (fun a => g (.inl a)) (Sum.inl ⁻¹' V))
    (hr : LiftsOn (fun b => g (.inr b)) (Sum.inr ⁻¹' V)) : LiftsOn g V := by
  refine ⟨Sum.elim hl.model hr.model,?_⟩
  rintro (a|b) h _ ⟨_,hx,e⟩ <;> dsimp only at e
  · exact (hl.models (a := a) h hx).congr (e.mono fun e => by rw [e]; rfl)
  · exact (hr.models (a := b) h hx).congr (e.mono fun e => by rw [e]; rfl)

theorem lifts_sum_elim {f : A → C} {g : B → C}
    (h : Lifts f) (j : Lifts g) : Lifts (Sum.elim f g) :=
  .sum_cases h j

variable [Zoom]

theorem Tabulates.sum {t : Hy (Finset R)} {u : Hy (Finset S)}
    (h : Tabulates A t) (g : Tabulates B u) :
    Tabulates (A ⊕ B) (t.disjSum u) where
  sound hz := by
    simp only [Finset.mem_disjSum, ev_or, ev_exists] at hz
    rcases hz with ⟨_,hx⟩|⟨_,hy⟩
    · obtain ⟨_,ha⟩ := h.sound hx.left
      exact ⟨_,ha.inl.congr hx.right⟩
    · obtain ⟨_,hb⟩ := g.sound hy.left
      exact ⟨_,hb.inr.congr hy.right⟩
  complete := by
    rintro (a|b) _ ⟨_,hx,e⟩ <;> dsimp only at e
    · exact ((h.complete hx).and e).mono fun t => by rw [t.2,Finset.inl_mem_disjSum]; exact t.1
    · exact ((g.complete hx).and e).mono fun t => by rw [t.2,Finset.inr_mem_disjSum]; exact t.1
  moderate := by
    simp only [Finset.card_disjSum, Nat.cast_add]
    exact h.moderate.add g.moderate

instance [Tabular A] [Tabular B] : Tabular (A ⊕ B) :=
  ((tabulates A).sum (tabulates B)).tabular

abbrev Tablet.sum (a b : Tablet) : Tablet := .of (a ⊕ b)

end

/-! ## Transport by equivalence and option -/

section
variable {D V : Type}

@[expose, instance_reducible] def Reps.equiv (e : D ≃ A) (k : V ≃ R) : Reps D V where
  Reads d y := ZoomCalc.Reads (e d) (k y)
  exists_reads d :=
    ⟨k.symm (rep (e d)),by simp only [Equiv.apply_symm_apply]; exact .rep _⟩
  unique h g := e.injective (Reads.uniq h g)
  congr h g := Reads.congr h (g.mono fun g => congrArg k g)

theorem DiscreteZ.equiv [DiscreteZ A] (e : D ≃ A) (k : V ≃ R) :
    @DiscreteZ D _ (Reps.equiv e k) :=
  letI := Reps.equiv e k
  ⟨fun {d y z} h g =>
    (Reads.ev_eq (a := e d) (x := k y) (y := k z) h g).mono fun h => k.injective h⟩

theorem Tabular.equiv [Zoom] [Tabular A] (e : D ≃ A) (k : V ≃ R) :
    @Tabular _ D _ (Reps.equiv e k) := by
  let := Reps.equiv e k
  let := DiscreteZ.equiv e k
  refine .of_surjective ⟨k.symm,fun a _ x hx => ?_⟩ e.symm.surjective
  change Reads (e (e.symm a)) (k (k.symm x))
  simpa only [Equiv.apply_symm_apply]

@[expose] def optSum (A : Type) : Option A ≃ A ⊕ Unit :=
  Equiv.optionEquivSumPUnit A

instance : Reps (Option A) (Option R) :=
  .equiv (optSum A) (optSum R)

instance [DiscreteZ A] : DiscreteZ (Option A) :=
  DiscreteZ.equiv (optSum A) (optSum R)

instance [Zoom] [Tabular A] : Tabular (Option A) :=
  Tabular.equiv (optSum A) (optSum R)

variable {z : Hy (Option R)}

theorem Reads.opt_some (h : Reads a x) : Reads (some a) (some x) :=
  Reads.inl (B := Unit) h

theorem Reads.opt_none : Reads (none : Option A) none :=
  Reads.inr (B := A) (a := ()) (x := ()) .unit

theorem reads_some_iff : Reads (some a) z ↔
    ∃ x : Hy R, Reads a x ∧ Ev (z = some x) := by
  refine ⟨?_,fun ⟨_,h,e⟩ => h.opt_some.congr (e.mono Eq.symm)⟩
  change Reads (Sum.inl (β := Unit) a) (optSum R z) → _
  rintro ⟨_,h,e⟩
  exact ⟨_,h,e.mono fun e => (optSum R).injective e⟩

theorem reads_none_iff : Reads (none : Option A) z ↔ Ev (z = none) := by
  refine ⟨?_,fun e => Reads.opt_none.congr (e.mono Eq.symm)⟩
  change Reads (Sum.inr (α := A) ()) (optSum R z) → _
  rintro ⟨_,_,e⟩
  exact e.mono fun e => (optSum R).injective e

theorem LiftsOn.opt_some (h : LiftsOn f U) : LiftsOn (fun a => some (f a)) U :=
  ⟨fun x => Option.some (h.model x),fun _ ha _ hx => (h.models ha hx).opt_some⟩

end

/-! ## Finite function types -/

section
open Filter
variable {ι : Type} {D E : ι → Type} [∀ i, Reps (D i) (E i)]

instance [Finite ι] [∀ i, DiscreteZ (D i)] : DiscreteZ (∀ i, D i) where
  ev_eq h g := by
    simp only [funext_iff, Ev, eventually_all]
    exact fun i => (h.apply i).ev_eq (g.apply i)

variable [Zoom]

private theorem moderate_prod (s : Finset ι) (x : Hy (ι → ℝ))
    (h : ∀ i, Moderate (x i)) : Moderate (∏ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact .const _
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i).mul ih

theorem Tabulates.pi [Fintype ι] [DecidableEq ι] {t : Hy (∀ i, Finset (E i))}
    (h : ∀ i, Tabulates (D i) (t i)) :
    Tabulates (∀ i, D i) (Fintype.piFinset t) where
  sound hx := by
    simp only [Fintype.mem_piFinset, Ev, eventually_all] at hx
    choose p hp using fun i => (h i).sound (hx i)
    exact ⟨p,hp⟩
  complete hx := by
    simp only [Fintype.mem_piFinset, Ev, eventually_all]
    exact fun i => (h i).complete (hx.apply i)
  moderate := by
    simp only [Fintype.card_piFinset, Nat.cast_prod]
    exact moderate_prod _ (fun i => ↑(t i).card) fun i => (h i).moderate

instance [Finite ι] [∀ i, Tabular (D i)] : Tabular (∀ i, D i) := by
  classical
  let := Fintype.ofFinite ι
  exact (Tabulates.pi (t := fun i => tableZ (D i)) (fun i => tabulates (D i))).tabular

end

/-! ## Cardinal arithmetic -/

section
variable [Zoom] [Tabular A] [Tabular B]

theorem tabCard_nonneg : 0 ≤ tabCard A :=
  Reads.zero.le (reads_tabCard A) (.of_forall (Nat.cast_nonneg _))

theorem tabCard_prod : tabCard (A × B) = tabCard A * tabCard B :=
  ((tabulates A).prod (tabulates B)).reads_tabCard.eq
    ((reads_tabCard A).mul (reads_tabCard B))
    (.of_forall (by intro; simp only [Finset.card_product, Nat.cast_mul]))

theorem tabCard_sum : tabCard (A ⊕ B) = tabCard A + tabCard B :=
  ((tabulates A).sum (tabulates B)).reads_tabCard.eq
    ((reads_tabCard A).add (reads_tabCard B))
    (.of_forall (by intro; simp only [Finset.card_disjSum, Nat.cast_add]))

namespace ModelsOn
variable {g : Hy (R → S)}

theorem maps_table (h : Models f g) :
    Ev (∀ x ∈ tableZ A, g x ∈ tableZ B) :=
  ev_forall.mpr fun _ => ev_imp.mpr fun hx =>
    let ⟨_,ha⟩ := (tabulates A).sound hx
    (h.reads_univ ha).mem_tableZ

omit [Tabular B] in
theorem inj_table (h : Models f g) (hi : Function.Injective f) :
    Ev (∀ x ∈ tableZ A, ∀ y ∈ tableZ A, g x = g y → x = y) :=
  ev_forall.mpr fun _ => ev_imp.mpr fun hx =>
  ev_forall.mpr fun _ => ev_imp.mpr fun hy =>
  ev_imp.mpr fun e =>
    let ⟨_,ha⟩ := (tabulates A).sound hx
    let ⟨_,hb⟩ := (tabulates A).sound hy
    (ha.eq_iff hb).mp (hi ((h.reads_univ ha).eq (h.reads_univ hb) e))

theorem surj_table (h : Models f g) (hs : Function.Surjective f) :
    Ev (∀ y ∈ tableZ B, ∃ x ∈ tableZ A, g x = y) :=
  ev_forall.mpr fun _ => ev_imp.mpr fun hy =>
    let ⟨b,hb⟩ := (tabulates B).sound hy
    let ⟨a,e⟩ := hs b
    ev_exists.mpr ⟨_, (Reads.rep a).mem_tableZ.and
      (((h.reads_univ (.rep a)).eq_iff hb).mp e)⟩

end ModelsOn

theorem tabCard_le_of_inj (h : Lifts f) (hi : Function.Injective f) :
    tabCard A ≤ tabCard B := by
  refine (reads_tabCard A).le (reads_tabCard B) ?_
  filter_upwards [h.models.maps_table, h.models.inj_table hi] with i hm hi
  exact Nat.cast_le.mpr (Finset.card_le_card_of_injOn _ (fun _ => hm _)
    (fun _ hx _ hy => hi _ hx _ hy))

theorem tabCard_le_of_surj (h : Lifts f) (hs : Function.Surjective f) :
    tabCard B ≤ tabCard A := by
  classical
  exact ((tabulates A).image h.models hs).reads_tabCard.le (reads_tabCard A)
    (.of_forall (Nat.cast_le.mpr Finset.card_image_le))

theorem tabCard_bij (h : Lifts f) (hb : Function.Bijective f) :
    tabCard A = tabCard B :=
  le_antisymm (tabCard_le_of_inj h hb.1) (tabCard_le_of_surj h hb.2)

theorem tabCard_fin (n : ℕ) : tabCard (Fin n) = n :=
  (tabulates_fin n).reads_tabCard.eq (.natCast n) (.of_forall (by simp))

theorem tabCard_fintype [Fintype A] : tabCard A = Fintype.card A :=
  (tabCard_bij (lifts_standard _) (Fintype.equivFin A).symm.bijective).symm.trans
    (tabCard_fin _)

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc
