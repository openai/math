module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
public import OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry.Leaf
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Probe
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Spokes.SpokesMore
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Matches

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry

section Silk
/-! Section basics. -/

open Function DC Studio

variable {R D : Type} [Ring R]

theorem cycleLift {X Y : DC R} (f : X ⟶d Y) (h : Injective f.f)
    (i) (y : Y.cycles i) {x} (e : f.f x = y) : x ∈ X.cycles i :=
  ⟨h (((f.p_f i x).symm.trans (congrArg _ e)).trans (y.2.1.trans e.symm)),
    h (((f.d_f x).symm.trans (congrArg _ e)).trans (y.2.2.trans (map_zero _).symm))⟩

theorem cycleBij {X Y : DC R} (f : X ⟶d Y) (h : Bijective f.f)
    (i) : Bijective (f.cycles i) := by
  refine ⟨fun x y e => Subtype.ext (h.1 (congrArg Subtype.val e)), fun y => ?_⟩
  obtain ⟨x,e⟩ := h.2 y.val
  exact ⟨⟨x,cycleLift f h.1 i y e⟩, Subtype.ext e⟩

variable [AddCommGroup D] [PartialOrder D] (F : Fabric R D)

/-- Slot sections. -/
abbrev Cloth (s : Set D) (d : D) := ↥((F.slot s d).cycles 0)

/-- Section identification. -/
def silk (d : D) : F.W d ≃ₗ[R] Cloth F ∅ d :=
  (F.Wcycles d).trans (.ofBijective _ (cycleBij _ (F.rf_empty_bij d) 0))

theorem silk_val (d) (x : F.W d) :
    (silk F d x).val = (F.rf ∅ d).f ⟨x,x.2.1⟩ := rfl

variable [IsOrderedAddMonoid D] (s : Set D) {d e : D}

/-- Increase twist. -/
abbrev loosen (h : d ≤ e) : Cloth F s d →ₗ[R] Cloth F s e := (F.up s h).cycles 0

theorem loosen_self (x : Cloth F s d) : loosen F s le_rfl x = x :=
  Subtype.ext (F.up_self s d x.val)

theorem loosen_twice {w : D} (h : d ≤ e) (k : e ≤ w) (x : Cloth F s d) :
    loosen F s k (loosen F s h x) = loosen F s (h.trans k) x :=
  Subtype.ext (F.up_up s h k x.val)

theorem loosen_silk (h : d ≤ e) (x : F.W d) :
    loosen F ∅ h (silk F d x) = silk F e ⟨x,F.W_mono h x.2⟩ :=
  Subtype.ext ((F.up_rf ∅ h ⟨x,x.2.1⟩))

/-- Restrict to slot. -/
abbrev trim (d : D) : Cloth F ∅ d →ₗ[R] Cloth F s d := (F.res (Set.empty_subset s) d).cycles 0

omit [IsOrderedAddMonoid D] in
theorem trim_silk_zero {c : D} (nn : 0 ≤ c) (x : F.W d) :
    trim F {c} d (silk F d x) = 0 ↔ x.val ∈ F.W (d - c) := by
  rw [Subtype.ext_iff]
  change (F.rf _ d).f ⟨x,x.2.1⟩ = 0 ↔ _
  rw [F.rf_zero,F.den_singleton nn]
  exact ⟨fun h => ⟨h,x.2.2⟩, fun h => h.1⟩

end Silk

section Paper
/-! At one level. -/

open Function Studio Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {R I : Type} [Ring R]

/-- One cut species. -/
structure Splint (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
    [MeasurableSpace K] [BorelSpace K] where
  x : ℕ
  y : ℕ
  ne : x ≠ y
  E : Seam K
  nn : 0 ≤ E
  cp : HasCompactSupport E

abbrev Splint.cut (s : Splint K) : Paint K := seam s.x s.y s.E

abbrev Splint.cuts (s : Splint K) : Set (Paint K) := {s.cut}

theorem Splint.ncut (s : Splint K) : 0 ≤ s.cut := seam_nonneg s.nn

/-- Rectangular pulses, at one level in abstract scalar Fabric. -/
structure Paper (F : Fabric R (Paint K)) (M : Ob R) where
  jot (d : Panel K) : Cloth F ∅ (rect d) →ₗ[R] M
  j : Joint K M
  inj (d) : Injective (jot d)
  stroke (s : Splint K) (d x) :
    jot d x ∈ j s.x s.y s.E ↔ trim F s.cuts _ x = 0
  even {d e} (h : d ≤ e) (x) : jot e (loosen F ∅ (rect_le_rect.mpr h) x) = jot d x

/-- Rectangular twist. -/
def Plain (d : Paint K) : Prop := ∃ e, d = rect e

theorem plain_rect (d : Panel K) : Plain (rect d) := ⟨_,rfl⟩

theorem Plain.add {d e : Paint K} (h : Plain d) (k : Plain e) : Plain (d+e) := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := k
  exact ⟨_,(rect.map_add a b).symm⟩

theorem Plain.large {d : Paint K} (h : Plain d) :
    ∀ᶠ e in atTop, d ≤ rect e := by
  obtain ⟨a,rfl⟩ := h
  exact (eventually_ge_atTop a).mono fun _ k => rect_le_rect.mpr k

variable {F : Fabric R (Paint K)}

/-- Regularity here means monic along all rectangular increases. -/
def Firm (F : Fabric R (Paint K)) (s : Set (Paint K)) : Prop :=
  ∀ ⦃d e⦄, Plain d → Plain e → ∀ (h : d ≤ e), Injective (F.up s h).f

theorem firm_empty (F : Fabric R (Paint K)) : Firm F ∅ := by
  intro d e _ _ h
  exact (F.monic_empty (sub_nonneg.mpr h)).inj_of h (by simp)

end Paper

section Lens
/-! Looking at patch sections. -/

open Function Studio Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {R I : Type} [Ring R]

/-- Interfaces a patch Fabric with the tensor Fabric. -/
structure Lens (G H : Fabric R (Paint K)) where
  rad : Panel K
  e : ℝ →+o Paint K
  b : ℝ
  eqn : e b = rect rad
  probe : G.Probe H e b

variable {F G H : Fabric R (Paint K)} {M : Ob R} [Fintype I]
  (A : Paper F M) (S : F.Spokes G I)

/-- Reading one coordinate. -/
abbrev aisle (s) (d) (i : I) : Cloth G s d →ₗ[R] Cloth F s d :=
  ((S.pr s i).diag d).cycles 0

theorem aisle_up (s) {d e} (h : d ≤ e) (i x) :
    aisle S s e i (loosen G s h x) = loosen F s h (aisle S s d i x) :=
  Subtype.ext (S.pr_up s h i x.val)

theorem aisle_ext (s d) {x y}
    (h : ∀ i, aisle S s d i x = aisle S s d i y) : x = y :=
  Subtype.ext (S.slot_ext (fun i => congrArg Subtype.val (h i)))

namespace Lens

variable (L : Lens G H) (s : Set (Paint K)) {d e f : Paint K}

abbrev fee := L.e L.b
abbrev OK := L.probe.OK
abbrev peek := L.probe.peekAt s

theorem plain : Plain L.fee := ⟨_,L.eqn⟩

theorem ample (hd : Plain d) :
    ∀ᶠ a in atTop, d + L.fee ≤ rect a :=
  (hd.add L.plain).large

theorem fits (d : Panel K) :
    (rect d : Paint K) + L.fee ≤ rect (d + L.rad) := by
  rw [map_add, ← L.eqn]

/-- Peek on sections. -/
abbrev gaze (h : d + L.fee ≤ e) : Cloth H s d →ₗ[R] Cloth G s e :=
  ((L.peek s).map h).cycles 0

theorem pre (h : d ≤ e) (k : e + L.fee ≤ f) (x) :
    L.gaze s k (loosen H s h x) = L.gaze s ((add_le_add_left h _).trans k) x :=
  Subtype.ext ((L.peek s).pre_apply h k x.val)

theorem post (h : d + L.fee ≤ e) (k : e ≤ f) (x) :
    loosen G s k (L.gaze s h x) = L.gaze s (h.trans k) x :=
  Subtype.ext ((L.peek s).post_apply h k x.val)

theorem gaze_inj (ok : L.OK) (firm : Firm H s)
    (hd : Plain d) (he : Plain e) (h : d + L.fee ≤ e) :
    Injective (L.gaze s h) := by
  intro x y eq
  let f := e + L.fee
  have k : e + L.fee ≤ f := le_rfl
  refine Subtype.ext (firm hd (he.add L.plain) ((ok.earn h).trans (ok.earn k)) ?_)
  rw [← ok.vp_apply h k x.val, ← ok.vp_apply h k y.val]
  exact congrArg _ (congrArg Subtype.val eq)

/-- Record patch sections in pulses. The branch with score inequality usable at any twist. -/
def letter (a : Panel K) (h : d + L.fee ≤ rect a) :
    Cloth H ∅ d →ₗ[R] (I → M) :=
  LinearMap.pi fun i => A.jot a ∘ₗ aisle S _ _ i ∘ₗ L.gaze ∅ h

theorem letter_spec {a} (h : d + L.fee ≤ rect a) (x i) :
    L.letter A S a h x i = A.jot a (aisle S _ _ i (L.gaze ∅ h x)) := rfl

theorem letter_eq_of_le {a b : Panel K} (le : a ≤ b) (h k) (x : Cloth H ∅ d) :
    L.letter A S b k x = L.letter A S a h x := by
  funext i
  rw [letter_spec, letter_spec, ← L.post _ h (rect_le_rect.mpr le), aisle_up]
  exact A.even le _

open scoped Classical in
/-- Branch-independent record (totalized). -/
def ink (d : Paint K) : Cloth H ∅ d →ₗ[R] (I → M) :=
  if h : ∃ a, d + L.fee ≤ rect a then L.letter A S h.choose h.choose_spec else 0

theorem ink_eq (a : Panel K) (h : d + L.fee ≤ rect a) (x) :
    L.ink A S d x = L.letter A S a h x := by
  classical
  let H' : ∃ b, d + L.fee ≤ rect b := ⟨a,h⟩
  obtain ⟨z,i,j⟩ := exists_ge_ge H'.choose a
  let hz : d + L.fee ≤ rect z := h.trans (rect_le_rect.mpr j)
  unfold ink
  rw [dite_eq_left H']
  exact (L.letter_eq_of_le A S i _ hz x).symm.trans (L.letter_eq_of_le A S j h hz x)

theorem ink_spec {a} (h : d + L.fee ≤ rect a) (x i) :
    L.ink A S d x i = A.jot a (aisle S _ _ i (L.gaze ∅ h x)) := by
  rw [L.ink_eq A S a h, letter_spec]

theorem ink_even (h : d ≤ e) (he : Plain e) (x) :
    L.ink A S e (loosen H ∅ h x) = L.ink A S d x := by
  obtain ⟨a,ha⟩ := (L.ample he).exists
  funext i
  rw [L.ink_spec A S ha, pre, L.ink_spec A S ((add_le_add_left h _).trans ha)]

theorem ink_inj (ok : L.OK) (hd : Plain d) :
    Injective (L.ink A S d) := by
  obtain ⟨a,ha⟩ := (L.ample hd).exists
  refine fun x y h => L.gaze_inj ∅ ok (firm_empty _) hd (plain_rect _) ha ?_
  refine aisle_ext S _ _ fun i => A.inj a ?_
  rw [← ink_spec, ← ink_spec, h]

/-- Patch lattice. -/
def lath : Lath K I M :=
  fun d => LinearMap.range (L.ink A S (rect d))

theorem mono : Monotone (L.lath A S) := by
  rintro a b le _ ⟨x,rfl⟩
  exact ⟨_,L.ink_even A S (rect_le_rect.mpr le) (plain_rect _) x⟩

end Lens

end Lens

section Mirror
/-! Raising cutoff without changing ink. -/

open Function Studio Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {R I : Type} [Ring R]

open Fabric

namespace Lens

variable {F G H : Fabric R (Paint K)} {M : Ob R} [Fintype I]
  (A : Paper F M) (S : F.Spokes G I)

variable {H' : Fabric R (Paint K)}
  (L : Lens G H) (U : Lens G H') (g : H.Op H' ∅ 0)

/-- Agreement via the peek. -/
def Mirror : Prop :=
  (U.probe.peek.putR g).Matches L.probe.peek

variable {L U g} {d e : Paint K}

abbrev rise (g : H.Op H' ∅ 0) (s) (d) : Cloth H s d →ₗ[R] Cloth H' s d :=
  ((g.cut (Set.empty_subset s)).diag d).cycles 0

namespace Mirror

theorem gaze (h : L.Mirror U g) (s) (i : d + L.fee ≤ e) (j : d + U.fee ≤ e)
    (x : Cloth H s d) :
    U.gaze s j (rise g s d x) = L.gaze s i x := by
  have eq := Op.Matches.cut h (Set.empty_subset s)
  rw [Op.cut_putR] at eq
  have eq' := eq.map j i
  rw [Op.putR_map] at eq'
  exact Subtype.ext (congrArg (fun p => DC.Hom.f p x.val) eq')

theorem ink (h : L.Mirror U g) (hd : Plain d) (x : Cloth H ∅ d) :
    U.ink A S d ((g.diag d).cycles 0 x) = L.ink A S d x := by
  obtain ⟨a,i,j⟩ := ((L.ample hd).and (U.ample hd)).exists
  have eq := h.gaze ∅ i j x
  unfold rise Op.cut at eq
  rw [g.restrict_refl] at eq
  funext k
  rw [U.ink_spec A S j,L.ink_spec A S i,eq]

theorem le (h : L.Mirror U g) (d) : L.lath A S d ≤ U.lath A S d := by
  rintro v ⟨x,rfl⟩
  exact ⟨_, h.ink A S (plain_rect _) x⟩

end Mirror
end Lens

end Mirror

end OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry
