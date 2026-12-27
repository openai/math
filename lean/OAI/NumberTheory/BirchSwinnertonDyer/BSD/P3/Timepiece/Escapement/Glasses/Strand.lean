module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Rim
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Belfry.Read

/-!
# A leaf of the polarized diagram
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Timepiece.Escapement.Glasses

/-! ## Line configurations and rules -/

section

open P2 SharedCat

open scoped Cut
open Filter

variable {p : Nat.Primes}

/-- Twist contribution on one leaf (pole, and seam directed to the root). -/
abbrev Glint (p : Nat.Primes) := RefinedPole p × Seam

def width (g : Glint p) : ℝ := mass g.1 + mass g.2

abbrev Loose (p : Nat.Primes) := { g : Glint p // 0 ≤ width g }

abbrev Pin (p : Nat.Primes) := Cut (RefinedPole p)

/-- A live configuration also specifies a pin. -/
structure Live (p : Nat.Primes) where
  g : Glint p
  pin : Pin p

namespace Live

def High (x : Live p) : Prop := mass x.pin.val ≤ width x.g

def low (x : Live p) : Glint p := (x.g.1 - x.pin.val, x.g.2)

structure Sub (x y : Live p) : Prop where
  up : x.g ≤ y.g
  lo : x.low ≤ y.low

instance : Preorder (Live p) where
  le := Sub
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ f g := ⟨f.up.trans g.up, f.lo.trans g.lo⟩

theorem mono (d : Pin p) : Monotone (fun g ↦ mk g d) :=
  fun _ _ h => ⟨h, sub_le_sub_right h.1 _, h.2⟩

variable {x y : Live p}

def openAt (h : x.High) : Loose p :=
  ⟨x.g, le_trans (map_nonneg _ x.pin.property) h⟩

def tailAt (h : x.High) : Loose p :=
  ⟨x.low, by simp [width, low]; linarith only [show _ ≤ mass x.g.1 + mass x.g.2 from h]⟩

theorem tail_le (h : x.High) : tailAt h ≤ openAt h :=
  ⟨sub_le_self _ x.pin.property, le_rfl⟩

def shift (x : Live p) (d : Pin p) : Live p :=
  { x with g := (x.g.1 + d.val, x.g.2) }

theorem le_shift (x : Live p) (d : Pin p) : x ≤ x.shift d :=
  mono _ ⟨le_add_of_nonneg_right d.property, le_rfl⟩

theorem shift_mono (h : x ≤ y) (d : Pin p) : x.shift d ≤ y.shift d := by
  have low_shift (z : Live p) : (z.shift d).low = (z.low.1 + d.val, z.low.2) := by
    exact Prod.ext (add_sub_right_comm ..) rfl
  refine ⟨⟨add_le_add_left h.up.1 _, h.up.2⟩, ?_⟩
  rw [low_shift, low_shift]
  exact ⟨add_le_add_left h.lo.1 _, h.lo.2⟩

theorem shift_comm (x : Live p) (d e : Pin p) :
    (x.shift d).shift e = (x.shift e).shift d :=
  congrArg (fun r => mk (r, _) _) (add_right_comm ..)

theorem shift_high {d : Pin p} :
    (x.shift d).High ↔ mass x.pin.val - width x.g ≤ mass d.val := by
  simp [High, width, shift]
  constructor <;> intro h <;> linarith only [h]

end Live

/-- Index category. A loose configuration or live window.
The width of the *twist* is required nonnegative only for the former. -/
inductive Strand (p : Nat.Primes)
  | loose (s : Loose p)
  | live (x : Live p)

namespace Strand

instance : Preorder (Strand p) where
  le
    | .loose s, .loose t => s ≤ t
    | .loose s, .live y => s.val ≤ y.g
    | .live x, .live y => x ≤ y
    | .live _, .loose _ => False
  le_refl := by rintro (_ | _) <;> exact le_rfl
  le_trans := by
    rintro (s | x) (t | y) (u | z) h k
    · exact le_trans h k
    · exact le_trans (α := Glint p) h k
    · exact k.elim
    · exact le_trans h k.up
    · exact h.elim
    · exact h.elim
    · exact k.elim
    · exact le_trans h k

variable {s t : Loose p} {x y : Live p}

theorem l (h : s ≤ t) : loose s ≤ loose t := h
theorem j (h : x ≤ y) : live x ≤ live y := h

theorem wake (h : x.High) : loose (Live.openAt h) ≤ live x :=
  le_rfl (α := Glint p)

theorem pin (s : Loose p) (d : Pin p) : loose s ≤ live ⟨s.val, d⟩ :=
  le_rfl (α := Glint p)

end Strand

open Strand

variable {C : Type*} [Category* C] (F : Strand p ⥤ C)

/-- Uniform notation for all restrictions. -/
abbrev thread {s t : Strand p} (h : s ≤ t) := F.map (homOfLE h)

@[simp]
theorem thread_refl (s : Strand p) : thread F (le_refl s) = 𝟙 _ := F.map_id _

@[reassoc]
theorem thread_comp {s t u : Strand p} (h : s ≤ t) (k : t ≤ u) :
    thread F h ≫ thread F k = thread F (h.trans k) :=
  (F.map_comp _ _).symm

@[reassoc] theorem thread_nat {F G : Strand p ⥤ C} (φ : F ⟶ G)
    {s t} (h : s ≤ t) : thread F h ≫ φ.app t = φ.app s ≫ thread G h :=
  φ.naturality _

/-- Elementary line rules: interpolation by a pin of critical width,
isolation when the leaf gate is away from the root place,
and dry shift with the seam unchanged. -/
structure Light : Prop where
  focus (s : Loose p) (d : Pin p) (h : width s.val = mass d.val) :
    IsIso (thread F (pin s d))
  isolate (v : Place ℚ) (b : Cut ℝ) (hv : v ≠ .finite p)
      {g g' : Glint p} (h : g ≤ g')
      (hp : Belfry.Bright v (g'.1 - g.1)) :
    IsIso (thread F (j (Live.mono (RefinesPole.pinCut (RefinedPole p) v b) h)))
  dry (x : Live p) (d : Pin p) (h : apart d.val x.pin.val) :
    IsIso (thread F (j (x.le_shift d)))

/-- Additional rule for constructing extensions: sections high enough
to accommodate a pin evaluate onto it with the usual tail as kernel. -/
structure HighRule [HasZeroMorphisms C] : Prop where
  epi {x : Live p} (h : x.High) : Epi (thread F (wake h))
  exact {x : Live p} (h : x.High) :
    ExactPair (thread F (l (Live.tail_le h))) (thread F (wake h))

end

/-! ## Dry shifts -/

section

open P2 SharedCat Strand Filter
open scoped Cut

variable {p : Nat.Primes}

scoped instance : Infinite (Place ℚ) :=
  Infinite.of_injective (fun q : Nat.Primes => (Place.finite (ratPlace q)))
    (fun _ _ h => Place.finite.inj h)

/-- Any mass apart from two pins. -/
theorem exists_far_pin (a b : Pin p) {c : ℝ} (hc : 0 ≤ c) :
    ∃ d : Pin p, mass d.val = c ∧ apart d.val a.val ∧ apart d.val b.val := by
  obtain ⟨v, h, k⟩ := ((RefinesPole.eventually_apart a.val).and
    (RefinesPole.eventually_apart b.val)).exists
  exact ⟨RefinesPole.pinCut (RefinedPole p) v ⟨c, hc⟩,
    RefinesPole.mass_pinCut .., Apart.symm (h c), Apart.symm (k c)⟩

end

/-! ## Continuing from loose values to all live windows -/

section

open P2 SharedCat Strand Filter Category
open scoped Cut

variable {p : Nat.Primes} {C : Type*} [Category* C]
variable {F G : Strand p ⥤ C}

/-- An intertwiner of the loose parts. -/
structure Filament (F G : Strand p ⥤ C) where
  app : ∀ s, F.obj (loose s) ⟶ G.obj (loose s)
  nat {s t} (h : s ≤ t) : thread F (l h) ≫ app t = app s ≫ thread G (l h)

attribute [reassoc] Filament.nat

namespace Live

/-- Opportunity to move dry to high. -/
structure Clearing (x : Live p) (d : Pin p) : Prop where
  dry : apart d.val x.pin.val
  high : (x.shift d).High

theorem pair_clearing (x y : Live p) :
    ∃ d, x.Clearing d ∧ y.Clearing d := by
  let w (z : Live p) := mass z.pin.val - width z.g
  obtain ⟨d, m, a, b⟩ := exists_far_pin x.pin y.pin (le_max_right (max (w x) (w y)) 0)
  exact ⟨d, ⟨a, shift_high.mpr (m.symm ▸ le_max_of_le_left (le_max_left ..))⟩,
    b, shift_high.mpr (m.symm ▸ le_max_of_le_left (le_max_right ..))⟩

theorem High.shift {x : Live p} (h : x.High) (d : Pin p) : (x.shift d).High :=
  shift_high.mpr ((sub_nonpos.mpr h).trans (map_nonneg _ d.property))

end Live
open Live

namespace Filament

variable (φ : Filament F G)

/-- Extension at high windows only. -/
structure Span where
  app (x : Live p) (h : x.High) : F.obj (live x) ⟶ G.obj (live x)
  compat {x} (h : x.High) :
    thread F (wake h) ≫ app x h = φ.app (openAt h) ≫ thread G (wake h)

attribute [reassoc] Span.compat

theorem span [Abelian C] (a : HighRule F) (b : HighRule G) : Nonempty (Span φ) := by
  have build (x : Live p) (h : x.High) :
      ∃ f, thread F (wake h) ≫ f = φ.app (openAt h) ≫ thread G (wake h) := by
    obtain ⟨z, e⟩ := a.exact h
    have := a.epi h
    exact ⟨_, e.g_desc _ (by
      change thread F (l (tail_le h)) ≫ _ = _
      obtain ⟨w, -⟩ := b.exact h
      rw [φ.nat_assoc (tail_le h), w, comp_zero])⟩
  choose app fac using build
  exact ⟨⟨app, fun h => fac _ h⟩⟩

variable {φ} (S : Span φ)

theorem Span.meets {s x} (h : loose s ≤ live x) (k : x.High) :
    thread F h ≫ S.app x k = φ.app s ≫ thread G h := by
  rw [← thread_comp F (l (show s ≤ openAt k from h)) (wake k), assoc, S.compat,
    φ.nat_assoc (show s ≤ openAt k from h), thread_comp]

variable [HasZeroMorphisms C] (a : HighRule F)
include a

@[reassoc]
theorem Span.nat {x y} (h : x ≤ y) (u : x.High) (v : y.High) :
    thread F (j h) ≫ S.app y v = S.app x u ≫ thread G (j h) := by
  have := a.epi u
  rw [← cancel_epi (thread F (wake u)), thread_comp_assoc, S.meets, S.compat_assoc,
    thread_comp]

/-- Criterion for extending a live value x: compatible at all arrows to high. -/
def Span.Covers (x : Live p) (f : F.obj (live x) ⟶ G.obj (live x)) : Prop :=
  ∀ ⦃y⦄ (h : x ≤ y) (u : y.High),
    thread F (j h) ≫ S.app y u = f ≫ thread G (j h)

namespace Span

variable (b : Light G)
include b

private theorem via_joint {x t y : Live p} (k : x ≤ t) (h : x ≤ y) (ht : t.High) (u : y.High)
    {f} (e : thread F (j k) ≫ S.app t ht = f ≫ thread G (j k))
    (d : Pin p) (dry : apart d.val y.pin.val) (joint : t ≤ y.shift d) :
    thread F (j h) ≫ S.app y u = f ≫ thread G (j h) := by
  have := b.dry y d dry
  rw [← cancel_mono (thread G (j (y.le_shift d))), assoc, assoc,
    ← S.nat a (y.le_shift d) u (u.shift d), thread_comp_assoc,
    ← thread_comp F (j k) (j joint), assoc, S.nat a joint ht, ← assoc, e,
    assoc, thread_comp, thread_comp]

private theorem via_one {x : Live p} {d : Pin p} (k : x.Clearing d)
    {f} (e : thread F (j (x.le_shift d)) ≫ S.app _ k.high = f ≫ thread G (j (x.le_shift d))) :
    S.Covers x f := by
  intro y h u
  obtain ⟨c, l, r⟩ := pair_clearing x y
  exact S.via_joint a b (x.le_shift c) h l.high u
    (S.via_joint a b (x.le_shift d) (x.le_shift c) k.high l.high e d k.dry
      ((le_shift _ c).trans_eq (shift_comm ..))) c r.dry (shift_mono h c)

theorem build (x : Live p) : ∃ f, S.Covers x f := by
  obtain ⟨d, k, -⟩ := pair_clearing x x
  have := b.dry x d k.dry
  exact ⟨(_ ≫ _) ≫ inv (thread G (j (x.le_shift d))), S.via_one a b k
    ((assoc ..).trans (by rw [IsIso.inv_hom_id, comp_id])).symm⟩

include S in
theorem extend : ∃ η : F ⟶ G, ∀ s, η.app (loose s) = φ.app s := by
  choose act cover using S.build a b
  let β (r : Strand p) : F.obj r ⟶ G.obj r :=
    match r with
    | loose s => φ.app s
    | live x => act x
  have toHigh {r y} (h : r ≤ live y) (u : y.High) :
      thread F h ≫ S.app y u = β r ≫ thread G h := by
    cases r with
    | loose s => exact S.meets h u
    | live x => exact cover x h u
  have nat {r t} (h : r ≤ t) : thread F h ≫ β t = β r ≫ thread G h := by
    cases t with
    | loose s =>
      cases r with
      | loose _ => exact φ.nat h
      | live _ => exact h.elim
    | live x =>
      obtain ⟨d, k, -⟩ := pair_clearing x x
      have := b.dry x d k.dry
      rw [← cancel_mono (thread G (j (x.le_shift d))), assoc,
        ← toHigh (j (x.le_shift d)) k.high, thread_comp_assoc, toHigh, assoc, thread_comp]
  exact ⟨⟨β, fun _ _ f => nat f.le⟩, fun _ => rfl⟩

end Span

end Filament

/-- Extend any loose intertwiner uniquely (existence here). -/
theorem Filament.extend [Abelian C] (a : HighRule F) (b : HighRule G) (c : Light G)
    (φ : Filament F G) : ∃ η : F ⟶ G, ∀ s, η.app (loose s) = φ.app s :=
  (φ.span a b).elim (fun S => S.extend a c)

theorem strand_ext [HasZeroMorphisms C] (a : HighRule F) (b : Light G)
    {η κ : F ⟶ G} (h : ∀ s, η.app (loose s) = κ.app (loose s)) : η = κ := by
  have e {x : Live p} (u : x.High) : η.app (live x) = κ.app (live x) := by
    have := a.epi u
    rw [← cancel_epi (thread F (wake u)), thread_nat, thread_nat, h]
  ext r
  cases r with
  | loose _ => exact h _
  | live x =>
    obtain ⟨d, k, -⟩ := pair_clearing x x
    have := b.dry x d k.dry
    rw [← cancel_mono (thread G (j (x.le_shift d))), ← thread_nat, ← thread_nat, e k.high]

end

end BSD.P3.Timepiece.Escapement.Glasses

end OAI.NumberTheory.BirchSwinnertonDyer
