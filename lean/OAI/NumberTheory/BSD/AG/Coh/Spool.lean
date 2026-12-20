module

public import Mathlib.Topology.Continuous
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Group.Pi.Basic

/-!
# Raw-sections resolution: degreewise construction

We give a lightweight model of the Godement resolution of a sheaf, for use
in this project's concrete geometry. Work first with abelian groups on an
arbitrary topological space, using a presentation by stalks.

`Spool` has prescribed stalks and a predicate of regularity for tuples. The
term in degree zero consists of *all* tuples (so satisfies a very simple
binary open-cover exact sequence). The cokernel, as a new Spool, has as
stalks the tuples modulo local regularity. Iterate on this cokernel.

This file gives the construction through all degrees and its functoriality,
including across different spaces, at the level of tuples (`Raw`).
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.AG.Godement

universe u

open Filter Topology

variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

structure Spool (X : Type u) [TopologicalSpace X] where
  fiber : X → Type u
  [inst : ∀ x, AddCommGroup (fiber x)]
  reg (x : X) : AddSubgroup (∀ y, fiber y)
  congr {x s t} : (∀ᶠ y in 𝓝 x, s y = t y) → s ∈ reg x → t ∈ reg x
  spread {x s} : s ∈ reg x → ∀ᶠ y in 𝓝 x, s ∈ reg y
  germ {x s} : s ∈ reg x → s x = 0 → ∀ᶠ y in 𝓝 x, s y = 0
  realize {x} (a : fiber x) : ∃ s, s ∈ reg x ∧ s x = a


namespace Spool
attribute [instance] inst

abbrev Raw (M : Spool X) := ∀ x, M.fiber x

structure Hom (f : Y → X) (M : Spool X) (N : Spool Y) where
  cont : Continuous f
  fiber (y : Y) : M.fiber (f y) →+ N.fiber y
  good {y s} : s ∈ M.reg (f y) → (fun z => fiber z (s (f z))) ∈ N.reg y

namespace Hom
variable {M : Spool X} {N : Spool Y} {P : Spool Z} {f : Y → X} {g : Z → Y}

@[ext] theorem ext {a b : Hom f M N}
    (h : ∀ y t, a.fiber y t = b.fiber y t) : a = b := by
  cases a; cases b; congr; ext; apply h

def raw (a : Hom f M N) : M.Raw →+ N.Raw where
  toFun s y := a.fiber y (s (f y))
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

theorem ext_raw {a b : Hom f M N} (h : ∀ s, a.raw s = b.raw s) : a = b := by
  apply ext
  intro y t
  obtain ⟨s, _, rfl⟩ := M.realize t
  exact congrFun (h s) y

def ident (M : Spool X) : Hom id M M where
  cont := continuous_id
  fiber _ := AddMonoidHom.id _
  good h := h

def comp (b : Hom g N P) (a : Hom f M N) : Hom (f ∘ g) M P where
  cont := a.cont.comp b.cont
  fiber z := (b.fiber z).comp (a.fiber (g z))
  good h := b.good (a.good h)


instance : Add (Hom f M N) where
  add a b := ⟨a.cont, fun y => a.fiber y + b.fiber y,
    fun {y _} hs => (N.reg y).add_mem (a.good hs) (b.good hs)⟩

end Hom

variable (M : Spool X)

abbrev TailFiber (x : X) := M.Raw ⧸ M.reg x

def shift : M.Raw →+ ∀ x, M.TailFiber x where
  toFun s _ := QuotientAddGroup.mk' _ s
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

theorem shift_zero {s : M.Raw} {x : X} : M.shift s x = 0 ↔ s ∈ M.reg x :=
  QuotientAddGroup.eq_zero_iff s

theorem shift_surj (x : X) : Function.Surjective (fun s => M.shift s x) :=
  QuotientAddGroup.mk'_surjective _

def tail : Spool X where
  fiber := M.TailFiber
  reg x := AddSubgroup.ofSub {s | ∃ r, ∀ᶠ y in 𝓝 x, M.shift r y = s y}
    ⟨M.shift 0, 0, .of_forall fun _ => rfl⟩ (by
      rintro s ⟨r, hr⟩ t ⟨q, hq⟩
      refine ⟨r + -q, ?_⟩
      rw [map_add, map_neg]
      exact (hr.and hq).mono fun y h => congrArg₂ (fun a b => a + -b) h.1 h.2)
  congr h := fun ⟨r, hr⟩ => ⟨r, (hr.and h).mono fun _ hy => hy.1.trans hy.2⟩

  spread := fun ⟨r, hr⟩ => (eventually_eventually_nhds.mpr hr).mono fun _ h => ⟨r, h⟩
  germ := by
    rintro x s ⟨r, hr⟩ h
    have := M.spread (M.shift_zero.mp (hr.self_of_nhds.trans h))
    exact (hr.and this).mono fun _ hy => hy.1.symm.trans (M.shift_zero.mpr hy.2)
  realize := by
    intro x a
    obtain ⟨r, rfl⟩ := M.shift_surj x a
    exact ⟨M.shift r, ⟨r, .of_forall fun _ => rfl⟩, rfl⟩

def d : M.Raw →+ M.tail.Raw := M.shift

theorem d_reg (s : M.Raw) (x : X) : M.d s ∈ M.tail.reg x :=
  ⟨s, .of_forall fun _ => rfl⟩

theorem dd (s : M.Raw) : M.tail.d (M.d s) = 0 :=
  funext fun x => M.tail.shift_zero.mpr (M.d_reg s x)

namespace Hom
variable {M} {N : Spool Y} {P : Spool Z} {f : Y → X} {g : Z → Y}

def tailFiber (a : Hom f M N) (y : Y) : M.tail.fiber (f y) →+ N.tail.fiber y :=
  QuotientAddGroup.map _ _ a.raw (fun _ => a.good)

theorem tailFiber_d (a : Hom f M N) (s : M.Raw) (y : Y) :
    a.tailFiber y (M.d s (f y)) = N.d (a.raw s) y := rfl


def tail (a : Hom f M N) : Hom f M.tail N.tail where
  cont := a.cont
  fiber := a.tailFiber
  good := by
    rintro y s ⟨r, hr⟩
    refine ⟨a.raw r, ?_⟩
    exact ((a.cont.tendsto y).eventually hr).mono fun z hz =>
      (a.tailFiber_d r z).symm.trans (congrArg (a.tailFiber z) hz)

theorem tail_ident : (ident M).tail = ident M.tail := by
  apply ext; intro x t
  obtain ⟨s, rfl⟩ := M.shift_surj x t
  rfl

theorem tail_comp (b : Hom g N P) (a : Hom f M N) :
    (b.comp a).tail = b.tail.comp a.tail := by
  apply ext; intro z t
  obtain ⟨s, rfl⟩ := M.shift_surj (f (g z)) t
  rfl

theorem tail_add (a b : Hom f M N) : (a + b).tail = a.tail + b.tail := by
  apply ext; intro y t
  obtain ⟨s, rfl⟩ := M.shift_surj (f y) t
  exact congrFun (map_add N.d (a.raw s) (b.raw s)) y

end Hom

def shiftN : ℕ → Spool X
  | 0 => M
  | n+1 => (shiftN n).tail

namespace Hom
variable {M} {N : Spool Y} {P : Spool Z} {f : Y → X} {g : Z → Y}

def shiftN (a : Hom f M N) : (n : ℕ) → Hom f (M.shiftN n) (N.shiftN n)
  | 0 => a
  | n+1 => (shiftN a n).tail


theorem shiftN_ident (n : ℕ) : (ident M).shiftN n = ident (M.shiftN n) := by
  induction n with
  | zero => rfl
  | succ n ih => exact (congrArg tail ih).trans tail_ident

theorem shiftN_comp (b : Hom g N P) (a : Hom f M N) (n : ℕ) :
    (b.comp a).shiftN n = (b.shiftN n).comp (a.shiftN n) := by
  induction n with
  | zero => rfl
  | succ n ih => exact (congrArg tail ih).trans (tail_comp _ _)

theorem shiftN_add (a b : Hom f M N) (n : ℕ) :
    (a + b).shiftN n = a.shiftN n + b.shiftN n := by
  induction n with
  | zero => rfl
  | succ n ih => exact (congrArg tail ih).trans (tail_add _ _)

end Hom


/-! ## Exactness through raw sections -/

open Function

namespace Hom
variable {M} {N : Spool Y} {f : Y → X}

theorem raw_surj (a : Hom f M N) (hf : Injective f)
    (ha : ∀ y, Surjective (a.fiber y)) : Surjective a.raw := by
  intro t
  have lift (x : X) : ∃ s : M.Raw, ∀ y, f y = x → a.raw s y = t y := by
    by_cases h : x ∈ Set.range f
    · obtain ⟨y, rfl⟩ := h
      obtain ⟨v, hv⟩ := ha y (t y)
      obtain ⟨s, -, rfl⟩ := M.realize v
      exact ⟨s, fun y' h' => hf h' ▸ hv⟩
    · exact ⟨0, fun y hy => False.elim (h ⟨y,hy⟩)⟩
  choose s hs using lift
  exact ⟨fun x => s x x, funext fun y => hs _ y rfl⟩

theorem tail_surj (a : Hom f M N) (hf : Injective f)
    (ha : ∀ y, Surjective (a.fiber y)) (y : Y) : Surjective (a.tail.fiber y) := by
  intro t
  obtain ⟨s, rfl⟩ := N.shift_surj y t
  obtain ⟨s, rfl⟩ := a.raw_surj hf ha s
  exact ⟨_, a.tailFiber_d s y⟩


theorem tail_inj (a : Hom f M N) (hf : ∀ y, map f (𝓝 y) = 𝓝 (f y))
    (ha : ∀ y, Injective (a.fiber y)) (y : Y) : Injective (a.tail.fiber y) := by
  rw [injective_iff_map_eq_zero]
  intro t ht
  obtain ⟨s, rfl⟩ := M.shift_surj (f y) t
  have hs : a.raw s ∈ N.reg y := N.shift_zero.mp ht
  obtain ⟨r, hr, he⟩ := M.realize (s (f y))
  apply M.shift_zero.mpr
  refine M.congr ?_ hr
  rw [← hf, eventually_map]
  have := N.germ ((N.reg y).sub_mem (a.good hr) hs)
    (sub_eq_zero.mpr (congrArg (a.fiber y) he))
  exact this.mono fun z hz => ha z (sub_eq_zero.mp hz)

theorem shiftN_inj (a : Hom f M N) (hf : ∀ y, map f (𝓝 y) = 𝓝 (f y))
    (ha : ∀ y, Injective (a.fiber y)) (n : ℕ) :
    ∀ y, Injective ((a.shiftN n).fiber y) := by
  induction n with
  | zero => exact ha
  | succ n ih => exact (a.shiftN n).tail_inj hf ih

theorem shiftN_surj (a : Hom f M N) (hf : Injective f)
    (ha : ∀ y, Surjective (a.fiber y)) (n : ℕ) :
    ∀ y, Surjective ((a.shiftN n).fiber y) := by
  induction n with
  | zero => exact ha
  | succ n ih => exact (a.shiftN n).tail_surj hf ih


variable {B P : Spool X} (a : Hom id M B) (b : Hom id B P)

theorem raw_inj (ha : ∀ x, Injective (a.fiber x)) : Injective a.raw :=
  fun _ _ h => funext fun x => ha x (congrFun h x)

theorem raw_exact (h : ∀ x, Exact (a.fiber x) (b.fiber x)) : Exact a.raw b.raw := by
  intro s
  constructor
  · intro hs
    have (x : X) : ∃ v, a.fiber x v = s x := (h x _).mp (congrFun hs x)
    choose v hv using this
    exact ⟨v, funext hv⟩
  · rintro ⟨r, rfl⟩
    exact funext fun x => (h x _).mpr ⟨r x, rfl⟩

theorem tail_exact (h : ∀ x, Exact (a.fiber x) (b.fiber x)) (x : X) :
    Exact (a.tail.fiber x) (b.tail.fiber x) := by
  intro t
  constructor
  · intro ht
    obtain ⟨s, rfl⟩ := B.shift_surj x t
    have hs : b.raw s ∈ P.reg x := P.shift_zero.mp ht
    obtain ⟨r, hr, he⟩ := B.realize (s x)
    have hz := P.germ ((P.reg x).sub_mem hs (b.good hr))
      (sub_eq_zero.mpr (congrArg (b.fiber x) he.symm))

    have (y : X) : ∃ v, b.fiber y (s y - r y) = 0 → a.fiber y v = s y - r y := by
      by_cases h' : b.fiber y (s y - r y) = 0
      · obtain ⟨v,hv⟩ := (h y _).mp h'
        exact ⟨v, fun _ => hv⟩
      · exact ⟨0, fun h'' => (h' h'').elim⟩
    choose v hv using this
    refine ⟨M.shift v x, Eq.symm ?_⟩
    change B.shift s x = B.shift (a.raw v) x
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    refine B.congr (hz.mono fun y hy => ?_) hr
    have hval := hv y ((map_sub (b.fiber y) _ _).trans hy)
    exact (sub_eq_iff_eq_add.mpr (by rw [add_comm]; exact (sub_eq_iff_eq_add.mp hval.symm))).symm
  · rintro ⟨u,rfl⟩
    obtain ⟨s, rfl⟩ := M.shift_surj x u
    change P.shift (b.raw (a.raw s)) x = 0
    rw [(a.raw_exact b h _).mpr ⟨s,rfl⟩, map_zero]
    rfl

theorem shiftN_exact (h : ∀ x, Exact (a.fiber x) (b.fiber x)) (n : ℕ) :
    ∀ x, Exact ((a.shiftN n).fiber x) ((b.shiftN n).fiber x) := by
  induction n with
  | zero => exact h
  | succ n ih => exact (a.shiftN n).tail_exact (b.shiftN n) ih

end Hom
end Spool
end OAI.NumberTheory.BSD.AG.Godement
