module

public import OAI.NumberTheory.BSD.AG.Coh.Spool
public import OAI.NumberTheory.BSD.AG.Coh.LES

/-!
# Cohomology by the raw-sections resolution

This file instantiates our elementary cochain API for the resolution, and
sets up the short exact sequences that will give long exact sequences for
coefficients as well as Mayer–Vietoris.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.AG.Godement.Spool

open Function Filter Topology

universe u
variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable (M : Spool X)

/-- Everywhere regular sections (as a subgroup). -/
def sections : AddSubgroup M.Raw where
  carrier := {s | ∀ x, s ∈ M.reg x}
  add_mem' hs ht x := (M.reg x).add_mem (hs x) (ht x)
  zero_mem' x := (M.reg x).zero_mem
  neg_mem' hs x := (M.reg x).neg_mem (hs x)

/-- Raw tuples give regular sections after shifting. -/
def diff : M.Raw →+ M.tail.sections := M.d.codRestrict _ M.d_reg

theorem diff_zero (s : M.Raw) : M.d s = 0 ↔ s ∈ M.sections :=
  funext_iff.trans (forall_congr' fun _ => M.shift_zero)

/-- Cohomology, definitionally sections at degree zero. -/
def Coh : ℕ → Type u
  | 0 => M.sections
  | n+1 => (M.shiftN n).tail.sections ⧸ (M.shiftN n).diff.range

instance instCoh : ∀ n, AddCommGroup (M.Coh n)
  | 0 => inferInstanceAs (AddCommGroup M.sections)
  | n+1 => inferInstanceAs
      (AddCommGroup ((M.shiftN n).tail.sections ⧸ (M.shiftN n).diff.range))


def cl : ∀ n, (M.shiftN n).sections →+ M.Coh n
  | 0 => AddMonoidHom.id _
  | n+1 => QuotientAddGroup.mk' (M.shiftN n).diff.range

def resolution : CX where
  C n := (M.shiftN n).Raw
  d {n} := (M.shiftN n).d
  H := M.Coh
  Rep {n} s a := ∃ hs, M.cl n ⟨s,hs⟩ = a
  cycles {n} s := ((M.shiftN n).diff_zero s).trans
    ⟨fun hs => ⟨_,hs,rfl⟩, fun ⟨_,hs,_⟩ => hs⟩
  lifts {n} a := by
    have : Surjective (M.cl n) := by
      cases n
      · exact fun x => ⟨x,rfl⟩
      · rename_i n
        exact QuotientAddGroup.mk'_surjective (M.shiftN n).diff.range
    obtain ⟨⟨x,hx⟩, rfl⟩ := this a
    exact ⟨x,hx,rfl⟩
  add := by
    rintro n x y _ _ ⟨hx,rfl⟩ ⟨hy,rfl⟩
    exact ⟨_, map_add (M.cl n) ⟨x,hx⟩ ⟨y,hy⟩⟩
  neg := by
    rintro n x _ ⟨hx,rfl⟩
    exact ⟨_, map_neg (M.cl n) ⟨x,hx⟩⟩
  uniq := fun ⟨_,ha⟩ ⟨_,hb⟩ => ha.symm.trans hb
  boundary_zero := fun ⟨_,h⟩ => congrArg (fun a : M.sections => (a : M.Raw)) h
  boundary := by
    intro n y
    constructor
    · rintro ⟨hy,h⟩
      have : (⟨y,hy⟩ : (M.shiftN n).tail.sections) ∈ (M.shiftN n).diff.range :=
        (QuotientAddGroup.eq_zero_iff _).mp h
      obtain ⟨x,hx⟩ := this
      exact ⟨x,congrArg Subtype.val hx⟩
    · rintro ⟨x,rfl⟩
      exact ⟨_,(QuotientAddGroup.eq_zero_iff (N := (M.shiftN n).diff.range)
        ((M.shiftN n).diff x)).mpr ⟨x,rfl⟩⟩

theorem rep0 (s : M.Raw) (a : M.sections) :
    M.resolution.Rep (n := 0) s a ↔ s = a.val :=
  ⟨fun ⟨_,h⟩ => congrArg (fun a : M.sections => a.val) h,
   fun h => h.symm ▸ show M.resolution.Rep (n := 0) a.val a from ⟨a.prop,rfl⟩⟩

namespace Hom
variable {M} {N : Spool Y} {P : Spool Z} {f : Y → X} {g : Z → Y}

def chain (a : Hom f M N) : CX.Map M.resolution N.resolution where
  c {n} := (a.shiftN n).raw
  comm _ := rfl

theorem chain_ident (n : ℕ) (x : M.resolution.C n) :
    (ident M).chain.c x = x := by
  change ((ident M).shiftN n).raw x = x
  rw [shiftN_ident]; rfl

theorem chain_comp (b : Hom g N P) (a : Hom f M N) {n} (x : M.resolution.C n) :
    b.chain.c (a.chain.c x) = (b.comp a).chain.c x := by
  change _ = ((b.comp a).shiftN n).raw x
  rw [shiftN_comp]; rfl

theorem chain_add (a b : Hom f M N) {n} (x : M.resolution.C n) :
    a.chain.c x + b.chain.c x = (a + b).chain.c x := by
  change _ = ((a + b).shiftN n).raw x
  rw [shiftN_add]; rfl


theorem h_zero (a : Hom f M N) (x : M.sections) :
    a.chain.h (n := 0) x = (⟨a.raw x.val, fun _ => a.good (x.prop _)⟩ : N.sections) :=
  N.resolution.uniq (a.chain.rep ((M.rep0 x.val x).mpr rfl)) ((N.rep0 _ _).mpr rfl)

theorem h_ident {n} (x : M.resolution.H n) : (ident M).chain.h x = x := by
  obtain ⟨s,h⟩ := M.resolution.lifts x
  apply M.resolution.uniq ((ident M).chain.rep h)
  rw [chain_ident]; exact h

theorem h_comp (b : Hom g N P) (a : Hom f M N) {n} (x : M.resolution.H n) :
    b.chain.h (a.chain.h x) = (b.comp a).chain.h x :=
  a.chain.h_comp b.chain _ (chain_comp b a) _

theorem h_add (a b : Hom f M N) {n} (x : M.resolution.H n) :
    a.chain.h x + b.chain.h x = (a + b).chain.h x := by
  obtain ⟨s,h⟩ := M.resolution.lifts x
  apply N.resolution.uniq (N.resolution.add (a.chain.rep h) (b.chain.rep h))
  rw [chain_add]
  exact (a+b).chain.rep h


theorem exact {B D : Spool X}
    (a : Hom id M B) (b : Hom id B D)
    (hi : ∀ x, Injective (a.fiber x))
    (he : ∀ x, Exact (a.fiber x) (b.fiber x))
    (hs : ∀ x, Surjective (b.fiber x)) : CX.SE a.chain b.chain where
  inj {n} := (a.shiftN n).raw_inj (a.shiftN_inj (fun _ => Filter.map_id) hi n)
  exact {n} := (a.shiftN n).raw_exact (b.shiftN n) (a.shiftN_exact b he n)
  surj {n} := (b.shiftN n).raw_surj injective_id (b.shiftN_surj injective_id hs n)

end Hom


/-- Positive-degree classes vanish locally, expressed as vanishing under
all pullbacks with sufficiently small image. -/
theorem locally_zero {n} (a : M.resolution.H (n+1)) (x : X) :
    ∃ U ∈ 𝓝 x, ∀ {Y : Type u} [TopologicalSpace Y] {N : Spool Y}
      {f : Y → X} (m : Hom f M N),
      (∀ y, f y ∈ U) → m.chain.h a = 0 := by
  obtain ⟨s,hs⟩ := M.resolution.lifts a
  obtain ⟨t,ht⟩ : ∃ t : M.resolution.C n, ∀ᶠ z in 𝓝 x, M.resolution.d t z = s z :=
    ((M.shiftN (n+1)).diff_zero s).mp (M.resolution.closed hs) x
  refine ⟨_,ht, ?_⟩
  intro Y _ N f m h
  apply N.resolution.uniq (m.chain.rep hs)
  refine N.resolution.boundary.mpr ⟨m.chain.c t, ?_⟩
  rw [m.chain.comm]
  exact funext fun y => congrArg ((m.shiftN (n+1)).fiber y) (h y)


section Cover

variable {M} {N : Spool Y} {P : Spool Z}
variable {W : Type u} [TopologicalSpace W] {Q : Spool W}
variable {f : Y → X} {g : Z → X} {i : W → Y} {j : W → Z}
variable (a : Hom f M N) (b : Hom g M P)
variable (c : Hom i N Q) (d : Hom j P Q)

private theorem raw_glue (hf : Injective f) (hg : Injective g)
    (ha : ∀ y, Surjective (a.fiber y))
    (hb : ∀ z, Surjective (b.fiber z))
    (hd : ∀ w, Injective (d.fiber w))
    (hinter : ∀ y z, f y = g z → ∃ w, j w = z)
    (hcomm : ∀ x, c.raw (a.raw x) = d.raw (b.raw x))
    (u : N.Raw) (v : P.Raw) (huv : c.raw u = d.raw v) :
    ∃ r, a.raw r = u ∧ b.raw r = v := by
  classical
  obtain ⟨s, rfl⟩ := a.raw_surj hf ha u
  obtain ⟨t, rfl⟩ := b.raw_surj hg hb v
  let r : M.Raw := fun x => if x ∈ Set.range f then s x else t x
  have hr : a.raw r = a.raw s :=
    funext fun y => congrArg (a.fiber y) (ite_eq_left ⟨y,rfl⟩)
  refine ⟨r, hr, ?_⟩
  have : d.raw (b.raw r) = d.raw (b.raw t) := by rw [← hcomm, hr, huv]

  funext z
  by_cases hz : g z ∈ Set.range f
  · obtain ⟨y,hy⟩ := hz
    obtain ⟨w,rfl⟩ := hinter y z hy
    exact hd w (congrFun this w)
  · exact congrArg (b.fiber z) (ite_eq_right hz)

/-- Exactness through a square of open restrictions covering the base;
the hypotheses are mildly asymmetric to reduce the input API. -/
theorem cover_exact
    (hf : Injective f) (hg : Injective g) (hi : Injective i)
    (nf : ∀ y, map f (𝓝 y) = 𝓝 (f y))
    (ng : ∀ z, map g (𝓝 z) = 𝓝 (g z))
    (nj : ∀ w, map j (𝓝 w) = 𝓝 (j w))
    (ha : ∀ y, Bijective (a.fiber y))
    (hb : ∀ z, Bijective (b.fiber z))
    (hc : ∀ w, Surjective (c.fiber w))
    (hd : ∀ w, Injective (d.fiber w))
    (hcover : ∀ x, x ∈ Set.range f ∨ x ∈ Set.range g)
    (hinter : ∀ y z, f y = g z → ∃ w, j w = z)
    (comm : ∀ {n} (x : M.resolution.C n),
      c.chain.c (a.chain.c x) = d.chain.c (b.chain.c x)) :
    CX.SE (a.chain.pair b.chain) (c.chain.diff d.chain) where
  inj {n} s t h := by
    funext x
    rcases hcover x with ⟨y,rfl⟩|⟨z,rfl⟩
    · exact a.shiftN_inj nf (fun y => (ha y).1) n y (congrFun (congrArg Prod.fst h) y)
    · exact b.shiftN_inj ng (fun z => (hb z).1) n z (congrFun (congrArg Prod.snd h) z)
  exact {n} := by
    rintro ⟨u,v⟩
    constructor
    · intro h
      change c.chain.c u - d.chain.c v = 0 at h
      obtain ⟨r,hr,hr'⟩ := raw_glue (a.shiftN n) (b.shiftN n) (c.shiftN n) (d.shiftN n)
        hf hg (a.shiftN_surj hf (fun y => (ha y).2) n)
        (b.shiftN_surj hg (fun z => (hb z).2) n)
        (d.shiftN_inj nj hd n) hinter comm u v (sub_eq_zero.mp h)
      exact ⟨r,Prod.ext hr hr'⟩
    · rintro ⟨r,h⟩
      rw [← h]
      exact sub_eq_zero.mpr (comm r)
  surj {n} t := by
    obtain ⟨s,rfl⟩ := (c.shiftN n).raw_surj hi (c.shiftN_surj hi hc n) t
    refine ⟨(s,0), ?_⟩
    change c.chain.c s - d.chain.c 0 = c.chain.c s
    rw [map_zero, sub_zero]

end Cover


theorem Hom.chain_congr {M : Spool X} {N : Spool Y} {f g : Y → X}
    (a : Hom f M N) (b : Hom g M N)
    (hf : f = g) (he : ∀ x, a.raw x = b.raw x) {n} (x : M.resolution.C n) :
    a.chain.c x = b.chain.c x := by
  subst g
  cases Hom.ext_raw he
  rfl

end OAI.NumberTheory.BSD.AG.Godement.Spool
