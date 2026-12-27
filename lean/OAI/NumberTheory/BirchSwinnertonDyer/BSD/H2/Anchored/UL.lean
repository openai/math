module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Spin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.HUL

/-!
# Labeling ultralimits

Fixed places, labels; varying rigs. We require the anchor sequences at
the generic site to be tight. References and costs pass as in [HUL](../HUL.lean).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
open CAT
open P2.Count (Scale)
open CategoryTheory MonoidalCategory
open Raw _root_.Filter Filter Topology

namespace Anchored

variable {P : Places} {σ : Scale} {I : Type} [Nonempty I] {G : I → Rig}
  (l : Ultrafilter I) (B : ∀ i, Anchored P (G i) σ)

abbrev array : Assigned P (piRig G) σ where
  toHSystem := HSystem.ul l (fun i => (B i).toHSystem)
  F := piLabel (fun i => (B i).F) (fun i => (B i).count)
  count A := (B _).count A

variable {A C D : Label σ}

abbrev Row (j : Option P) (A : Label σ) := ∀ i, (B i).st j A

/-- Uniform version of `Raw.Sits` at an arbitrary site. -/
def Slot : {j : Option P} → (array l B).st j A → Row B j A → Prop
  | none => Sits
  | some _ => Sits

/-- Tightness test for a generic row (also require boundedness). -/
def Fits (x : Row B none A) : Prop :=
  Near 0 (piMk l (fun i => (B i).gen) (A := (array l B).F.obj A) x)

/-- Pack a row (junk if unbounded or not tight when required). -/
def load : {j : Option P} → Row B j A → (array l B).st j A
  | none => pack (A := (array l B).F.obj A)
      ((piAmbient l (fun i => (B i).gen)).tightRegion)
  | some v => pack (A := (array l B).F.obj A)
      ((piAmbient l (fun i => (B i).loc v)).univRegion)


def sample : {j : Option P} → (array l B).st j A → Row B j A
  | none => piRow
  | some _ => piRow

def Tuned : Prop :=
  ∀ A t, Fits l B (fun i => (B i).c none t A)

variable {j : Option P} {v : P}

theorem slot_sample (a : (array l B).st j A) : Slot l B a (sample l B a) := by
  cases j <;> exact sits a

theorem slot_zero : Slot l B (0 : (array l B).st j A) (fun _ => 0) := by
  cases j <;> exact sits_zero

theorem slot_none {x : Row B none A} (hx : UL.Bd l 0 x) (hf : Fits l B x) :
    Slot l B (load l B x) x :=
  sits_pack hx hf

theorem slot_some {x : Row B (some v) A} (hx : UL.Bd l 0 x) :
    Slot l B (load l B x) x :=
  sits_pack hx trivial


namespace Slot
variable {l B}

theorem gen {a : (array l B).st none A} {x} (h : Slot l B a x) : Sits a x := h

theorem loc {a : (array l B).st (some v) A} {x} (h : Slot l B a x) : Sits a x := h

theorem fits {a : (array l B).st none A} {x} (h : Slot l B a x) : Fits l B x :=
  h.gen.mem

section
variable {a a' : (array l B).st j A} {b : (array l B).st j C}
  {x x' : Row B j A} {y : Row B j C}
  (h : Slot l B a x)
include h

theorem bd : UL.Bd l 0 x := by
  cases j
  · exact h.gen.bd
  · exact h.loc.bd

theorem load_eq : load l B x = a := by
  cases j
  · exact h.gen.pack_eq
  · exact h.loc.pack_eq

theorem dist_lim (k : Slot l B a' x') :
    Tendsto (fun i => dist (x i) (x' i)) l (𝓝 (dist a a')) := by
  cases j
  · exact h.gen.dist_lim k.gen
  · exact h.loc.dist_lim k.loc

theorem norm_lim : Tendsto (fun i => dist 0 (x i)) l (𝓝 (dist 0 a)) :=
  (slot_zero l B).dist_lim h

theorem iff : Slot l B a x' ↔ Tendsto (fun i => dist (x' i) (x i)) l (𝓝 0) := by
  cases j
  · exact h.gen.iff
  · exact h.loc.iff

theorem congr (e : ∀ᶠ i in (l : Filter I), x i = x' i) : Slot l B a x' := by
  cases j
  · exact h.gen.congr e
  · exact h.loc.congr e


theorem unique (k : Slot l B a' x) : a = a' := h.load_eq.symm.trans k.load_eq

theorem eq (k : Slot l B a' x') (e : ∀ᶠ i in (l : Filter I), x i = x' i) :
    a = a' := (h.congr e).unique k

theorem eq_iff (k : Slot l B a' x') :
    a = a' ↔ Tendsto (fun i => dist (x i) (x' i)) l (𝓝 0) := by
  cases j
  · exact h.gen.eq_iff k.gen
  · exact h.loc.eq_iff k.loc

theorem centered (hc : ∀ᶠ i in (l : Filter I), Centered (x i)) :
    Centered a := by
  cases j
  · exact h.gen.centered hc
  · exact h.loc.centered hc

theorem mix (k : Slot l B a' x') (t : ℝ) :
    Slot l B (mix t a a') (fun i => mix t (x i) (x' i)) := by
  cases j
  · exact h.gen.mix k.gen t
  · exact h.loc.mix k.loc t

theorem act (e : A ≅ C) :
    Slot l B ((array l B).act e a) (fun i => (B i).act e (x i)) := by
  cases j
  · exact h.gen.act ((array l B).F.mapIso e)
  · exact h.loc.act ((array l B).F.mapIso e)

open Functor.Monoidal in
theorem ten (k : Slot l B b y) :
    Slot l B ((array l B).ten a b) (fun i => (B i).ten (x i) (y i)) := by
  cases j
  · exact (h.gen.ten k.gen).act (μIso (array l B).F A C)
  · exact (h.loc.ten k.loc).act (μIso (array l B).F A C)


theorem emits (k : Slot l B b y) {f : Label.Map A C}
    (e : ∀ᶠ i in (l : Filter I), (B i).emits (x i) f (y i)) :
    (array l B).emits a f b :=
  ((h.ten k).act (Label.S f)).eq (h.ten k) e

end

section
variable {a : (array l B).st none A} {x} (h : Slot l B a x)
include h

theorem scale (t : ℝ) :
    Slot l B (scale t a) (fun i => scale t (x i)) :=
  h.gen.scale t

theorem plus {b : (array l B).st none A} {y} (k : Slot l B b y) :
    Slot l B (plus a b) (fun i => plus (x i) (y i)) :=
  h.gen.plus k.gen

theorem R (v : P) :
    Slot (j := some v) (A := A) l B ((array l B).R v a) (fun i => (B i).R v (x i)) :=
  Sits.R h.gen v

theorem h_le {r : WithTop ℝ}
    (k : ∀ᶠ i in (l : Filter I), (B i).h (x i) ≤ r) :
    (array l B).h a ≤ r := Sits.h_le h.gen k

end

end Slot

omit [Nonempty I] in
theorem bounded_c (j t A) :
    UL.Bd l 0 (fun i => (B i).c j t A) := by
  refine ⟨|t| * √A.rate, .of_forall fun i => ?_⟩
  simpa using ((B i).dist_c j A t 0).le


def anchorUL (j) (t : ℝ) (A) : (array l B).st j A :=
  load l B (fun i => (B i).c j t A)

namespace Tuned
variable {l B} (g : Tuned l B)
include g

theorem slot (j t A) :
    Slot l B (anchorUL l B j t A) (fun i => (B i).c j t A) := by
  cases j
  · exact slot_none l B (bounded_c ..) (g A t)
  · exact slot_some l B (bounded_c ..)

theorem coil (j) :
    Device.Coil (X := (array l B).dev ((array l B).site j)) Set.univ
      (anchorUL l B j) := by
  constructor
  · intro t ht
    constructor
    · intro A C e
      exact ((g.slot j t A).act e).eq (g.slot j t C)
        (.of_forall fun i => (B i).act_c j ht e)
    · intro A C
      exact (g.slot j t (A ⊗ C)).eq ((g.slot j t A).ten (g.slot j t C))
        (.of_forall fun i => ((B i).ten_c j ht A C).symm)
  · intro s t hs ht h A C e
    have k := (g.slot j s A).ten (g.slot j t C)
    exact (k.act (Label.control e)).eq k
      (.of_forall fun i => ((B i).coil j).control hs ht h e)
  · intro t ht A C D f k a
    have ha : Slot (j := j) (A := A) l B a _ := slot_sample l B a
    have u := ha.ten (g.slot j t D)
    have v := ha.ten (g.slot j t C)
    exact le_of_tendsto_of_tendsto'
      ((u.act (Label.S (fun n => k n ∘ f n))).dist_lim u)
      (((v.act (Label.S f)).dist_lim v).const_mul 4)
      (fun i => ((B i).coil j).ea t ht f k _)

private theorem slot_exists {a : (array l B).st j A} {x} (ha : Slot l B a x) (t : ℝ) :
    ∃ b : (array l B).st j A, Slot l B b (fun i => ((B i).spin j A).shift t (x i)) := by
  cases j with
  | none =>
    refine ⟨_, (ha.plus (g.slot none t A)).congr (.of_forall fun i => ?_)⟩
    exact (B i).plus_c (x i) t
  | some v =>
    refine ⟨_, slot_some l B ?_⟩
    obtain ⟨r,hr⟩ := ha.bd
    refine ⟨|t| * √A.rate + r, ?_⟩
    filter_upwards [hr] with i hi
    refine (dist_triangle _ (x i) _).trans (add_le_add ?_ hi)
    rw [dist_comm, Splitter.dist_shift, spin_speed]

def motion (a : (array l B).st j A) (t : ℝ) : (array l B).st j A :=
  load l B (fun i => ((B i).spin j A).shift t (sample l B a i))


theorem slot_motion {a : (array l B).st j A} {x} (ha : Slot l B a x) (t : ℝ) :
    Slot l B (motion a t) (fun i => ((B i).spin j A).shift t (x i)) := by
  have k := slot_sample l B a
  obtain ⟨b,hb⟩ := g.slot_exists k t
  rw [motion, hb.load_eq, hb.iff]
  simpa using k.iff.mp ha

theorem slot_default (a : (array l B).st j A) (t : ℝ) :
    Slot l B (motion a t) (fun i => ((B i).spin j A).shift t (sample l B a i)) :=
  g.slot_motion (slot_sample ..) t

def splitter (j A) : Splitter ((array l B).st j A) where
  shift t a := motion a t
  speed := √A.rate
  shift_zero a := (g.slot_default a 0).eq (slot_sample ..) (.of_forall fun _ => Splitter.shift_zero ..)
  line a s t :=
    tendsto_nhds_unique_of_eventuallyEq ((g.slot_default a s).dist_lim (g.slot_default a t))
      tendsto_const_nhds (.of_forall fun i => by simp only [Splitter.line, spin_speed])
  short a b t :=
    le_of_tendsto_of_tendsto' ((g.slot_default a t).dist_lim (g.slot_default b t))
      ((slot_sample l B a).dist_lim (slot_sample l B b)) (fun _ => Splitter.short ..)

end Tuned


/-- Anchored ultralimit. -/
abbrev ul (g : Tuned l B) : Anchored P (piRig G) σ where
  toAssigned := array l B
  c := anchorUL l B
  c_zero j A := (g.slot j 0 A).eq (slot_zero l B) (.of_forall fun i => (B i).c_zero ..)
  coil := g.coil
  ray_c j A := by
    intro s t _ _
    exact tendsto_nhds_unique_of_eventuallyEq ((g.slot j s A).dist_lim (g.slot j t A))
      tendsto_const_nhds (.of_forall fun i => (B i).dist_c ..)
  centered_c j {t} ht A := (g.slot ..).centered (.of_forall fun i => (B i).centered_c j ht A)
  h_c {t} ht A := le_antisymm
    ((g.slot none t A).h_le (.of_forall fun i => ((B i).h_c ht A).le))
    ((array l B).h_nonneg _)
  R_c v t A := ((g.slot none t A).R v).eq (g.slot (some v) t A) (.of_forall fun i => (B i).R_c ..)
  spin := g.splitter
  spin_zero j A t :=
    (g.slot_motion (slot_zero l B) t).eq (g.slot j t A) (.of_forall fun i => (B i).spin_zero ..)


variable {l B} (g : Tuned l B)

theorem slot_c (j t A) :
    Slot l B ((ul l B g).c j t A) (fun i => (B i).c j t A) :=
  g.slot ..

namespace Slot
variable {a : (array l B).st j A} {x}

theorem spin (h : Slot l B a x) (t) :
    Slot l B (((ul l B g).spin j A).shift t a) (fun i => ((B i).spin j A).shift t (x i)) :=
  g.slot_motion h t

theorem pair_lim {b : (array l B).st j A} {y} (h : Slot l B a x) (k : Slot l B b y) :
    Tendsto (fun i => pair (x i) (y i)) l (𝓝 (pair a b)) := by
  cases j
  · exact h.gen.pair_lim k.gen
  · exact h.loc.pair_lim k.loc

theorem coord_lim (h : Slot l B a x) :
    Tendsto (fun i => (B i).coord j (x i)) l (𝓝 ((ul l B g).coord j a)) := by
  rw [← one_mul ((ul l B g).coord j a), ← (ul l B g).pair_c]
  simpa only [pair_c, one_mul] using h.pair_lim (slot_c g j 1 A)

end Slot
end Anchored
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
