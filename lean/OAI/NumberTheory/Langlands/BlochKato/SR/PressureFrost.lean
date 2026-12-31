module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Sizes
import OAI.NumberTheory.Langlands.BlochKato.Tone.ToneBasic

/-!
# Charging pure cooling along a marker column
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Cal EN Lab Filter _root_.MeasureTheory
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K} {T : Screen B S} {a : T.R}

open scoped Classical

variable {X Y Z : Lab finiteKit}

/-- Characterizing a cold column in a register. -/
def Fiber (t : Tone X) (f : X → Y) (c : ℝ) : Prop :=
  c ≤ 0 ∧ ∀ x y, t x y = if x ≠ y ∧ f x = f y then c else 0

namespace Fiber

variable {t : Tone X} {f : X → Y} {c : ℝ}

theorem pad (h : Fiber t f c) (Z : Lab finiteKit) :
    Fiber (Y := Y.prod Z) (t.product 0) (fun x => (f x.1, x.2)) c := by
  refine ⟨h.1, ?_⟩
  rintro ⟨x,u⟩ ⟨y,v⟩
  have mk {X Y : Lab finiteKit} (x y : X) (u v : Y) :
      ((x,u) : X.prod Y) = (y,v) ↔ x = y ∧ u = v := Prod.ext_iff
  by_cases huv : u = v

  · subst v
    by_cases e : x = y
    · subst y; simp [Tone.product]
    · simp [Tone.product,mk,e,h.2]
  · simp [Tone.product,mk,huv]
    intro ne
    rw [h.2]; split; exact h.1; exact le_rfl

theorem smul (h : Fiber t f c) {s} (hs : 0 ≤ s) :
    Fiber (s • t) f (s*c) :=
  ⟨mul_nonpos_of_nonneg_of_nonpos hs h.1, fun x y => by simp [h.2]⟩

theorem split (h : Fiber t f c) (e : Gate X (Y.prod Z))
    (hf : ∀ x, (e x).1 = f x) :
    t = Tone.pull e (Tone.product 0 (Tone.full Z c)) := by
  funext x y
  have pairs : x = y ↔ (e x).1 = (e y).1 ∧ (e x).2 = (e y).2 :=
    e.injective.eq_iff.symm.trans Prod.ext_iff
  rw [h.2, ← hf, ← hf y]
  simp only [ne_eq,pairs]
  unfold Tone.pull
  by_cases p : (e x).1 = (e y).1 <;> by_cases q : (e x).2 = (e y).2
  all_goals simp [Tone.product,Tone.full,p,q,h.1]


theorem rate (h : Fiber t f c) (e : Gate X (Y.prod Z))
    (hf : ∀ x, (e x).1 = f x) (G : Geo finiteKit) :
    t.Good ∧ dist (t.state G) 0 ^ 2 = c^2 * G.rate Z := by
  have ht := Tone.good_zero (A := Y) |>.product (Tone.good_full Z c)
  rw [h.split e hf]
  refine ⟨ht.pull e, ?_⟩
  rw [Tone.state_pull _ _ ht, dist_push_zero, Tone.state_product _ Tone.good_zero (Tone.good_full ..),
    dist_tens_zero_sq,Tone.state_zero,Tone.state_full,dist_anchor_zero_sq, dist_self]
  ring

end Fiber

/-- A cold-column decomposition at a word. -/
structure Frost (T : Screen B S) (a : T.R) (i : T.I) where
  Q : ALab finiteKit
  A : Lab finiteKit
  e : Gate (T.wire i a.ι).lab (Q.lab.prod A)
  c : ℝ

namespace Frost

variable {i : T.I} (F : Frost T a i)

abbrev rate := F.c^2 * (T.E i).X.rate F.A

def Holds (t : Brush T (T.reg · a)) : Prop :=
  ∀ g, Fiber (Y := ((T.Y i).prod F.Q).lab) (t i g) (fun x => (x.1,(F.e x.2).1)) F.c

theorem holds_rate {t} (h : F.Holds t) (g) :
    (t i g).Good ∧ dist ((t i g).state (T.E i).X) 0 ^ 2 = F.rate :=
  (h g).rate (((Gate.refl (T.Y i).lab).prod F.e).trans (Gate.assoc ..).symm)
    (fun _ => rfl) _

end Frost

private theorem equal_iff {U V W X : ALab finiteKit} (p : ALab.Flag U V W) (x y : X.prod V) :
    (∃ v, y = x + (0,p.i v)) ↔
      ((x.1,(p.coord x.2).1) : X.prod W) = (y.1,(p.coord y.2).1) := by
  rw [p.coord_fst,p.coord_fst]
  constructor
  · rintro ⟨v,rfl⟩
    change _ = (x.1 + 0,p.p (x.2 + p.i v))
    rw [map_add,p.p_i,add_zero,add_zero]
  · intro e
    have a : x.1 = y.1 := (Prod.ext_iff.mp e).1
    have b : p.p x.2 = p.p y.2 := (Prod.ext_iff.mp e).2
    obtain ⟨v,hv⟩ := (p.exact' (y.2-x.2)).mp (by rw [map_sub,b,sub_self])
    refine ⟨v,Prod.ext ?_ ?_⟩
    · exact (show y.1 = x.1 + 0 from by rw [a,add_zero])
    · change y.2 = x.2 + p.i v
      rw [hv,add_sub_cancel]


namespace Brush.Cool

variable {t : Brush T (T.reg · a)} {M : ℝ} (h : t.Cool M) (run : T.Running)
include h run

theorem frost (i) : ∃ F : Frost T a i, F.Holds t ∧ M = F.rate := by
  obtain ⟨ι,inst,s,hs,rfl,h⟩ := h
  obtain ⟨φ,inj,add,e⟩ := h i
  let f : T.wire i ι →+ T.wire i a.ι := combine φ add
  obtain ⟨Q,p,hp⟩ := exists_kernel_flag f inj
  refine ⟨⟨Q,(T.wire i ι).lab,p.coord,-s⟩,fun g => ⟨neg_nonpos.mpr hs,?_⟩,?_⟩
  · intro x y
    rw [e]
    have : φ = p.i := congrArg DFunLike.coe hp
    rw [this]
    exact if_congr (and_congr_right (fun _ => equal_iff p x y)) rfl rfl
  · change _ = (-s)^2 * T.inkRate i (T.wire i ι)
    rw [run.rate_wire,neg_sq]

theorem strength : t.Strength M := by
  choose F hf e using h.frost run
  have eq (i g) := ((F i).holds_rate (hf i) g).2.trans (e i).symm
  refine ⟨fun i g => ((F i).holds_rate (hf i) g).1, ?_, eq⟩
  obtain ⟨i⟩ := T.U.nonempty
  exact eq i 1 ▸ sq_nonneg _

end Brush.Cool


/-- Swap the last two of three. -/
def endSwap (X Y Z : Lab finiteKit) : Gate ((X.prod Y).prod Z) ((X.prod Z).prod Y) :=
  (Gate.assoc ..).trans (((Gate.refl _).prod (Gate.swap ..)).trans (Gate.assoc ..).symm)

namespace Frost

variable {i : T.I} (F : Frost T a i) (r : Render a)

/-- Remaining slab after removing the cold column. -/
abbrev slab := ((T.Y i).prod F.Q).prod (r.array i)

def cut : Gate (r.full i).lab ((F.slab r).lab.prod F.A) :=
  ((((Gate.refl (T.Y i).lab).prod F.e).trans (Gate.assoc ..).symm).prod (Gate.refl (r.array i).lab)).trans
    (endSwap ..)

theorem slice {t} (h : F.Holds t) {s} (hs : 0 ≤ s) (g) :
    s • r.spread i (t i) g =
      Tone.pull (F.cut r) (Tone.product 0 (Tone.full F.A (s * F.c))) :=
  (((h g).pad (r.array i).lab).smul hs).split (F.cut r) (fun _ => rfl)

end Frost
end OAI.NumberTheory.Langlands.BlochKato.SR
