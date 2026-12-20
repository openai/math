module
public import OAI.NumberTheory.EllipticRank.Flux.Board
public import OAI.NumberTheory.EllipticRank.Flux.Approve
public import OAI.NumberTheory.RankCircuits.NSA.Step
public import OAI.NumberTheory.RankCircuits.NSA.RSumMore

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
open scoped OAI.NumberTheory.EllipticRank.FQ
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

variable {m : Mill z}

/-- Comparator sweep compatible with symmetries `s`.

  Entries indexed by rolls; each tick sorts matched pairs by meet/join.
  `braid g k` maps roll addresses as required when applying symmetry `g` at step `k`.
  Thus at `k=0` must realize left composition of symmetries. Requirements:
  braid carries a pair to a pair (in either order), and after tick,
  braid carries that pair to the same pair in order.

  By the end the braid must be the identity, forcing each entry to be symmetric
  in our use with small roll domain and legal trajectory from an orbit (`orbit`). -/
structure Sweep (X : m.C.Obj) where
  D : ℕˢ
  small : z.G.Mod D
  short : (D : ℝˢ) ≼ z.A
  s : z.Ω → (X ⟶ₕ X)
  spell : ∀ a, Spell (s a)
  inj : ∀ a, (s a).Injective
  low : ℕˢ → z.Ω → Prop
  mate : ℕˢ → z.Ω → z.Ω
  braid : z.Ω → ℕˢ → z.Ω → z.Ω
  mate_low {k} : k < D → ∀ a, low k (mate k a) ↔ ¬low k a
  inv {k} : k < D → ∀ a, mate k (mate k a) = a
  start g a : s (braid g 0 a) = (s g).comp (s a)
  done g a : braid g D a = a
  -- a pair of inputs rocks either straight or crossed
  shift g {k} : k < D → ∀ a, braid g (k+1) a = braid g k a ∨
    braid g (k+1) a = mate k (braid g k a)
  flips g {k} : k < D → ∀ a, braid g k (mate k a) = mate k (braid g k a)
  low_next g {k} : k < D → ∀ a, low k (braid g (k+1) a) ↔ low k a
  legal_s : Legal s
  legal_spell : Legal spell
  legal_low : Legal low
  legal_mate : Legal mate
  legal_braid : Legal braid

namespace Sweep
attribute [legal] legal_s legal_spell legal_low legal_mate legal_braid

variable {X : m.C.Obj} (w : Sweep X)

theorem submod (U V N : X.Sub) :
    costOne N (U ⊓ V) + costOne N (U ⊔ V) ≤ costOne N U + costOne N V := by
  have h := U.travel_sort V N N
  rw [inf_idem,sup_idem] at h
  unfold costOne
  linarith [mul_le_mul_of_nonneg_left h m.lip_nonneg, charge_submod U V]

open Classical in
/-- One round of comparators. -/
def tick (k : ℕˢ) (a : z.Ω) (y : z.Ω → X.Sub) : X.Sub :=
  if w.low k a then y a ⊓ y (w.mate k a) else y a ⊔ y (w.mate k a)

open Classical in
theorem schematic : HX.Obj.Schematic (fun p => w.tick (ifst p) (isnd p)) :=
  .ite (.inf (.read (by legal)) (.read (by legal)))
    (.sup (.read (by legal)) (.read (by legal))) (by legal)

theorem image_tick (g) (k : ℕˢ) (a) (y : z.Ω → X.Sub) :
    (w.s g).image (w.tick k a y) = w.tick k a (fun b => (w.s g).image (y b)) := by
  unfold tick
  split
  · rw [← Hom.image_inf_preimage,(w.inj g).preimage_image]
  · rw [Hom.image_sup]

/-- Reindex input array by braid, then sort = sort and reindex by next braid. -/
theorem braid_tick (g) {k} (hk : k < w.D) (a) (y : z.Ω → X.Sub) :
    w.tick k (w.braid g (k+1) a) y = w.tick k a (fun b => y (w.braid g k b)) := by
  classical
  simp only [tick,w.low_next g hk,w.flips g hk]
  rcases w.shift g hk a with h|h
  · rw [h]
  · rw [h,w.inv hk,inf_comm,sup_comm]

variable [z.G.Small z.Ω]

private theorem saving (v : ℕˢ → z.Ω → z.G.R)
    (step : ∀ k, k < w.D → ∀ a, w.low k a →
      v (k+1) a + v (k+1) (w.mate k a) ≤ v k a + v k (w.mate k a))
    (lv : Legal v := by legal) :
    z.meanRoll (v w.D) ≤ z.meanRoll (v 0) := by
  refine div_le_div_of_nonneg_right ?_ Quote.roll_pos.le
  apply Legal.descend (f := fun k => Scale.sum (v k)) (by legal) w.small
  intro k hk
  have e t : Scale.sum (fun a => v t a + v t (w.mate k a)) =
      Scale.sum (v t) + Scale.sum (v t) := by
    rw [Scale.sum_add (by legal) (by legal), Scale.sum_bij (w.mate k) (by legal)
      (Function.Involutive.bijective (w.inv hk)) (g := v t) (by legal)
      (f := fun a => v t (w.mate k a)) (fun _ => rfl)]
  have dbl {x y : z.G.R} : x+x ≤ y+y → x ≤ y := by intro h; linarith
  apply dbl
  rw [←e,←e]
  apply Scale.sum_mono (by legal) (by legal)
  intro a
  by_cases l : w.low k a
  · exact step k hk a l
  simpa only [w.inv hk,add_comm] using step k hk _ ((w.mate_low hk a).mpr l)

theorem mean_strict {u v : z.Ω → z.G.R}
    (lu : Legal u) (lv : Legal v) (h : ∀ a, u a ≤ v a) (s : ∃ a, u a < v a) :
    z.meanRoll u < z.meanRoll v :=
  div_lt_div_of_pos_right (Scale.sum_lt lu lv h s) Quote.roll_pos

theorem mean_select (u : z.Ω → z.G.R) (lu : Legal u := by legal) :
    ∃ a, u a ≤ z.meanRoll u := by
  obtain ⟨a⟩ : Nonempty z.Ω := by fqstd; infer_instance
  by_contra! h
  exact lt_irrefl _ ((meanRoll_const _).symm.trans_lt
    (mean_strict (by legal) lu (fun i => (h i).le) ⟨a,h a⟩))

def Fixed (U : X.Sub) : Prop := ∀ g, (w.s g).image U = U

/-- Rolling noise: pull back through each symmetry. -/
def pull (N : X.Sub) (a) := (w.s a).preimage N

omit [z.G.Small z.Ω] in
@[legal] theorem legal_pull : Legal w.pull := by unfold pull; legal

theorem cost_pull (hb : Bare X) (U N : X.Sub) :
    cost (w.pull N) U = z.meanRoll (fun a => costOne N ((w.s a).image U)) := by
  unfold cost
  rw [← meanRoll_const (charge m U), ← meanRoll_mul _ (by legal),
    ← meanRoll_add (by legal) (by legal)]
  congr 1
  funext a
  rw [pull,← (w.inj a).travel_image,((w.inj a).bijective le_rfl).2.image_preimage,costOne]
  have c := Clean.spell (w.spell a) hb hb
  rw [le_antisymm (c.charge_image_le U) (by
    simpa only [(w.inj a).preimage_image] using c.charge_preimage_le ((w.s a).image U))]

/-- From cost against rolling noise (average cost of orbit against `N`)
  get a symmetric witness against `N` with at most that cost.
  Sweep the orbit via Mill iteration; telescope cost and symmetry discrepancy. -/
theorem orbit (hb : Bare X) (U N : X.Sub) :
    ∃ V : X.Sub, w.Fixed V ∧ costOne N V ≤ cost (w.pull N) U := by
  classical
  obtain ⟨y,ly,first,next⟩ := m.idc X w.D w.short (x := fun a => (w.s a).image U)
    (by legal) (f := w.tick) w.schematic
  obtain ⟨a,ha⟩ := mean_select (fun a => costOne N (y w.D a))
  refine ⟨y w.D a, fun g => ?_,ha.trans ?_⟩
  · have h := w.saving (fun k a => ((w.s g).image (y k a)).travel (y k (w.braid g k a)))
      (fun k hk b l => by
        simp only [next k hk,w.braid_tick g hk,w.image_tick]
        rw [tick,tick,tick,tick]
        simp only [l, w.mate_low hk, w.inv hk, ite_true, not_true_eq_false, ite_false]
        rw [sup_comm,sup_comm (y k _)]
        exact HX.Obj.Sub.travel_sort ..)
    simp only [w.done, first, w.start, Hom.image_comp, HX.Obj.Sub.travel_self] at h
    rw [← HX.Obj.Sub.travel_zero]
    by_contra e
    exact not_lt_of_ge h (mean_strict (by legal) (by legal)
      (fun _ => HX.Obj.Sub.travel_nonneg ..)
      ⟨a,(HX.Obj.Sub.travel_nonneg ..).lt_of_ne (Ne.symm e)⟩)
  · simp only [w.cost_pull hb,← congrFun first]
    apply w.saving (fun k a => costOne N (y k a))
    intro k hk b l
    simp [next k hk,tick,l,w.mate_low hk,w.inv hk]
    rw [sup_comm]
    exact submod ..

omit [z.G.Small z.Ω] in
/-- Get layout quotation if layout cuts are exactly symmetric cuts.
  Use Cash quote for rolling noise; symmetric challengers see unchanged cost,
  winner becomes symmetric via `orbit`. -/
theorem board {α : Type*} {r : Pool z} {a : Mold m α} (w : Sweep a.carrier)
    (hb : Bare a.carrier) (c : Canvas r a.carrier) (fix : ∀ x, w.Fixed (a.cut x))
    (onto : ∀ U, w.Fixed U → ∃ x, a.cut x = U) :
    Board r a := by
  intro T N d lN ld
  have := r.small
  let k (t) (g) : Shade r (w.pull (N t) g) := (d t).preimage (w.spell g) c.1
  have lk : Legal k := by unfold k; legal
  refine ⟨fun t => approval (k t), ?_, fun t => ⟨fun x => ?_, ?_⟩⟩
  · unfold approval
    legal
  · simpa only [w.cost_pull hb,fix x _,meanRoll_const] using (approved (k t) hb).upper (a.cut x)
  · obtain ⟨U,hU⟩ := (approved (k t) hb).lower
    obtain ⟨V,f,h⟩ := w.orbit hb U (N t)
    obtain ⟨x,rfl⟩ := onto V f
    exact ⟨x,h.trans hU⟩
