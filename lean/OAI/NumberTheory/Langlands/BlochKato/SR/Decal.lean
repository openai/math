module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Loop
import OAI.NumberTheory.Langlands.BlochKato.SR.Reliable
import OAI.NumberTheory.Langlands.BlochKato.SR.PressureInk
import OAI.NumberTheory.Langlands.BlochKato.SR.Stride
import OAI.NumberTheory.Langlands.BlochKato.PlanRead
import OAI.NumberTheory.Langlands.BlochKato.AssaySplit
import OAI.NumberTheory.Langlands.BlochKato.Family.WorksBasic

/-!
# Recipe for ordinary entries, with at most one relative slot per phase
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Analysis.Langlands

open Cal EN Lab Filter _root_.MeasureTheory
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K} {T : Screen B S} {a : T.R}

structure Outline (T : Screen B S) where
  A : Venue T
  o : Bool
  L : Bool → Lottery
  J : Type
  [inst : Fintype J]
  seed : J
  f : J → Age B.C.base.G

attribute [instance] Outline.inst

abbrev Outline.E (O : Outline T) := T.view O.o

/-- A decal of ordinary entries on this schedule. -/
structure Decal (O : Outline T) (i : T.I) (Y : Lab finiteKit) where
  axis : ∀ b, O.L b → T.Label i → Tone Y
  leg : O.J → T.Label i → Tone Y

structure Outline.OK (O : Outline T) : Prop extends O.A.Good where
  nonneg j : 0 ≤ O.f j
  short j : Surface.Short (O.f j)
  disjoint : Pairwise (fun j k => O.f j ⊓ O.f k = 0)

@[instance_reducible] def Render.outline (r : Render a) : Outline T where
  A := r.A
  o := r.o
  L := r.L
  J := Option r.q.Id
  seed := none
  f := r.q.slotAge

def Render.decal (r : Render a) (i) : Decal r.outline i (r.full i).lab :=
  ⟨r.axis i,r.leg i⟩

variable {O : Outline T} {i : T.I} {Y : Lab finiteKit}

theorem Outline.OK.single (h : O.OK) (z) : ∃ j, ∀ k ≠ j, O.f k z = 0 := by
  by_cases hz : ∀ k, O.f k z = 0
  · exact ⟨O.seed,fun k _ => hz k⟩
  · obtain ⟨j,hj⟩ := not_forall.mp hz
    exact ⟨j,fun _ => off_slot h.disjoint hj⟩

lemma Screen.held_side (T : Screen B S) (o i) {Y : Lab finiteKit}
    (q : (T.view o i).remote.Refs Y) (b) :
    (T.held o i q).side b =
      ((T.view o i).free.side b).aug ((T.view o i).remote.test b) (q b) := by
  cases b <;> rfl

namespace Decal

variable (d : Decal O i Y) (q : (O.E i).remote.Refs Y)

structure OK : Prop where
  outline : O.OK
  axis b k g : (d.axis b k g).Good
  leg j g : (d.leg j g).Good

def fire (b : Bool) (x : State (O.E i).X Y) : ℝ :=
  (∑ j, T.relative O.o i b (O.f j) (d.leg j) x) +
    (O.L b).avg (fun k => O.A.s.P * O.A.axis (O.o ^^ b) i (d.axis b k) x)

@[instance_reducible] def set : Plan (O.E i).remote Y where
  L := O.L
  rel := ∑ j, T.ink i (O.f j) (d.leg j)
  axis b k := B.C.axisInk S (T.k i) b O.A.p (d.axis b k)
  rig := q

theorem rel (z j) (hj : ∀ k ≠ j, O.f k (T.blur i z) = 0) :
    (d.set q).rel.rel z = O.f j (T.blur i z) • d.leg j (T.record i z) := by
  rw [set]
  dsimp only
  rw [T.inks_rel, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  exact fun k _ ne => by rw [hj k ne,zero_smul]

theorem at_axis (h : O.OK) (b k z) :
    ((d.set q).axis b k).axis b O.A.p z = d.axis b k (T.mark i z) :=
  B.C.axisInk_axis S _ b _ _ h.good z

theorem away (b k) {p} (hp : p ≠ O.A.p) :
    ((d.set q).axis b k).axis b p = 0 :=
  B.C.axisInk_axis_of_ne S _ b _ _ (.inr hp)

variable {d}
namespace OK
variable (h : d.OK)
include h

theorem valid : (d.set q).Valid where
  rel := T.inks_valid i _ _ h.outline.nonneg h.outline.short h.outline.disjoint h.leg
  relOnly := T.inks_only ..
  axis b k := B.C.axisInk_valid S _ b _ _ h.outline.good (h.axis b k)
  axisOnly _ _ := B.C.axisInk_axisOnly ..

omit h in
private theorem orient_axis (T : Screen B S) (i : T.I) (o b) :
    (T.view o i).axis b = (T.view (o ^^ b) i).axis false := by
  cases o <;> cases b <;> rfl

theorem ordinary (b x) : (O.E i).ordinary (d.set q) b x = d.fire b x := by
  have e := (h.outline.sound O.o i).toCoreLaw
  rw [e.read (h.valid q), fire]
  refine congrArg₂ (· + ·) ?_ ?_
  · unfold Screen.relative
    rw [← integral_finsetSum _ (fun j _ => h.outline.toRunning.int_rel O.o b
      (h.outline.nonneg j) (h.outline.short j) (h.leg j) x)]
    refine integral_congr_ae (Eventually.of_forall (fun z => ?_))
    obtain ⟨j,hj⟩ := h.outline.single (T.blur i z)
    dsimp only
    rw [Engine.Jrel, d.rel _ _ _ hj, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
    exact fun k _ ne => by rw [hj k ne,zero_smul,e.rel.zero_right,mul_zero]
  · refine (O.L b).avg_congr fun k => ?_
    rw [finsum_eq_single _ O.A.p]
    · rw [Venue.axis, mul_div_cancel₀ _ O.A.s.p_pos.ne']
      unfold Engine.Jaxis
      simp only [d.at_axis _ h.outline]
      rw [orient_axis T i O.o b]
    · intro p hp
      unfold Engine.Jaxis
      simp only [d.away _ _ _ hp,Pi.zero_apply,(e.axis _ _).zero_right,integral_zero]

theorem obj (b x) :
    ((O.E i).obj (d.set q)).side b x = (T.held O.o i q).side b x + d.fire b x := by
  have e := (h.outline.sound O.o i).toWorks
  rw [e.side_val (h.valid q),Engine.extra,h.ordinary,← add_assoc,
    Screen.held_side,(e.remote_only b).aug_apply]
  rfl

end OK
end Decal

namespace Render

variable {r : Render a} (g : r.A.Good) (v : r.q.Valid)
include g v

theorem decal_ok (i) : (r.decal i).OK where
  outline := ⟨g,v.nonneg,v.short,v.disjoint⟩
  axis b k := (plays_limited g v b k).choose_spec.good i
  leg j := (pours_limited v j).choose_spec.good i

end Render
end OAI.NumberTheory.Langlands.BlochKato.SR
