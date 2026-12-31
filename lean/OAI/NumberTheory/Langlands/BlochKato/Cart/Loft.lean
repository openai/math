module

import OAI.NumberTheory.Langlands.BT.CAT
import OAI.NumberTheory.Langlands.BTMetric
public import OAI.NumberTheory.Langlands.BlochKato.Site
public import OAI.NumberTheory.Langlands.BlochKato.Window
public import OAI.NumberTheory.Langlands.BlochKato.Section.Scope.PoolStable
public import OAI.NumberTheory.Langlands.BlochKato.Section.Unfold
import OAI.NumberTheory.Langlands.Mark.Holds

/-!
# Data of a small room before stabilization
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato


open Section ArithmeticIntersections.Packet Mark Lab EN

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} [Scene F] [Gates F]


namespace Cart

/-- Ordinary site inputs. -/
structure Loft (C : Cart F) (R : Scope F.Generic F.Model) (P : R.Pool) : Prop where
  cart : C.Valid
  beam : C.Beam R
  unfold : R.Unfolds
  pool : P.Valid
  bar {s} (hs : IsReg s) (a) : C.bar R s a ∈ P.set

namespace Loft

open _root_.Filter _root_.Topology

variable {C : Cart F} {R : Scope F.Generic F.Model} {P : R.Pool}

omit [Gates F] in
theorem iso_sym (g : Sym) : Isometry ((g • ·) : R.Room → R.Room) :=
  Isometry.of_dist_eq (R.liftAction_dist Sym g)

theorem iso_gate (g : Circuit) : Isometry ((g • ·) : R.Room → R.Room) :=
  Isometry.of_dist_eq (R.liftAction_dist Circuit g)

variable (h : C.Loft R P)
include h

theorem valid : R.Valid := h.beam.valid

variable [Scope.RoomAPI]

private theorem extend (f g : R.Room → R.Room) (hf : Isometry f) (hg : Isometry g)
    (e : ∀ u, f (R.pt u) = g (R.pt u)) (x) : f x = g x :=
  let s := {y | f y = g y}
  have i : R.pt '' {u | R.Sees u} ⊆ s := by rintro _ ⟨u,-,rfl⟩; exact e u
  closure_minimal i (isClosed_eq hf.continuous hg.continuous) (h.valid.fm.dense_pt x)

theorem compatible : Compatible R.Room where
  conj g c d e := by
    refine h.extend _ _ ((iso_sym g).comp (iso_gate c)) ((iso_gate d).comp (iso_sym g)) ?_
    intro u
    simp only [← h.beam.ren.pt, ← h.beam.gate.pt, Compatible.conj g c d e]
  rename s hs hm g hg c e := by
    refine h.extend _ _ (iso_sym g) (iso_gate c) ?_
    intro u
    simp only [← h.beam.ren.pt, ← h.beam.gate.pt, Compatible.rename s hs hm g hg c e]

theorem nominal : Nominal R.Room := by
  intro x
  obtain ⟨y,m,l⟩ := mem_closure_iff_seq_limit.mp (h.valid.fm.dense_pt x)
  have a (n) : ∃ s, Local s ∧ Holds s (y n) := by
    obtain ⟨u,-,e⟩ := m n
    obtain ⟨s,hs,i,j⟩ := h.cart.localized.nominal_model u
    rw [← e]
    exact ⟨s,hs, fun g hg => by rw [← h.beam.ren.pt, i g hg],
      fun c hc => by rw [← h.beam.gate.pt, j c hc]⟩
  choose s hs i using a
  have b n := (i n).mono (Set.subset_iUnion s n)
  exact ⟨_, Local.iUnion (Cardinal.mk_nat.trans_le Cardinal.aleph0_le_continuum) hs,
    fun g hg => tendsto_nhds_unique (((iso_sym g).continuous.tendsto x).comp l)
      (l.congr fun n => ((b n).1 g hg).symm),
    fun c hc => tendsto_nhds_unique (((iso_gate c).continuous.tendsto x).comp l)
      (l.congr fun n => ((b n).2 c hc).symm)⟩

variable [Scope.SunAPI]

theorem stable : Stable P.set P.tensor := by
  refine h.pool.stable h.valid fun x => ?_
  obtain ⟨s,a,b⟩ := h.nominal x
  exact ⟨s,a,b.1⟩

variable {s t : Set Wire}

omit h [Scope.RoomAPI] [Scope.SunAPI] in
theorem apart_of_on {X Y : Type} [SMul Sym X] [SMul Sym Y]
    [SMul Circuit X] [SMul Circuit Y] {x : X} {y : Y}
    (i : On s x) (j : On t y) (d : Disjoint s t) : Apart x y :=
  ⟨_,_,i.1.local', j.1.local', i.2.1, j.2.1, d⟩

omit [Scope.RoomAPI] [Scope.SunAPI] in
theorem mem {p q} (hp : p ∈ P.set) (hq : q ∈ P.set)
    (d : Apart p q) : P.tensor p q ∈ P.set :=
  let ⟨_,_,hs,ht,i,j,d⟩ := d
  h.pool.tensor_mem hs ht d hp hq i j

theorem tensor_on {p q} (hp : p ∈ P.set) (hq : q ∈ P.set)
    (i : On s p) (j : On t q) (d : Disjoint s t) : On (s ∪ t) (P.tensor p q) :=
  letI := h.compatible
  ⟨i.1.union j.1, (h.nominal.holds_iff (i.1.union j.1).local').mpr
    (h.stable.supports hp hq (apart_of_on i j d) i.2.1 j.2.1)⟩

open scoped Pointwise

theorem tensor_gate {p q} (hp : p ∈ P.set) (hq : q ∈ P.set)
    (i : On s p) (j : On t q) (d : Disjoint s t) {c : Circuit} (hc : Moves s c) :
    c • P.tensor p q = P.tensor (c • p) q := by
  have := h.compatible
  have hs := i.1.local'
  refine h.stable.gate hs ⟨hq,hs.apart_set.mpr ⟨_,j.1.local',j.2.1,d.symm⟩⟩
    hp i.2.1 (iso_gate c) (h.pool.gate c hp) (i.circuit hc).2.1 ?_
  intro x hx
  obtain ⟨_,l,k,f⟩ := hs.apart_set.mp hx.2
  exact ((h.nominal.holds_iff l).mpr k).2 c (hc.mono (fun _ a b => Set.disjoint_left.mp f b a))

theorem rank {p} (hp : p ∈ P.set) : rk p = 0 := by
  refine h.pool.hull (s := {p | rk p = 0}) h.valid.rk_zero ?_
    (isClosed_eq BTMetric.continuous_rk continuous_const) ?_ hp
  · intro x hx a
    let y : Centered F.Generic := ⟨x,h.pool.mean_zero hx⟩
    change rk (R.sun (y.val.scale a)) = 0
    rw [h.valid.sf.sun_rk, ← Score2.dilate_eq, ← Centered.val_dilate]
    exact (dilate a y).mean_zero
  · intro x hx y hy t i j
    change rk x = 0 at hx
    change rk y = 0 at hy
    rw [Set.mem_ofPred_eq, BT.rk_interp x y i j, hx, hy]
    simp

end Loft
end Cart

end OAI.NumberTheory.Langlands.BlochKato
