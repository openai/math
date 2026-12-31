module

import OAI.NumberTheory.Langlands.LatticeModifications.ClockBasic
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Orchard.Tree.Refine
public import OAI.NumberTheory.Langlands.LatticeModifications.Terrain.TenderSlide

/-!
Re-cut criterion.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications FieldSetup Supply Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {p : Nat.Primes} {I J : Type} {U : UFrame I} {V : UFrame J}

namespace Orchard.Tree

open Tender

variable [GenericKit.{0}] [VelocityKit.{0}]
  {B : Backdrop} {W : WireSys B.N} (t : Tree g K B W)

open Query

theorem assay_mono {v X w n m b} (hn : n ≤ m) (h : t.assay v X w m b) :
    t.assay v X w n b := by
  intro k
  exact ⟨(h k).1.trans (mul_le_mul_of_nonneg_right
      (by gcongr; exact toll_anti hn) (Terrain.unit_pos ..).le),
    fun a ha => ((h k).2 a (Terrain.rects_mono _ _ _ hn ha)).trans
      (mul_le_mul_of_nonneg_right (toll_anti hn) w.mass_pos.le)⟩

abbrev set (d : Index g K) (l r) (X) :=
  g.bankVisit (t.scope d) ⟨d.1,l,r⟩ X

/-- A slide (Year). -/
structure Slide (d : Index g K) (f g' a b) (X) (s : Face) (r : g.d.Leg → ℝ) : Prop where
  slides : (t.set d f g' X).sched.Slides (t.set d a b X).sched s (fun _ => r)
  move (n w) (hw : w.forget.face ⊆ s) :
    Terrain.rects (t.o d) (t.set d a b X) w n ⊆
      Terrain.rects (t.o d) (t.set d f g' X) w (n+1)

variable {t} {d : Index g K} {f g' a b : Fold g.d.Leg} {r : g.d.Leg → ℝ}

theorem Slide.transfer {X s} (h : t.Slide d f g' a b X s r)
    {n m} (hm : n+1 ≤ m) (ht : toll m ≤ toll n / g.clock.vol r)
    {w} (sg : Ordinary.Single w) (hw : w.forget.face ⊆ s)
    {z} (p : t.assay ⟨d.1,f,g'⟩ X w m z) :
    t.assay ⟨d.1,a,b⟩ X w n z := by
  intro _
  apply Terrain.tender_slide (t.o d) h.slides hw (Nat.le_of_lt hm)
    ((h.move _ _ hw).trans (Terrain.rects_mono _ _ _ hm)) _ (p d.2)
  rw [Finset.prod_const, show w.forget.slots.card = 1 from sg, pow_one]
  exact ht

theorem lets_slide (v : Vista g K) (q : Fuel) {x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I}
    (h : ∀ᶠ i in U.f, t.Slide d f g' a b (x.colors i) x.shape r) :
    (t.bureau q).Lets U (County.absolute (v.wall d.1 f g')).district
      (County.absolute (v.wall d.1 a b)).district x := by
  choose N hn ht using fun n => exists_toll_lt
    (div_pos (toll_pos n) (g.clock.vol_pos r)) (n+1)
  intro D m k
  refine t.refine_ok k ?_ (.of_forall fun _ _ _ => rfl) N ?_
  · exact .of_forall fun _ => rfl
  filter_upwards [h] with i hi n w sg hw z p u hu
  change u ∈ [v.visit, ⟨d.1,a,b⟩] at hu
  rcases List.mem_cons.mp hu with rfl | e
  · exact t.assay_mono (Nat.le_of_lt (hn n)) (p _ List.mem_cons_self)
  rw [List.mem_singleton] at e
  subst u
  exact hi.transfer (hn n) (ht n).le sg hw (p _ (List.mem_cons.mpr (.inr List.mem_cons_self)))

end Orchard.Tree
end OAI.NumberTheory.Langlands.ArithmeticShtukas
