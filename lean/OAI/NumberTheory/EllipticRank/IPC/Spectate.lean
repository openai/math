module

public import OAI.NumberTheory.EllipticRank.IPC.Opens

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.IPC
open Gems _root_.OAI.NumberTheory.EllipticRank.Inv LEX LEX.Env
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test Read)
open scoped Classical
open Inv.Palette Inv.Palette.Wallet
open Trace

namespace Expedition
variable {E : Env} {P : Palette} {D : Expedition E P}

variable {x : D.Ticket}

lemma buy_same (r : P.C.Slot) (z : E.Seat (D.raw r)) (t : ℝ) :
    tap (D.buy r z).sig t = tap (D.issue r z) t := by cases r <;> rfl

lemma Ticket.Fresh.raw (R : D.Ready) (h : x.Fresh) (t : ℝ) :
    tap x.loc.sym t ≤ tap x.sig t := by
  obtain ⟨s,z,rfl⟩ := h
  change _ ≤ tap (D.buy s z).sig t
  rw [buy_same]
  obtain ⟨r,e⟩ := R.issue_raw s z
  refine (z.to_root t).trans ?_
  rw [e]
  exact Test.exact_le.mpr fun _ _ a => congrArg r (a.eq le_rfl)

lemma Ticket.Fresh.live (R : D.Ready) (h : x.Fresh) (τ : E.Trace) :
    τ.Live (tap D.y.sym + tap x.loc.sym) x.sig := by
  obtain ⟨s,z,rfl⟩ := h
  change τ.Knows (tap (D.buy s z).sig) _
  rw [buy_same]
  exact (R.issue_live s z τ).up (Test.add_le.mpr
    ⟨(z.from_root _).trans Test.snd_le,Test.fst_le⟩)

lemma root_in {r : E.Root} {s : Finset E.Root} (m : r ∈ s) (d : ℝ) :
    tap r.sym d ≤ rootsTest s d :=
  Test.le_sum (T := fun x => tap x.sym d) m

variable {a : D.Box} {r : Finset E.Root} {τ : E.Trace}

namespace Supply

lemma raw (R : D.Ready) (h : Supply r a) (t) :
    rootsTest (sites a) t ≤ tray a t := by
  unfold rootsTest sites tray
  rw [Finset.sum_image h.inj]
  exact Finset.sum_le_sum (fun _ m => (h.fresh _ m).raw R _)

lemma knows (R : D.Ready) (h : Supply r a) (σ : E.Trace) :
    σ.Knows (tray a) (tap D.y.sym + rootsTest (sites a) 0) :=
  .sum fun _ m => ((h.fresh _ m).live R _).up (add_le_add le_rfl (root_in (site m) _))

lemma free (R : D.Ready) (h : Supply r a) (σ : E.Trace) :
    σ.May (tray a) (tap D.y.sym + rootsTest (sites a) 0) := by
  simpa using (h.knows R σ).may 0

lemma good (R : D.Ready) (h : Supply τ.roots a) {X} (g : τ.Good X)
    (y : tap D.y.sym ≤ X) : (τ.enlarge (sites a)).Good (X + tray a) :=
  (g.enlarge (good_roots _ 0) h.dis).transfer
    (.add (.le Test.fst_le) ((h.knows R _).up (add_le_add y le_rfl)))
    (.le (add_le_add le_rfl (h.raw R _)))

lemma q (R : D.Ready) (h : Supply τ.roots a) {v X} (V : τ.Valid v X)
    (y : widen (tap D.y.sym) ≤ X) (W : (τ.enlarge (sites a)).Valid v (X + widen (tray a))) :
    (τ.enlarge (sites a)).q v (X + widen (tray a)) = τ.q v X := by
  have eq := V.spectate (good_roots _ 0) h.dis
  rw [rootsTest_stamp] at eq
  have U := V.enlarge ((good_roots _ 0).valid v) h.dis
  rw [← eq]
  apply le_antisymm
  · exact ((U.bid.freeW (h.free R _) (by rw [map_add]; exact add_le_add y le_rfl)).down
      (add_le_add Test.fst_le le_rfl)).bound W
  · exact U.mono W (add_le_add le_rfl (Test.widen_mono (h.raw R _)))

lemma price (R : D.Ready) (h : Supply τ.roots a) {X} (g : τ.Good X)
    (y : tap D.y.sym ≤ X) (v) :
    (τ.enlarge (sites a)).q v (widen (X + tray a)) = τ.q v (widen X) := by
  rw [map_add]
  exact h.q R (g.valid v) (Test.widen_mono y)
    (by rw [← map_add]; exact (h.good R g y).valid v)

lemma p (R : D.Ready) (h : Supply τ.roots a) {X} (g : τ.Good X)
    (y : tap D.y.sym ≤ X) :
    (τ.enlarge (sites a)).p (X + tray a) = τ.p X := by
  simpa using h.price R g y none

open Filter in
lemma gain (R : D.Ready) (h : Supply τ.roots a) {X} (g : τ.Good X)
    (y : tap D.y.sym ≤ X) (v) :
    (τ.enlarge (sites a)).gain (X + tray a) v = τ.gain X v := by
  unfold Trace.gain
  unfold limUnder
  refine congrArg _ (Filter.map_congr ?_)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with s nn
  simp only [Trace.gap, Test.add_dil, tray_dil, mul_zero]
  have z : tap D.y.sym ≤ X.dil s := by simpa using Test.dil_mono _ nn y
  rw [h.p R (g.dil _) z, h.price R (g.dil _) z]

lemma step (R : D.Ready) (h : Supply τ.roots a) {A B} (g : τ.Ready A B)
    (y : tap D.y.sym ≤ order A B) :
    (τ.enlarge (sites a)).step A (B + tray a) = (τ.step A B).enlarge (sites a) := by
  have e : order A (B + tray a) = order A B + tray a := by simp [order, add_assoc]
  apply Trace.ext
  · rfl
  · simp only [rows_step,rows_enlarge,charge,e,h.p R g.order y]
  · funext; rw [earned_step,e,h.gain R g.order y]; rfl

lemma H (R : D.Ready) (h : Supply τ.roots a) {X} (g : τ.Good X)
    (y : tap D.y.sym ≤ X) {F : Type} {f : E.Ω → F} (l : τ.Live X f) :
    (τ.enlarge (sites a)).H (X + tray a) f = τ.H X f := by
  have z := h.p R (g.read l 1)
    ((show tap D.y.sym ≤ X.stamp 0 from Test.stamp_mono _ y).trans Test.fst_le)
  simpa [Trace.H,add_right_comm] using z

end Supply

namespace Stage

variable {S T : D.Stage}

lemma Safe.slide (g : S.Safe) (m : x ∈ S.box) (t) : S.τ.Good (S.slide x t) :=
  g.good.transfer (.blind (by rw [S.slide_stamp m, foot_stamp]))
    (.blind (by rw [S.slide_stamp m, foot_stamp]))

lemma Safe.plus (R : D.Ready) (g : S.Safe) (h : Supply S.τ.roots a) :
    (S.plus a).Safe where
  good := by rw [foot_shift S (g.dis h)]; exact h.good R g.good S.y_foot
  y := S.τ.left_sub _ g.y
  typed _ m := (Finset.mem_union.mp m).elim (g.typed _) (fun j => (h.fresh _ j).typed R)
  sites := by rw [box_plus, sites_union, τ_plus, roots_enlarge]; exact Finset.union_subset_union g.sites le_rfl

lemma Safe.opens (R : D.Ready) (g : S.Safe) (o : S.Opens T) : T.Safe := by
  obtain ⟨_,h,rfl⟩ := o; exact g.plus R h

end Stage
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
