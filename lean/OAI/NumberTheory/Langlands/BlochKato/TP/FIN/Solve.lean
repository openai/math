module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.DiskFork
import Mathlib.Tactic.Abel

/-!
Near engine theorem. Every valid edge obstruction is uniquely a period modulo
differences of read-zero vertices. The period is identified on disks by
the low horizontal reading. Boundedness returns to ordinary caps.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open Gauge Filter

variable {R : Type} [Ring R] {p : ℕ}

namespace Tail

variable {Y : Tail R p}

lemma split_disk (h : Y.g.DepthZ Y.deep Y.z) (l) (x : Y.Disk) :
    ∃ v w, x = Y.inc v + low p Y.turn l w := by
  obtain ⟨k,hk⟩ := Y.disk.some_ball x
  obtain ⟨v,-,w,e⟩ := low_in_disk h.iso h.complete l hk
  exact ⟨v,w,e⟩

/-- Pass from two-variable disk low ideal to the ordinary one,
without needing closedness of that ideal or saturation of the sum. -/
lemma low_pair (h : Y.g.DepthZ Y.deep Y.z) {l : List ℕ}
    {z' : Module.End R Y} {w} (hs : Y.Sync Y z' w)
    (comm : ∀ y, z' (Y.z y) = Y.z (z' y))
    {y v v'} (e : Y.inc y = low p Y.turn l v + low p w l v') :
    ∃ u u', y = low p Y.z l u + low p z' l u' := by
  have cw x : w (Y.turn x) = Y.turn (w x) :=
    (Y.sync_turn.comp hs).congr (hs.comp Y.sync_turn) comm x
  have ww x : w (low p Y.turn l x) = low p Y.turn l (w x) := low_comm p w cw _ _
  obtain ⟨u',a,rfl⟩ := split_disk h l v'
  have f : Y.inc (y - low p z' l u') = low p Y.turn l (v + low p w l a) := by
    have g : low p Y.turn l (low p w l a) = low p w l (low p Y.turn l a) :=
      low_comm p (low p Y.turn l) (fun x => (ww x).symm) _ _
    rw [map_sub,e,low_comm p Y.inc (fun x => (hs.inc x).symm),map_add,map_add,g]
    abel
  obtain ⟨u,hu⟩ := low_reflect h.iso h.complete h.toDepth.gauge_sep f
  exact ⟨u,u',sub_eq_iff_eq_add.mp hu⟩

end Tail

namespace Fork.Near

variable {F : Fork R p} {B : F.Beat} (H : Near B)
  {T : Type} {β : T → F.Y} {u : T → ℕ → F.X} (P : Pulse B β u)

include H

lemma t_low (x) :
    F.tD (low p F.X.turn B.l x) = low p B.w B.l (F.tD x) :=
  low_comm p F.tD (fun z =>
    (F.X.sync_turn.comp H.sync_t).congr (H.sync_t.comp H.sync_w) H.comm_t z) _ _

lemma r_low (x) :
    F.rD (low p F.X.turn B.l x) = low p F.Y.turn B.l (F.rD x) :=
  low_comm p F.rD (fun z =>
    (F.X.sync_turn.comp H.sync_r).congr (H.sync_r.comp F.Y.sync_turn) H.comm_r z) _ _

include P

lemma horizontal {x y} (eq : F.diff x = F.Y.inc y) (hy : y ∈ F.valid) :
    ∃ a, x - F.X.inc (u a 0) ∈ F.X.weight.adhere B.N := by
  obtain ⟨v,w,rfl⟩ := Tail.split_disk H.vertex B.l x
  have e : F.Y.inc (y - F.d v) =
      low p F.Y.turn B.l (-F.rD w) + low p B.w B.l (F.tD w) := by
    rw [map_sub,← eq,map_add,H.sync_d.inc,add_sub_cancel_left,map_neg,
      diff,LinearMap.sub_apply,H.t_low,H.r_low]
    abel
  obtain ⟨z,z',f⟩ := Tail.low_pair H.edge H.sync_w H.comm_z e
  obtain ⟨a,ha⟩ := P.horizontal v z z' (by rwa [← f,add_sub_cancel])
  exact ⟨a,by
    rw [add_sub_right_comm,← map_sub]
    exact Submodule.add_mem _ (F.X.weight.inc_adhere ha) (low_adhere H.low_mem w)⟩


/-- Period solution by passage from the approximants. -/
lemma period (a) : ∃ x, F.diff x = F.Y.inc (β a) ∧
    x - F.X.inc (u a 0) ∈ F.X.weight.adhere B.N := by
  have hc := (P.cauchy a).map F.X.weight.iso_inc.gain.bound
  obtain ⟨x,hx⟩ := F.X.weight.hat_complete _ hc
  refine ⟨x, sub_eq_zero.mp <| H.edge.sep_disk _ fun n k => ?_, fun k => ?_⟩
  · obtain ⟨m,j,hm⟩ := ((P.jets a n).and ((hx.map H.sync_d.gain.bound) k)).exists
    refine ⟨_,j,?_⟩
    rw [map_sub,← H.sync_d.inc,sub_sub_sub_cancel_right]
    rw [← neg_sub]
    exact Submodule.neg_mem _ hm
  · obtain ⟨m,hm⟩ := (hx k).exists
    refine ⟨_,P.nominal a m,?_⟩
    rw [map_sub,sub_sub_sub_cancel_right]
    rw [← neg_sub]
    exact Submodule.neg_mem _ hm

lemma modulo {x y} (eq : F.diff x = F.Y.inc y) (hc : y ∈ F.crossed) (a) :
    x - F.X.inc (u a 0) ∈ F.X.weight.adhere B.N ↔
    y - β a ∈ B.N.map F.d := by
  obtain ⟨v,hv,nv⟩ := H.period P a
  have e : F.diff (x - v) = F.Y.inc (y - β a) := by rw [map_sub,map_sub,eq,hv]
  constructor
  · intro hx
    have h := Submodule.sub_mem _ hx nv
    rw [sub_sub_sub_cancel_right] at h
    obtain ⟨w,hw,wv⟩ := H.bounded e (F.crossed.sub_mem hc (P.crossed a)) h
    exact ⟨w,hw,H.edge.inc_injective <| by rw [← H.sync_d.inc,wv,e]⟩
  · rintro ⟨w,hw,wv⟩
    have wx : F.X.inc w = x - v := H.diff_injective (by rw [H.sync_d.inc,wv,e])
    have h := Submodule.add_mem _ (F.X.weight.inc_adhere hw) nv
    rwa [wx,sub_add_sub_cancel] at h

/-- Engine theorem near. Every valid edge has unique period-coordinate
modulo differences of reading-zero vertices. -/
theorem solve {y} (hy : y ∈ F.valid) : ∃! a, y - β a ∈ B.N.map F.d := by
  obtain ⟨x,hx⟩ := H.solve_disk hy
  obtain ⟨a,ha⟩ := H.horizontal P hx hy
  refine ⟨a,(H.modulo P hx (H.crossed hy) _).mp ha, fun b hb => P.separate b a ?_⟩
  have h := Submodule.sub_mem _ ha ((H.modulo P hx (H.crossed hy) _).mpr hb)
  rw [sub_sub_sub_cancel_left, ← map_sub] at h
  exact (H.adhere_reflect _).mp h

end Fork.Near


end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
