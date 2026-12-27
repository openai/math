module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Local
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Flights
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.BoardFrame

/-!
# Edge sheets
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
open _root_.CategoryTheory CategoryTheory P2 SharedCat

structure Route {C : Context} {W : WX C} (i j : W.I) (E : Cut Seam) : Prop where
  ne : i ≠ j
  compact : E.val.Compact

variable {C : Context} {W : WX C}

abbrev seamCut (W : WX C) (E : Cut Seam) : Cut W.S :=
  ⟨Ctrl.const _ E.val,fun _ => E.2⟩

abbrev edge (i j : W.I) (E : Cut Seam) : Cut W.T :=
  LegTwist.edgeCut i j (seamCut W E)

namespace Route

variable {i j : W.I} {E : Cut Seam} (r : Route i j E) (m : Msg)

include r

omit r in
lemma edge_rev (i j : W.I) (E : Cut Seam) :
    edge i j (revCut E) = edge j i E :=
  LegTwist.edgeCut_rev i j (seamCut W E)

lemma flip : Route j i (revCut E) := ⟨r.ne.symm,r.compact.transpose⟩

lemma capped : W.edgeRule (seamCut W E) :=
  (Seam.Capped.of_edge r.compact).const _

lemma forest (s) : W.Forest false [edge i j E,m.q W i s] := by
  rw [← edge_rev]
  exact ⟨[j,i], fun v => if v = i then 0 else 1,
    .cons (.edge i (by simp [r.ne.symm]) (.seam _ r.flip.capped))
      (by simp [r.ne.symm]) (.cons (.mark (.pin _)) (by simp) .nil)⟩

variable [Subsingleton W.α]

abbrev joint (s : Cut ℝ) : Sheet W :=
  .ofForest _ (r.forest m s)

lemma reach (s : Cut ℝ) : (m.line i s).Edge (r.joint m s) :=
  W.station.restr (List.subset_cons_of_subset _ (.refl _))

lemma dials (s : Cut ℝ) : m.DialsAll (r.joint m s) i s :=
  (m.dialsAll_iff ..).mpr (r.reach m s)

lemma killed (s : Cut ℝ) (w : W.Probe) :
    w.sense.Killed ((r.joint m s).page w).ps (LegTwist.edgeCut i j E) := by
  apply w.sense.killed
  have e : (w.tw W.dial).cut (edge i j E) = LegTwist.edgeCut i j E :=
    W.tw_edgeCut ..
  rw [← e]
  exact List.mem_cons_self

lemma dials_bridge {s h : Cut ℝ} (g : Bridges m.p E s h) :
    m.DialsAll (r.joint m s) j h := by
  intro w
  have k : w.sense.Killed ((r.joint m s).page w).ps (STw.ordPin w.p i (m.depthCut s)) :=
    (r.dials m s w).killed (List.mem_singleton_self _)
  have k' := w.sense.killed_pin_guard r.ne (r.killed m s w) k (g := m.depthCut h)
    ((Seam.costPin_pole ..).mpr ⟨(m.depthCut s).2,(Pole.isPin_atBase _).smul _,g⟩)
  exact w.sense.restr_cons.mpr ⟨k',w.sense.restr_nil _⟩

lemma bridge {s h : Cut ℝ} (g : Bridges m.p E s h) :
    (m.line j h).Edge (r.joint m s) :=
  (m.dialsAll_iff ..).mp (r.dials_bridge m g)

lemma shorten {s h : Cut ℝ} (l : s ≤ h) :
    (r.joint m h).Edge (r.joint m s) :=
  W.station.restr_of_le (by
    intro p hp
    rcases List.mem_cons.mp hp with rfl|hp
    · exact ⟨_,List.mem_cons_self,le_rfl⟩
    cases List.mem_singleton.mp hp
    exact ⟨_,.tail _ (.head _),m.q_mono i l⟩)


lemma stripe (t : W.T) (s h : Cut ℝ) :
    QSlot.Stripe t (t + (m.q W i h).val) (r.joint m s).ps
      (r.joint m (s+h)).ps (r.joint m h).ps :=
  .perm (.tail rfl (m.q_add i s h).symm)
    (.swap ..) (.swap ..) (.swap ..)

lemma fresh (t : W.T) (s : Cut ℝ) {b : Cut Pole}
    (k : apart (m.depthCut s).val b.val) (x : Wrd W.I) {u}
    (e : t + (monoCut i b).val = u) (h : (r.joint m s).Turn t (r.joint m s) u) :
    IsIso (h.ink x) :=
  h.fresh i k (.tail _ (.head _)) e x

end Route
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
