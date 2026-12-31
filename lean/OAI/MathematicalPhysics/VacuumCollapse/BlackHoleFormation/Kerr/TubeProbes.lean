module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Drum.TubeDrum
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Tube.Measure
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.KerrTest

/-!
# Bulk and slice probes

Use `t.bulk.probes` or `t.slice.probes` with `t : d.Time` specifying a prefix
respectively a slice. Bulk probe filters increase with prefix length.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr

set_option autoImplicit false
noncomputable section

open Set SmoothBranching.Ultra MeasureTheory Filter

lemma Test.probes_eq_of_ee {z : Zone} {μ ν : Test z} (h : Ev (μ.m = ν.m)) :
    μ.probes = ν.probes := by
  have hle {a b : Test z} (hab : Ev (a.m = b.m)) : a.probes ≤ b.probes := by
    rw [Filter.le_def]
    rintro S ⟨s,w,hs,hw,hp⟩
    exact ⟨s, w, (hab.and hs).mono fun ⟨e,h⟩ => by dsimp only; rw [e]; exact h,
      (hab.and hw).mono (fun ⟨e,h⟩ => by dsimp only; rw [e]; exact h), hp⟩
  exact le_antisymm (hle h) (hle (h.mono Eq.symm))

namespace Drum.Time
open SmoothBranching

variable {d : Drum}

def bulk (t : d.Time) : Test d.zone where
  m := d.tube.bulk t.val
  finite := by intro; infer_instance
  lives := d.tube.ae_bulk.mono fun _ h => t.dom_sub h

def slice (t : d.Time) : Test d.zone where
  m := d.tube.slice t.val
  finite := by intro; infer_instance
  lives := d.tube.ae_slice.mono fun _ h => t.face_sub h

lemma bulk_mem (t : d.Time) : ∀ᶠ p in t.bulk.probes, Ev (p.x.val ∈ d.tube.dom t.val) :=
  t.bulk.of_ae (P := fun z => z ∈ d.tube.dom t.val) (.of_forall d.tube.ae_bulk)

lemma slice_mem (t : d.Time) : ∀ᶠ p in t.slice.probes, Ev (p.x.val ∈ d.tube.face t.val) :=
  t.slice.of_ae (P := fun z => z ∈ d.tube.face t.val) (.of_forall d.tube.ae_slice)

variable {s t : d.Time}

lemma slice_ee (he : Ev (s.val = t.val)) : s.slice.probes = t.slice.probes :=
  Test.probes_eq_of_ee (he.mono (fun e => congrArg d.tube.slice e))

lemma bulk_prefix (h : s ≤ t) {P : Probe d.zone → Prop} :
    (∀ᶠ p in s.bulk.probes, P p) ↔
      ∀ᶠ p in t.bulk.probes, Ev (p.x.val 0 ≤ s.val) → P p := by
  let u : Hy (Set (V 4)) := {z | z 0 ≤ s.val}
  have he : Ev (s.bulk.m = (t.bulk.restrict u).m) :=
    (le_iff.mp h).mono fun h => (d.tube.bulk_restrict h).symm
  rw [Test.probes_eq_of_ee he]
  exact t.bulk.probes_restrict_iff (u := u)
    (.of_forall (measurableSet_le (measurable_pi_apply _) measurable_const))

lemma bulk_mono (h : s ≤ t) : s.bulk.probes ≤ t.bulk.probes :=
  tendsto_id'.mp (fun {_} hP => (bulk_prefix h).mpr
    (Filter.Eventually.mono hP fun _ h _ => h))

@[simp] lemma bulk_zero : (0 : d.Time).bulk.probes = ⊥ := by
  have hae : Ev (∀ᵐ _ ∂(0 : d.Time).bulk.m, False) := by
    apply Ev.of_forall
    intro i
    change ∀ᵐ _ ∂d.tube.bulk 0, False
    simp
  exact eventually_false_iff_eq_bot.mp
    (((0 : d.Time).bulk.of_ae (P := fun _ => False) hae).mono fun _ h => ev_const.mp h)

end Drum.Time

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr
