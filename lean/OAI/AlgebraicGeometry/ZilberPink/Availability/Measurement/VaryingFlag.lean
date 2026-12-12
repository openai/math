module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.Measurement.Antipodal

/-! Reassembling the disk rule for a varying active flag. -/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid PadCalculus
open FlagInterpolation hiding ht Maps

variable [M : World] [Arith M] [BandRules M]
variable {k β : ★ ℝ} {a' : ★ Arena} {c : ℕ}

namespace OrientationData
variable (e : OrientationData k β a' c)
variable {I J : Type} [DecidableEq I] [Fintype I] [FrameIx I]
  [DecidableEq J] [Fintype J] [FrameIx J]
variable {P Q : ℕ} {F G : ModuleFlag (★ℂ) I} {F' G' : ModuleFlag (★ℂ) J}
variable {X : Case I} {Y : Case J}

open Set

def vault (P : ℕ) (X : Case I) :=
  Icc (act X.rack (padSections I (e.lo P))) (act X.rack (padSections I (e.hi P)))

lemma shelve (X : Case I) {x : e.Orb I} (h : x ∈ e.box P I) :
    act X.rack x ∈ e.vault P X :=
  ⟨(act X.rack).monotone h.1,(act X.rack).monotone h.2⟩

structure Tube (P : ℕ) (X : Case I) (K : Band) (R : ★ℝ)
    (x : ★ℂ → e.Orb I) : Prop where
  mem (z) : cnorm z ≤ R → x z ∈ e.box P I
  disk : e.DiskRep R (fun z => band K (act X.rack (x z)))

variable {K : Band} {R : ★ℝ}

lemma resolves (a : X.Costs k P) (w : Wide k (margin P) K) :
    Resolved K (act X.rack (padSections I (e.lo P))) (act X.rack (padSections I (e.hi P))) :=
  a.rack.resolved (e.focus_lo P) (e.focus_hi P) (e.lo_hi P) (w.2.mono (margin_covers _))

def rate (k : ★ℝ) (X : Case I) (K : Band) (d : ★ℝ) :=
  d + 2 * zoom (sLog k) (sLog (cnorm X.rack.val.det)) +
    2 * Nat.card I * K.right (sLog k)

lemma size_vault (a : X.Costs k P) (w : Wide k (margin P) K)
    {x : e.Orb I} (h : x ∈ e.box P I) :
    ValuedLattice.size (band K (act X.rack x)) = rate k X K (tally x) := by
  rw [show _ = _ from a.rack.focused (e.focus_lo P) (e.focus_hi P) h
    (w.2.mono (margin_covers _)), ht_act]
  rfl

variable {e}

namespace Tube
variable {x y v : ★ℂ → e.Orb I}

lemma const {x : e.Orb I} (m : x ∈ e.box P I) : e.Tube P X K R (fun _ => x) :=
  ⟨fun _ _ => m,.const ..⟩

lemma flip (hx : e.Tube P X K R x) : e.Tube P X K R (fun z => conj (x z)) := by
  refine ⟨fun z h => ?_, ?_⟩
  · have t := e.conj_mem (hx.mem z h)
    rw [e.conj_hi] at t; exact t
  obtain ⟨f,i,w⟩ := e.band_conj K I
  refine (hx.disk.push_inj i.inj).congr (fun z _ => ?_)
  rw [← w,e.conjugate]

variable (a : X.Costs k P) (w : Wide k (margin P) K) {d : ★ℝ}
include a w

lemma sup (hx : e.Tube P X K R x) (hy : e.Tube P X K R y)
    (eq : ∀ z, cnorm z ≤ R → v z = x z ⊔ y z)
    (cost : ∀ z, cnorm z ≤ R → tally (v z) = d) :
    e.Tube P X K R v := by
  have m z (h : cnorm z ≤ R) : v z ∈ e.box P I := by
    rw [eq z h]
    exact ⟨(hx.mem z h).1.trans le_sup_left,sup_le (hx.mem z h).2 (hy.mem z h).2⟩
  have p z (h : cnorm z ≤ R) :
      band K (act X.rack (v z)) = band K (act X.rack (x z)) ⊔ band K (act X.rack (y z)) := by
    rw [eq z h,map_sup]
    exact (e.resolves a w).band_sup (e.shelve _ (hx.mem z h)) (e.shelve _ (hy.mem z h))
  refine ⟨m,(hx.disk.sup hy.disk (d := rate k X K d) ?_).congr (fun z h => (p z h).symm)⟩
  intro z h
  rw [← p z h,e.size_vault a w (m z h),cost z h]

lemma inf (hx : e.Tube P X K R x) (hy : e.Tube P X K R y)
    (eq : ∀ z, cnorm z ≤ R → v z = x z ⊓ y z)
    (cost : ∀ z, cnorm z ≤ R → tally (v z) = d) :
    e.Tube P X K R v := by
  have m z (h : cnorm z ≤ R) : v z ∈ e.box P I := by
    rw [eq z h]
    exact ⟨le_inf (hx.mem z h).1 (hy.mem z h).1,inf_le_left.trans (hx.mem z h).2⟩
  have p z (h : cnorm z ≤ R) :
      band K (act X.rack (v z)) = band K (act X.rack (x z)) ⊓ band K (act X.rack (y z)) := by
    rw [eq z h,map_inf]
    exact (e.resolves a w).band_inf (e.shelve _ (hx.mem z h)) (e.shelve _ (hy.mem z h))
  refine ⟨m,(hx.disk.inf hy.disk (d := rate k X K d) ?_).congr (fun z h => (p z h).symm)⟩
  intro z h
  rw [← p z h,e.size_vault a w (m z h),cost z h]

lemma through {F : ★ℂ → ModuleFlag (★ℂ) I}
    (h : ∀ z, cnorm z ≤ R → Fits P (F z)) (t : Fits P G)
    (score : ∀ z, cnorm z ≤ R → (FlagInterpolation.ht (F z) : ★ℝ) = d)
    (row : e.Tube P X K R (fun z => e.row P (F z))) :
    e.Tube P X K R (fun z => e.blend P (F z) G) := by
  have j := e.generic.cuts P I
  have b : e.Tube P X K R (fun z => e.bright P (F z)) :=
    inf a w row (const (x := active (pulse k β) _ (padSections I (e.hi P)))
      ⟨le_active ..,j.active_le j.bound⟩)
      (fun z r => j.active_eq (e.row_box (h z r)))
      (fun z r => by rw [e.ht_bright (h z r),score z r])

  have m := e.row_box t
  have c : e.Tube P X K R (fun z => e.branch P (F z) G) :=
    sup a w b (const (x := e.dimmed P G)
      ⟨j.le_dormant m.1,(dormant_le ..).trans m.2⟩)
      (fun _ _ => rfl) (fun z r => by rw [e.ht_branch (h z r) t,score z r])
  exact sup a w c c.flip (fun _ _ => rfl)
    (fun z r => by rw [e.ht_blend (h z r) t,score z r])

end Tube

variable (e)

/-- Reduces the specializing-disk rule, on wide band, to its oriented low-row
analogue. -/
lemma flex {F : ★ℂ → ModuleFlag (★ℂ) I} {d : ℤ}
    (a : X.Costs k P) (w : Wide k (margin P) K)
    (h : ∀ z, cnorm z ≤ R → Fits P (F z))
    (score : ∀ z, cnorm z ≤ R → FlagInterpolation.ht (F z) = d)
    (row : e.DiskRep R (fun z => band K (act X.rack (e.row P (X.bare (F z)))))) :
    e.DiskRep R (fun z => e.meter.run K {X with F := F z}) := by
  have t z r := X.fits_bare (h z r)
  refine (Tube.through a w t a.unlit (d := d) ?_
      ⟨fun z r => e.row_box (t z r),row⟩).disk.congr (fun z r => ?_)
  · intro z r; rw [X.ht_bare (h z r),score z r]

  · rw [meter_run,e.weigh_eq (X := {X with F := F z}) ⟨h z r,a.dormant,a.gauge⟩]
    rfl

end OrientationData
end OAI.AlgebraicGeometry.ZilberPink.Availability
