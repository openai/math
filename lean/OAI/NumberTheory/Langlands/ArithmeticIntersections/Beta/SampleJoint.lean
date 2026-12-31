module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.RampAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Speed
public import OAI.NumberTheory.Langlands.Jensen.MarkOn
public import OAI.NumberTheory.Langlands.Rack.TransferAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Freeze
import OAI.NumberTheory.Langlands.Jensen.MarkMotion

/-!
# Finite Jensen test on samples

Take any path starting at a constant, constant speed (uniform in disk),
endpoint marked, endpoint constant on small subdisks of the smaller
core disk. Choose a chamber with inner samples sufficiently deep. At
evaluations we obtain the joint finite Jensen test with all static ramps,
including on every fitting belt.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta
open Mixed BLine Jensen

variable {p : Nat.Primes} {a : Params p} [IsAlgClosed (C p)] {D : Chamber a}

lemma Speed.mark {P : Ac.{0}} [Tensor P] [Rows P]
    [Rack.NatTransferWorks.{0,0}] [Rack.TransferAPI.{0,0}]
    {S : LMS P} {g : Rack.Gens S (C p)} {A : Row P}
    {x : C p → ℝ → S A} {M} {o : S A} (h : Speed a M o x)
    (hm : MarkOn S D.box.trunk g (fun z => x z M)) :
    MarkOn S D.box.trunk g (fun z => x z (D.H z)) := by
  have hheight {z} (hz : pt z ∈ D.box.trunk) :
      D.H z ∈ Set.Icc 0 M :=
    ⟨(D.heights hz).1.le, (D.heights hz).2.trans h.peak⟩
  have ht : HarmOn D.box.trunk (fun z => D.H z / M) := by
    simp only [div_eq_inv_mul]
    exact (D.harm.mono D.box.trunk_subset).const_mul _
  have ht01 z (hz : pt z ∈ D.box.trunk) : D.H z / M ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (hheight hz).1 h.top_pos.le, (div_le_one h.top_pos).mpr (hheight hz).2⟩
  refine ((MarkOn.const o).interp hm ht ht01 ?_).congr D.box.isOpen_trunk ?_
  · obtain ⟨c,hc⟩ := h.end_const
    apply (harmOn_const (c ^ 2)).congr
    intro v hv
    filter_upwards [v.tendsto_pt_cn.eventually (D.box.isOpen_trunk.mem_nhds hv)] with z hz
    rw [hc z (D.trunk_disk hz)]
  · exact fun z hz => (h.interp_eq (D.trunk_disk hz) (hheight hz)).symm

variable {B : Base} [LMS.RevalueAPI.{0}] {s : Spindle B.R}

/-- All finite-sample primitives of two kinds, given an auxiliary marking. -/
inductive InSamples (s : Spindle B.R) (m : Marking B) (D : Chamber a)
    (e : (B.prime p).Eval) :
    (A : Row B.R.B) → (D.Site → e.system A) → Prop where
  | path {A} {x : C p → ℝ → e.system A} {M o ε}
      (h : Speed a M o x)
      (hm : MarkOn e.system D.box.trunk (m p e (Study.line _) D.box.trunk)
        (fun z => x z M))
      (hw : Width a ε (fun z => x z M))
      (hr : ∀ v, D.r v < ε) :
      InSamples s m D e A (fun i => x (D.location i) (D.height i))
  | ramp {L : Belt p s} (h : L.Fits a)
      (hv : e.Picks (B.place L.b.F (.finite L.b.v))) (hx) :
      InSamples s m D e _ (D.frozen (L.static e hx))

def samples (s : Spindle B.R) (m : Marking B) (D : Chamber a)
    (e : (B.prime p).Eval) : Rack.Gens e.system D.Site :=
  fun A => {x | InSamples s m D e A x}

namespace RampWorks

variable {T : PlaceTower} {d : Flow B s}
    (w : RampWorks d T p)

include w

lemma trunk_domain (D : Chamber a) : (Study.line (C p)).Domain D.box.trunk :=
  ⟨w.admissible, D.box.isOpen_trunk, Set.subset_univ _⟩

lemma trunk_mem {e : (B.prime p).Eval} {L : Belt p s} {ι}
    (h : L.Allows T a e ι) (D : Chamber a) (hx) :
    (fun z => L.ramp d e ι hx z (D.H z)) ∈
      ramps d T p e (Study.line (C p)) D.box.trunk (L.X.row hx) := by
  simpa only [Chamber.lift, add_zero, D.pad_zero] using
    h.ramp_mem d D hx ⟨le_rfl, a.margin_pos.le⟩ (Set.Subset.refl _) (w.reg D 0)

end RampWorks

variable [Rack.NatTransferWorks.{0,0}] [Rack.TransferAPI.{0,0}]

/-- Marking hosts ramps for this spindle. -/
def Hosts (p : Nat.Primes) [IsAlgClosed (C p)] (n : Marking B) (s : Spindle B.R) : Prop :=
  ∃ (T : PlaceTower) (d : Flow B s), RampWorks d T p ∧ ramps d T ≤ n

lemma Hosts.berg {n : Marking B} (hosts : Hosts p n s) (j : n.JointAt p)
    (dom : (Study.line (C p)).Domain D.box.trunk) {m} (le : m ≤ n)
    {e : (B.prime p).Eval} {A} {y} (hy : y ∈ samples s m D e A) :
    Berg D.center_mem (n p e (Study.line _) D.box.trunk) y := by
  obtain ⟨_,_,w,r⟩ := hosts
  have on := j e dom
  cases hy with
  | path h hm hw hr =>
    exact ⟨_, (h.mark hm).of_le (le _ _ _ _), h.link D hr hw⟩
  | ramp h hv hx =>
    obtain ⟨ι, hi⟩ := w.allows h hv
    exact ⟨_, on.markOn (r _ _ _ _ _ (w.trunk_mem hi D hx)),
      (w.returns hi D hx).link (w.continuous h e hx)⟩

/-- Also mixed across all hosted spindles. -/
lemma samples_mix {n : Marking B} (j : n.JointAt p) (D : Chamber a)
    (dom : (Study.line (C p)).Domain D.box.trunk)
    (e : (B.prime p).Eval) :
    Rack.Joint D.test e.system (fun A => {x |
      ∃ s, Hosts p n s ∧ ∃ m ≤ n, x ∈ samples s m D e A}) := by
  apply (joint_bergs D.center_mem (j e dom)).mono
  rintro _ _ ⟨_,w,_,le,hy⟩
  exact w.berg j dom le hy

lemma RampWorks.joint_samples {T} {d : Flow B s} (w : RampWorks d T p) {m}
    (j : Marking.JointAt (d.marking T ⊔ m) p)
    (D : Chamber a) (e : (B.prime p).Eval) :
    Rack.Joint D.test e.system (samples s m D e) :=
  (samples_mix (w.has m j) D (w.trunk_domain D) e).mono
    fun _ _ h => ⟨s, ⟨_,_,w,le_sup_left⟩, m, le_sup_right, h⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta
