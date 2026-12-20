module

public import OAI.NumberTheory.BSD.RADCOM.C08.Core.Credit
public import OAI.NumberTheory.BSD.RADCOM.C08.Core.ActionBundle

/-!
# Drift credit

Core constraints moving under low-frequency translation. Stability
and consequences for regular cuts.
-/

@[expose] public section
set_option maxHeartbeats 60000
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet OAI.NumberTheory.HeckeWeil.AR Filter Topology Rotor

variable {W : Coh} {G : QGroup} {A : W.C.Ob}
variable {X Y U V : W.G.Cut} {q L M : ℝ}

namespace CoreAction

/-- Low translates at log-frequency `-n`. -/
def drift (Φ : CoreAction W G) (A : W.C.Ob) (X : W.G.Cut) : ℝ → W.G.Cut :=
  fun n => Φ.tr A X (Z.tau (-n))

/-- Credit for low translates of a core constraint U, within a
fixed base X at strike q. -/
structure DriftCredit (Φ : CoreAction W G) (A : W.C.Ob) (X : W.G.Cut) (q : ℝ)
    (U : W.G.Cut) (L : ℝ) : Prop where
  core : Φ.Core A U
  credit : Credit W A X q (Φ.drift A U) L

variable {Φ : CoreAction W G} [Φ.Basic]

namespace Core

lemma drift_visible (h : Φ.Core A X) : W.VisibleSeq A (Φ.drift A X) :=
  fun _ => (h.tr _).visible

lemma drift_cheap (h : Φ.Core A X) : W.Cheap A atTop (Φ.drift A X) :=
  h.cheap.comp Z.tendsto_tau_neg_early

lemma drift_inf (h : Φ.Core A X) (k : Φ.Core A Y) :
    Φ.drift A (X ⊓ Y) = Φ.drift A X ⊓ Φ.drift A Y :=
  funext fun _ => h.tr_inf k _

lemma drift_mono (h : Φ.Core A X) (k : Φ.Core A Y) (e : X ≤ Y) :
    Φ.drift A X ≤ Φ.drift A Y :=
  fun _ => (h.tr_le_tr k _).mpr e

end Core

lemma drift_full (Φ : CoreAction W G) [Φ.Basic] (a : W.Neutral A) :
    Φ.drift A (W.η.ob A).full = fun _ => (W.η.ob A).full :=
  funext fun _ => a.tr_full Φ _

namespace DriftCredit

lemma full (a : W.Neutral A) (X q) :
    Φ.DriftCredit A X q (W.η.ob A).full 0 :=
  ⟨a.core_full Φ, by rw [drift_full Φ a]; exact Credit.full a.bundle X q⟩

lemma inf (h : Φ.DriftCredit A X q U L) (k : Φ.DriftCredit A X q V M) :
    Φ.DriftCredit A X q (U ⊓ V) (L + M) where
  core := h.core.inf k.core
  credit := by
    rw [h.core.drift_inf k.core]
    exact h.credit.inf k.credit

lemma closed (Φ : CoreAction W G) [Φ.Basic] (A X q L) :
    IsClosed {U | Φ.DriftCredit A X q U L} := by
  rw [← closure_subset_iff_isClosed]
  intro U hu
  have hc : Φ.Core A U :=
    closure_minimal (fun _ h => h.core) (Φ.isClosed_core A) hu
  refine ⟨hc, Credit.of_approx hc.drift_visible (fun ε hε => ?_)⟩
  obtain ⟨V,(hv : Φ.DriftCredit A X q _ L),hd⟩ := Metric.mem_closure_iff.mp hu ε hε
  exact ⟨_, hv.credit, fun _ => (hc.dist_tr hv.core _).trans_le hd.le⟩

variable [W.Metric]

omit [Φ.Basic] in
lemma of_tendsto {ι : Type*} {m : Filter ι} [m.NeBot] {f : ι → ℝ}
    (h : ∀ i, Φ.DriftCredit A X (f i) U L) (ht : Tendsto f m (𝓝 q)) :
    Φ.DriftCredit A X q U L :=
  ⟨(h (Filter.nonempty_of_neBot m).some).core,
    Credit.of_tendsto (fun i => (h i).credit) ht⟩

lemma bound (h : Φ.DriftCredit A X q U L) (hq : 0 ≤ q)
    (hy : W.Reg A Y) (he : Y ≤ X) :
    W.deg A Y + q * len Y ≤ q * len U + L := by
  have p := h.credit.move (Ultrafilter.of_le atTop) hy.visible.seq (fun _ => he)
    (Pays.const hy _ q)
  have v := hy.visible.seq.inf h.credit.visible
  apply sub_le_iff_le_add.mp
  apply (p.bound v h.core.neutral).trans
  exact mul_le_mul_of_nonneg_left (le_of_tendsto' (v.tendsto_ulen _)
    (fun _ => (len_mono inf_le_right).trans_eq (h.core.len_tr _))) hq

lemma clip (h : Φ.DriftCredit A X q U L) (hy : W.Reg A Y)
    (he : Y ≤ X) (hu : W.Clear A U) :
    W.deg A Y + q * len Y ≤ W.deg A (Y ⊓ U) + q * len (Y ⊓ U) + L := by
  have p := h.credit.move (Ultrafilter.of_le atTop) hy.visible.seq (fun _ => he)
    (Pays.const hy _ q)
  rw [show Φ.drift A U = fun _ => U from funext fun _ => hu.tr Φ _] at p
  exact sub_le_iff_le_add.mp (Pays.bound_const p (hy.inf hu.reg).visible)

end DriftCredit
end CoreAction

lemma Rotor.gain_iff {T : Kernel W G} {R : Rotor W G} [R.action.Basic] {F : Profile G} :
    R.Gain T A F X U L ↔
      R.action.DriftCredit (T.obj * A) (W.cyl T.obj A (T.ker F) X) F.comass U
        (F.comass * L) :=
  ⟨fun h => ⟨h.core, h.core.drift_visible, fun hu hy he => h.move _ hu _ hy he _⟩,
   fun h => ⟨h.core, fun _ hu _ hy he _ => h.credit.move hu hy he⟩⟩

end OAI.NumberTheory.BSD.RADCOM
