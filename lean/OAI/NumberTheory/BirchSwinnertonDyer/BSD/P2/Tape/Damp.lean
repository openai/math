module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.VoiceAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Depth.Length
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Gap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Depth.Gap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Face
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Neutral
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Quotient

/-!
# Reduced eval and vanishing

Use the actual kernel of reduced evaluation. When comparison
has no defect at the depth in question, this is the
specialization of the profile kernel.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter MeasureTheory
open scoped Topology

namespace BSD.P2.Tape
open H SharedCat
variable {A : Arith}

variable {d : Depth A}

/-- Kernel of reduced evaluation. -/
def muted (T : Tape A) (d : Depth A) (w : ℝ) (p : Profile) :
    Subobject (d.red (T.obj w)) :=
  Subobject.pull (d.redMap (T.eval w p)) ⊥

lemma muted_eq_kernel (T : Tape A) (d : Depth A) (w : ℝ) (p : Profile) :
    T.muted d w p = kernelSubobject (d.redMap (T.eval w p)) := Subobject.pull_bot _

variable {T : Tape A} {p q : Profile} {w v : ℝ}

lemma muted_pull :
    T.muted d w p =
      (kernelSubobject (d.redMap (T.toSlot w p))).pull (d.redMap (faceπ _)) := by
  rw [muted, eval, d.redMap_comp, Subobject.pull_comp, Subobject.pull_bot]

private lemma spec (T : Tape A) (p : Profile) (d : Depth A) (w) :
    d.spec (T.kernel w p) = Subobject.pull (d.redMap (faceπ (T.kernel w p))) ⊥ := by
  rw [Subobject.pull_bot, d.redMap_kernel_epi, faceπ, Subobject.kernel_proj]
  rfl

lemma spec_le_muted (T : Tape A) (d : Depth A) (w p) :
    d.spec (T.kernel w p) ≤ T.muted d w p := by
  rw [spec, muted_pull]
  exact Subobject.pull_mono _ bot_le

lemma muted_eq_spec (h : IsIso (d.redMap (T.toSlot w p))) :
    T.muted d w p = d.spec (T.kernel w p) := by
  rw [muted_pull, Subobject.kernel_eq_bot_iff.mpr inferInstance, ← spec]

lemma epi_red_eval (h : IsIso (d.redMap (T.toSlot w p))) :
    Epi (d.redMap (T.eval w p)) := by
  rw [eval, d.redMap_comp]
  infer_instance

lemma dist_muted_spec :
    dist (T.muted d w p) (d.spec (T.kernel w p)) =
      deg (Limits.kernel (d.redMap (T.toSlot w p))) := by
  rw [muted_pull, spec, (Torsion.isometry_pull _).dist_eq]
  rw [dist_bot_eq_size]
  exact deg_iso (kernelSubobjectIso _)

lemma push_proj_muted {e} (he : e ≤ d) :
    (T.muted d w p).push (Depth.proj he _) ≤ T.muted e w p := by
  rw [muted, muted, Subobject.push_le_iff_le_pull, ← Subobject.pull_comp, ← Depth.proj_naturality,
    Subobject.pull_comp]
  exact Subobject.pull_mono _ bot_le

variable [Shifts A] [H.Good A] [T.Good]

lemma Echo.muted_anti (hp : T.Echo p) (hq : T.Echo q) (le : q ≤ᵐ[volume] p) :
    T.muted d w p ≤ T.muted d w q := by
  rw [muted, muted, ← hp.eval_restrict hq le, d.redMap_comp, Subobject.pull_comp]
  exact Subobject.pull_mono _ bot_le

lemma Echo.muted_congr (hp : T.Echo p) (hq : T.Echo q) (eq : p =ᵐ[volume] q) :
    T.muted d w p = T.muted d w q :=
  le_antisymm (hp.muted_anti hq eq.ge) (hq.muted_anti hp eq.le)

lemma Echo.sum_dist_muted (hp : T.Echo p) (hw : p.mu ≤ w)
    {ι : Type*} {s : Finset ι} {D : ι → Depth A}
    (dis : (s : Set ι).Pairwise (fun i j => (D i).Coprm (D j))) :
    ∑ i ∈ s, dist (T.muted (D i) w p) ((D i).spec (T.kernel w p)) ≤
      deg (T.slot w p) := by
  have := hp.iso_generic_toSlot hw
  have := (hp.rational w).bundle_face
  simp only [dist_muted_spec]
  apply (Depth.sum_isogeny_loss _ dis).trans
  exact sub_le_self _ (by rw [deg_face]; exact neg_nonneg.mpr (cutDeg_nonpos _))

lemma Spoken.pull_radix_muted (hp : T.Spoken p) (r) (h : w ≤ v)
    (off : ∀ D, d.Coprm (A.shiftP r D)) :
    (T.muted d v p).pull (d.redMap (T.radix r w v)) = T.muted d w p := by
  have := hp.iso_red_slotRadix r h off
  rw [muted, muted, ← Subobject.pull_comp, ← d.redMap_comp, ← hp.eval_slotRadix r h,
    d.redMap_comp, Subobject.pull_comp, Subobject.pull_bot (d.redMap (T.slotRadix ..)),
    Subobject.kernel_eq_bot_iff.mpr inferInstance]

lemma Spoken.dist_muted_le (hp : T.Spoken p) (hq : T.Echo q) (le : q ≤ᵐ[volume] p) (d w) :
    dist (T.muted d w p) (T.muted d w q) ≤ (p.mu - q.mu) * d.cost := by
  have := hp.epi_slotRestrict hq le w
  rw [muted, muted, ← hp.eval_restrict hq le, d.redMap_comp, Subobject.pull_comp]
  apply (Torsion.dist_pull_le ..).trans
  rw [Subobject.pull_bot, dist_bot_eq_size', size_eq_subdeg, subdeg,
    deg_iso (kernelSubobjectIso _), deg_kernel,
    Subobject.image_eq_top_iff.mpr inferInstance, subdeg_top, d.deg_red, d.deg_red,
    hp.mass_slot, hq.mass_slot, sub_mul]

lemma Spoken.sum_dist_radix_muted (hp : T.Spoken p) (r) (h : w ≤ v)
    {ι : Type*} {s : Finset ι} {D : ι → Depth A}
    (dis : (s : Set ι).Pairwise (fun i j => (D i).Coprm (D j))) :
    ∑ i ∈ s, dist (T.muted (D i) w p)
      ((T.muted (D i) v p).pull ((D i).redMap (T.radix r w v))) ≤ (v-w) * p.nu := by
  have := hp.iso_generic_slotRadix r h
  refine le_trans (Finset.sum_le_sum ?_) ((Depth.sum_isogeny_loss (T.slotRadix r w v p) dis).trans ?_)
  · intro i _
    rw [muted, muted, ← Subobject.pull_comp, ← Depth.redMap_comp, ← hp.eval_slotRadix r h,
      Depth.redMap_comp, Subobject.pull_comp]
    apply (Torsion.dist_pull_le ..).trans
    rw [Subobject.pull_bot, dist_bot_eq_size', size_eq_subdeg, subdeg, deg_iso (kernelSubobjectIso _)]
  · rw [hp.slot_degree, hp.slot_degree, add_sub_add_right_eq_sub, ← sub_mul]

end BSD.P2.Tape

end OAI.NumberTheory.BirchSwinnertonDyer
