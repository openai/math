module

public import OAI.NumberTheory.BSD.RADCOM.C11.World.Test
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Blend
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Column
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Basic
import OAI.NumberTheory.BSD.RADCOM.C05.EI.FormPos

/-!
# Matrix-chart laws

`MatrixLaw` asks the scalar `Law` on probes.
Obtain it on all PSD tests via `Blend`. Thus we may also
pass integrality, tightness, etc., by generic `Blend` API;
see also `PSDTest` calculus for plane charts.

* `MatrixLaw.law`: matrix-valued degree law
* `MatrixLaw.test`: chart law for PSD tests

`Energy.Form.exists_sum_probe_ne`: decomposition into nonempty sum.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open Energy Sheet

variable {Bs : Blocks} {v : Dims Bs}

theorem Energy.Form.exists_sum_probe_ne {X : Form v} (hx : 0 ≤ X) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (p : ι → Probe v),
      X = ∑ i, (p i).sq := by
  obtain ⟨p, hp⟩ := Form.exists_sum_probe hx
  obtain ⟨z, hz⟩ := Form.exists_sq_probe_zero v
  refine ⟨Option (Σ i, v i), inferInstance, inferInstance, fun i => i.elim z p, ?_⟩
  simpa only [Fintype.sum_option, Option.elim_none, Option.elim_some, hz, zero_add] using hp

namespace Chart

variable {C : Sheet} {S : Shell C} {W : C.Ob}

namespace Blend
variable {ι : Type*} [Fintype ι] [Nonempty ι] {w : ι → ℝ}

theorem columns {c : Chart W.columnShell ℝ} {cs : ι → Chart W.columnShell ℝ}
    (h : c.Blend w cs) (hs : ∀ i, (cs i).Columns) : c.Columns where
  inc A j := h.integral fun i => (hs i).inc A j
  pr A j := h.integral fun i => (hs i).pr A j

theorem same_D {T : Shell C} {c : Chart S ℝ} {cs : ι → Chart S ℝ}
    {d : Chart T ℝ} {ds : ι → Chart T ℝ} {A B}
    (h : c.Blend w cs) (k : d.Blend w ds)
    (hs : ∀ i, ((cs i).D A).Same ((ds i).D B)) :
    (c.D A).Same (d.D B) := by
  have iff (x) : c.Reg A x ↔ d.Reg B x :=
    let i := Classical.arbitrary ι
    (h.reg i).trans (((hs i).iff x).trans (k.reg i).symm)
  refine ⟨iff, fun {x} hx => ?_⟩
  refine (h.deg hx).trans (Eq.trans ?_ (k.deg ((iff _).mp hx)).symm)
  exact Finset.sum_congr rfl fun i _ =>
    congrArg (w i * ·) ((hs i).eq ((h.reg i).mp hx))

end Blend

@[expose] def MatrixLaw (c : Chart S (Form v)) : Prop :=
  ∀ p, (c.probe p).Law

namespace MatrixLaw
section
variable {c : Chart S (Form v)} (h : c.MatrixLaw)
include h

theorem probe (p) : (c.probe p).Law := h p

variable {X : Form v}

theorem blend {ι : Type*} [Fintype ι] {p : ι → Probe v}
    (hx : X = ∑ i, (p i).sq) :
    (c.test X).Blend 1 (fun i => c.probe (p i)) := by
  refine Blend.of_sum (fun i => h _) (fun _ => Iff.rfl) ?_
  intro _ _ _
  simp only [deg_test, hx, map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => Form.sq_dot (p i).idx (p i).vec _

theorem exists_blend (hx : 0 ≤ X) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (p : ι → Probe v),
      (c.test X).Blend 1 (fun i => c.probe (p i)) := by
  obtain ⟨ι, fin, ne, p, hp⟩ := Form.exists_sum_probe_ne hx
  exact ⟨ι, fin, ne, p, h.blend hp⟩

theorem test (hx : 0 ≤ X) : (c.test X).Law :=
  let ⟨_, _, _, _, b⟩ := h.exists_blend hx
  b.law

variable {A B : S.F} {f : C.Arr}

theorem integral (hx : 0 ≤ X) (hf : ∀ p, (c.probe p).Integral A B f) :
    (c.test X).Integral A B f :=
  let ⟨_, _, _, _, b⟩ := h.exists_blend hx
  b.integral fun _ => hf _

theorem tight (hx : 0 ≤ X) (hf : ∀ p, (c.probe p).Tight A B f) :
    (c.test X).Tight A B f :=
  let ⟨_, _, _, _, b⟩ := h.exists_blend hx
  b.tight fun _ => hf _

theorem isom (hx : 0 ≤ X) (hf : ∀ p, (c.probe p).Isom A B f) :
    (c.test X).Isom A B f :=
  let ⟨_, _, _, _, b⟩ := h.exists_blend hx
  b.isom fun _ => hf _

theorem full_test [C.Ab] (hx : 0 ≤ X) {q} (k : ∀ p, (c.probe p).Full q) :
    (c.test X).Full q :=
  let ⟨_, _, _, _, b⟩ := h.exists_blend hx
  b.full fun _ => k _

theorem test_sq (p : Probe v) : (c.test p.sq).Law := by
  rw [Chart.test_sq]
  exact h _

theorem test_zero : (c.test 0).Law := h.test le_rfl

variable {x y : C.Cut}

theorem ok (hx : c.Reg A x) : S.Ok A := h.test_zero.ok hx

theorem le (hx : c.Reg A x) : x ≤ (S.η A).full := h.test_zero.le hx

theorem full (a : S.Ok A) : c.Reg A (S.η A).full := h.test_zero.full a

theorem bot (a : S.Ok A) : c.Reg A ⊥ := h.test_zero.bot a

theorem inf (hx : c.Reg A x) (hy : c.Reg A y) : c.Reg A (x ⊓ y) :=
  h.test_zero.inf hx hy

theorem sup (hx : c.Reg A x) (hy : c.Reg A y) : c.Reg A (x ⊔ y) :=
  h.test_zero.sup hx hy

theorem deg_bot (a : S.Ok A) : c.deg A ⊥ = 0 := by
  apply Form.ext_probe
  intro p
  rw [map_zero]
  exact (h.test_sq p).deg_bot a

theorem supermod (hx : c.Reg A x) (hy : c.Reg A y) :
    c.deg A x + c.deg A y ≤ c.deg A (x ⊓ y) + c.deg A (x ⊔ y) := by
  refine Form.le_iff_probe.mpr fun p => ?_
  rw [map_add, map_add]
  exact (h.test_sq p).supermod hx hy

theorem law (a : S.Ok A) : (c.D A).Law :=
  ⟨h.sup, h.inf, h.bot a, h.deg_bot a, h.supermod⟩

theorem box (hx : c.Reg A x) (hy : c.Reg B y) :
    c.Reg (S.plus A B) ((S.η A).box (S.η B) x y) :=
  h.test_zero.box hx hy

theorem deg_box (hx : c.Reg A x) (hy : c.Reg B y) :
    c.deg (S.plus A B) ((S.η A).box (S.η B) x y) = c.deg A x + c.deg B y := by
  refine Form.ext_probe fun p => ?_
  rw [map_add]
  exact (h.test_sq p).deg_box hx hy

theorem d_plus (a : S.Ok A) (b : S.Ok B) :
    c.d (S.plus A B) = c.d A + c.d B := by
  refine Form.ext_probe fun p => ?_
  rw [map_add]
  exact (h.test_sq p).d_plus a b

end

theorem columns {c : Chart W.columnShell (Form v)} (h : c.MatrixLaw) {X} (hx : 0 ≤ X)
    (k : ∀ p, (c.probe p).Columns) : (c.test X).Columns :=
  let ⟨_, _, _, _, b⟩ := h.exists_blend hx
  b.columns fun _ => k _

end MatrixLaw
end Chart
end OAI.NumberTheory.BSD.RADCOM
