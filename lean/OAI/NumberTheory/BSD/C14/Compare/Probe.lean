module

public import OAI.NumberTheory.BSD.C14.Register.Frames
public import OAI.NumberTheory.BSD.C03.TensorMaps
import OAI.NumberTheory.BSD.C14.Register.API
import OAI.NumberTheory.BSD.Cat.Exact

/-!
# Natural probes

This factors out the naturality needed in comparison. A probe is a cut
on B ⊗ N depending on a list of input flags on the spectator N.
We restrict its laws to `Fit` (input neutral steps on a finite register).

The two laws are:

* `pass`: any integral arrow taking input levels into the corresponding
  levels takes the probe into the corresponding probe;
* `extend`: inert extension by an additional spectator.

The **same** laws will drive bank action, contraction of support,
external addition, **and** marker sampling. We'll verify them for a
family of probes from any loom.
-/

@[expose] public section

noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen


namespace OAI.NumberTheory.BSD.C14.Compare

variable {A : AC} {κ : Type*}

/-- Allowable inputs. -/
structure Fit (N : A.Bundle) (x : κ → F N.DCut) : Prop where
  neutral : N.Neutral
  pos : 0 < N.rank
  simple k : Simple (x k)
  clear k t : N.DClear (cut (x k) t)

theorem Fit.shift {N : A.Bundle} {x : κ → F N.DCut} (hx : Fit N x) (c : ℝ) :
    Fit N (fun k => shift (x k) c) where
  neutral := hx.neutral
  pos := hx.pos
  simple k := (hx.simple k).shift c
  clear k t := by rw [cut_shift]; exact hx.clear k _

variable [A.Tensor]

abbrev Probe (B : A.Bundle) (κ : Type*) :=
  ∀ N : A.Bundle, (κ → F N.DCut) → (B ⊗ᵦ N).DCut

namespace Probe
variable {B N M : A.Bundle}

structure Law (q : Probe B κ) : Prop where
  pass {N M : A.Bundle} {x y} (hx : Fit N x) (hy : Fit M y) (f : N ⟶ᵦ M) :
    (∀ k t, f.fiber.dmap (cut (y k) t) ≤ cut (x k) t) →
    (B.fiber.id ⊗ₕ f.fiber).dmap (q M y) ≤ q N x
  extend {N M : A.Bundle} {x y} (hx : Fit N x) (hy : Fit (N ⊗ᵦ M) y)
      (hM : M.Neutral) (hm : 0 < M.rank) :
    (∀ k t, cut (y k) t = cut (x k) t ⊗ᵈ ⊤) →
    (B.fiber.assoc N.fiber M.fiber).hom.dmap (q (N ⊗ᵦ M) y) = q N x ⊗ᵈ ⊤

variable {q : Probe B κ} (h : q.Law)
include h

theorem Law.iso {x y} (hx : Fit N x) (hy : Fit M y) (e : N ≅ᵦ M)
    (he : ∀ k t, e.fiber.hom.dmap (cut (y k) t) = cut (x k) t) :
    (B.fiber.id ⊗ₕ e.fiber.hom).dmap (q M y) = q N x := by
  refine le_antisymm (h.pass hx hy e.hom fun k t => (he k t).le) ?_
  let i := (Iso.refl B.fiber).tens e.fiber
  change q N x ≤ i.dmapIso _
  rw [← i.dmapIso.symm_apply_le, i.dmapIso_symm_apply, i.dcomap_eq]
  dsimp only [i]
  rw [Iso.tens_symm, Iso.symm_refl]
  refine h.pass hy hx e.symm.hom ?_
  intro k t
  rw [← he]
  change e.fiber.symm.hom.dmap _ ≤ _
  rw [← e.fiber.dcomap_eq, e.fiber.dcomap_dmap]

theorem Law.mono {x y} (hx : Fit N x) (hy : Fit N y)
    (hl : ∀ k, x k ≤ y k) : q N x ≤ q N y := by
  have r := h.pass hy hx N.id fun k t => by
    change N.fiber.id.dmap _ ≤ _
    rw [Hom.id_dmap]
    exact cut_mono (hl k) t
  change (B.fiber.id ⊗ₕ N.fiber.id).dmap _ ≤ _ at r
  simpa only [id_tens_id, Hom.id_dmap] using r

end Probe

/-- Flag probes, also commuting with constant shifts. -/
abbrev Rule (B : A.Bundle) (κ : Type*) :=
  ∀ N : A.Bundle, (κ → F N.DCut) → F (B ⊗ᵦ N).DCut

namespace Rule

variable {B : A.Bundle}

def level (R : Rule B κ) (t : ℝ) : Probe B κ :=
  fun N x => cut (R N x) t

structure Law (R : Rule B κ) : Prop where
  probe (t : ℝ) : (R.level t).Law
  shift {N : A.Bundle} {x} (hx : Fit N x) (c : ℝ) :
    R N (fun k => shift (x k) c) = shift (R N x) c

end Rule
end OAI.NumberTheory.BSD.C14.Compare

namespace OAI.NumberTheory.BSD.C14.Frames.Frame

open Compare

variable {A : AC} [A.Tensor] {κ : Type*}
  {w : Word A} {K : Frames w}
  {N M : A.Bundle} {n m : Sites A} (r : K.Frame N n)

/-- Read a bank list in this frame. -/
def inputs (f : κ → K.B.X) : κ → F N.DCut :=
  fun k => r.unlift (f k)

variable {f : κ → K.B.X} (hf : ∀ k, K.B.Step n (f k))
include hf

theorem lift_inputs (k : κ) :
    r.lift (r.inputs f k) = f k :=
  r.lift_unlift (hf k).supp

theorem inputs_fit : Fit N (r.inputs f) := by
  have h (k : κ) : K.B.Step n (r.lift (r.inputs f k)) := by
    rw [r.lift_inputs hf]
    exact hf k
  exact ⟨r.neutral, r.pos, fun k => ((r.step_lift _).mp (h k)).2,
    fun k => ((r.step_lift _).mp (h k)).1⟩

theorem send_inputs (k : κ) (t : ℝ) :
    r.send (cut (r.inputs f k) t) = cut (f k) t := by
  rw [← r.cut_lift, r.lift_inputs hf]

theorem inputs_iso (s : K.Frame M n) (k : κ) (t : ℝ) :
    (r.iso s).fiber.hom.dmap (cut (s.inputs f k) t) = cut (r.inputs f k) t := by
  apply r.send_injective
  rw [r.send_iso_dmap, s.send_inputs hf, r.send_inputs hf]

theorem inputs_tens (s : K.Frame M m) (d : Disjoint n m) (k : κ) (t : ℝ) :
    cut ((r.tens s d).inputs f k) t = cut (r.inputs f k) t ⊗ᵈ ⊤ := by
  apply (r.tens s d).send_injective
  rw [send_inputs _ (fun i => (hf i).mono Finset.subset_union_left), r.tens_send_left,
    r.send_inputs hf]

theorem inputs_tens_right (s : K.Frame M m) (d : Disjoint m n) (k : κ) (t : ℝ) :
    cut ((s.tens r d).inputs f k) t = ⊤ ⊗ᵈ cut (r.inputs f k) t := by
  apply (s.tens r d).send_injective
  rw [send_inputs _ (fun i => (hf i).mono Finset.subset_union_right), s.tens_send_right,
    r.send_inputs hf]

theorem inputs_shift (c : ℝ) :
    r.inputs (fun k => shift (f k) c) = fun k => shift (r.inputs f k) c := by
  funext k
  apply r.lift_injective
  rw [r.lift_inputs (fun i => (hf i).shift c), r.lift_shift, r.lift_inputs hf]

omit hf in
theorem inputs_cast (e : n = m) (f : κ → K.B.X) :
    (r.cast e).inputs f = r.inputs f := by
  subst m
  rw [cast_self]

end OAI.NumberTheory.BSD.C14.Frames.Frame

namespace OAI.NumberTheory.BSD.C14.Compare.Probe.Law

variable {A : AC} [A.Tensor] {κ : Type*}
  {w : Word A} {K : Frames w}
  {B N M : A.Bundle} {q : Probe B κ} (h : q.Law)
  {n m : Sites A} (r : K.Frame N n)
  {f : κ → K.B.X} (hf : ∀ k, K.B.Step n (f k))
include h hf

theorem inputs_tens (s : K.Frame M m) (d : Disjoint n m) :
    (B.fiber.assoc N.fiber M.fiber).hom.dmap (q _ ((r.tens s d).inputs f)) =
      q N (r.inputs f) ⊗ᵈ ⊤ :=
  h.extend (r.inputs_fit hf)
    ((r.tens s d).inputs_fit (fun k => (hf k).mono Finset.subset_union_left))
    s.neutral s.pos (r.inputs_tens hf s d)

theorem inputs_iso (s : K.Frame M n) :
    (B.fiber.id ⊗ₕ (r.iso s).fiber.hom).dmap (q M (s.inputs f)) =
      q N (r.inputs f) :=
  h.iso (r.inputs_fit hf) (s.inputs_fit hf) _ (r.inputs_iso hf s)

end OAI.NumberTheory.BSD.C14.Compare.Probe.Law
