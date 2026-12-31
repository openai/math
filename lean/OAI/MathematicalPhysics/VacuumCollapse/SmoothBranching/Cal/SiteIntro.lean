module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.SiteWorld
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCountable

/-!
# Header: construction and complements

An explicit constructor, further consequences, countability reminders.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal

set_option autoImplicit false
@[expose] public section

open Set Filter Geometry Bichar Cyl World
open scoped Topology ContDiff Matrix.Norms.Elementwise

/-! ## Complement to the strong transfer

No countability assumption needed.
-/

section
open SmoothBranching.Extensions

variable {ι : Type*} {l : Filter ι} {φ : Farm} {s : ι → Shell} {s₀ : Shell}

lemma StrongShell.coarsen (h : StrongShell φ l s s₀) :
    Coarsens l (fun L => StrongShell φ L s s₀) :=
  ((h.same.coarsen.and h.coated.coarsen).and (h.tends.coarsen.and h.tends_f.coarsen)).mono
    fun _ ⟨⟨a,b⟩,c,d⟩ => ⟨a,b,c,d⟩

lemma FaceConvergence.reindex {ι' : Type*} {L : Filter ι'} {f : ι' → ι}
    (h : FaceConvergence φ l s s₀) (hf : Tendsto f L l) :
    FaceConvergence φ L (s ∘ f) s₀ where
  sheet x hx := (h.sheet x hx).reindex hf
  src x hx := (h.src x hx).reindex hf
  sink x hx := (h.sink x hx).reindex hf
  red x hx := (h.red x hx).reindex hf
  rates := h.rates.comp hf
  κ := h.κ.comp hf
  k := h.k.comp hf

end

section
variable [SiteCore]

namespace Header

variable [HeaderStrong] {ι : Type} {l : Filter ι} {φ : Farm} {r : ℝ} {s : ι → Shell} {s₀ : Shell}
    (h : Header φ r s₀) (ht : StrongShell φ l s s₀)
include h ht

lemma strong' : ∀ᶠ i in l, Header φ r (s i) := by
  obtain ⟨L, _, hle, ht⟩ := ht.coarsen.exists
  exact (h.strong ht).filter_mono hle

lemma faceConvergence' : FaceConvergence φ l s s₀ := by
  obtain ⟨L, _, hle, ht⟩ := ht.coarsen.exists
  exact (h.faceConvergence ht).reindex (tendsto_id'.mpr hle)

lemma edgeLimit' : EdgeLimit l (fun i => (s i).e) s₀.e s₀.P rim stop φ.θ.G := by
  obtain ⟨L, _, hle, ht⟩ := ht.coarsen.exists
  obtain ⟨h₀, he, U, ho, hs, hu, hb, hv⟩ := h.edgeLimit ht
  exact ⟨h₀, he.filter_mono hle, U, ho, hs, fun x hx => (hu x hx).filter_mono hle,
    hb, hv.filter_mono hle⟩

end Header

/-! ## Constructor -/

class HeaderIntro : Prop where
  of_front {φ : Farm} {r : ℝ} {s : Shell}
    (farm : φ.Valid) (r_lo : 0.193 ≤ r) (r_hi : r ≤ 0.202) (p_pos : 0 < s.p)
    (coat : Coated φ s) (base : Base s.g) (base_f : Base s.f) (world : GlobalFront φ r s)
    {h src sink κ b k} (front : IFront φ r s h src sink κ b k) : Header φ r s
  identify {φ : Farm} {r : ℝ} {s : Shell} : Header φ r s →
    ∀ {h src sink κ b k}, IFront φ r s h src sink κ b k →
    s.sheet = h ∧ s.src = src ∧ s.sink = sink ∧ s.κ = κ ∧ (s.rates φ.θ.a).b = b ∧ s.k = k

namespace Header
export HeaderIntro (of_front identify)
end Header

end

/-! ## Using past labels on the actual metric -/

/-- Neither past nor a neighborhood of it needs the filling-in.
Consequently one can switch freely between the metrics for labels. -/
structure Unspoiled (s : Shell) (t : ℝ) (e : Phase) : Prop where
  approaches : s.sheet.Approaches s.i t e
  fake : s.sheet.Approaches s.fi t e
  past : ∀ u ≤ t, tx u (ray s.i t e u).1 ∉ s.dirty ∧ ray s.i t e u = ray s.fi t e u
  germ : Function.uncurry (s.sheet.label s.i) =ᶠ[𝓝 (t,e)] Function.uncurry (s.sheet.label s.fi)

namespace Unspoiled

variable {s : Shell} {t : ℝ} {e : Phase} (h : Unspoiled s t e)
include h

lemma label : s.sheet.label s.i t e = s.sheet.label s.fi t e := h.germ.eq_of_nhds

lemma label_germ : s.sheet.label s.i t =ᶠ[𝓝 e] s.sheet.label s.fi t :=
  (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually h.germ

lemma rank : s.sheet.SkyRank s.i t e ↔ s.sheet.SkyRank s.fi t e := by
  unfold Sheet.SkyRank
  rw [h.label_germ.fderiv_eq]

end Unspoiled

variable [SiteCore]

open Geometry.Sector in
class HeaderPast : Prop where
  step_eq {φ : Farm} {r : ℝ} {s : Shell} :
    Header φ r s → s.sheet.step s.i = s.sheet.step s.fi
  unspoiled {φ : Farm} {r : ℝ} {s : Shell} {t : ℝ} {e : Phase} :
    Header φ r s → s.sheet.Approaches s.fi t e →
    (∀ u ≤ t, tx u (ray s.fi t e u).1 ∉ s.dirty) →
    Unspoiled s t e
  entry {φ : Farm} {r : ℝ} {s : Shell} {t q : ℝ} {e : Phase} {f : Met} :
    Header φ r s → Probe φ.rho r s.g s.sheet f t q e →
    Unspoiled s t (enter s.g t q e)
  probe_actual {φ : Farm} {r : ℝ} {s : Shell} {t q : ℝ} {e : Phase} :
    Header φ r s →
    (Probe φ.rho r s.g s.sheet s.fi t q e ↔ Probe φ.rho r s.g s.sheet s.i t q e)

namespace Header
export HeaderPast (step_eq unspoiled entry probe_actual)

variable [HeaderPast] {φ : Farm} {r : ℝ} {s : Shell} (h : Header φ r s)
include h

lemma pin_actual [HeaderFace] : Sector.Pin φ.rho φ.locus r s.g s.sheet s.i := by
  intro z hz
  obtain ⟨t, p, hp⟩ := h.pin z hz
  exact ⟨t, p, h.probe_actual.mp hp⟩

end Header

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal
