module

public import OAI.AlgebraicGeometry.Langlands.Betti.Blade.Lefschetz
public import OAI.AlgebraicGeometry.Langlands.Betti.KBase
public import OAI.AlgebraicGeometry.Langlands.Betti.Glue

/-!
Bundle Kähler data; construct Weyl operator on forms.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti

/-- Bundle metric data for Kähler identities. -/
structure KData (X : Type) [TopologicalSpace X] [PlotSpace X] (n : ℕ) [PureDim X n] where
  Ω : Form X
  K : Form.Kaehler Ω

namespace KData
open Form
variable {X : Type} [TopologicalSpace X] [PlotSpace X] {n : ℕ} [PureDim X n]
  (s : KData X n)
  {e : Patch X n} {z : V n}

lemma ext_normal {a b : Form X}
    (h : ∀ (d : Patch X n) w, Normal s.Ω d w → a.ev d w = b.ev d w) :
    a = b :=
  s.K.ext_normal n h

lemma normal (x : X) : ∃ d : Patch X n, ∃ w, Normal s.Ω d w ∧ d w = x :=
  s.K.normal n x

section
open Blade
open scoped ContDiff

private lemma compat {g : Blade n} (hg : Positive g) {F : V n →L[ℂ] V n}
    (h : cPull F g = euclid n) (a) :
    cPull F (cPull g.unframe (W (cPull g.frame a))) =
      W (cPull F a) := by
  have he : cPull (g.unframe.comp F) (euclid n) = euclid n := by
    rw [cPull_comp, hg.unframe_norm, h]
  rw [← cPull_comp, ← W_pull he, cPull_comp, hg.unframe_pull]

private lemma exists_W (a : Form X) :
    ∃ b : Form X, ∀ (e : Patch X n) z, Normal s.Ω e z →
      b.ev e z = W (a.ev e z) := by
  let G (e : Patch X n) (z) :=
    let g := s.Ω.ev e z
    cPull g.unframe (W (cPull g.frame (a.ev e z)))
  let R (e : Patch X n) := Raw.pull e.symm (Raw.chart (G e))
  have reg (e : Patch X n) x (hx : x ∈ e.target) : (R e).Regular x := by
    have hp := e.plot (e.map_target hx)
    have hg := s.K.positive (e.map_target hx)
    have hc : ContDiffAt ℝ ∞ (G e) (e.symm x) :=
      cdCPull (hg.cd_unframe.comp _ (s.Ω.cd hp)) (cdLinC _
        (cdCPull (hg.cd_frame.comp _ (s.Ω.cd hp)) (a.cd hp)))
    exact (Raw.regular_chart hc).pull (e.holoAt_symm hx)
  have he (d : Patch X n) (e : Patch X n) z (hz : Normal s.Ω e z) (hx : e z ∈ d.target) :
      R d n e z = W (a.ev e z) := by
    let w := d.symm (e z)
    have hg := s.K.positive (d.map_target hx)
    have hp := (d.holoAt_symm hx).plot hz.plot
    have he := (s.Ω.patch_apply hz.plot (d.map_target hx) (d.right_inv hx).symm).symm.trans hz.eq
    change Blade.pull (fderiv ℝ (d.symm ∘ e) z) (G d w) = _
    rw [hp.analyticAt.differentiableAt.fderiv_restrictScalars ℝ,
      a.patch_apply hz.plot (d.map_target hx) (d.right_inv hx).symm]
    exact compat hg he (a.ev d w)
  have hag i j x (hi : x ∈ (i : Patch X n).target) (hj : x ∈ (j : Patch X n).target) :
      (R i).Agree (R j) x := by
    obtain ⟨e,z,hz,rfl⟩ := s.normal x
    rw [Raw.agree_patch (reg i _ hi) (reg j _ hj) (e.map_source hz.mem),
      e.left_inv hz.mem, he _ _ _ hz hi, he _ _ _ hz hj]
  obtain ⟨b,hb⟩ := Raw.glue R (fun e => e.open_target) (fun x => PureDim.patch x) reg hag
  refine ⟨b,fun e z hz => ?_⟩
  have hx := e.map_source hz.mem
  exact (hb e _ hx rfl hz.plot).trans (he e e z hz hx)
end

private def w (a : Form X) : Form X := (s.exists_W a).choose
private lemma ev_w (hz : Normal s.Ω e z) (a) :
    (w s a).ev e z = Blade.W (a.ev e z) :=
  (s.exists_W a).choose_spec e z hz

/-- Weyl operator. -/
@[no_expose] def W : Module.End ℂ (Form X) where
  toFun := w s
  map_add' _ _ := s.ext_normal fun _ _ hz => by simp [ev_w s hz]
  map_smul' _ _ := s.ext_normal fun _ _ hz => by simp [ev_w s hz]

lemma ev_W (hz : Normal s.Ω e z) (a) :
    (s.W a).ev e z = Blade.W (a.ev e z) := s.ev_w hz a

def Wi : Module.End ℂ (Form X) := (-1 : ℂ)^n • (Form.flip.comp s.W)

lemma ev_flip (a : Form X) {m} (p : V m → X) (z) :
    (flip a).ev p z = Blade.flip (a.ev p z) :=
  (ev_paint ..).trans (Blade.flip_eq _).symm

lemma ev_Wi (hz : Normal s.Ω e z) (a) :
    (s.Wi a).ev e z = Blade.Wi (a.ev e z) := by
  change ((-1 : ℂ)^n • flip (s.W a)).ev _ _ = _
  rw [ev_smul, ev_flip, s.ev_W hz, Blade.Wi_apply]

lemma W_Wi (a) : s.W (s.Wi a) = a :=
  s.ext_normal fun _ _ hz => by rw [s.ev_W hz, s.ev_Wi hz, Blade.W_Wi]

lemma Wi_W (a) : s.Wi (s.W a) = a :=
  s.ext_normal fun _ _ hz => by rw [s.ev_Wi hz, s.ev_W hz, Blade.Wi_W]

/-- Support does not grow, if checked in normal frames. -/
lemma supp {a b : Form X} (h : ∀ (e : Patch X n) z, Normal s.Ω e z →
    a.ev e z = 0 → b.ev e z = 0) : b.supp ⊆ a.supp := by
  apply supp_subset a.closed_supp
  intro x hx
  obtain ⟨e,z,hz,rfl⟩ := s.normal x
  rw [agree_patch' hz.mem, ev_zero]
  exact h e z hz (ev_zero_off hz.plot hx)

/-- In a patch at any point we may read off all forms in
a normalized coframe. -/
def snap (e : Patch X n) (z : V n) : Form X →ₐ[ℂ] Blade n :=
  (Blade.cPull (Blade.frame (s.Ω.ev e z))).comp (eval e z)

lemma realize (hz : z ∈ e.source) :
    ∃ b : Patch X n, ∃ w, Normal s.Ω b w ∧ b w = e z ∧
      ∀ a : Form X, a.ev b w = s.snap e z a :=
  s.K.normalize hz

lemma unsnap (hz : z ∈ e.source) (a : Form X) :
    Blade.cPull (s.Ω.ev e z).unframe (s.snap e z a) = a.ev e z :=
  (s.K.positive hz).unframe_pull _

lemma band_normal {P : ℕ → ℕ → Prop} {a : Form X}
    (h : ∀ (e : Patch X n) z, Normal s.Ω e z → a.ev e z ∈ Blade.band n P) :
    a ∈ band X P := by
  intro m p z hp
  obtain ⟨e,w,hw,he⟩ := s.normal (p z)
  rw [a.patch_apply hp hw.mem he.symm]
  exact Blade.pull_mem_band (h _ _ hw) _

end KData
end OAI.AlgebraicGeometry.Langlands.Betti
