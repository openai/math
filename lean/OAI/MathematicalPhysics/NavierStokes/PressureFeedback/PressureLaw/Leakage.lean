module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.ClearedAndSmoothPressureDayData
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Statement
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.SpacetimeVolumeAndDivergence
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Pairing
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Loop.Beat
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Scene
import OAI.Analysis.AsymptoticField.KSet
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Prices

/-!
# Temporal invisibility and spatial leakage

Two ways of keeping oscillatory contributions invisible, in
particular when handling nonlocal transfer.

* Temporal beat invisibility (exact): moving projections preserve
  beats. The dual mechanism is preservation of softness.
* Leakage estimates, used on sums of spatially oscillatory errors.
  To bound what a sum contributes to a probe, or what remains
  **after** transfer (tr), we can add the individual contributions.

Also the basic linearity and bound on the probe score.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.PressureLaw

open Analysis.AsymptoticField Filter Set Topology

variable [Scale]

open scoped FastCol Matrix Matrix.Norms.Elementwise Quick

/-! ## Beats through projection -/

section
/-! ### Temporal estimates imply softness -/

variable {b : Board} {l : Loop} {x : AsymptoticVector3}

section
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E]
  [NormedSpace 𝓡 E] {f : FieldOn E} {M : ℝ} {D : Drum}

lemma Tab.soft (hf : Tab (D.box b) f M) (hu : l.U ⊆ b.U)
    (hs : l.span ⊆ D.span) (hd : ∀ t ∈ l.span, l.step ⊆ D.pace t)
    (hx : x ∈ b.Ω) : l.Soft (fun t => f (t, x)) :=
  ⟨(reg_column hf.reg hx).mono hu, M, fun _ ht =>
    ((hf.column hx).cjet (hu (l.within ht)) (hs ht)).mono_set (hd _ ht)⟩

end

abbrev Loop.Move (l : Loop) (b : Board) (g : Vie) :=
  Movement b.Ω l.span (shifts ∅ (fun _ => l.step)) g.Y

variable {g : Vie} {f : FieldOn AsymptoticVector3}

lemma Kernel.Moving.soft {T} (h : Moving g b T)
    (hb : b.OK) (hu : l.U ⊆ b.U) (move : l.Move b g)
    {v} (hv : Source b.Ω v) (hx : x ∈ b.Ω) :
    l.Soft (fun t => T (fun p => v p.2) (t, x)) := by
  let d := Drum.temp l.span (fun _ => l.step) ∅ ∅ 0
  obtain ⟨K, k, i, p⟩ := hv.tucked
  obtain ⟨M, hM, m⟩ := k.exists_bound (hv.reg.ni.mono i)
  -- Ask only for sup control of the (compact static) input — no spatial derivatives.
  have t : Tab (d.spatial b.Ω) v M := by
    refine .of_cjet rfl hv.reg hM (fun y hy _ => ?_)
    refine .of_dirDerivWithin (hv.reg.regAt (hb.openΩ.isOpen.mem_nhds hy)) ?_ (fun _ hv => hv.elim)
    by_cases e : v y = 0
    · simpa [e] using hM
    · exact m _ (p _ hy e)
  exact (h.tab (by rw [union_self]; exact move) (hv.tucked.static _) t.static).soft
    hu Subset.rfl (fun _ _ => Subset.rfl) hx

/-! ### Moving adjoint projections preserve beats

To integrate a pairing, tests go through the projection **first**.
They are static before, soft afterwards.
-/

private lemma kernel_beat (hg : g.OK b) (hb : b.OK) (eq : l.U = b.U)
    (move : l.Move b g)
    (P : Shot → (AsymptoticVector3 → AsymptoticVector3) → AsymptoticVector3 → AsymptoticVector3)
    (frozen : ∀ t ∈ b.U, Kernel.Frozen (g.shot t) b.Ω (P (g.shot t)))
    (h : Kernel.Moving g b (onShots g.shot P))
    (hf : b.Payload f) (osc : ∀ y ∈ b.Ω, l.Beat (fun t => f (t, y))) (hx : x ∈ b.Ω) :
    l.Beat (fun t => onShots g.shot P f (t, x)) := by
  let T := onShots g.shot P
  have u : l.U ⊆ b.U := eq.subset
  refine ⟨(reg_column (h.reg hf) hx).mono u, ?_⟩
  intro φ hφ
  let a p := φ p.1 • f p
  have sr : RegularOn (fun p => φ p.1) b.dom :=
    hφ.reg.comp RegularOn.id.fst (fun _ hp => eq.symm ▸ hp.1)
  have ha : b.Payload a := hf.smul_left sr
  have r : RegularOn (T a) b.dom := h.reg ha
  trans interval l.a l.b (T a) x
  · refine intervalIntegral_congr (fun t ht => ?_)
    have ht := u (l.closed ht)
    exact ((frozen _ ht).smul (hf.source ht) (φ t) hx).symm

  have i := u l.left
  have j := u l.right
  refine (hg.shot i).detect hb.openΩ (reg_interval hb r i j) ?_ x hx
  intro v hv
  let D : AsymptoticVector3 →ₗ[𝓡] AsymptoticVector3 →ₗ[𝓡] 𝓡 := dotProductBilin _ _
  have pv : b.Payload (fun p => v p.2) := hv.static _
  rw [Shot.vol_congr _ (show EqOn (fun x => interval l.a l.b (T a) x ⬝ᵥ v x)
      (interval l.a l.b (fun p => T a p ⬝ᵥ v p.2)) b.Ω from
    fun y hy => (intervalIntegral_clm ((reg_column r hy).ni.mono (l.closed.trans u))
      (D.flip (v y)).toContinuousLinearMap).symm),
    hg.vol_interval hb i i j (pv.dot_left r)]
  let b₀ p := a p ⬝ᵥ T (fun p => v p.2) p
  trans intervalIntegral l.a l.b (g.volume b.Ω b₀)
  · refine intervalIntegral_congr (fun _ ht => ?_)
    have ht := u (l.closed ht)
    have e := (frozen _ ht).adjoint (ha.source ht) hv
    exact e
  have q : b.Payload b₀ := ha.dot_right (h.reg pv)
  rw [← hg.vol_interval hb i i j q]
  refine ((g.shot _).vol_congr ?_).trans (Shot.vol_zero ..)
  exact fun y hy => (((osc y hy).smul hφ).bilinear (h.soft hb u move hv hy) D).mean

namespace Vie.OK

variable [Projection]

theorem beat_leray (hg : g.OK b) (hb : b.OK) (eq : l.U = b.U)
    (move : l.Move b g)
    (hf : b.Payload f) (osc : ∀ y ∈ b.Ω, l.Beat (fun t => f (t, y))) (hx : x ∈ b.Ω) :
    l.Beat (fun t => g.leray b.Ω f (t, x)) :=
  kernel_beat hg hb eq move (fun s => s.leray b.Ω)
    (fun _ ht => (hg.shot ht).leray_shot hb.openΩ) (hg.leray_vie hb) hf osc hx

theorem beat_tr (hg : g.OK b) (hb : b.OK) (eq : l.U = b.U)
    (move : l.Move b g)
    (hf : b.Payload f) (osc : ∀ y ∈ b.Ω, l.Beat (fun t => f (t, y))) (hx : x ∈ b.Ω) :
    l.Beat (fun t => g.tr b.Ω f (t, x)) :=
  kernel_beat hg hb eq move (fun s => s.tr b.Ω)
    (fun _ ht => (hg.shot ht).tr_shot hb.openΩ) (hg.tr_vie hb) hf osc hx

end Vie.OK

end

/-! ## Tests and leakage -/

open Spool

variable [Params] {v : Venue} {s : Team} {x y : AsymptoticVector3 → AsymptoticVector3}

omit [Params] in
lemma test_congr (e : EqOn x y v.b.Ω) : test v s x = test v s y :=
  labelIntegral_congr fun _ hx => congrArg _ (e hx)

namespace Venue.OK

open Index

variable (h : v.OK)
include h

section
variable {f g : AsymptoticVector3 → AsymptoticVector3}

lemma test_add (hs : RegularOn s.probe v.b.Ω) (hf : Source v.b.Ω f) (hg : Source v.b.Ω g) :
    test v s (f + g) = test v s f + test v s g :=
  Eq.trans (labelIntegral_congr (fun _ _ => dotProduct_add ..))
    (labelIntegral_add h.board.openΩ (hf.dot_left hs) (hg.dot_left hs))

lemma test_sub (hs : RegularOn s.probe v.b.Ω) (hf : Source v.b.Ω f) (hg : Source v.b.Ω g) :
    test v s (f - g) = test v s f - test v s g := by
  have hd : Source v.b.Ω (f - g) := hf.sub hg
  rw [eq_sub_iff_add_eq, ← h.test_add hs hd hg, sub_add_cancel]

lemma norm_test {A B} {p q k} (hs : Tab (.all v.b.Ω p q k) s.probe A)
    (hf : Source v.b.Ω f) (nn : 0 ≤ B) (bound : ∀ x ∈ v.b.Ω, ‖f x‖ ≤ B) :
    ‖test v s f‖ ≤ cost 540 ^ 3 * (A * B) :=
  norm_labelIntegral_le h.board.openΩ (hf.dot_left hs.reg)
    (Real.exp_pos _).le (mul_nonneg hs.nonneg nn)
    (fun _ hx _ => h.bound _ hx) fun _ hx =>
      (norm_dotProduct_le ..).trans
        (mul_le_mul (hs.norm hx trivial) (bound _ hx) (norm_nonneg _) hs.nonneg)

end

/-- Oscillatory contribution: slope bound on the pairing; gain by
integration by parts against the wisp. -/
lemma test_osc {m : AsymptoticVector3 → 𝓡} {r B}
    (w : Wisp v.b.Ω m r) (hp : RegularOn s.probe v.b.Ω)
    (hx : Source v.b.Ω x) (b : 0 ≤ B)
    (slope : ∀ z ∈ v.b.Ω, ‖dirDerivWithin univ (asymptoticUnitVec 2)
      (fun y => s.probe y ⬝ᵥ x y) z‖ ≤ B) :
    ‖test v s (m • x)‖ ≤ cost 540 ^ 3 * B * r := by
  change ‖labelIntegral _ (fun y => s.probe y ⬝ᵥ (m y • x y))‖ ≤ _
  simp only [dotProduct_smul]
  exact w.norm_labelIntegral_le h.board.openΩ (hx.dot_left hp)
    (Real.exp_pos _).le b h.bound slope

variable {ι : Type} [Index ι]
variable {f : ι → AsymptoticVector3 → AsymptoticVector3} {A : ℝ}

private lemma varies_test
    (hp : RegularOn s.probe v.b.Ω) (st : Store v.b.Ω f)
    (support : ∀ i, Inside v.b.Ω v.W (f i)) :
    Varies (fun i => test v s (f i)) := by
  have p : Payload (tube ι) v.b.Ω (fun z => f (tick z.1) z.2) :=
    ⟨st.joint, v.W, h.outer, h.workspace, fun t _ => support (tick t)⟩
  exact varies_of_tube ((p.dot_left (hp.comp RegularOn.id.snd
    (fun _ hz => hz.2))).reg_labelIntegral openRep_tube h.board.openΩ)

lemma test_total
    (hp : RegularOn s.probe v.b.Ω) (st : Store v.b.Ω f)
    (support : ∀ i, Inside v.b.Ω v.W (f i))
    (e : EqOn x (fun z => total fun i => f i z) v.b.Ω)
    (price : ∀ i, ‖test v s (f i)‖ ≤ A) :
    ‖test v s x‖ ≤ ‖size ι‖ * A := by
  have through := total_commute h.board.openΩ.isOpen st support (test v s)
    (fun _ => h.varies_test hp)
    (fun _ _ rf rg sf sg => h.test_add hp
      ⟨rf, v.W, h.outer, h.workspace, sf⟩ ⟨rg, v.W, h.outer, h.workspace, sg⟩)
    (fun _ _ => test_congr)
  rw [test_congr e, ← through]
  exact norm_total_le (h.varies_test hp st support) price

lemma tr_total [Projection] {g : Shot} {p q k}
    (hg : g.OK v.b.Ω) (st : Store v.b.Ω f)
    (support : ∀ i, Inside v.b.Ω v.W (f i))
    (e : EqOn x (fun z => total fun i => f i z) v.b.Ω)
    (price : ∀ i, Tab (.all v.b.Ω p q k) (g.tr v.b.Ω (f i)) A) :
    Tab (.all v.b.Ω p q k) (g.tr v.b.Ω x) (‖size ι‖ * A) := by
  have o := h.board.openΩ
  have st' := hg.tr_store o st h.outer h.workspace support
  exact (Tab.total o.isOpen st' price).congr o.isOpen
    (((hg.tr_shot o).congr e).trans fun _ hx =>
      (hg.total_tr o st h.outer h.workspace support hx).symm)

/-! ### Scores -/

variable {σ : Type} {c : Contest σ} {m n : FieldOn AsymptoticVector3}

lemma score_congr (t : c.instant ∈ PressureLaw.span) (e : EqOn m n v.b.dom) :
    c.score v s m = c.score v s n :=
  test_congr (x := slice m c.instant) (y := slice n c.instant) fun _ hx => e ⟨h.span t, hx⟩

lemma score_add (t : c.instant ∈ PressureLaw.span) (hp : RegularOn s.probe v.b.Ω)
    (hm : v.b.Payload m) (hn : v.b.Payload n) :
    c.score v s (m + n) = c.score v s m + c.score v s n :=
  h.test_add hp (hm.source (h.span t)) (hn.source (h.span t))

lemma score_sub (t : c.instant ∈ PressureLaw.span) (hp : RegularOn s.probe v.b.Ω)
    (hm : v.b.Payload m) (hn : v.b.Payload n) :
    c.score v s (m - n) = c.score v s m - c.score v s n :=
  h.test_sub hp (hm.source (h.span t)) (hn.source (h.span t))

end Venue.OK

end PressureFeedback.PressureLaw

end

end OAI.MathematicalPhysics.NavierStokes
