module
public import OAI.NumberTheory.EllipticRank.FQ.Kiln.Red
public import OAI.NumberTheory.RankCircuits.HX.Bar

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi
open HX.Knobs

variable {z : Input} {a b : z.sig.Wire}

open Classical

theorem rain_ingress (F : Frame) {p} (hp : p ∈ F.labels) (f : F.K.V → ℝ) :
    (rain F).eval (fun i => if p ∈ F.labels ∧ i ∈ F.group p then f i else 0) =
      ∑ i ∈ F.group p, F.K.wt i * f i := by
  simp [hp,mul_ite]

theorem ingress {p : z.P} (hp : p ∈ z.marks) (x : z.G.R) :
    reval (cloud z) (fun i => if Inside p i then x else 0) = x := by
  let f := opack fun i => if Inside p i then x.val else 0
  have h (i) : f i =ₐ[z.G.v] (if Inside p i then x else 0).val := by
    rw [show f i = if Inside p i then x.val else 0 from by standardize; rfl]
    split_ifs <;> rtrop
  have k := reval_approx (cloud z) (by legal)
    (f := fun i => if Inside p i then x else 0) h
  have e : heval (cloud z) f = x.val := by
    fqstd with hp
    simp [hp,mul_ite,← Finset.sum_mul,F.grouped _ hp]
  rw [e] at k; rtrop

theorem combine {f : z.P → z.loc → z.G.R} {g : z.loc → z.G.R}
    (hf : Legal f) (hg : Legal g) (nn : ∀ i, 0 ≤ g i)
    (out : ∀ p i, ¬Inside p i → f p i = 0)
    (est : ∀ p i, Inside p i → f p i ≤ g i) :
    Scale.sumOn z.marks (fun p => reval (cloud z) (f p)) ≤ reval (cloud z) g := by
  rw [Scale.sumOn,reval_comm _ _ hf]
  refine reval_mono _ (by legal) hg fun i => ?_
  change Scale.sumOn z.marks _ ≤ _
  by_cases e : ∃ p, Inside p i
  · obtain ⟨p,h⟩ := e
    have hp : p ∈ z.marks := by standardize with h; exact h.1
    rw [← Scale.sumOn_spike _ hp (g i)]
    refine Scale.sumOn_mono _ (by legal) (by legal) (fun q _ => ?_)
    split_ifs with l
    · subst q; exact est _ _ h
    · rw [out]; fqstd with h l
      exact fun k => Finset.disjoint_left.mp (F.disjoint _ _ h.1 k.1 l) h.2 k.2
  · push Not at e
    simpa [out _ i (e _)] using nn i

open HX

theorem D_nonneg (z : Input) : 0 ≤ z.G.res z.D := by rtrop

/-- Bar formula persists by unit group weight. -/
theorem red_roll {p : z.P} (hp : p ∈ z.marks) (U : (C z).Zone a) (d : Tick z.G) :
    ((red p U).roll (z.G.res d.val)).dim = max (z.G.res z.D - z.G.res d.val) 0 * U.dim := by
  obtain ⟨x,h,rfl⟩ := rep U
  rw [Batch.red_eq, ← Lab.zone_run,ambient_dim,Batch.zone,Batch.sale_dim]
  refine (congrArg (reval (cloud z)) ?_).trans (ingress hp _)
  funext i
  change ((localAt i).zone _).dim = _
  rw [Lab.zone_run,Batch.pan_local]
  split_ifs
  · exact x.pane_roll ..
  · exact Zone.dim_eq_zero.mpr (bot_unique (Zone.roll_le_self ..))

theorem free_red {p : z.P} (hp : p ∈ z.marks) (U : (C z).Zone a) :
    (red p U).obj.Free (z.G.res z.D) U.dim := by
  refine ⟨D_nonneg z,fun t => ?_⟩
  have e := red_roll hp U (Motor.clock t)
  rw [Motor.roll_eq_push, show z.G.res (Motor.clock t).val = max t 0 from Scale.res_val _] at e
  change (((red p U).roll t ⊔ ⊥).dim - (⊥ : (H z).Zone a).dim) = _
  rw [sup_bot_eq,Zone.dim_bot,sub_zero]
  exact e
