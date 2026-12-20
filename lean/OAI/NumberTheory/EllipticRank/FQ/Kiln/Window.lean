module
public import OAI.NumberTheory.EllipticRank.FQ.Kiln.WideOps
public import OAI.NumberTheory.EllipticRank.Low.Compiler

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine
set_option synthInstance.maxSize 4096

open Filter

variable {z : Input} {I : Obj}

theorem readout {q : Oracle.Eye → I → z.G.R} {r : I → Oracle.Read}
    {W : I → z.G.R → Prop} (hr : IsInternal r) (rq : ∀ t i, Reads z t (r i) (q t i))
    (win : ∀ᶠ t in Oracle.master.around, ∀ i, W i (q t i)) :
    Low.Readout (q Oracle.master) W := by
  obtain ⟨r,rfl⟩ := hr
  refine ⟨r, fun i => (rq _ i).approx, ?_⟩
  filter_upwards [win] with t h i
  exact ⟨(rq t i).mod, (congrArg (W i) (rq t i).score_eq).mpr (h i)⟩

namespace Lab

abbrev lab (τ : Method z) (t : Oracle.Eye) : Lab z := ⟨t,τ⟩

variable (τ : Method z) {P : Probe} {a : P → z.sig.Wire}

/-- Lengths from narrow family of plans are locally stable. -/
theorem stable (ha : Legal a) {E : ∀ p, Plan (a p)} (h : Legal E) :
    ∀ᶠ t in Oracle.master.around, ∀ p,
      ((lab τ Oracle.master).zone (E p)).dim = ((lab τ t).zone (E p)).dim := by
  let r := opack fun p => τ.lengthRead (E p)
  filter_upwards [Oracle.master.agreeAll r] with t ht p
  have e := (ht p).symm
  rw [opack_apply (by legal)] at e
  exact ((lab τ Oracle.master).length_reads (E p)).score_eq.symm.trans
    ((congrArg _ e).trans ((lab τ t).length_reads (E p)).score_eq)

/-- Clamp wide family of plans by lattice expression:
ensures robust length bounds using stability on narrow endpoints. -/
theorem window {g : I → P} (hg : IsInternal g) (ha : Legal a)
    {U : ∀ i, (lab τ Oracle.master).model.Zone (a (g i))}
    {V W : ∀ p, (lab τ Oracle.master).model.Zone (a p)}
    {E : ∀ i, Plan (a (g i))}
    (h : Wide E) (e : ∀ i, (lab τ Oracle.master).zone (E i) = U i)
    (v : Legal V) (w : Legal W) (vw : ∀ p, V p ≤ W p)
    (u : ∀ i, V (g i) ≤ U i ∧ U i ≤ W (g i)) :
    Low.Readout (fun i => (U i).dim) (fun i x => (V (g i)).dim ≤ x ∧ x ≤ (W (g i)).dim) := by
  obtain ⟨S,s,rfl⟩ := (lab τ Oracle.master).present v
  obtain ⟨T,l,rfl⟩ := (lab τ Oracle.master).present w
  let B := fun i => ((S (g i)).either (E i)).both (T (g i))
  have b (i) : (lab τ Oracle.master).zone (B i) = U i := by
    simp [B,e,sup_eq_right.mpr (u i).1, (u i).2]
  have k := (local_frame ha).pull hg
  have y : Wide B :=
    Wide.both k (Wide.either k ((local_wide ha s).pull hg) h) ((local_wide ha l).pull hg)
  rw [← funext b]
  apply readout (q := fun t i => ((lab τ t).zone (B i)).dim)
    (Wide.meters k τ y) (fun t i => (lab τ t).length_reads (B i))
  filter_upwards [stable τ ha (E := fun p => (S p).both (T p)) (by legal),
    stable τ ha l] with t g₁ g₂ i
  specialize g₁ (g i)
  rw [zone_both,zone_both, inf_eq_left.mpr (vw _)] at g₁
  unfold B
  rw [g₁, g₂, zone_both, zone_either]
  exact ⟨HX.Zone.dim_mono (inf_le_inf le_sup_left le_rfl), HX.Zone.dim_mono inf_le_right⟩
