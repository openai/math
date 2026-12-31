module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.BoilerHot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.ReducedWeak
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferOps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory

/-!
# Linear combinations of sources and gauge price

Tools for lifting the compact response of `Ell.CRRaw`, also used in
lifting edits and in the Room stage. See ADS `rell` (reduced equation).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Ultra ZoomCalc

open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

variable [Zoom]

section

open AxK
variable {w : ℝ}
variable {f g : KFieldM}

lemma KSymM.zero : KSymM 0 where
  symm _ := Matrix.isSymm_zero
  toric _ := ⟨fun _ => rfl, by simp⟩
  rev _ := by simp [ReversibleAt]

lemma KSymM.add (hf : KSymM f) (hg : KSymM g) : KSymM (f + g) where
  symm x := (hf.symm x).add (hg.symm x)
  toric x := by
    obtain ⟨tf, af⟩ := hf.toric x
    obtain ⟨tg, ag⟩ := hg.toric x
    refine ⟨fun t => congrArg₂ (· + ·) (tf t) (tg t), ?_⟩
    simp [af, ag, mul_add, add_mul]
  rev x := by
    unfold ReversibleAt
    rw [Pi.add_apply, Pi.add_apply, mul_add, add_mul]
    exact congrArg₂ (· + ·) (hf.rev x) (hg.rev x)

lemma KSymM.smul (hf : KSymM f) (c : K) : KSymM (c • f) where
  symm x := (hf.symm x).smul c
  toric x := by
    obtain ⟨tf, af⟩ := hf.toric x
    refine ⟨fun t => congrArg (c • ·) (tf t), ?_⟩
    simp [af]
  rev x := by
    unfold ReversibleAt
    rw [Pi.smul_apply, Pi.smul_apply, mul_smul_comm, smul_mul_assoc]
    exact congrArg (c • ·) (hf.rev x)

lemma KSymM.neg (hf : KSymM f) : KSymM (-f) := by
  simpa using hf.smul (-1)

lemma KSymM.sub (hf : KSymM f) (hg : KSymM g) : KSymM (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

lemma KSourceM.zero : KSourceM w 0 :=
  ⟨KSymM.zero, LiftsOn.const 0, fun _ => Hol.const 0, by simp⟩

lemma KSourceM.add (hf : KSourceM w f) (hg : KSourceM w g) : KSourceM w (f + g) :=
  ⟨hf.toKSymM.add hg.toKSymM, hf.lifts.add hg.lifts, fun x => (hf.hol x).add (hg.hol x),
    (Function.support_add f g).trans (Set.union_subset hf.support hg.support)⟩

lemma KSourceM.smul (hf : KSourceM w f) (c : K) : KSourceM w (c • f) :=
  ⟨hf.toKSymM.smul c, (LiftsOn.const c).smul hf.lifts, fun x => (Hol.const c).smul (hf.hol x),
    (Function.support_smul_subset_right (fun _ => c) f).trans hf.support⟩

lemma KSourceM.neg (hf : KSourceM w f) : KSourceM w (-f) := by
  simpa using hf.smul (-1)

lemma KSourceM.sub (hf : KSourceM w f) (hg : KSourceM w g) : KSourceM w (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

end

section

open AxK
variable {w : ℝ}
variable {f g : KFieldV}

lemma KSymV.zero : KSymV 0 where
  time _ _ := rfl
  axial := by simp
  rev := by simp

lemma KSymV.add (hf : KSymV f) (hg : KSymV g) : KSymV (f + g) where
  time x t := congrArg₂ (· + ·) (hf.time x t) (hg.time x t)
  axial := by simp [hf.axial, hg.axial, Matrix.mulVec_add]
  rev := by simp [hf.rev, hg.rev, Matrix.mulVec_add]

lemma KSymV.smul (hf : KSymV f) (c : K) : KSymV (c • f) where
  time x t := congrArg (c • ·) (hf.time x t)
  axial := by simp [hf.axial, Matrix.mulVec_smul]
  rev := by simp [hf.rev, Matrix.mulVec_smul]

lemma KSymV.neg (hf : KSymV f) : KSymV (-f) := by
  simpa using hf.smul (-1)

lemma KSymV.sub (hf : KSymV f) (hg : KSymV g) : KSymV (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

lemma KSourceV.zero : KSourceV w 0 :=
  ⟨KSymV.zero, LiftsOn.const 0, fun _ => Hol.const 0, by simp⟩

lemma KSourceV.add (hf : KSourceV w f) (hg : KSourceV w g) : KSourceV w (f + g) :=
  ⟨hf.toKSymV.add hg.toKSymV, hf.lifts.add hg.lifts, fun x => (hf.hol x).add (hg.hol x),
    (Function.support_add f g).trans (Set.union_subset hf.support hg.support)⟩

lemma KSourceV.smul (hf : KSourceV w f) (c : K) : KSourceV w (c • f) :=
  ⟨hf.toKSymV.smul c, (LiftsOn.const c).smul hf.lifts, fun x => (Hol.const c).smul (hf.hol x),
    (Function.support_smul_subset_right (fun _ => c) f).trans hf.support⟩

lemma KSourceV.neg (hf : KSourceV w f) : KSourceV w (-f) := by
  simpa using hf.smul (-1)

lemma KSourceV.sub (hf : KSourceV w f) (hg : KSourceV w g) : KSourceV w (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

end

section

variable {f g : KFieldM} {fr gr : Hy FieldM}

lemma MatchesM.zero : MatchesM 0 (fun [UIdx] => 0) :=
  ⟨Ev.of_forall SourceM.zero, ModelsOn.const Reads.zero,
    TameZ.const (c := 0) (Reads.zero (A := KMat 4 4)).moderate_norm⟩

lemma MatchesM.add (hf : MatchesM f fr) (hg : MatchesM g gr) :
    MatchesM (f + g) (fr + gr) :=
  ⟨(hf.source.and hg.source).mono (fun h => h.1.add h.2),
   fun _ m _ hx => (hf.models m hx).add (hg.models m hx), hf.tame.add hg.tame⟩

lemma MatchesM.neg (hf : MatchesM f fr) : MatchesM (-f) (-fr) :=
  ⟨hf.source.mono (fun h => h.neg),
    fun _ m _ hx => (hf.models m hx).neg, hf.tame.neg⟩

lemma MatchesM.sub (hf : MatchesM f fr) (hg : MatchesM g gr) :
    MatchesM (f - g) (fr - gr) :=
  ⟨(hf.source.and hg.source).mono (fun h => h.1.sub h.2),
    fun _ m _ hx => (hf.models m hx).sub (hg.models m hx), hf.tame.sub hg.tame⟩

lemma MatchesM.smul (hf : MatchesM f fr) {c : K} {cr : Hy ℝ} (hc : Reads c cr) :
    MatchesM (c • f) (cr • fr) :=
  ⟨hf.source.mono (fun h => h.smul _),
    fun _ m _ hx => hc.smul (hf.models m hx),
    (TameZ.const hc.moderate_norm).smul hf.tame⟩

end

section

variable {f g : KFieldV} {fr gr : Hy FieldV}

lemma MatchesV.zero : MatchesV 0 (fun [UIdx] => 0) :=
  ⟨Ev.of_forall SourceV.zero, ModelsOn.const Reads.zero,
    TameZ.const (c := 0) (Reads.zero (A := KV 4)).moderate_norm⟩

lemma MatchesV.add (hf : MatchesV f fr) (hg : MatchesV g gr) :
    MatchesV (f + g) (fr + gr) :=
  ⟨(hf.source.and hg.source).mono (fun h => h.1.add h.2),
   fun _ m _ hx => (hf.models m hx).add (hg.models m hx), hf.tame.add hg.tame⟩

lemma MatchesV.neg (hf : MatchesV f fr) : MatchesV (-f) (-fr) :=
  ⟨hf.source.mono (fun h => h.neg),
    fun _ m _ hx => (hf.models m hx).neg, hf.tame.neg⟩

lemma MatchesV.sub (hf : MatchesV f fr) (hg : MatchesV g gr) :
    MatchesV (f - g) (fr - gr) :=
  ⟨(hf.source.and hg.source).mono (fun h => h.1.sub h.2),
    fun _ m _ hx => (hf.models m hx).sub (hg.models m hx), hf.tame.sub hg.tame⟩

lemma MatchesV.smul (hf : MatchesV f fr) {c : K} {cr : Hy ℝ} (hc : Reads c cr) :
    MatchesV (c • f) (cr • fr) :=
  ⟨hf.source.mono (fun h => h.smul _),
    fun _ m _ hx => hc.smul (hf.models m hx),
    (TameZ.const hc.moderate_norm).smul hf.tame⟩

end

/-! ### Gauge price

The reduced equation (in densitized form) is the right packaging when
estimating a violation of the actual densitized equation. -/

open EE.Spot

variable {w p : ℝ} {x : KV 4} {h a Λ : K} {g S : KFieldM} {H : KFieldV}

private theorem half_price : Price 0 (EE.half : K) := by
  unfold EE.half
  simpa [map_ofNat] using Price.real (2⁻¹)

theorem gaugeDen_price
    (b : Price 0 (g x)) (l : Low 0 (g x).det) (d : Price 0 (dm g x))
    {W : KFieldV} (bW : Price p (W x)) (dW : Price p (dv W x)) :
    Price p (DeT.gaugeDen (vol g) g W x) := by
  have hv : Price 0 (vol g x) := by
    change Price _ (K.sqrt _)
    simpa using b.detZ.abs.sqrt
  have u : Price 0 (g x)⁻¹ := by simpa using b.matrix_invZ l
  have mul {r} {s t : K} (hs : Price 0 s) (ht : Price r t) : Price r (s*t) := by
    simpa using hs.mul ht
  have ch (i j k) : Price 0 (christ g x i j k) :=
    mul half_price (.sum fun a _ => mul (u.entry i a)
      ((((d.apply j).entry k a).add ((d.apply k).entry j a)).sub ((d.apply a).entry j k)))
  have cov (i j) : Price p (nablaCov g W x i j) :=
    ((dW.apply i).apply j).sub (.sum fun a _ => mul (ch a i j) (bW.apply a))
  have hs : Price p (DeT.symD g W x) :=
    fun i j => mul half_price ((cov i j).add (cov j i))
  have hp : Price p (EE.pair (g x)⁻¹ (DeT.symD g W x)) :=
    .sum fun i _ => .sum fun j _ => mul (u.entry i j) (hs.entry i j)
  have hr : Price p (EE.rev (g x) (g x)⁻¹ (DeT.symD g W x)) :=
    hs.sub (by simpa using (mul half_price hp).smul b)
  unfold DeT.gaugeDen EE.raise
  simpa using (mul (.ofNat 2) hv).smul ((u.mul hr).mul u)

theorem kSolves.density_price [ArcTheory] {h : K}
    (hs : kSolves a Λ S H g) (hx : x ∈ kBelt)
    (b : Price 0 (g x)) (l : Low 0 (g x).det) (d : Price 0 (dm g x)) :
    let W := DeT.w g (KerrK.bl a) - H
    HolAt W x → KX h p W → Price p (density Λ (vol g) g x - S x) := by
  intro W hW hX
  rw [← hs hx]
  unfold DeT.redDen
  rw [sub_sub_cancel]
  refine gaugeDen_price b l d (hX.bound x hx) ?_
  change Price p (dv W x)
  intro i j
  have h : dv W x i j = Cal.D i W x j := hW.difZ_apply j _
  rw [h]
  exact ((hX.der i).bound x hx).apply j

theorem holAt_w [ArcTheory] {b : KFieldM}
    (hg : HolAt g x) (dg : (g x).det ≠ 0) (hb : HolAt b x) (db : (b x).det ≠ 0) :
    HolAt (DeT.w g b) x := by
  have hc {f : KFieldM} (hf : HolAt f x) (df : (f x).det ≠ 0) (i j k) :
      HolAt (fun y => christ f y i j k) x := by
    have d (i j k) : HolAt (fun y => dm f y i j k) x :=
      (holAt_matrix_iffZ.mp hf j k).holAt_difZ_const _
    have u := holAt_matrix_iffZ.mp (hf.matrix_invZ df)
    unfold christ EE.christ
    exact (HolAt.const _).mul (.sum fun a _ =>
      (u i a).mul (((d j k a).add (d k j a)).sub (d a j k)))
  have u := holAt_matrix_iffZ.mp (hg.matrix_invZ dg)
  apply holAt_pi_iff.mpr
  intro a
  unfold DeT.w DeT.trace Matrix.mulVec dotProduct
  exact .sum fun k _ => (holAt_matrix_iffZ.mp hg a k).mul
    (.sum fun i _ => .sum fun j _ => (u i j).mul ((hc hg dg k i j).sub (hc hb db k i j)))

/-! ### Buying from BoxTheory -/

lemma MatchesM.buy [BoxTheory] {Sr : Hy FieldM} (hm : MatchesM S Sr)
    (hol : ∀ x, Hol S (disc w x))
    {α : ℝ} {hr : Hy ℝ} (rh : Reads h hr)
    (hp : 0 < h) (hb : h ≤ 1) (hl : Low w h) (αp : 0 < α) (αb : α ≤ 1) :
    BuyY α w h hr S Sr :=
  BoxTheory.buy hm.models hm.tame (hm.source.mono fun m =>
    ⟨m.cd, fun x => (m.toric x).time, m.support⟩) hol rh hp hb hl αp αb

lemma MatchesV.buy [BoxTheory] {Hr : Hy FieldV} (hm : MatchesV H Hr)
    (hol : ∀ x, Hol H (disc w x))
    {α : ℝ} {hr : Hy ℝ} (rh : Reads h hr)
    (hp : 0 < h) (hb : h ≤ 1) (hl : Low w h) (αp : 0 < α) (αb : α ≤ 1) :
    BuyY α w h hr H Hr :=
  BoxTheory.buy hm.models hm.tame (hm.source.mono fun m =>
    ⟨m.cd, m.time, m.support⟩) hol rh hp hb hl αp αb

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell
