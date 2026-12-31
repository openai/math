module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PhysicalTransfer.Layer.SmoothRepresentatives
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
import OAI.Analysis.VectorCalculus.LieDerivative
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PhysicalTransfer.Layer.Tapes.LayerProfiles
import OAI.Analysis.AsymptoticField.Param


open OAI.Analysis.AsymptoticField.SmoothRepresentative OAI.Analysis.NormEstimates
open OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.PhysicalTransfer.Layer.Tapes

open Analysis.AsymptoticField Set Function Filter
open scoped ContDiff Topology FastNormed FastVector FastCol

/-! ## Horizontal homotopy -/

section Col
variable [Scale]

/-- A residual density that can be represented with no horizontal
dependence and with vanishing vertical component. -/
structure Band (I : Set 𝓡) (B : 𝓡)
    (f : 𝓡 → AsymptoticVector3 → AsymptoticVector3) : Prop extends CInk I B f where
  center : ∀ s ∈ I, ∀ q ∈ cslab 10, f s (q 2 • asymptoticUnitVec 2) = f s q
  flat : ∀ s ∈ I, ∀ q ∈ cslab 10, f s q 2 = 0

namespace Horizontal

variable {I : Set 𝓡} {B : 𝓡} {f : 𝓡 → AsymptoticVector3 → AsymptoticVector3}
variable {s : 𝓡} {q : AsymptoticVector3} {j : Fin 3}

abbrev Ω := cslab 10

theorem slice (h : CInk I B f) (hs : s ∈ I) :
    RegularOn (f s) Ω :=
  h.regular.comp ((RegularOn.const s).prod .id) fun _ hq => ⟨hs, hq⟩

def line (j : Fin 3) (q : AsymptoticVector3) (t : 𝓡) :
    AsymptoticVector3 := q + t • asymptoticUnitVec j

theorem high (hj : j ≠ 2) (q : AsymptoticVector3) (t : 𝓡) : line j q t 2 = q 2 := by
  simp [line, asymptoticUnitVec, Ne.symm hj]

theorem inside (hj : j ≠ 2) (hq : q ∈ Ω) (t : 𝓡) : line j q t ∈ Ω := by
  change |line j q t 2| < 10
  rwa [high hj]

theorem base : line j q 0 = q := by simp [line]

theorem along {u : AsymptoticVector3 → AsymptoticVector3} (hu : RegularOn u Ω) {s : Set 𝓡}
    (m : MapsTo (line j q) s Ω) :
    NearlyInternalOn (fun t => u (line j q t)) s :=
  (hu.comp ((RegularOn.const q).add (RegularOn.id.smul (.const _))) m).ni

section Slice
variable (h : CInk I B f) (hs : s ∈ I)
include h hs

theorem along_deriv {r : Set 𝓡} (m : MapsTo (line j q) r Ω) (k : Fin 3) :
    NearlyInternalOn (fun t => dirDerivWithin univ (asymptoticUnitVec k) (f s) (line j q t)) r :=
  along ((slice h hs).cds_univ isOpen_cslab [asymptoticUnitVec k]) m

theorem has {t : 𝓡} (ht : line j q t ∈ Ω) :
    HasDerivAt (fun t => f s (line j q t))
      (dirDerivWithin univ (asymptoticUnitVec j) (f s) (line j q t)) t :=
  hasDerivAt_dirDerivWithin_comp ((slice h hs).diff.differentiableAt
    (isOpen_cslab.mem_nhds ht)) (dc_affine q (asymptoticUnitVec j) t)

theorem ftc {a : 𝓡} (m : MapsTo (line j q) (uIcc 0 a) Ω) :
    intervalIntegral 0 a (fun t => dirDerivWithin univ (asymptoticUnitVec j) (f s) (line j q t)) =
      f s (line j q a) - f s q := by
  rw [intervalIntegral_eq_sub (along (slice h hs) m)
    (fun _ ht => (has h hs (m ht)).hasDerivWithinAt), base]

theorem endpoint (hj : j ≠ 2) (hq : q ∈ Ω) :
    f s (line j q 1) = f s q := by
  refine h.per s hs _ (inside hj hq _) _ hq ?_
  rw [line, add_sub_cancel_left]
  exact axis_deck hj (one_mem _)

end Slice

/-! ### Weighted averages -/

/-- Weighted average over the period; unit weight gives the usual
mean and linear weight gives the primitive `Tⱼ`. -/
def ave (j : Fin 3) (w : 𝓡 → 𝓡) (f : 𝓡 → AsymptoticVector3 → AsymptoticVector3)
    (s : 𝓡) (q : AsymptoticVector3) :=
  intervalIntegral 0 1 (fun t => w t • f s (line j q t))

section Average
variable {w : 𝓡 → 𝓡}
variable (h : CInk I B f) (hj : j ≠ 2)
include h hj

abbrev J := uIcc (0 : 𝓡) 1

theorem route (hw : RegularOn w J) :
    RegularOn (fun p => w p.2 • f p.1.1 (line j p.1.2 p.2)) ((I ×ˢ Ω) ×ˢ J) :=
  (hw.comp RegularOn.id.snd (fun _ hp => hp.2)).smul (h.regular.comp
    (RegularOn.id.fst.fst.prod (RegularOn.id.fst.snd.add (RegularOn.id.snd.smul (.const _))))
    (fun _ hp => ⟨hp.1.1, inside hj hp.1.2 _⟩))

theorem dirDerivWithin_ave (hw : RegularOn w J) (hs : s ∈ I) (hq : q ∈ Ω) (v : AsymptoticVector3) :
    dirDerivWithin univ v (ave j w f s) q =
      intervalIntegral 0 1 (fun t => w t • dirDerivWithin univ v (f s) (line j q t)) := by
  let g := fun x t => w t • f s (line j x t)
  have hg : RegularOn (fun p => g p.1 p.2) (Ω ×ˢ J) :=
    (route h hj hw).comp (((RegularOn.const s).prod RegularOn.id.fst).prod RegularOn.id.snd)
      fun _ hp => ⟨⟨hs, hp.1⟩, hp.2⟩
  refine (RegularOn.cds_intervalIntegral_const_open (f := g) hg isOpen_cslab hq [v]).trans
    (intervalIntegral_congr fun t _ => ?_)
  -- Slide the translation and constant factor through the derivative.
  change dirDerivWithin univ v (fun x => (w t • f s) (x + t • asymptoticUnitVec j)) q = _
  rw [dirDerivWithin_univ, dirDerivWithin_univ, fderiv_comp_add_right, fderiv_const_smul_field]
  rfl

theorem div_ave (hw : RegularOn w J) (hs : s ∈ I) (hq : q ∈ Ω) :
    cdiv univ (ave j w f s) q = 0 := by
  let g := fun k t => w t • dirDerivWithin univ (asymptoticUnitVec k) (f s) (line j q t)
  let u := fun k t => g k t k
  have n (k) : NearlyInternalOn (g k) J :=
    hw.ni.smul (along_deriv h hs (fun _ _ => inside hj hq _) k)
  calc
    _ = ∑ k, intervalIntegral 0 1 (u k) := by
      unfold cdiv
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [dirDerivWithin_ave h hj hw hs hq]
      exact (intervalIntegral_eval (n k) k).symm
    _ = intervalIntegral 0 1 (fun t => ∑ k, u k t) :=
      (intervalIntegral_sum (F := u) (fun k _ => (n k).apply k)).symm
    _ = 0 := intervalIntegral_eq_zero_of_uIcc (fun t _ => by
      change ∑ k, w t • dirDerivWithin univ (asymptoticUnitVec k) (f s) (line j q t) k = 0
      rw [← Finset.smul_sum, ← cdiv, h.div _ hs _ (inside hj hq t), smul_zero])

theorem closed (hi : IsOpen I) (hw : RegularOn w J) : CInk I B (ave j w f) where
  regular := RegularOn.intervalIntegral_const_open
    (f := fun (x : 𝓡 × AsymptoticVector3) t => w t • f x.1 (line j x.2 t))
    (route h hj hw) (hi.prod isOpen_cslab)
  per s hs q hq q' hq' d := by
    apply intervalIntegral_congr
    intro t _
    dsimp only
    rw [h.per s hs _ (inside hj hq t) _ (inside hj hq' t)]
    rwa [line, line, add_sub_add_right_eq_sub]
  support s hs q hq hn := by
    by_contra hz
    apply hn
    refine intervalIntegral_eq_zero_of_uIcc (fun t _ => ?_)
    have : f s (line j q t) = 0 := by
      by_contra n
      have := h.support s hs _ (inside hj hq t) n
      rw [high hj] at this
      exact hz this
    rw [this, smul_zero]
  div _ hs _ hq := div_ave h hj hw hs hq

end Average

/-! ### One periodic direction

Decompose `f` as the unit mean plus an axial derivative. Taking the
mean kills the axial derivative and preserves other vanishing axial
derivatives. -/

def Silent (j : Fin 3) (I : Set 𝓡) (f : 𝓡 → AsymptoticVector3 → AsymptoticVector3) : Prop :=
  ∀ s ∈ I, ∀ q ∈ Ω, dirDerivWithin univ (asymptoticUnitVec j) (f s) q = 0

abbrev mean (j : Fin 3) := ave j (fun _ => 1)

section One
variable (h : CInk I B f) (hj : j ≠ 2)
include h hj

theorem quiet : Silent j I (mean j f) := by
  intro s hs q hq
  rw [dirDerivWithin_ave h hj (RegularOn.const _) hs hq]
  simp only [one_smul]
  rw [ftc h hs (fun t _ => inside hj hq t), endpoint h hs hj hq, sub_self]

theorem keep {k} (hk : Silent k I f) : Silent k I (mean j f) := by
  intro s hs q hq
  rw [dirDerivWithin_ave h hj (RegularOn.const _) hs hq]
  simp only [one_smul]
  exact intervalIntegral_eq_zero_of_uIcc (fun t _ => hk s hs _ (inside hj hq t))

theorem split_one (hs : s ∈ I) (hq : q ∈ Ω) :
    dirDerivWithin univ (asymptoticUnitVec j) (ave j (fun t => t) f s) q =
      f s q - mean j f s q := by
  have m : MapsTo (line j q) (uIcc 0 1) Ω := fun t _ => inside hj hq t
  rw [dirDerivWithin_ave h hj RegularOn.id hs hq,
    intervalIntegral_parts NearlyInternalOn.id (NearlyInternalOn.const 1)
      (along (slice h hs) m) (along_deriv h hs m j)
      (fun t _ => (hasDerivAt_id' t).hasDerivWithinAt)
      (fun _ ht => (has h hs (m ht)).hasDerivWithinAt)]
  rw [one_smul, endpoint h hs hj hq, zero_smul, sub_zero]
  rfl

end One

/-! ### After both means

Both horizontal derivatives vanish. Hence the field depends only on
height. Its third component vanishes: by divergence it's constant
along the vertical too; and it's zero in the vacuum margin. -/

theorem toward_top (hq : q ∈ Ω) :
    MapsTo (line 2 q) (uIcc 0 (9 - q 2)) Ω := by
  intro t ht
  change |line 2 q t 2| < 10
  apply abs_lt.mpr
  change line 2 q t 2 ∈ Ioo (-10) 10
  apply ordConnected_Ioo.uIcc_subset (abs_lt.mp hq) (show (9 : 𝓡) ∈ Ioo _ _ by norm_num)
  simpa [line, asymptoticUnitVec] using affine_uIcc (c := q 2) (d := 1) ht

section Both
variable (h : CInk I B f) (hs : s ∈ I)
include h hs

theorem slide (hj : j ≠ 2) (hj' : Silent j I f)
    (hq : q ∈ Ω) (a : 𝓡) : f s (line j q a) = f s q := by
  rw [← sub_eq_zero, ← ftc h hs (fun t _ => inside hj hq t)]
  exact intervalIntegral_eq_zero_of_uIcc (fun t _ => hj' s hs _ (inside hj hq t))

theorem center (h0 : Silent 0 I f) (h1 : Silent 1 I f) (hq : q ∈ Ω) :
    f s (q 2 • asymptoticUnitVec 2) = f s q := by
  have e : q 2 • asymptoticUnitVec 2 = line 1 (line 0 q (-q 0)) (-q 1) := by
    ext i
    fin_cases i <;> simp [line, asymptoticUnitVec]
  rw [e, slide h hs (by decide) h1 (inside (by decide) hq _), slide h hs (by decide) h0 hq]

theorem flat_d (h0 : Silent 0 I f) (h1 : Silent 1 I f) (hq : q ∈ Ω) :
    dirDerivWithin univ (asymptoticUnitVec 2) (f s) q 2 = 0 := by
  have := h.div s hs q hq
  rwa [cdiv, Fin.sum_univ_three, h0 s hs q hq, h1 s hs q hq, Pi.zero_apply, Pi.zero_apply,
    zero_add, zero_add] at this

theorem flat (h0 : Silent 0 I f) (h1 : Silent 1 I f) (hB : B < 9)
    (hq : q ∈ Ω) : f s q 2 = 0 := by
  let p := line 2 q (9 - q 2)
  have m := toward_top hq
  have vac : f s p = 0 := by
    have z : p 2 = 9 := by simp [p, line, asymptoticUnitVec]
    by_contra n
    have le := h.support s hs p (m right_mem_uIcc) n
    rw [z, abs_of_pos (by norm_num)] at le
    exact hB.not_ge le
  have d : (f s p - f s q) 2 = 0 := by
    unfold p
    rw [← ftc h hs m, ← intervalIntegral_eval (along_deriv h hs m 2)]
    exact intervalIntegral_eq_zero_of_uIcc fun _ ht => flat_d h hs h0 h1 (m ht)
  rwa [vac, Pi.sub_apply, Pi.zero_apply, zero_sub, neg_eq_zero] at d

end Both

theorem band (h : CInk I B f) (h0 : Silent 0 I f) (h1 : Silent 1 I f)
    (hB : B < 9) : Band I B f :=
  ⟨h, fun _ hs _ => center h hs h0 h1, fun _ hs _ => flat h hs h0 h1 hB⟩

/-- Horizontal homotopy. The first two summands can be realized as
curls, the last directly. No enlargement of the support slab in Col. -/
theorem resolve (h : CInk I B f) (hi : IsOpen I) (hB : B < 9) :
    ∃ u v w, CInk I B u ∧ CInk I B v ∧ Band I B w ∧
      ∀ s ∈ I, ∀ q ∈ Ω, f s q =
        dirDerivWithin univ (asymptoticUnitVec 0)
          (u s) q + dirDerivWithin univ (asymptoticUnitVec 1) (v s) q + w s q := by
  have j : (0 : Fin 3) ≠ 2 := by decide
  have k : (1 : Fin 3) ≠ 2 := by decide
  have m := closed h j hi (RegularOn.const 1)
  refine ⟨_, _, _, closed h j hi RegularOn.id, closed m k hi RegularOn.id,
    band (closed m k hi (RegularOn.const 1)) (keep m k (quiet h j)) (quiet m k) hB,
    fun s hs q hq => ?_⟩
  rw [split_one h j hs hq, split_one m k hs hq, add_assoc, sub_add_cancel, sub_add_cancel]

end Horizontal

end Col

section Realization

/-! ## Real operators producing divergence-free fields -/

/-- Smooth solenoidal ink, doubly periodic horizontally, vertical support in a slab. -/
structure Black (b : ℝ) (f : ℝ → R3 → R3) : Prop extends Ink b f where
  solenoidal : ∀ s q, coordDivergence (f s) q = 0

variable {b : ℝ}

section Real
variable {f : ℝ → R3 → R3}

theorem diff (h : Ink b f) (s : ℝ) (q : R3) : DifferentiableAt ℝ (f s) q :=
  (h.smooth.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) _

theorem vacuum (h : Ink b f) (s : ℝ) {q : R3} (hq : b < |q 2|) : f s q = 0 :=
  not_ne_iff.mp fun n => hq.not_ge (h.support s q n)

theorem Black.add (h : Black b f) {g} (k : Black b g) :
    Black b (fun s q => f s q + g s q) where
  smooth := h.smooth.add k.smooth
  per s q q' d := congrArg₂ _ (h.per s q q' d) (k.per s q q' d)
  support s q n := le_of_not_gt fun hq =>
    n (by rw [vacuum h.toInk s hq, vacuum k.toInk s hq, zero_add])
  solenoidal s q := by
    rw [coordDivergence_op.add (diff h.toInk s q)
      (diff k.toInk s q), h.solenoidal, k.solenoidal, zero_add]

/-- For smooth `g`, the curl of `g × eⱼ`. -/
def shear (j : Fin 3) (g : ℝ → R3 → R3) (s : ℝ) (q : R3) :=
  partialDeriv j (g s) q - coordDivergence (g s) q • unitVec j

theorem black_curl (h : Ink b f) : Black b (fun s => curl (f s)) where
  smooth := contDiff_iff_contDiffAt.mpr fun (_, _) =>
    curl_op.uncurry h.smooth.contDiffAt (by simp)
  per s q q' d := by
    have e : (fun x => f s (x + (q - q'))) = f s :=
      funext fun x => h.per s _ _ (by rw [add_sub_cancel_left]; exact d)
    have := curl_op.comp_add_right (f s) (q - q') q'
    rw [e, add_sub_cancel] at this
    exact this.symm
  support s q n := by
    refine le_of_not_gt fun hq => n ?_
    have e : f s =ᶠ[𝓝 q] fun _ => 0 := by
      filter_upwards [(smooth_coord 2).continuous.abs.continuousAt (Ioi_mem_nhds hq)]
        with _ hx using vacuum h _ hx
    rw [curl_op.congr e, curl_op.const]
  solenoidal s q := by
    have r : ContDiff ℝ 2 (f s) :=
      (h.smooth.comp (contDiff_const.prodMk contDiff_id)).of_le
        (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))
    exact coordDivergence_curl r.contDiffAt

theorem black_shear (h : Ink b f) (j : Fin 3) : Black b (shear j f) := by
  have e : shear j f = fun s => curl (fun q => cross (f s q) (unitVec j)) := by
    funext s q
    rw [curl_cross_const (diff h s q), jacobian_unitVec, shear]
  rw [e]
  exact black_curl {
    smooth := contDiff_cross h.smooth contDiff_const
    per := fun s q q' d => by simp only [h.per s q q' d]
    support := fun s q n => le_of_not_gt fun hq =>
      n (by rw [vacuum h s hq]; simp) }

def height (z : ℝ) : R3 := z • unitVec 2

def project (q : R3) := q - height (q 2)

/-- Horizontal band depending only on height. -/
def stripe (g : ℝ → R3 → R3) (s : ℝ) (q : R3) :=
  project (g s (height (q 2)))

theorem smooth_height : ContDiff ℝ ∞ height := contDiff_id.smul contDiff_const

theorem smooth_project : ContDiff ℝ ∞ project :=
  contDiff_id.sub (smooth_height.comp (smooth_coord 2))

theorem height_level (z : ℝ) : height z 2 = z := by simp [height, unitVec]

theorem ink_stripe (h : Ink b f) : Ink b (stripe f) where
  smooth := smooth_project.comp (h.smooth.comp
    (contDiff_fst.prodMk (smooth_height.comp ((smooth_coord 2).comp contDiff_snd))))
  per s q q' d := by rw [stripe, stripe, d.level]
  support s q n := by
    refine le_of_not_gt fun hq => n ?_
    rw [stripe, vacuum h _ (by rwa [height_level])]
    simp [project, height]

theorem black_stripe (h : Ink b f) : Black b (stripe f) where
  toInk := ink_stripe h
  solenoidal s q := by
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : j = 2
    · subst j
      have e : (fun x => stripe f s x 2) = fun _ => 0 := by ext; simp [stripe, project, height_level]
      rw [← partialDeriv_val 2 (diff (ink_stripe h) s q), e]
      simp
    let g := fun z => project (f s (height z))
    have r : ContDiff ℝ ∞ g :=
      smooth_project.comp (h.smooth.comp (contDiff_const.prodMk smooth_height))
    have d : DifferentiableAt ℝ (fun x : R3 => x 2) q :=
      (smooth_coord 2).differentiable (by simp) _
    change partialDeriv j (fun x : R3 => g (x 2)) q j = 0
    rw [partialDeriv_comp _ (g := g) (f := fun x : R3 => x 2) (r.differentiable (by simp) _) d,
      partialDeriv_coord, ite_eq_right (Ne.symm hj), map_zero]
    rfl

end Real

/-! ## Represent the decomposition

For the axial derivative of `u`, we'd like to just take the
corresponding real derivative. But the representative of `u` might
have a tiny divergence. Use the curl instead, i.e. correct by this
divergence in the axial direction. Represent the horizontal band by
explicitly projecting both input and output.
-/

variable [Scale]

def rise (z : 𝓡) : CEu 3 := CEu.ofVc (z • asymptoticUnitVec 2)
def plane (q : CEu 3) := q - rise (q.toVc 2)

theorem sm_height : SMRep (fun _ => height) rise :=
  SMRepOn.id.smul (.const (SMRepOn.represents_unitVec 2))

theorem sm_project : SMRep (fun _ => project) plane :=
  SMRepOn.id.sub (sm_height.comp_univ (sm_coord 2))

section Represent
variable {I : Set 𝓡} {B : 𝓡} {f : 𝓡 → AsymptoticVector3 → AsymptoticVector3} {g : ℕ → ℝ → R3 → R3}

/-- Any representative of a band remains such after centering the
horizontal coordinates before evaluation, and projecting the output
to horizontal components. -/
theorem stripe_rep (h : Band I B f) (hg : SV g f (I ×ˢ cslab 10)) :
    SV (fun i => stripe (g i)) f (I ×ˢ cslab 10) := by
  have i := SMRepOn.id (S := strip I)
  have center := i.fst.prodMk ((sm_height.comp_univ (sm_coord 2)).comp_univ i.snd)
  have m : MapsTo (fun p => (p.1, rise (p.2.toVc 2))) (strip I) (strip I) := by
    rintro ⟨s, q⟩ ⟨hs, hq⟩
    refine ⟨hs, ?_⟩
    change |(q.toVc 2 • (asymptoticUnitVec 2 : AsymptoticVector3)) 2| < 10
    simpa [asymptoticUnitVec] using (show |q.toVc 2| < 10 from hq)
  refine (sm_project.comp_univ (hg.comp center m)).congr ?_
  rintro ⟨s, q⟩ ⟨hs, hq⟩
  change _ = plane (CEu.ofVc (f s (q.toVc 2 • asymptoticUnitVec 2)))
  rw [h.center s hs q.toVc hq]
  suffices f s q.toVc = f s q.toVc - f s q.toVc 2 •
    (asymptoticUnitVec 2 : AsymptoticVector3) from this
  rw [h.flat s hs q.toVc hq, zero_smul, sub_zero]

abbrev eu (f : 𝓡 → AsymptoticVector3 → AsymptoticVector3) (s : 𝓡) (q : CEu 3) :=
  CEu.ofVc (f s q.toVc)

theorem shear_rep (h : CInk I B f) (hg : SV g f (I ×ˢ cslab 10))
    (hi : IsOpen I) (j : Fin 3) :
    SV (fun i => shear j (g i))
      (fun s => dirDerivWithin univ (asymptoticUnitVec j) (f s)) (I ×ˢ cslab 10) := by
  have o : IsOpen (strip I) := hi.prod isOpen_cslab
  have d := SMRepOn.coordDivergence_snd (f := eu f) hg (slice_open o)
  have p := SMRepOn.partialDeriv_snd (f := eu f) hg (slice_open o) j
  refine (p.sub (d.smul (.const (SMRepOn.represents_unitVec j)))).congr ?_
  rintro ⟨s, q⟩ ⟨hs, hq⟩
  suffices dirDerivWithin univ (asymptoticUnitVec j) (f s) q.toVc =
      dirDerivWithin univ (asymptoticUnitVec j)
        (f s) q.toVc - cdiv univ (f s) q.toVc • asymptoticUnitVec j from this
  rw [h.div s hs q.toVc hq, zero_smul, sub_zero]

end Represent

/-- Solve all constraints for a density. -/
theorem makeBlack {a c B f} (h : CInk (Ioo a c) B f) (hB : B < 9)
    (hb : Represents (fun _ => b) (B+1/4)) :
    ∃ g, SV g f (Ioo a c ×ˢ cslab 10) ∧ ∀ i, Black b (g i) := by
  obtain ⟨u, v, w, hu, hv, hw, e⟩ := Horizontal.resolve h isOpen_Ioo hB
  obtain ⟨_, U, U'⟩ := makeInk hu hb
  obtain ⟨_, V, V'⟩ := makeInk hv hb
  obtain ⟨_, W, W'⟩ := makeInk hw.toCInk hb
  refine ⟨_, ?_, fun i => ((black_shear (U' i) 0).add
    (black_shear (V' i) 1)).add (black_stripe (W' i))⟩
  exact (((shear_rep hu U isOpen_Ioo 0).add
    (shear_rep hv V isOpen_Ioo 1)).add (stripe_rep hw W)).congr
    (fun q hq => e _ hq.1 q.2.toVc hq.2)

end Realization

/-! ## Tape assembly -/

public theorem step : WStep (SlabLaw) (Tape : TapeLaw) := by
  filter_upwards
  intros
  obtain ⟨y, hy, y'⟩ := makeVector SlabLaw.chart.regular
    (fun s hs q hq r hr => (SlabLaw.chart.deck s hs q hq r hr).mpr)
  obtain ⟨u, hu, u'⟩ := makeBlack SlabLaw.base (by norm_num) narrow
  obtain ⟨v, hv, v'⟩ := makeBlack SlabLaw.variation (by norm_num) wide
  obtain ⟨a, ha, a'⟩ := makePiece
  obtain ⟨c, hc, c'⟩ := makeClock SlabLaw.tangent
  let : Tape := ⟨y, u, v, a, c⟩
  exact ⟨inferInstance, hy, hu, hv, ha, hc, Eventually.of_forall fun i =>
    ⟨y' i, (u' i).toInk, (v' i).toInk, (u' i).solenoidal, (v' i).solenoidal,
     (a' i).1, c' i, (a' i).2.1, (a' i).2.2⟩⟩

end HarmonicTransfer.PhysicalTransfer.Layer.Tapes

end

end OAI.MathematicalPhysics.NavierStokes
