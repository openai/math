module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.Measurement.Stability

/-!
# Recoverable sections on orientation pieces

Key: two different scales of left inverse for active and dormant pieces.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid PadCalculus
open FlagInterpolation hiding ht Maps

variable [M : World] [Arith M] [BandRules M]
variable {k β : ★ ℝ} {a : ★ Arena} {c : ℕ}

namespace OrientationData
variable (e : OrientationData k β a c)
variable {I J : Type} [DecidableEq I] [Fintype I] [FrameIx I]
  [DecidableEq J] [Fintype J] [FrameIx J]
variable {P Q : ℕ} {F G : ModuleFlag (★ℂ) I} {F' G' : ModuleFlag (★ℂ) J}
variable {X : Case I} {Y : Case J}

variable {f : Matrix J I (★ℂ)}

omit [BandRules M] [FrameIx I] [DecidableEq J] [FrameIx J] in
open ComplexAPI in
private lemma rescale {v : ★ℝ} (hk : Huge k) (hv : Huge v)
    (w : SplitMono (Poly v) F F' f) :
    ∃ z, Soft k z ∧ Poly v (cnorm z)⁻¹ ∧
    ∃ r, FlagInterpolation.Maps F' F r ∧ MaxEntry (Subpower k) r ∧ r * f = z • 1 := by
  obtain ⟨r,s,a⟩ := w
  let d := 1 + ∑ p : I × J, cnorm (r p.1 p.2)
  have de : 1 ≤ d := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => cnorm_nonneg _)
  have dp : 0 < d := zero_lt_one.trans_le de
  let z := (d⁻¹ : ★ℝ)
  have n : cnorm (z : ★ℂ) = d⁻¹ := cnorm_of_nonneg (inv_nonneg.mpr dp.le)
  refine ⟨(z:★ℂ), ⟨?_,?_⟩, ?_, (z:★ℂ) • r, s.retract.smul _, ?_, by rw [smul_mul,s.left]⟩
  · rw [Ne, ← cnorm_eq_zero,n]
    exact inv_ne_zero dp.ne'
  · rw [n]
    exact (Subpower.one hk).of_le (inv_le_one_of_one_le₀ de)
  · rw [n,inv_inv]
    exact (Poly.one hv).add (Poly.sum (fun _ _ => a _ _) hv) hv

  · intro i j
    change Subpower k (cnorm (_ * _))
    rw [cnorm_mul,n]
    apply (Subpower.one hk).of_le
    rw [inv_mul_le_iff₀ dp,mul_one]
    exact (Finset.single_le_sum (f := fun p : I × J => cnorm (r p.1 p.2))
      (fun _ _ => cnorm_nonneg _) (Finset.mem_univ (i,j))).trans
        (le_add_of_nonneg_left zero_le_one)

lemma bright_sections (h : Fits P F) (t : Fits P F')
    (a : MaxEntry (Subpower k) f) (w : SplitMono (Poly (swell k β)) F F' f) :
    Sections f (e.lo P) (active (pulse k β) (e.lo P) (e.edge P))
      (e.bright P F) (e.bright P F') := by
  obtain ⟨z,n,p,r,m,b,s⟩ := rescale e.huge_k e.jump.upper w
  refine sections_of_scaled a (le_active ..) ?_ ?_ n (e.generic.full_scalar n p
    ⟨le_active ..,(e.slit P).active_mono le_rfl (e.edge_le P)⟩) s
    (e.bright_maps P (good_of_fits t) (good_of_fits h) b m)
  · rw [← active_tutti (pulse_ne _ _)]
    exact (e.slits P).active_mem (e.row_mem h)
  · rw [← active_tutti (pulse_ne _ _)]
    exact (e.slits P).active_mem (e.row_mem t)

lemma dimmed_sections (h : Fits P F) (t : Fits P F')
    (a : MaxEntry (Subpower k) f) (w : SplitMono (Poly k) F F' f) :
    Sections f (e.lo P) (dormant (pulse k β) (e.lo P) (e.edge P))
      (e.dimmed P F) (e.dimmed P F') := by
  obtain ⟨z,n,p,r,m,b,s⟩ := rescale e.huge_k e.huge_k w
  have l := (e.slit P).le_dormant (e.edge_order P)
  refine sections_of_scaled a l ?_ ?_ n (e.full_scalar n p
    ⟨l,(dormant_le ..).trans (e.edge_le P)⟩) s
    (e.dimmed_maps P (good_of_fits t) (good_of_fits h) b m)
  · rw [← dormant_tutti (pulse_ne _ _)]
    exact (e.slits P).dormant_mem (e.row_mem h)
  · rw [← dormant_tutti (pulse_ne _ _)]
    exact (e.slits P).dormant_mem (e.row_mem t)

private lemma flipTest {x : e.Orb I} {y : e.Orb J} {H : e.Orb Unit}
    (r : f.map star = f)
    (s : Sections f (e.lo P) H x y) :
    Sections f (e.lo P) (conj H) (conj x) (conj y) := by
  have g (p : e.Orb (I ⊕ J)) : conj (twist f p) = twist f (conj p) := by
    -- as in Grid.Orbit.Arrows

    have w : (fromBlocks 1 0 f 1 : Matrix (I ⊕ J) (I ⊕ J) (★ℂ)).map star =
        fromBlocks 1 0 (f.map star) 1 := by
      ext (i|i) (j|j) <;> simp [one_apply] <;> split <;> simp
    change conj (play _ p) = _
    rw [conj_play (shear_det_ne f),w,r]; rfl
  have k (p : e.Orb (I ⊕ J)) :
      conj ((twist f).symm p) = (twist f).symm (conj p) := by
    apply (twist f).injective; rw [← g]; simp
  refine ⟨s.tame, (e.conj_lo P) ▸ conj_mono s.order, e.conj_mem s.source,
    e.conj_mem s.target, ?_⟩
  simpa only [conj_inf,conj_tensor,k,conj_tutti,e.conj_lo] using conj_mono s.test

lemma blend_sections (h : Fits P F) (t : Fits P G) (h' : Fits P F') (t' : Fits P G')
    (r : f.map star = f) (a : MaxEntry (Subpower k) f)
    (m : SplitMono (Poly (swell k β)) F F' f) (n : SplitMono (Poly k) G G' f) :
    Sections f (e.lo P) (e.hi P) (e.blend P F G) (e.blend P F' G') := by
  have b := (e.bright_sections h h' a m).sup (e.dimmed_sections t t' a n) (e.slit P).duo
  rw [(e.slit P).recombine ⟨e.edge_order P,le_rfl⟩] at b
  rw [← e.stage]
  exact b.sup (e.flipTest r b) (e.duo P)

lemma sections (a : X.Costs k P) (b : Y.Costs k P)
    {f} (h : X.Into k β Y f) :
    Sections (X.bareMap Y (f.map cxMap)) (e.lo P) (e.hi P) (e.base P X) (e.base P Y) := by
  have := e.giant
  have := e.giant'
  have x : Both (Poly k) X.rack⁻¹ := a.good.gauge.cx.inv
  have y : Both (Poly k) Y.rack⁻¹ := b.good.gauge.cx.inv
  have w : X.bareMap Y (f.map cxMap) * X.rack⁻¹.val = Y.rack⁻¹.val * (f.map cxMap) := by
    simp [Case.bareMap,Matrix.mul_assoc]
  exact e.blend_sections a.lit a.unlit b.lit b.unlit
    (by rw [Case.bareMap_real,real_matrix]) (Case.bareMap_small h.gauge.gaze)
    (h.active.act (x.relax e.jump.poly) (y.relax e.jump.poly) w) (h.dormant.act x y w)

variable {K : Band}

lemma level_read {Y : Case (I ⊕ J)} (a : X.Costs k P) (b : Y.Costs k P)
    (h : X.Into k β Y (matInl I J _)) (l : K.Holds (sLog k) (24*P + 3*P)) :
    ValuedLattice.pull (K.inl (ixOf I) (ixOf J)) (band K (e.weigh Y)) ≤ band K (e.weigh X) := by
  rw [e.weigh_eq a,e.weigh_eq b]
  obtain ⟨_,id,g⟩ := h.gauge.split

  refine (e.sections a b h).pull_inl (e.focus_lo _) (e.focus_hi _) a.rack b.rack
    ?_ (Case.bareMap_small g) ?_ l
  · simp [Case.bareMap,map_matInl, ← Matrix.mul_assoc]
  · rw [Case.bareMap,Case.bareMap]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Y.rack.val, Units.mul_inv,Matrix.one_mul,
      ← Matrix.mul_assoc _ _ X.rack.val, ← Matrix.map_mul,id]
    simp

end OrientationData
end OAI.AlgebraicGeometry.ZilberPink.Availability
