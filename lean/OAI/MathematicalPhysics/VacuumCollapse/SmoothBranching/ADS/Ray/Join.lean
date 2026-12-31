module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallDirectRayAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorCone
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorProjection
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManScalar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManVel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSpaceIso
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# Joining rays and sheets

Cf. ADl3. The concatenation argument for individual rays rests on
simple Lorentzian algebra: a future null tangent is already determined by
momentum on the spacelike seam. The concatenation itself then uses
the flow property.

For sheets (ADl1), the same seam argument applies to a single ruling.
Splicing full sheets needs a careful reparametrization. Here we show
how to sew it once we know that the two sheets overlap near the seam
by a change of parameters, by blending the change in a collar. This
will be used after the actual overlap is established using geodesic
uniqueness; importantly no loss of derivatives is necessary.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ray

set_option autoImplicit false

@[expose] public section
noncomputable section

section

open Set Filter
open scoped Topology ContDiff Matrix

variable {M : Mfd 4} {W : Wall M} {K O : Set M} {k : ℕ∞ω}
  {p q q' r : Tangent M} {c : ℝ}

lemma regularAround (h : W.Around k K) : ∃ O, K ⊆ O ∧ W.h.Regular 2 O := by
  obtain ⟨_, hu, hk⟩ := h
  obtain ⟨O, hO, hr⟩ := hu.regularNear
  exact ⟨O, hk.trans hO, hr.of_le hu.low⟩

lemma Light.smul (h : Light W p) (hc : 0 < c) : Light W (c • p) := by
  refine ⟨h.1.smul hc.le, ?_, smul_ne_zero hc.ne' h.2.2⟩
  unfold Lor.normSq
  rw [Tangent.smul_base, Tangent.smul_vec, bil_smul_smul]
  exact mul_eq_zero_of_right _ h.2.1

lemma Light.of_smul (h : Light W (c • p)) (hc : 0 < c) : Light W p := by
  have h' := h.smul (inv_pos.mpr hc)
  rwa [← mul_smul, inv_mul_cancel₀ hc.ne', one_smul] at h'

/-! ## Latching -/

/-- Uniqueness of a future null vector given its tangential momentum
on a spacelike hyperplane. -/
lemma eq_of_tangential {C : Cone 4} (hg : C.Good) {A : Mat 4 3}
    (ha : (pull C.g A).PosDef) {v w : V 4}
    (hv : C.causal v) (hw : C.causal w)
    (nv : bil C.g v v = 0) (nw : bil C.g w w = 0)
    (he : ∀ u, bil C.g v (A *ᵥ u) = bil C.g w (A *ᵥ u)) : v = w := by
  -- Their difference is both orthogonal and nontimelike.
  have nn : 0 ≤ bil C.g (v - w) (v - w) := by
    rw [bil_sub_self hg.isSymm, nv, nw, add_zero, sub_nonneg]
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (hg.bil_causal hv hw)
  obtain ⟨u, hu⟩ := hg.toLorentz.exists_unitNormal ha
  obtain ⟨b, hb⟩ : ∃ b : ℝ, v - w = b • u :=
    ⟨_, hu.perp_smul fun z => by rw [bil_sub_left, he, sub_self]⟩
  rw [hb, bil_smul_smul] at nn
  rw [← sub_eq_zero, hb]
  by_cases h : b = 0
  · rw [h, zero_smul]
  exact (nn.not_gt (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero h) hu.bil_neg)).elim

/-- Uniqueness up to scale when tangential momenta are given up to scale. -/
lemma Light.eq_smul {x : M} (hp : Light W p) (hq : Light W q)
    (ep : p.base = x) (eq : q.base = x) (hg : (W.h.cone x).Good) {A : Mat 4 3}
    (ha : (pull (W.h.mat x) A).PosDef)
    (hc : 0 < c)
    (he : ∀ u, bil (W.h.mat p.base) p.vec (A *ᵥ u) =
      c * bil (W.h.mat q.base) q.vec (A *ᵥ u)) :
    p = c • q := by
  rcases p with ⟨xp, v⟩
  rcases q with ⟨xq, w⟩
  change xp = x at ep
  change xq = x at eq
  subst xp
  subst xq
  have h := hq.smul hc
  refine Tangent.ext rfl ?_
  refine eq_of_tangential hg ha hp.1 h.1 hp.2.1 h.2.1 ?_
  intro u
  rw [Tangent.smul_vec, bil_smul_left]
  exact he u

lemma Latch.aligned {a : cyl → M} {z : Stamp} (hp : Latch W a z p) (hq : Latch W a z q)
    (lp : Light W p) (lq : Light W q) (hg : (W.h.cone p.base).Good) :
    ∃ c : ℝ, 0 < c ∧ p = c • q := by
  obtain ⟨s, hs, es⟩ := hp.momentum
  obtain ⟨t, ht, et⟩ := hq.momentum
  refine ⟨_, div_pos hs ht, lp.eq_smul lq hp.base hq.base
    (hp.base ▸ hg) hp.space.posDef (div_pos hs ht) ?_⟩
  intro u
  rw [es, et]
  rw [mul_neg, ← mul_assoc, div_mul_cancel₀ _ ht.ne']

/-! ## Concatenating affine geodesics -/

lemma Link.start_mem (h : Link W K p q) : p.base ∈ K := by
  obtain ⟨_, T, hT, γ, _, m, _, e, _⟩ := h
  exact e ▸ m 0 (left_mem_Icc.mpr hT.le)

/-- Changing the speed of an affine ray. -/
lemma Link.scale [Lor.GeoCore] (h : Link W K p q) (hc : 0 < c) :
    Link W K (c • p) q := by
  obtain ⟨l, T, hT, γ, geo, m, phys, ep, eq, d, hd, ed⟩ := h
  have e : c * (T / c) = T := mul_div_cancel₀ T hc.ne'
  have hm : MapsTo (fun t => c * t) (Icc 0 (T / c)) (Icc 0 T) :=
    fun _ ht => ⟨mul_nonneg hc.le ht.1, (mul_le_mul_of_nonneg_left ht.2 hc.le).trans_eq e⟩
  refine ⟨l.smul hc, _, div_pos hT hc, _, geo.scale c hm,
    fun t ht => m _ (hm ht), fun t ht => phys _ ⟨mul_nonneg hc.le ht.1,
      (mul_lt_mul_of_pos_left ht.2 hc).trans_eq e⟩, ?_, ?_⟩
  · rw [mul_zero, ep]
  · rw [e]
    exact ⟨eq, c * d, mul_pos hc hd, by rw [Tangent.smul_vec, ed, mul_smul]⟩

lemma Link.rescale_end (h : Link W K p q) (hc : 0 < c) (eq : q = c • q') :
    Link W K p q' := by
  subst q
  obtain ⟨l, T, hT, γ, geo, m, phys, ep, e, d, hd, ed⟩ := h
  exact ⟨l, T, hT, γ, geo, m, phys, ep, e, d * c, mul_pos hd hc,
    by rw [ed, Tangent.smul_vec, mul_smul]⟩

section Flow

variable [Lor.GeoCore]

lemma link_iff_flow (hr : W.h.Regular 2 O) (hK : K ⊆ O) :
    Link W K p q ↔ Light W p ∧ ∃ T : ℝ, 0 < T ∧
      (∀ t ∈ Icc 0 T,
        W.h.Lives O p t ∧ (W.h.flow O p t).base ∈ K ∧
          (t < T → 0 < W.Ω (W.h.flow O p t).base)) ∧
      ∃ c : ℝ, 0 < c ∧ W.h.flow O p T = c • q := by
  constructor
  · rintro ⟨l, T, hT, γ, g, m, ph, rfl, eq, c, hc, ec⟩
    have hm : MapsTo (fun t => (γ t).base) (Icc 0 T) O := fun _ ht => hK (m _ ht)
    have hsub {t : ℝ} (ht : t ∈ Icc 0 T) : uIcc 0 t ⊆ Icc 0 T :=
      ordConnected_Icc.uIcc_subset (left_mem_Icc.mpr hT.le) ht
    refine ⟨l, T, hT, ?_, c, hc, ?_⟩
    · intro t ht
      rw [g.flow_eq hr hm (hsub ht) rfl]
      exact ⟨g.lives_zero_start hm (hsub ht), m t ht, fun e => ph t ⟨ht.1, e⟩⟩
    · rw [g.flow_eq hr hm (hsub (right_mem_Icc.mpr hT.le)) rfl]
      exact Tangent.ext eq ec
  · rintro ⟨l, T, hT, h, c, hc, e⟩
    refine ⟨l, T, hT, _, (hr.geoOn_flow p).mono (fun t ht => (h t ht).1),
      fun t ht => (h t ht).2.1, fun t ht => (h t (Ico_subset_Icc_self ht)).2.2 ht.2,
      Lor.flow_zero .., ?_, c, hc, ?_⟩ <;> rw [e] <;> rfl

lemma Link.trans (h : Link W K p q) (h' : Link W K q r)
    (hr : W.h.Regular 2 O) (hK : K ⊆ O) : Link W K p r := by
  obtain ⟨l, s, hs, h, c, hc, e⟩ := (link_iff_flow hr hK).mp h
  obtain ⟨_, t, ht, h', d, hd, e'⟩ := (link_iff_flow hr hK).mp
    (show Link W K (W.h.flow O p s) r from e.symm ▸ h'.scale hc)
  have ls := (h s (right_mem_Icc.mpr hs.le)).1
  refine (link_iff_flow hr hK).mpr ⟨l, _, add_pos hs ht, ?_, d, hd, ?_⟩
  · rintro u ⟨hu, hu'⟩
    rcases lt_or_ge u s with hu''|hu''
    · obtain ⟨a, b, ph⟩ := h u ⟨hu, hu''.le⟩
      exact ⟨a, b, fun _ => ph hu''⟩
    · obtain ⟨v, rfl⟩ := exists_add_of_le hu''
      obtain ⟨a, b, ph⟩ := h' v ⟨nonneg_of_le_add_right hu'', le_of_add_le_add_left hu'⟩
      rw [ls.flow_add hr a]
      exact ⟨ls.add hr a, b, fun he => ph (lt_of_add_lt_add_left he)⟩
  · exact (ls.flow_add hr (h' t (right_mem_Icc.mpr ht.le)).1).trans e'

end Flow

section Join

variable [Lor.GeoAPI]

lemma Light.flow {t : ℝ} (h : Light W p) (hr : W.h.Regular 2 O) (ht : W.h.Lives O p t) :
    Light W (W.h.flow O p t) :=
  ⟨ht.isCausal hr h.1, (ht.normSq_flow hr).trans h.2.1, ht.flow_vec_ne_zero hr h.2.2⟩

lemma Link.end_light (h : Link W K p q)
    (hr : W.h.Regular 2 O) (hK : K ⊆ O) : Light W q := by
  obtain ⟨l, T, hT, h, c, hc, e⟩ := (link_iff_flow hr hK).mp h
  exact Light.of_smul (e ▸ l.flow hr (h T (right_mem_Icc.mpr hT.le)).1) hc

variable {a b : cyl → M} {e : V 3 → M} {B : Set (V 3)} {X Y : Set Stamp} {A : Set cyl}

/-- Latches allow concatenation at a spacelike seam. -/
lemma Link.join {z : Stamp} (h : Link W K p q) (h' : Link W K q' r)
    (l : Latch W a z q) (l' : Latch W a z q') (hw : W.Around k K) : Link W K p r := by
  obtain ⟨_, hK, hr⟩ := regularAround hw
  obtain ⟨c, hc, e⟩ := l.aligned l' (h.end_light hr hK) h'.1 (hr.good _ (hK h.end_mem))
  exact (h.rescale_end hc e).trans h' hr hK

lemma feed_across (h : Feed W K e B a X) (h' : Across W K a X b Y)
    (hw : W.Around k K) : Feed W K e B b Y := by
  refine ⟨h.1, fun p hp lp => ?_⟩
  obtain ⟨_, l, z, hz, latch⟩ := h.2 p hp lp
  obtain ⟨_, _, latch', l', endpt⟩ := h' z hz
  exact ⟨_, l.join l' latch latch' hw, endpt⟩

lemma feed_shine (h : Feed W K e B a X) (h' : Shine W K a X A)
    (hw : W.Around k K) : Lit W K e B A := by
  refine ⟨h.1, fun p hp lp => ?_⟩
  obtain ⟨_, l, z, hz, latch⟩ := h.2 p hp lp
  obtain ⟨_, _, latch', l', endpt⟩ := h' z hz
  exact ⟨_, l.join l' latch latch' hw, endpt⟩

end Join

/-! ## Preparations for joining sheets

The cut condition already aligns ruling velocities at a seam.
We will later need some elementary facts about reparametrizing
sheets; we separate them from the task of constructing a smooth
reparametrization on the overlap.
-/

variable {F G H a : cyl → M} {x : sph 2} {t : ℝ} {z : cyl}
  {d : sph 2 → ℝ} {f : sph 2 → sph 2}

lemma reg_cyl : Reg cyl k :=
  reg_line.prod (sph.reg 2 k)

/-- Unit in the ruling parameter on the cylinder. -/
abbrev vert : V 3 := Pi.single 0 1

lemma vert_ne : vert ≠ 0 := fun e => by
  simpa [vert] using congrFun e 0

lemma vprod_line (a : V 1) : vprod 1 2 (a, 0) = a 0 • vert := by
  funext i
  refine Fin.addCases (m := 1) (n := 2) ?_ ?_ i
  · intro j
    rw [vprod_castAdd]
    fin_cases j
    simp [vert]
  · intro j
    rw [vprod_natAdd]
    have hj : Fin.natAdd 1 j ≠ (0 : Fin (1 + 2)) :=
      ne_of_gt (show 0 < 1 + j.val from Nat.add_pos_left Nat.one_pos _)
    simp only [vert, Pi.smul_apply, Pi.single_eq_of_ne hj, smul_zero, Pi.zero_apply]

lemma vprod_vert : vprod 1 2 (1, 0) = vert := by
  rw [vprod_line, Pi.one_apply, one_smul]

/-- Ruling direction in phase space. -/
def phase (F : cyl → M) (z : cyl) : Tangent M := ⟨F z, dot F z⟩

def Immersed (F : cyl → M) (z : cyl) : Prop :=
  Function.Injective (jac cyl M F z).mulVec

def Ruled (W : Wall M) (F : cyl → M) (z : cyl) : Prop :=
  ∀ v, bil (W.h.mat (F z)) (dot F z) (jac cyl M F z *ᵥ v) = 0

lemma Immersed.dot_ne (h : Immersed F z) : dot F z ≠ 0 :=
  fun e => vert_ne (h (e.trans (Matrix.mulVec_zero _).symm))

lemma Sheet.light (h : Sheet W K k F) (hz : z.1 ∈ Icc 0 1) :
    Light W (phase F z) :=
  ⟨(h.ruled z hz).1, (h.ruled z hz).2 vert,
    Immersed.dot_ne (h.immersion z hz)⟩

lemma phase_congr (he : F =ᶠ[𝓝 z] G) : phase F z = phase G z := by
  unfold phase dot
  rw [he.eq_of_nhds, jac_congr he]

lemma Ruled.congr (h : Ruled W G z) (he : F =ᶠ[𝓝 z] G) : Ruled W F z := by
  unfold Ruled dot
  rw [he.eq_of_nhds, jac_congr he]
  exact h

/-! ### Matching at a cut -/

/-- Differential of the cut graph. -/
def cutTangent (d : sph 2 → ℝ) (x : sph 2) (u : V 2) : V 3 :=
  vprod 1 2 (jac (sph 2) line d x *ᵥ u, u)

lemma cut_decomp (d : sph 2 → ℝ) (x : sph 2) (v : V 3) :
    ∃ (s : ℝ) (u : V 2), v = s • vert + cutTangent d x u := by
  obtain ⟨⟨a, u⟩, rfl⟩ := (vprod 1 2).surjective v
  let b := jac (sph 2) line d x *ᵥ u
  refine ⟨(a - b) 0, u, ?_⟩
  unfold cutTangent
  rw [← vprod_line, ← map_add]
  rw [Prod.mk_add_mk, sub_add_cancel, zero_add]

namespace Cut

lemma tangent (h : Cut W F t f a d) (hF : CdAt cyl M 1 F (t, x))
    (hf : CdAt (sph 2) (sph 2) 1 f x) (u : V 2) :
    jac cyl M F (t, x) *ᵥ vprod 1 2 (0, u) =
      jac cyl M a (d (f x), f x) *ᵥ
        cutTangent d (f x) (jac (sph 2) (sph 2) f x *ᵥ u) := by
  have hd := h.cd.cdAt (x := f x)
  have hi := sph.reg 2 1 (f x)
  have ha := (h.space (f x)).cd
  let j (y : sph 2) : cyl := (d y, id y)
  change CdAt cyl M 1 a (j (f x)) at ha
  have e : (fun y => F (t, y)) = (a ∘ (fun y => (d y, id y))) ∘ f :=
    funext h.eqn
  rw [← jac_partial_right hF, e,
    jac_comp _ (ha.comp (f x) (hd.prodMk hi)) hf, jac_comp _ ha (hd.prodMk hi),
    jac_prodMk hd hi, jac_id, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    vstack_mulVec, Matrix.one_mulVec]
  rfl

lemma injective (h : Cut W F t f a d) (hF : CdAt cyl M 1 F (t, x)) (hi : Immersed F (t, x))
    (hf : CdAt (sph 2) (sph 2) 1 f x) :
    Function.Injective (jac (sph 2) (sph 2) f x).mulVec := by
  intro u v e
  have e' : vprod 1 2 (0, u) = vprod 1 2 (0, v) := by
    apply hi
    rw [h.tangent hF hf, h.tangent hF hf, e]
  exact congrArg Prod.snd ((vprod 1 2).injective e')

lemma orthogonal (h : Cut W F t f a d) (hF : CdAt cyl M 1 F (t, x)) (hi : Immersed F (t, x))
    (hf : CdAt (sph 2) (sph 2) 1 f x) (hn : Ruled W F (t, x))
    (u : V 2) : bil (W.h.mat (F (t, x))) (dot F (t, x))
      (jac cyl M a (d (f x), f x) *ᵥ cutTangent d (f x) u) = 0 := by
  have hs : Function.Surjective (jac (sph 2) (sph 2) f x).mulVec :=
    LinearMap.surjective_of_injective (f := Matrix.toLin' (jac (sph 2) (sph 2) f x))
      (h.injective hF hi hf)
  obtain ⟨_, rfl⟩ := hs u
  rw [← h.tangent hF hf]
  exact hn _

end Cut

/-- Adjacent sheets, with a relabeling at the seam. -/
structure Matched (W : Wall M) (K : Set M) (k : ℕ∞ω) (F G : cyl → M) (f : sph 2 → sph 2)
    : Prop where
  around : W.Around k K
  left : Sheet W K k F
  right : Sheet W K k G
  cd : Cd (sph 2) (sph 2) k f
  injective : ∀ x, Function.Injective (jac (sph 2) (sph 2) f x).mulVec
  velocity : ∀ x, ∃ c : ℝ, 0 < c ∧ phase F (1, x) = c • phase G (0, f x)

lemma around_low (h : W.Around k K) : 2 ≤ k :=
  let ⟨_, hw, _⟩ := h
  hw.low

namespace Matched

lemma eqn (h : Matched W K k F G f) (x : sph 2) : F (1, x) = G (0, f x) :=
  let ⟨_, _, e⟩ := h.velocity x
  congrArg Tangent.base e

/-- Matching at an identified cut; in particular, the velocity directions line up. -/
lemma of_cut (hw : W.Around k K) (hF : Sheet W K k F) (hG : Sheet W K k G)
    (hf : Cd (sph 2) (sph 2) k f)
    (left : Cut W F 1 f a d) (right : Cut W G 0 id a d) :
    Matched W K k F G f := by
  have t : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have s : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have hk : 1 ≤ k := le_trans (by decide : (1 : ℕ∞ω) ≤ 2) (around_low hw)
  refine ⟨hw, hF, hG, hf, fun x => left.injective ((hF.cd _ t).of_le hk)
    (hF.immersion _ t) (hf.cdAt.of_le hk), fun x => ?_⟩
  obtain ⟨_, hK, hr⟩ := regularAround hw
  have good := hr.good _ (hK (hF.maps (1, x) t))
  rw [left.eqn x] at good
  -- Compare momenta on the seam chart. Both vanish on the cut
  -- tangent space, and have the same sign on the vertical.
  have c := div_pos_of_neg_of_neg (left.sign x) (right.sign (f x))
  refine ⟨_, c, (hF.light t).eq_smul (hG.light s) (left.eqn x) (right.eqn (f x))
    good (left.space (f x)).posDef c ?_⟩
  intro v
  obtain ⟨b, u, rfl⟩ := cut_decomp d (f x) v
  have l := left.orthogonal ((hF.cd (1, x) t).of_le hk) (hF.immersion _ t)
    (hf.cdAt.of_le hk) (hF.ruled _ t).2 u
  have r := right.orthogonal ((hG.cd (0, f x) s).of_le hk) (hG.immersion _ s)
    (sph.reg ..) (hG.ruled _ s).2 u
  simp only [id_eq] at r
  simp only [phase, Matrix.mulVec_add, Matrix.mulVec_smul, bil_add_right,
    bil_smul_right, l, r, add_zero]
  rw [mul_left_comm (_ / _) b]
  exact congrArg (b * ·) (div_mul_cancel₀ _ (right.sign (f x)).ne).symm

end Matched

/-! ### Reparametrization -/

/-- Change of time and relabeling, preserving the ruling. -/
def bend (τ : cyl → ℝ) (f : sph 2 → sph 2) (z : cyl) : cyl :=
  (τ z, f z.2)

/-- Speed of a parameter change along a ruling. -/
def speed (τ : cyl → ℝ) (z : cyl) : ℝ :=
  (jac cyl line τ z *ᵥ vert) 0

variable {τ : cyl → ℝ}

lemma cd_bend (hτ : CdAt cyl line k τ z) (hf : CdAt (sph 2) (sph 2) k f z.2) :
    CdAt cyl cyl k (bend τ f) z :=
  hτ.prodMk (hf.comp_snd z)

lemma jac_bend (hτ : CdAt cyl line 1 τ z) (hf : CdAt (sph 2) (sph 2) 1 f z.2)
    (u : V 1 × V 2) :
    jac cyl cyl (bend τ f) z *ᵥ vprod 1 2 u =
      vprod 1 2 (jac cyl line τ z *ᵥ vprod 1 2 u, jac (sph 2) (sph 2) f z.2 *ᵥ u.2) := by
  have hs : CdAt cyl (sph 2) 1 Prod.snd z := cdAt_snd (sph.reg ..)
  change jac cyl cyl (fun y => (τ y, (f ∘ Prod.snd) y)) z *ᵥ _ = _
  rw [jac_prodMk hτ (hf.comp z hs), jac_comp z hf hs, vstack_mulVec,
    ← Matrix.mulVec_mulVec, jac_snd, sndMat_mulVec_vprod]

lemma jac_bend_vert (hτ : CdAt cyl line 1 τ z) (hf : CdAt (sph 2) (sph 2) 1 f z.2) :
    jac cyl cyl (bend τ f) z *ᵥ vert = speed τ z • vert := by
  rw [← vprod_vert, jac_bend hτ hf, Matrix.mulVec_zero, vprod_vert, vprod_line]
  rfl

lemma inj_bend (hτ : CdAt cyl line 1 τ z) (hf : CdAt (sph 2) (sph 2) 1 f z.2)
    (hs : speed τ z ≠ 0)
    (hi : Function.Injective (jac (sph 2) (sph 2) f z.2).mulVec) :
    Function.Injective (jac cyl cyl (bend τ f) z).mulVec := by
  suffices h : ∀ v, jac cyl cyl (bend τ f) z *ᵥ v = 0 → v = 0 from
    fun {v w} e => sub_eq_zero.mp (h (v - w) (by rw [Matrix.mulVec_sub, e, sub_self]))
  intro v e
  obtain ⟨⟨a, b⟩, rfl⟩ := (vprod 1 2).surjective v
  have hb : b = 0 := by
    rw [jac_bend hτ hf] at e
    exact hi ((congrArg Prod.snd ((map_eq_zero_iff _ (vprod 1 2).injective).mp e)).trans
      (Matrix.mulVec_zero _).symm)
  subst b
  rw [vprod_line] at e ⊢
  rw [Matrix.mulVec_smul, jac_bend_vert hτ hf, smul_comm, smul_eq_zero] at e
  exact e.resolve_left hs

lemma phase_bend (hτ : CdAt cyl line 1 τ z) (hf : CdAt (sph 2) (sph 2) 1 f z.2)
    (hF : CdAt cyl M 1 F (bend τ f z)) :
    phase (F ∘ bend τ f) z = speed τ z • phase F (bend τ f z) := by
  refine Tangent.ext rfl ?_
  change jac cyl M _ z *ᵥ vert = _ • (jac cyl M F (bend τ f z) *ᵥ vert)
  rw [jac_comp _ hF (cd_bend hτ hf), ← Matrix.mulVec_mulVec,
    jac_bend_vert hτ hf, Matrix.mulVec_smul]

lemma Ruled.bend_map (h : Ruled W F (bend τ f z))
    (hτ : CdAt cyl line 1 τ z) (hf : CdAt (sph 2) (sph 2) 1 f z.2)
    (hF : CdAt cyl M 1 F (bend τ f z)) :
    Ruled W (F ∘ bend τ f) z := by
  intro v
  have e : dot (F ∘ bend τ f) z = speed τ z • dot F (bend τ f z) :=
    congrArg Tangent.vec (phase_bend hτ hf hF)
  rw [e, Function.comp_apply, jac_comp _ hF (cd_bend hτ hf), ← Matrix.mulVec_mulVec,
    bil_smul_left, h, mul_zero]

/-- Sheet conditions pointwise, except the sign of the defining function. -/
structure Snap (W : Wall M) (K : Set M) (k : ℕ∞ω) (F : cyl → M) (z : cyl) : Prop where
  mem : F z ∈ K
  cd : CdAt cyl M k F z
  inj : Immersed F z
  light : Light W (phase F z)
  ruled : Ruled W F z
  germ : 0 < W.Ω (F z) → ∀ᶠ y in 𝓝 z, Ruled W F y

lemma Sheet.snap (h : Sheet W K k F) (hz : z.1 ∈ Icc 0 1) :
    Snap W K k F z :=
  ⟨h.maps _ hz, h.cd _ hz, h.immersion _ hz, h.light hz, (h.ruled _ hz).2, h.germ _ hz⟩

lemma Sheet.of_snap (h : ∀ z : cyl, z.1 ∈ Icc 0 1 → Snap W K k F z)
    (phys : ∀ z : cyl, z.1 ∈ Ico 0 1 → 0 < W.Ω (F z)) :
    Sheet W K k F where
  maps z hz := (h z hz).mem
  phys := phys
  cd z hz := (h z hz).cd
  immersion z hz := (h z hz).inj
  ruled z hz := ⟨(h z hz).light.1, (h z hz).ruled⟩
  germ z hz := (h z hz).germ

lemma Snap.congr (h : Snap W K k F z) (he : G =ᶠ[𝓝 z] F) : Snap W K k G z where
  mem := he.eq_of_nhds.symm ▸ h.mem
  cd := h.cd.congr_of_eventuallyEq he
  inj := by unfold Immersed; rw [jac_congr he]; exact h.inj
  light := by rw [phase_congr he]; exact h.light
  ruled := h.ruled.congr he
  germ := by
    rw [he.eq_of_nhds]
    intro hp
    filter_upwards [h.germ hp, he.eventuallyEq_nhds] with y hy ey
    exact hy.congr ey

lemma Snap.bend_map (h : Snap W K k F (bend τ f z)) (hk : 1 ≤ k) (hm : Reg M 1)
    (hτ : CdAt cyl line k τ z) (hf : Cd (sph 2) (sph 2) k f) (hs : 0 < speed τ z)
    (hi : Function.Injective (jac (sph 2) (sph 2) f z.2).mulVec) :
    Snap W K k (F ∘ bend τ f) z := by
  have ht := hτ.of_le hk
  have hf₁ := hf.of_le hk
  have hF := h.cd.of_le hk
  refine ⟨h.mem, h.cd.comp z (cd_bend hτ hf.cdAt), ?_, ?_,
    h.ruled.bend_map ht hf₁.cdAt hF, ?_⟩
  · intro v w e
    rw [jac_comp _ hF (cd_bend ht hf₁.cdAt), ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec] at e
    exact inj_bend ht hf₁.cdAt hs.ne' hi (h.inj e)
  · rw [phase_bend ht hf₁.cdAt hF]
    exact h.light.smul hs
  · intro hp
    have hc := (cd_bend ht hf₁.cdAt).continuousAt.tendsto
    filter_upwards [hc.eventually (h.germ hp),
      hc.eventually (hF.eventually reg_cyl hm (by decide)),
      ht.eventually reg_cyl reg_line (by decide)] with y hr hy ht'
    exact hr.bend_map ht' hf₁.cdAt hy

/-! ### Sewing along an overlap -/

/-- Left piece runs at doubled speed. -/
def fast (z : cyl) : ℝ := z.1 + z.1

abbrev mid : ℝ := 1 / 2

/-- A parameter change on the right, making the sheets agree on a
neighborhood of the seam. -/
structure Overlap (k : ℕ∞ω) (F G : cyl → M) (f : sph 2 → sph 2) (τ : cyl → ℝ) : Prop where
  cd : ∀ z : cyl, z.1 ∈ Icc mid 1 → CdAt cyl line k τ z
  pos : ∀ z : cyl, z.1 ∈ Icc mid 1 → 0 < speed τ z
  mono (x : sph 2) : StrictMonoOn (fun t => τ (t, x)) (Icc mid 1)
  mid_eq (x : sph 2) : τ (mid, x) = 0
  one (x : sph 2) : τ (1, x) = 1
  seam (x : sph 2) : F ∘ bend fast id =ᶠ[𝓝 (mid, x)] G ∘ bend τ f

/-- Full sheet, matching the outer endpoints of the two sheets. -/
structure Sewn (W : Wall M) (K : Set M) (k : ℕ∞ω) (F G : cyl → M) (f : sph 2 → sph 2)
    (H : cyl → M) : Prop where
  sheet : Sheet W K k H
  start (x : sph 2) : ∃ c : ℝ, 0 < c ∧ phase H (0, x) = c • phase F (0, x)
  finish (x : sph 2) : ∃ c : ℝ, 0 < c ∧ phase H (1, x) = c • phase G (1, f x)

lemma cd_fast : CdAt cyl line k fast z :=
  let h : CdAt cyl line k Prod.fst z := cdAt_fst (reg_line _)
  h.add h

lemma speed_fast (z : cyl) : 0 < speed fast z := by
  have h : HasJacAt cyl line Prod.fst (fstMat 1 2) z := hasJacAt_fst
  have hj : jac cyl line fast z = _ := (h.add h).jac
  rw [speed, hj, Matrix.add_mulVec, ← vprod_vert, fstMat_mulVec_vprod]
  exact add_pos one_pos one_pos

lemma fast_mid (x : sph 2) : fast (mid, x) = 1 := add_halves (1 : ℝ)

lemma fast_zero (x : sph 2) : fast (0, x) = 0 := zero_add (0 : ℝ)

lemma fast_mem {z : cyl} (hz : z.1 ∈ Icc 0 mid) :
    fast z ∈ Icc 0 1 :=
  ⟨add_nonneg hz.1 hz.1, (add_le_add hz.2 hz.2).trans_eq (add_halves (1 : ℝ))⟩

lemma zero_lt_mid : 0 < mid := by unfold mid; norm_num

lemma mid_lt_one : mid < 1 := by unfold mid; norm_num

lemma Overlap.mem (h : Overlap k F G f τ) (hz : z.1 ∈ Icc mid 1) :
    τ z ∈ Icc 0 1 :=
  ⟨(h.mid_eq z.2).symm.trans_le ((h.mono z.2).monotoneOn
      (left_mem_Icc.mpr mid_lt_one.le) hz hz.1),
    ((h.mono z.2).monotoneOn hz (right_mem_Icc.mpr mid_lt_one.le) hz.2).trans_eq
      (h.one z.2)⟩

lemma Matched.one_le (h : Matched W K k F G f) : 1 ≤ k :=
  le_trans (by decide : (1 : ℕ∞ω) ≤ 2) (around_low h.around)

/-- Given an overlap as above, assemble one sheet. -/
lemma Overlap.sew (h : Overlap k F G f τ) (hm : Matched W K k F G f) :
    ∃ H, Sewn W K k F G f H := by
  have reg : Reg M 1 :=
    let ⟨_, _, hr⟩ := regularAround hm.around
    hr.reg₂.of_le (by decide)
  let H (z : cyl) : M :=
    if z.1 < mid then F (bend fast id z) else G (bend τ f z)
  have l {z : cyl} (hz : z.1 < mid) : H =ᶠ[𝓝 z] F ∘ bend fast id := by
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (gt_mem_nhds hz)]
      with y hy using ite_eq_left hy
  have r {z : cyl} (hz : mid ≤ z.1) : H =ᶠ[𝓝 z] G ∘ bend τ f := by
    rcases hz.eq_or_lt with e|hz
    · have he := h.seam z.2
      rw [e] at he
      filter_upwards [he] with y hy
      dsimp only [H]
      split
      · exact hy
      · rfl
    · filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (lt_mem_nhds hz)]
        with y hy using ite_eq_right (not_lt_of_ge (le_of_lt hy))
  refine ⟨H, .of_snap ?_ ?_, ?_, ?_⟩
  · intro z hz
    rcases lt_or_ge z.1 mid with e|e
    · have hs : Snap W K k F (bend fast id z) :=
        hm.left.snap (fast_mem ⟨hz.1, e.le⟩)
      refine (hs.bend_map hm.one_le reg cd_fast (sph.reg 2 k) (speed_fast z) ?_).congr (l e)
      intro v w eq
      rwa [jac_id, Matrix.one_mulVec, Matrix.one_mulVec] at eq
    · have hz' : z.1 ∈ Icc mid 1 := ⟨e, hz.2⟩
      have hs : Snap W K k G (bend τ f z) := hm.right.snap (h.mem hz')
      exact (hs.bend_map hm.one_le reg (h.cd z hz') hm.cd (h.pos z hz')
        (hm.injective _)).congr (r e)
  · intro z hz
    rcases lt_or_ge z.1 mid with e|e
    · rw [(l e).eq_of_nhds]
      exact hm.left.phys _ ⟨add_nonneg hz.1 hz.1,
        (add_lt_add e e).trans_eq (add_halves (1 : ℝ))⟩
    · rw [(r e).eq_of_nhds]
      have hz' : z.1 ∈ Icc mid 1 := ⟨e, hz.2.le⟩
      exact hm.right.phys _ ⟨(h.mem hz').1,
        ((h.mono z.2) hz' (right_mem_Icc.mpr mid_lt_one.le) hz.2).trans_eq (h.one z.2)⟩
  · intro x
    have e : bend fast id (0, x) = (0, x) := Prod.ext (fast_zero x) rfl
    refine ⟨_, speed_fast (0, x), ?_⟩
    rw [phase_congr (l zero_lt_mid), phase_bend cd_fast (sph.reg ..), e]
    rw [e]
    exact (hm.left.cd _ ⟨le_rfl, zero_le_one⟩).of_le hm.one_le
  · intro x
    have hz : (1 : ℝ) ∈ Icc mid 1 := ⟨mid_lt_one.le, le_rfl⟩
    have e : bend τ f (1, x) = (1, f x) := Prod.ext (h.one x) rfl
    refine ⟨_, h.pos (1, x) hz, ?_⟩
    rw [phase_congr (r mid_lt_one.le),
      phase_bend ((h.cd _ hz).of_le hm.one_le) (hm.cd.cdAt.of_le hm.one_le), e]
    rw [e]
    exact (hm.right.cd _ ⟨zero_le_one, le_rfl⟩).of_le hm.one_le

lemma Cut.follow (h : Cut W F t f a d) (g : sph 2 → sph 2)
    (he : ∀ x : sph 2, ∃ c : ℝ, 0 < c ∧ phase H (t, x) = c • phase F (t, g x)) :
    Cut W H t (f ∘ g) a d where
  cd := h.cd
  space := h.space
  eqn x :=
    let ⟨_, _, e⟩ := he x
    (congrArg Tangent.base e).trans (h.eqn _)
  sign x := by
    obtain ⟨c, hc, e⟩ := he x
    have eb : H (t, x) = F (t, g x) := congrArg Tangent.base e
    have ev : dot H (t, x) = c • dot F (t, g x) := congrArg Tangent.vec e
    rw [eb, ev, bil_smul_left]
    exact mul_neg_of_pos_of_neg hc (h.sign _)

namespace Sewn

variable {a' : cyl → M} {d' : sph 2 → ℝ} {g : sph 2 → sph 2}

lemma sail (h : Sewn W K k F G f H)
    (h₀ : Cut W F 0 id a d) (h₁ : Cut W G 1 g a' d')
    (hf : Cd (sph 2) (sph 2) k f) (sf : Function.Surjective f)
    (hg : Cd (sph 2) (sph 2) k g) (sg : Function.Surjective g) :
    Sail W K k a d a' d' :=
  ⟨H, h.sheet, h₀.follow id h.start, g ∘ f, hg.comp hf, sg.comp sf, h₁.follow f h.finish⟩

lemma land (h : Sewn W K k F G f H)
    {β : cyl → cyl} {δ : sph 2 → ℝ}
    (h₀ : Cut W F 0 id a d) (h₁ : Dock W G β δ) (sf : Function.Surjective f) :
    Land W K k a d β δ := by
  have eb (x : sph 2) : H (1, x) = G (1, f x) :=
    let ⟨_, _, e⟩ := h.finish x
    congrArg Tangent.base e
  refine ⟨H, h.sheet, h₀.follow id h.start, ⟨?_, ?_, ?_⟩⟩
  · intro x
    rw [eb]
    exact h₁.face _
  · intro x
    obtain ⟨c, hc, e⟩ := h.finish x
    have ev : dot H (1, x) = c • dot G (1, f x) := congrArg Tangent.vec e
    rw [eb, ev, Matrix.mulVec_smul, Pi.smul_apply]
    exact mul_neg_of_pos_of_neg hc (h₁.sign _)
  · simp only [eb]
    exact (sf.range_comp (fun x => β (W.mark (G (1, x))))).trans h₁.cut

end Sewn

/-! ### Blending parameters -/

lemma cd_row {n : ℕ} {N : Mfd n} {F : cyl → N}
    (h : CdAt cyl N k F (t, x)) :
    CdAt line N k (fun s => F (s, x)) t := by
  let j (s : line) : cyl := (s, x)
  change CdAt cyl N k F (j t) at h
  change CdAt line N k (F ∘ j) t
  have hj : CdAt line cyl k j t :=
    CdAt.prodMk (reg_line t) (N := sph 2) (g := fun _ => x) cdAt_const
  exact CdAt.comp (f := j) t h hj

lemma deriv_speed (h : CdAt cyl line 1 τ (t, x)) :
    HasDerivAt (fun s => τ (s, x)) (speed τ (t, x)) t := by
  have h' : ContDiffAt ℝ 1 (fun s : ℝ => τ (s, x)) t :=
    (cdAt_iff_contDiffAt line line).mp (cd_row h)
  rw [speed, ← vprod_vert, ← jac_partial_left h, jac_mulVec,
    linChart_line, linChart_symm_line, Pi.one_apply]
  exact ((h'.differentiableAt (by decide)).hasFDerivAt).hasDerivAt

lemma mono_speed {a b : ℝ}
    (h : ∀ t ∈ Icc a b, CdAt cyl line 1 τ (t, x))
    (hs : ∀ t ∈ Icc a b, 0 < speed τ (t, x)) :
    StrictMonoOn (fun t => τ (t, x)) (Icc a b) :=
  strictMonoOn_of_deriv_pos (convex_Icc ..)
    (fun t ht => (cd_row (h t ht)).continuousAt.continuousWithinAt)
    (fun t ht => by
      rw [(deriv_speed (h t (interior_subset ht))).deriv]
      exact hs t (interior_subset ht))

lemma speed_congr {σ : cyl → ℝ} (he : σ =ᶠ[𝓝 z] τ) : speed σ z = speed τ z := by
  rw [speed, speed, jac_congr he]

lemma speed_fst (z : cyl) : speed Prod.fst z = 1 := by
  rw [speed, jac_fst, ← vprod_vert, fstMat_mulVec_vprod]
  rfl

private lemma cutoff {r s : ℝ} (hrs : r < s) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ Monotone χ ∧
      (∀ t, χ t ∈ Icc 0 1) ∧ (∀ t ≤ r, χ t = 0) ∧ ∀ t ≥ s, χ t = 1 := by
  have hw := sub_pos.mpr hrs
  refine ⟨Real.smoothTransition ∘ (fun t => (t - r) / (s - r)),
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _),
    Real.smoothTransition.monotone.comp ?_, fun _ =>
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, ?_, ?_⟩
  · exact fun _ _ h => div_le_div_of_nonneg_right (sub_le_sub_right h _) hw.le
  · exact fun _ h => Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hw.le)
  · exact fun _ h => Real.smoothTransition.one_of_one_le
      ((one_le_div hw).mpr (sub_le_sub_right h _))

private lemma blend_pos {x dx t w dw : ℝ} (hx : x < t) (hd : 0 < dx)
    (hw : w ∈ Icc 0 1) (hw' : 0 ≤ dw) :
    0 < dx + (dw * (t - x) + w * (1 - dx)) := by
  have h : 0 < (1 - w) * dx + w := by
    rcases lt_or_eq_of_le hw.2 with h|h
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h) hd) hw.1
    · rw [h, sub_self, zero_mul, zero_add]
      exact one_pos
  linarith only [h, mul_nonneg hw' (sub_pos.mpr hx).le]

private lemma blend_at (hk : 1 ≤ k) (h : CdAt cyl line k τ (t, x))
    (hs : 0 < speed τ (t, x)) (hh : τ (t, x) < t)
    {χ : ℝ → ℝ} (hc : ContDiff ℝ k χ) (hm : Monotone χ) (hb : χ t ∈ Icc 0 1) :
    let σ : cyl → ℝ := fun z => τ z + χ z.1 * (z.1 - τ z)
    CdAt cyl line k σ (t, x) ∧ 0 < speed σ (t, x) := by
  intro σ
  have hc' : CdAt line line k χ t := (cdAt_iff_contDiffAt line line).mpr hc.contDiffAt
  have hf : CdAt cyl line k Prod.fst (t, x) := cdAt_fst (reg_line _)
  have hc'' : CdAt cyl line k (χ ∘ Prod.fst) (t, x) :=
    CdAt.comp (M := cyl) (N := line) (P := line) (f := Prod.fst) (t, x) hc' hf
  have cd : CdAt cyl line k σ (t, x) :=
    h.add (hc''.mul (hf.sub h))
  refine ⟨cd, ?_⟩
  have dc : HasDerivAt χ (deriv χ t) t :=
    (((hc.of_le hk).differentiable (by decide)) t).hasDerivAt
  have dt := deriv_speed (h.of_le hk)
  rw [(deriv_speed (cd.of_le hk)).unique (dt.add (dc.mul ((hasDerivAt_id t).sub dt)))]
  exact blend_pos hh hs hb hm.deriv_nonneg

private lemma collar {P : cyl → Prop}
    (h : ∀ x : sph 2, ∀ᶠ z in 𝓝 (mid, x), P z) :
    ∃ r s : ℝ, mid < r ∧ r < s ∧ s < 1 ∧ ∀ z : cyl, z.1 ∈ Icc mid s → P z := by
  obtain ⟨u, v, hu, -, hu', hv', huv⟩ :=
    generalized_tube_lemma (isCompact_singleton (x := mid))
      (isCompact_univ (X := sph 2)) (isOpen_interior (s := {z | P z}))
      (by rintro ⟨t, x⟩ ⟨rfl, -⟩; exact mem_interior_iff_mem_nhds.mpr (h x))
  obtain ⟨a, b, ⟨ha, hb⟩, hab⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (hu.mem_nhds (hu' (mem_singleton mid)))
  obtain ⟨s, hs, hs'⟩ := exists_between (lt_min hb mid_lt_one)
  obtain ⟨r, hr, hr'⟩ := exists_between hs
  obtain ⟨h1, h2⟩ := lt_min_iff.mp hs'
  refine ⟨r, s, hr, hr', h2, fun z hz => ?_⟩
  apply interior_subset (huv ?_)
  exact ⟨hab ⟨ha.trans_le hz.1, hz.2.trans_lt h1⟩, hv' trivial⟩

/-- To get an overlap on the right half, it suffices to match near the
seam; elsewhere we blend towards the identity in order to preserve
the sign of the speed. -/
lemma overlap_local (hk : 1 ≤ k) (hk' : k ≤ ∞)
    (h : ∀ x : sph 2, ∀ᶠ z in 𝓝 (mid, x), CdAt cyl line k τ z ∧ 0 < speed τ z)
    (hmid : ∀ x, τ (mid, x) = 0)
    (he : ∀ x : sph 2, F ∘ bend fast id =ᶠ[𝓝 (mid, x)] G ∘ bend τ f) :
    ∃ σ, Overlap k F G f σ := by
  obtain ⟨r, s, hr, hrs, hs, hcollar⟩ := collar
    (P := fun z => CdAt cyl line k τ z ∧ 0 < speed τ z ∧ τ z < z.1) (by
      intro x
      have hlt : τ (mid, x) < mid := (hmid x).trans_lt zero_lt_mid
      filter_upwards [h x, ((h x).self_of_nhds.1.continuousAt.eventually_lt
        continuous_fst.continuousAt hlt)] with z hz hz'
      exact ⟨hz.1, hz.2, hz'⟩)
  obtain ⟨χ, hc, hm, hb, h0, h1⟩ := cutoff hrs
  let σ : cyl → ℝ := fun z => τ z + χ z.1 * (z.1 - τ z)
  have id (z : cyl) (hz : s ≤ z.1) : σ z = z.1 := by
    dsimp only [σ]
    rw [h1 _ hz, one_mul, add_sub_cancel]
  have cd_pos (z : cyl) (hz : z.1 ∈ Icc mid 1) : CdAt cyl line k σ z ∧ 0 < speed σ z := by
    rcases le_or_gt z.1 s with hz'|hz'
    · obtain ⟨hd, hp, hl⟩ := hcollar z ⟨hz.1, hz'⟩
      exact blend_at hk hd hp hl (hc.of_le hk') hm (hb _)
    · have e : σ =ᶠ[𝓝 z] Prod.fst := by
        filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (lt_mem_nhds hz')]
          with y hy using id y (le_of_lt hy)
      have cf : CdAt cyl line k Prod.fst z := cdAt_fst (reg_line _)
      rw [speed_congr e, speed_fst]
      exact ⟨cf.congr_of_eventuallyEq e, one_pos⟩
  have eq (x : sph 2) : σ =ᶠ[𝓝 (mid, x)] τ := by
    filter_upwards [(continuous_fst.continuousAt (x := (mid, x))).preimage_mem_nhds
      (gt_mem_nhds hr)] with y hy
    dsimp only [σ]
    rw [h0 _ (le_of_lt hy), zero_mul, add_zero]
  refine ⟨σ, fun z hz => (cd_pos z hz).1, fun z hz => (cd_pos z hz).2,
    fun x => mono_speed (fun t ht => (cd_pos _ ht).1.of_le hk) (fun t ht => (cd_pos _ ht).2),
    fun x => (eq x).eq_of_nhds.trans (hmid x), fun x => id (1, x) hs.le, fun x => ?_⟩
  apply (he x).trans
  filter_upwards [eq x] with z hz
  dsimp only [Function.comp_apply, bend]
  rw [hz]

end

/-!
## Rulings of null sheets

For the null sheets in ADl1–3 and the rays in ADd3, ADe2–3.

We pass to the geodesic flow on individual rulings. A null arc satisfying
the pregeodesic equation in the interior can be given an affine parameter
through the endpoints. We prove this by using a parallel timelike field to
set the speed. As a consequence we can compare two such arcs starting with
the same direction; as far as each is monotone in a given local clock, they
agree at equal clock values. We also prove that the pregeodesic equation
follows from the null ruling condition on sheets.

This gives the overlap of sheets needed above. Solve near a point of
the seam for the parameter on the right matching the left reading of
some local clock; the arc comparison shows that the two sheets actually
agree, which removes dependence on the clock and gives a well defined
parameter near the seam.
-/

open Set Filter
open scoped Topology ContDiff Matrix

variable {M : Mfd 4}

/-- A null pregeodesic on a compact interval. -/
structure Arc (W : Wall M) (O : Set M) (c : ℝ → M) (v : ℝ → V 4) (a b : ℝ) : Prop where
  regular : W.h.Regular 2 O
  maps : MapsTo c (Icc a b) O
  lt : a < b
  cd : CdOn line M 1 c (Icc a b)
  ne : ∀ t ∈ Icc a b, v t ≠ 0
  null : ∀ t ∈ Icc a b, bil (W.h.mat (c t)) (v t) (v t) = 0
  accel : ∀ t ∈ Icc a b, ∃ w, M.HasCovWithinAt W.h.mat c v (v t) w (Icc a b) t
    ∧ (t ∈ Ioo a b → ∃ r : ℝ, w = r • v t)

variable {W : Wall M} {O : Set M} {c : ℝ → M} {v : ℝ → V 4} {a b s t : ℝ}

lemma metricOne (h : W.h.Regular 2 O) {x : M} (hx : x ∈ O) :
    M.IsMetricAt 1 W.h.mat x :=
  (h.of_le (by decide : (1 : ℕ∞ω) ≤ 2)).isMetricAt hx

namespace Arc

/-! ## Parallel direction -/

private lemma const_eq {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivWithinAt f 0 (Icc a b) t)
    (ht : t ∈ Icc a b) (hs : s ∈ Icc a b) :
    f t = f s := by
  have d : ∀ t ∈ interior (Icc a b), HasDerivWithinAt f 0 (interior (Icc a b)) t :=
    fun t ht => (hd t (by rwa [interior_Icc] at ht)).mono interior_subset
  have l := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc ..) hf d (fun _ _ => le_rfl)
  have r := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc ..) hf d (fun _ _ => le_rfl)
  rcases le_total t s with h|h
  · exact le_antisymm (l ht hs h) (r ht hs h)
  · exact le_antisymm (r hs ht h) (l hs ht h)

section

variable (h : Arc W O c v a b) {u e : ℝ → V 4}
include h

lemma metric (t : ℝ) (ht : t ∈ Icc a b) : M.IsMetricAt 1 W.h.mat (c t) :=
  metricOne h.regular (h.maps ht)

lemma cov (hu : M.ParallelOn W.h.mat c u (Icc a b)) (ht : t ∈ Icc a b) :
    M.HasCovWithinAt W.h.mat c u (v t) 0 (Icc a b) t := by
  obtain ⟨_, vel⟩ := hu t ht
  obtain ⟨_, vel', _⟩ := h.accel t ht
  exact (vel.hasVel.unique (uniqueDiffOn_Icc h.lt t ht) vel'.hasVel) ▸ vel

lemma parallel [ParallelAPI] (ht : t ∈ Icc a b) (w : V 4) :
    ∃ u, M.ParallelOn W.h.mat c u (Icc a b) ∧ u t = w :=
  ParallelAPI.exists_parallel h.regular.reg₂ h.metric h.cd isPreconnected_Icc ht w

/-- Velocity measured against a reference field. -/
def reading (_h : Arc W O c v a b) (u : ℝ → V 4) (t : ℝ) : ℝ :=
  bil (W.h.mat (c t)) (u t) (v t)

variable [ConnectAPI]

lemma reading_deriv (hu : M.ParallelOn W.h.mat c u (Icc a b))
    (ht : t ∈ Icc a b) {w : V 4}
    (hd : M.HasCovWithinAt W.h.mat c v (v t) w (Icc a b) t) :
    HasDerivWithinAt (h.reading u) (bil (W.h.mat (c t)) (u t) w) (Icc a b) t := by
  have d := (h.cov hu ht).hasDeriv_bil hd (h.metric t ht)
  rw [bil_zero_left, zero_add] at d
  exact d

lemma reading_cont (hu : M.ParallelOn W.h.mat c u (Icc a b)) :
    ContinuousOn (h.reading u) (Icc a b) := by
  intro t ht
  obtain ⟨_, hd, _⟩ := h.accel t ht
  exact (h.reading_deriv hu ht hd).continuousWithinAt

/-- Against any parallel field, readings change at a common rate. -/
lemma reading_ratio (hu : M.ParallelOn W.h.mat c u (Icc a b))
    (he : M.ParallelOn W.h.mat c e (Icc a b))
    (hne : ∀ t ∈ Icc a b, h.reading e t ≠ 0)
    (ht : t ∈ Icc a b) (hs : s ∈ Icc a b) :
    h.reading u t / h.reading e t = h.reading u s / h.reading e s := by
  refine const_eq ((h.reading_cont hu).div (h.reading_cont he) hne) ?_ ht hs
  intro t ht
  have ht' := Ioo_subset_Icc_self ht
  obtain ⟨_, hd, hw⟩ := h.accel t ht'
  obtain ⟨r, rfl⟩ := hw ht
  have d := (h.reading_deriv hu ht' hd).div (h.reading_deriv he ht' hd) (hne t ht')
  rw [bil_smul_right, bil_smul_right, mul_left_comm (h.reading u t) r,
    mul_assoc, reading, reading, sub_self, zero_div] at d
  exact d

variable [ParallelAPI]

/-- Factor velocity into a positive speed times a parallel field,
prescribing the normalization at one point. -/
lemma factor (hs : s ∈ Icc a b) {d : ℝ} (hd : 0 < d) :
    ∃ (ρ : ℝ → ℝ) (w : ℝ → V 4),
      ContinuousOn ρ (Icc a b) ∧ ρ s = d ∧
      M.ParallelOn W.h.mat c w (Icc a b) ∧
      ∀ t ∈ Icc a b, 0 < ρ t ∧ v t = ρ t • w t := by
  have gs := h.regular.good _ (h.maps hs)
  obtain ⟨n, ht⟩ := gs.exists_time
  obtain ⟨e, he, es⟩ := h.parallel hs n
  have hne (t : ℝ) (ht' : t ∈ Icc a b) : h.reading e t ≠ 0 := by
    apply (h.regular.good _ (h.maps ht')).bil_ne _ (h.null t ht').le (h.ne t ht')
    rw [he.bil_eq he h.metric isPreconnected_Icc ht' hs, es]
    exact gs.neg ht
  let ρ (t : ℝ) := h.reading e t / h.reading e s * d
  have hc : ContinuousOn ρ (Icc a b) :=
    ((h.reading_cont he).div_const _).mul continuousOn_const
  have rs : ρ s = d := by unfold ρ; rw [div_self (hne s hs), one_mul]
  obtain ⟨w, hw, ws⟩ := h.parallel hs (d⁻¹ • v s)
  refine ⟨ρ, w, hc, rs, hw, fun t ht' => ⟨?_, ?_⟩⟩
  · by_contra! hneg
    obtain ⟨r, hr, hr'⟩ :=
      isPreconnected_Icc.intermediate_value ht' hs hc
        ⟨hneg, rs.symm ▸ hd.le⟩
    exact mul_ne_zero (div_ne_zero (hne r hr) (hne s hs)) hd.ne' hr'
  · refine ext_bil_right (h.metric t ht').det_ne fun x => ?_
    obtain ⟨u, hu, rfl⟩ := h.parallel ht' x
    rw [bil_smul_right, hu.bil_eq hw h.metric isPreconnected_Icc ht' hs,
      ws, bil_smul_right]
    dsimp only [ρ]
    rw [mul_assoc, mul_inv_cancel_left₀ hd.ne']
    change h.reading u t = _ * h.reading u s
    rw [div_mul_eq_mul_div, mul_comm,
      ← div_mul_eq_mul_div, ← h.reading_ratio hu he hne ht' hs, div_mul_cancel₀ _ (hne t ht')]

end

/-! ## Affine parameter -/

private lemma primitive {ρ : ℝ → ℝ} (hab : a ≤ b) (hs : ℝ)
    (hc : ContinuousOn ρ (Icc a b)) (hp : ∀ t ∈ Icc a b, 0 < ρ t) :
    ∃ A T : ℝ → ℝ, Continuous A ∧ StrictMono A ∧ A hs = 0 ∧
      Function.LeftInverse T A ∧ ∀ t ∈ Icc a b, HasDerivAt T (ρ t)⁻¹ (A t) := by
  -- Extend the speed constantly at the ends and integrate.
  let r := (Icc a b).domRestrict ρ ∘ projIcc a b hab
  have cr : Continuous r := hc.domRestrict.comp continuous_projIcc
  let A (t : ℝ) := ∫ x in hs..t, r x
  have d (t : ℝ) : HasStrictDerivAt A (r t) t :=
    intervalIntegral.integral_hasStrictDerivAt_right
      (cr.intervalIntegrable _ _) (cr.stronglyMeasurableAtFilter ..) cr.continuousAt
  have sm : StrictMono A := strictMono_of_deriv_pos fun t => by
    rw [(d t).hasDerivAt.deriv]
    exact hp _ (projIcc a b hab t).2
  have li := Function.leftInverse_invFun sm.injective
  refine ⟨A, _, continuous_iff_continuousAt.mpr (fun t => (d t).hasDerivAt.continuousAt), sm,
    intervalIntegral.integral_same, li, fun t ht => ?_⟩
  have rt : r t = ρ t := by dsimp only [r, Function.comp_apply]; rw [projIcc_of_mem _ ht]; rfl
  have dt := rt ▸ d t
  have ne := (hp t ht).ne'
  have map := dt.map_nhds_eq ne
  apply HasDerivAt.of_local_left_inverse (f := A) _ _ ne
  · rw [← map, eventually_map]
    exact Eventually.of_forall fun t => congrArg A (li t)
  · rw [ContinuousAt, li t, ← map, tendsto_map'_iff, li.id]
    exact tendsto_id
  · rw [li t]
    exact dt.hasDerivAt

variable [ConnectAPI] [ParallelAPI] [Lor.GeoCore]

/-- Affine time along an arc, normalized by a phase-space tangent. -/
lemma affine (h : Arc W O c v a b) (hs : s ∈ Icc a b)
    {p : Tangent M} {d : ℝ} (hd : 0 < d)
    (hp : (⟨c s, v s⟩ : Tangent M) = d • p) :
    ∃ A : ℝ → ℝ, Continuous A ∧ StrictMono A ∧ A s = 0 ∧
      ∀ t ∈ Icc a b, W.h.Lives O p (A t) ∧
        W.h.pos O p (A t) = c t ∧
        ∃ r : ℝ, 0 < r ∧ W.h.flow O p (A t) = r • (⟨c t, v t⟩ : Tangent M) := by
  obtain ⟨ρ, w, hc, rs, hw, eq⟩ := h.factor hs hd
  obtain ⟨A, T, ca, sm, az, ta, dt⟩ :=
    primitive h.lt.le s hc (fun t ht => (eq t ht).1)
  let J := A '' Icc a b
  have tm : MapsTo T J (Icc a b) := by rintro _ ⟨x, hx, rfl⟩; rwa [ta x]
  let γ (r : ℝ) : Tangent M := ⟨c (T r), w (T r)⟩
  have inv (t : ℝ) (ht : t ∈ Icc a b) : (ρ t)⁻¹ • v t = w t := by
    obtain ⟨hr, e⟩ := eq t ht
    rw [e, inv_smul_smul₀ hr.ne']
  have geo : W.h.GeoOn γ J := by
    rintro _ ⟨t, ht, rfl⟩
    have cov := h.cov hw (tm (mem_image_of_mem A ht))
    have z := cov.comp (dt t ht).hasDerivWithinAt tm
    rw [ta t, inv t ht, smul_zero] at z
    have e : (γ (A t)).vec = w t := congrArg w (ta t)
    rw [e]
    exact z
  have phase (t : ℝ) (ht : t ∈ Icc a b) :
      γ (A t) = (ρ t)⁻¹ • (⟨c t, v t⟩ : Tangent M) := by
    unfold γ
    rw [ta t]
    exact Tangent.ext rfl (inv t ht).symm
  have ini : γ 0 = p := by
    rw [← az, phase s hs, hp, rs, inv_smul_smul₀ hd.ne']
  refine ⟨A, ca, sm, az, fun t ht => ?_⟩
  have sub : uIcc 0 (A t) ⊆ J :=
    (isPreconnected_Icc.image _ ca.continuousOn).ordConnected.uIcc_subset
      ⟨s, hs, az⟩ ⟨t, ht, rfl⟩
  have hm : MapsTo (fun r => (γ r).base) J O := fun _ hr => h.maps (tm hr)
  rw [Lor.pos, geo.flow_eq h.regular hm sub ini, phase t ht]
  refine ⟨?_, rfl, _, inv_pos.mpr (eq t ht).1, rfl⟩
  rw [← ini]
  exact geo.lives_zero_start hm sub

lemma link (h : Arc W O c v a b) {K : Set M} (hK : K ⊆ O)
    (maps : MapsTo c (Icc a b) K) (phys : ∀ t ∈ Ico a b, 0 < W.Ω (c t))
    (hf : W.h.causal (c a) (v a)) :
    Link W K ⟨c a, v a⟩ ⟨c b, v b⟩ := by
  have ha := left_mem_Icc.mpr h.lt.le
  obtain ⟨A, ca, sm, az, flow⟩ := h.affine ha one_pos (one_smul ℝ _).symm
  refine (link_iff_flow h.regular hK).mpr
    ⟨⟨hf, h.null a ha, h.ne a ha⟩, A b, az.symm.trans_lt (sm h.lt),
      ?_, (flow b (right_mem_Icc.mpr h.lt.le)).2.2⟩
  intro s hs
  rw [← az] at hs
  obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc h.lt.le ca.continuousOn hs
  obtain ⟨l, e, _⟩ := flow t ht
  rw [← Lor.pos, e]
  exact ⟨l, maps ht, fun hlt => phys t ⟨ht.1, sm.lt_iff_lt.mp hlt⟩⟩

/-! ## Comparison of arcs -/

private lemma reach (h : Arc W O c v a b) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    {p : Tangent M} {d : ℝ} (hd : 0 < d) (hp : (⟨c s, v s⟩ : Tangent M) = d • p)
    {τ : M → ℝ} (hm : StrictMonoOn (τ ∘ c) (Icc a b)) :
    ∃ r, W.h.pos O p r = c t ∧ StrictMonoOn (τ ∘ W.h.pos O p) (uIcc 0 r) := by
  obtain ⟨A, ca, sm, az, flow⟩ := h.affine hs hd hp
  have sub := (isPreconnected_Icc.image _ ca.continuousOn).ordConnected.uIcc_subset
    ⟨s, hs, az⟩ (mem_image_of_mem A ht)
  refine ⟨_, (flow t ht).2.1, fun x hx y hy hxy => ?_⟩
  obtain ⟨r, hr, rfl⟩ := sub hx
  obtain ⟨u, hu, rfl⟩ := sub hy
  rw [Function.comp_apply, Function.comp_apply, (flow r hr).2.1, (flow u hu).2.1]
  exact hm hr hu (sm.lt_iff_lt.mp hxy)

omit [ConnectAPI] [ParallelAPI] [Lor.GeoCore] in
private lemma clock_lt {f : ℝ → ℝ} {x y : ℝ} (hx : StrictMonoOn f (uIcc 0 x))
    (hy : StrictMonoOn f (uIcc 0 y)) (hlt : x < y) : f x < f y := by
  rcases le_or_gt 0 x with h|h
  · exact hy (mem_uIcc.mpr (.inl ⟨h, hlt.le⟩)) right_mem_uIcc hlt
  rcases le_or_gt y 0 with h'|h'
  · exact hx right_mem_uIcc (mem_uIcc.mpr (.inr ⟨hlt.le, h'⟩)) hlt
  exact (hx right_mem_uIcc left_mem_uIcc h).trans (hy left_mem_uIcc right_mem_uIcc h')

/-- Two arcs starting in the same direction, each strictly increasing
in a local clock, agree when compared at equal clock values. -/
lemma agree {c' : ℝ → M} {v' : ℝ → V 4} {a' b' s' t' : ℝ}
    (h : Arc W O c v a b) (h' : Arc W O c' v' a' b')
    (hs : s ∈ Icc a b) (hs' : s' ∈ Icc a' b') (ht : t ∈ Icc a b) (ht' : t' ∈ Icc a' b')
    {d : ℝ} (hd : 0 < d)
    (hp : (⟨c s, v s⟩ : Tangent M) = d • (⟨c' s', v' s'⟩ : Tangent M))
    {τ : M → ℝ} (hm : StrictMonoOn (τ ∘ c) (Icc a b))
    (hm' : StrictMonoOn (τ ∘ c') (Icc a' b'))
    (e : τ (c t) = τ (c' t')) :
    c t = c' t' := by
  obtain ⟨x, ex, mx⟩ := h.reach hs ht hd hp hm
  obtain ⟨y, ey, my⟩ := h'.reach hs' ht' one_pos (one_smul ℝ _).symm hm'
  rw [← ex, ← ey] at e ⊢
  rcases lt_trichotomy x y with hlt|rfl|hlt
  · exact ((clock_lt mx my hlt).ne e).elim
  · rfl
  · exact ((clock_lt my mx hlt).ne e.symm).elim

end Arc

/-! ## Rulings -/

/-- Dimension of the annihilator. -/
lemma normal_dir {g : Mat 4 4} (hg : g.det ≠ 0) {A : Mat 4 3}
    (hi : Function.Injective A.mulVec) {p q : V 4}
    (hn : p ≠ 0) (hp : ∀ v, bil g p (A *ᵥ v) = 0)
    (hq : ∀ v, bil g q (A *ᵥ v) = 0) :
    ∃ r : ℝ, q = r • p := by
  obtain ⟨u, hu⟩ : ∃ u, bil g p u ≠ 0 := by
    by_contra! h
    exact hn (ext_bil_left hg (by intro u; rw [h, bil_zero_left]))
  have hu' : (prependCol u A).det ≠ 0 :=
    prependCol_det_ne_iff.mpr ⟨hi, by rintro ⟨v, rfl⟩; exact hu (hp v)⟩
  refine ⟨bil g q u / bil g p u, ext_bil_left hg fun v => ?_⟩
  obtain ⟨s, w, rfl⟩ := prependCol_surjective hu' v
  rw [bil_smul_left, bil_add_right, bil_add_right, hp, hq, add_zero, add_zero,
    bil_smul_right, bil_smul_right, mul_left_comm (_ / _) s, div_mul_cancel₀ _ hu]

section Variation

variable {n : ℕ} {M : Mfd n} {g : M → Mat n n}
  {c : ℝ → M} {v : ℝ → V n} [ConnectAPI]

private lemma cov_orthogonal {z : ℝ → V n} {u w w' : V n}
    (hg : M.IsMetricAt 1 g (c t))
    (h : M.HasCovAt g c v u w t) (h' : M.HasCovAt g c z u w' t)
    (hz : ∀ᶠ s in 𝓝 t, bil (g (c s)) (v s) (z s) = 0) :
    bil (g (c t)) w (z t) + bil (g (c t)) (v t) w' = 0 :=
  (hasDerivWithinAt_univ.mp (h.hasDeriv_bil h' hg)).unique
    ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hz)

private lemma cov_null {u w : V n} (hg : M.IsMetricAt 1 g (c t))
    (h : M.HasCovAt g c v u w t)
    (hz : ∀ᶠ s in 𝓝 t, bil (g (c s)) (v s) (v s) = 0) :
    bil (g (c t)) w (v t) = 0 := by
  have e := cov_orthogonal hg h h hz
  rw [bil_comm hg.isSymm (v t)] at e
  exact self_eq_neg.mp (eq_neg_of_add_eq_zero_left e)

/-- In a variation with null-orthogonal first partial, the first
acceleration is orthogonal to both partials. -/
lemma variation [VariationAPI] (hr : Reg M 2) {F : ℝ × ℝ → M}
    (h : CdAt (line ×ᵐ line) M 2 F (s, t)) (hg : M.IsMetricAt 1 g (F (s, t)))
    (hz : ∀ᶠ q in 𝓝 (s, t),
      bil (g (F q)) (M.vel₁ F q) (M.vel₁ F q) = 0 ∧
      bil (g (F q)) (M.vel₁ F q) (M.vel₂ F q) = 0) :
    let A := M.accel g (fun r => F (r, t)) s
    bil (g (F (s, t))) A (M.vel₁ F (s, t)) = 0 ∧
    bil (g (F (s, t))) A (M.vel₂ F (s, t)) = 0 := by
  let D := M.cov₁ g F (M.vel₂ F) (s, t)
  have v₂ : CdAt (line ×ᵐ line) (M.TM hr) 1 (fun q => ⟨F q, M.vel₂ F q⟩) (s, t) :=
    VariationAPI.cd_vel₂ h hr
  -- Compute D also by differentiating the other way around.
  have hd : bil (g (F (s, t))) (M.vel₁ F (s, t)) D = 0 := by
    rw [bil_comm hg.isSymm]
    apply cov_null (c := fun r => F (s, r)) (v := fun r => M.vel₁ F (s, r))
      (t := t) hg (v₂.torsion_c1 hg)
    exact (continuousAt_const.prodMk_nhds continuousAt_id).eventually
      (hz.mono fun _ hp => hp.1)
  let j (r : ℝ) := (r, t)
  have hj : CdAt line (line ×ᵐ line) 2 j s :=
    CdAt.prodMk (reg_line _) (cdAt_const (N := line))
  have a := (CdAt.comp (N := (line ×ᵐ line)) (f := j) s h hj).hasCovAt_accel g
  have cv := CdAt.comp (M := line) (N := line ×ᵐ line) (f := j) s v₂ (hj.of_le (by decide))
  have d : M.HasCovAt g (F ∘ j) (M.vel₂ F ∘ j) (M.vel₁ F (s, t)) D s :=
    cv.hasCovAt g
  have e := hj.continuousAt.tendsto.eventually hz
  constructor
  · exact cov_null (c := F ∘ j) (v := vel M (F ∘ j)) (t := s) hg a (e.mono fun _ hp => hp.1)
  · have z := cov_orthogonal (c := F ∘ j) (t := s) hg a d (e.mono fun _ hp => hp.2)
    exact (add_zero _).symm.trans ((congrArg (_ + ·) hd.symm).trans z)

end Variation

variable {F : cyl → M} {x : sph 2}

/-- The ruling line at an angle. -/
def row (F : cyl → M) (x : sph 2) (t : ℝ) : M := F (t, x)

lemma vel_row (h : CdAt cyl M 1 F (t, x)) :
    vel M (row F x) t = dot F (t, x) := by
  change _ = jac cyl M F (t, x) *ᵥ vert
  rw [← vprod_vert, ← jac_partial_left h, mulVec_ones_col]
  rfl

section

variable {f : ℝ → sph 2}

/-- A variation of a ruling. -/
private def rows (F : cyl → M) (f : ℝ → sph 2) (z : ℝ × ℝ) : M := F (z.1, f z.2)

private lemma rows_vel₁ (h : CdAt cyl M 1 F (s, f t)) :
    M.vel₁ (rows F f) (s, t) = dot F (s, f t) :=
  vel_row h

private lemma rows_vel₂ (h : CdAt cyl M 1 F (s, f t)) {v : V 2}
    (hf : HasVelAt (sph 2) f v t) :
    M.vel₂ (rows F f) (s, t) = jac cyl M F (s, f t) *ᵥ vprod 1 2 (0, v) := by
  have hv : HasVelAt cyl (fun u => (s, f u)) (vprod 1 2 (0, v)) t :=
    (hasVelAt_const (M := line)).prodMk hf
  exact ((h.hasJacAt le_rfl).comp_hasVelAt t hv).vel

variable [ConnectAPI] [VariationAPI]

private lemma accel_variation (hr : Reg M 2) (h : CdAt cyl M 2 F (s, f t))
    (hf : CdAt line (sph 2) 2 f t) {v : V 2} (hv : HasVelAt (sph 2) f v t)
    (hg : M.IsMetricAt 1 W.h.mat (F (s, f t)))
    (hz : ∀ᶠ y in 𝓝 (s, f t), Ruled W F y) :
    let A := M.accel W.h.mat (row F (f t)) s
    bil (W.h.mat (F (s, f t))) A (dot F (s, f t)) = 0 ∧
    bil (W.h.mat (F (s, f t))) A (jac cyl M F (s, f t) *ᵥ vprod 1 2 (0, v)) = 0 := by
  let j (p : ℝ × ℝ) : cyl := (p.1, f p.2)
  have hj : CdAt (line ×ᵐ line) cyl 2 j (s, t) :=
    (cdAt_fst (N := line) (reg_line _)).prodMk (hf.comp_snd _)
  have cd : CdAt (line ×ᵐ line) M 2 (rows F f) (s, t) :=
    CdAt.comp (M := line ×ᵐ line) (N := cyl) (P := M) (f := j) (g := F) (s, t) h hj
  have low : (1 : ℕ∞ω) ≤ 2 := by decide
  rw [← rows_vel₁ (h.of_le low), ← rows_vel₂ (h.of_le low) hv]
  have e : row F (f t) = fun u => rows F f (u, t) := rfl
  have e' : F (s, f t) = rows F f (s, t) := rfl
  rw [e, e']
  refine variation (g := W.h.mat) (F := rows F f) (s := s) (t := t) hr cd hg ?_
  change CdAt cyl M 2 F (j (s, t)) at h
  have tj := hj.continuousAt.tendsto
  filter_upwards [tj.eventually hz, tj.eventually (h.eventually reg_cyl hr (by decide)),
    continuous_snd.continuousAt.tendsto.eventually
      (hf.eventually reg_line (sph.reg _ _) (by decide))]
  rintro ⟨s', t'⟩ hz' h' hf'
  change CdAt cyl M 2 F (s', f t') at h'
  rw [rows_vel₁ (h'.of_le low), rows_vel₂ (h'.of_le low) (hf'.hasVelAt low)]
  exact ⟨hz' vert, hz' _⟩

/-- Pregeodesic equation for a ruling. -/
lemma accel_row (hr : Reg M 2) (h : CdAt cyl M 2 F (s, x))
    (hg : M.IsMetricAt 1 W.h.mat (F (s, x))) (hi : Immersed F (s, x))
    (hz : ∀ᶠ y in 𝓝 (s, x), Ruled W F y) :
    ∃ r : ℝ, M.accel W.h.mat (row F x) s = r • dot F (s, x) := by
  refine normal_dir hg.det_ne hi hi.dot_ne hz.self_of_nhds fun v => ?_
  obtain ⟨⟨u, w⟩, rfl⟩ := (vprod 1 2).surjective v
  obtain ⟨_, rfl, hw, cd⟩ := exists_curve_hasVelAt 0 x w (sph.reg 2 2 x)
  obtain ⟨orth, orth'⟩ := accel_variation hr h cd hw hg hz
  unfold dot at orth
  have e : (u, w) = (u, (0 : V 2)) + ((0 : V 1), w) := by
    rw [Prod.mk_add_mk, add_zero, zero_add]
  rw [e, map_add, vprod_line, Matrix.mulVec_add, Matrix.mulVec_smul, bil_add_right,
    bil_smul_right, orth', orth, mul_zero, add_zero]

end

variable [ConnectAPI] [VariationAPI]

/-- Criterion for a null arc from a sheet; no assumptions beyond the
endpoints of the arc. -/
lemma arc_row (hr : W.h.Regular 2 O) (hab : a < b)
    (hm : ∀ t ∈ Icc a b, F (t, x) ∈ O)
    (h : ∀ t ∈ Icc a b, CdAt cyl M 2 F (t, x))
    (hi : ∀ t ∈ Icc a b, Immersed F (t, x))
    (hz : ∀ t ∈ Icc a b, Ruled W F (t, x))
    (germ : ∀ t ∈ Ioo a b, ∀ᶠ y in 𝓝 (t, x), Ruled W F y) :
    Arc W O (row F x) (fun t => dot F (t, x)) a b := by
  have cd {t : ℝ} (ht : t ∈ Icc a b) : CdAt line M 2 (row F x) t :=
    cd_row (h t ht)
  have low : (1 : ℕ∞ω) ≤ 2 := by decide
  refine ⟨hr, fun _ ht => hm _ ht, hab,
    fun _ ht => ((cd ht).of_le low).cdWithinAt, fun t ht => (hi t ht).dot_ne,
    fun t ht => hz t ht vert, fun t ht => ⟨M.accel W.h.mat (row F x) t, ?_,
      fun hto => accel_row hr.reg₂ (h t ht) (metricOne hr (hm t ht))
        (hi t ht) (germ t hto)⟩⟩
  have eq (u : ℝ) (hu : u ∈ Icc a b) := vel_row ((h u hu).of_le low)
  rw [← eq t ht]
  exact ((cd ht).hasCovAt_accel W.h.mat).within.congr
    (fun _ _ => rfl) (fun _ hu => (eq _ hu).symm) ht

lemma link_row [ParallelAPI] [Lor.GeoCore] {K : Set M} {k : ℕ∞ω}
    (hK : W.Around k K) (F : cyl → M) (x : sph 2)
    (maps : ∀ t ∈ Icc 0 1, F (t, x) ∈ K)
    (phys : ∀ t ∈ Ico 0 1, 0 < W.Ω (F (t, x)))
    (cd : ∀ t ∈ Icc 0 1, CdAt cyl M 2 F (t, x))
    (inj : ∀ t ∈ Icc 0 1, Immersed F (t, x))
    (null : ∀ t ∈ Icc 0 1, Ruled W F (t, x))
    (germ : ∀ t ∈ Ioo 0 1, ∀ᶠ y in 𝓝 (t, x), Ruled W F y)
    (future : W.h.causal (F (0, x)) (dot F (0, x))) :
    Link W K (phase F (0, x)) (phase F (1, x)) := by
  obtain ⟨_, hKO, hr⟩ := regularAround hK
  have arc := arc_row hr zero_lt_one (fun t ht => hKO (maps t ht)) cd inj null germ
  exact arc.link hKO (fun _ ht => maps _ ht) phys future

/-! ## Local clocks -/

variable {τ : cyl → ℝ} {z : cyl} {k : ℕ∞ω}

section
omit [ConnectAPI] [VariationAPI]

lemma continuousAt_speed (h : CdAt cyl line 1 τ z) :
    ContinuousAt (speed τ) z := by
  let e := (sph 2).chart z.2
  have m : z.2 ∈ e.source := (sph 2).mem _
  let U : ℝ × V 2 → ℝ := τ ∘ Prod.map id e.symm
  have cd : ContDiffAt ℝ 1 U (z.1, e z.2) := by
    refine (cdAt_iff_contDiffAt (line ×ᵐ flat 2) line).mp ?_
    have ca := CdAt.prodMap (N := flat 2) (z.1, e z.2) (reg_line _)
      (cdAt_chart_symm (sph.reg 2 1 _) m)
    refine CdAt.comp (N := cyl) _ ?_ ca
    change CdAt cyl line 1 τ (z.1, e.symm (e z.2))
    rwa [e.left_inv m]
  let j (y : cyl) : ℝ × V 2 := (y.1, e y.2)
  have cj : ContinuousAt j z :=
    continuous_fst.continuousAt.prodMk ((e.continuousAt m).comp continuous_snd.continuousAt)
  have c : ContinuousAt (fun y => fderiv ℝ U (j y) (1, 0)) z :=
    (ContinuousAt.comp (f := j) (cd.continuousAt_fderiv (by decide)) cj).clm_apply
      continuousAt_const
  refine c.congr ?_
  filter_upwards [cj.eventually (cd.eventually (by decide)),
    continuous_snd.continuousAt.eventually (e.open_source.eventually_mem m),
    h.eventually reg_cyl reg_line (by decide)]
  rintro ⟨s, y⟩ cd' m' h'
  have d : HasDerivAt (fun t => τ (t, e.symm (e y))) (fderiv ℝ U (j (s, y)) (1, 0)) s :=
    (cd'.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt
      (f := fun t => (t, e y)) s
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s (e y)))
  rw [show e.symm (e y) = y from e.left_inv m'] at d
  exact d.unique (deriv_speed h')

private lemma Immersed.test (hi : Immersed F z)
    (hm : CdAt M M k id (F z)) (hk : 1 ≤ k) :
    ∃ π, CdAt M (flat 3) k π (F z) ∧
      ∀ v, jac M (flat 3) π (F z) *ᵥ (jac cyl M F z *ᵥ v) = v := by
  obtain ⟨u, hu⟩ :=
    LinearMap.exists_leftInverse_of_injective (Matrix.toLin' (jac cyl M F z))
      (LinearMap.ker_eq_bot.mpr hi)
  let L := u.toContinuousLinearMap
  have hc := cdAt_chart hm (M.mem _)
  have hL : CdAt (flat 4) (flat 3) k L (M.chart (F z) (F z)) :=
    cdAt_flat_iff.mpr L.contDiff.contDiffAt
  refine ⟨_, hL.comp (F z) hc, fun v => ?_⟩
  rw [jac_comp _ (hL.of_le hk) (hc.of_le hk), jac_chart, Matrix.mul_one,
    jac_flat_mulVec, L.fderiv]
  exact DFunLike.congr_fun hu v

lemma Immersed.eventually (hi : Immersed F z) (h : CdAt cyl M 1 F z) :
    ∀ᶠ y in 𝓝 z, Immersed F y := by
  obtain ⟨π, hπ, eq⟩ := hi.test (M.reg_one _) le_rfl
  have d : (jac cyl (flat 3) (π ∘ F) z).det ≠ 0 := by
    refine mulVec_injective_iff_det_ne.mp fun u v e => ?_
    rwa [jac_comp _ hπ h, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, eq, eq] at e
  filter_upwards [(hπ.comp z h).eventually_det_ne le_rfl d,
    h.continuousAt.eventually (hπ.eventually M.reg_one (flat 3).reg_one (by decide)),
    h.eventually reg_cyl M.reg_one (by decide)] with y d hπ h
  intro u v e
  apply mulVec_injective_iff_det_ne.mpr d
  rw [jac_comp _ hπ h, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, e]

def advance (σ : M → ℝ) (p : Tangent M) : ℝ :=
  (jac M line σ p.base *ᵥ p.vec) 0

lemma advance_smul (σ : M → ℝ) (p : Tangent M) (c : ℝ) :
    advance σ (c • p) = c * advance σ p := by
  rw [advance, advance, Tangent.smul_vec, Matrix.mulVec_smul]
  rfl

/-- Local scalar clock increasing on a ruling. -/
lemma Immersed.clock (hi : Immersed F z) (hm : CdAt M M k id (F z)) (hk : 1 ≤ k) :
    ∃ σ, CdAt M line k σ (F z) ∧ 0 < advance σ (phase F z) := by
  obtain ⟨π, hπ, eq⟩ := hi.test hm hk
  let l : V 3 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have hl : CdAt (flat 3) line k l (π (F z)) :=
    (cdAt_iff_contDiffAt (flat 3) line).mpr l.contDiff.contDiffAt
  refine ⟨_, hl.comp _ hπ, ?_⟩
  change 0 < (jac M line _ (F z) *ᵥ (jac cyl M F z *ᵥ vert)) 0
  rw [jac_comp _ (hl.of_le hk) (hπ.of_le hk), ← Matrix.mulVec_mulVec, eq,
    jac_mulVec, linChart_line, linChart_symm_flat, l.fderiv]
  change 0 < vert 0
  rw [vert, Pi.single_eq_same]
  exact one_pos

variable {σ : M → ℝ}

lemma speed_comp (h : CdAt cyl M 1 F z) (hs : CdAt M line 1 σ (F z)) :
    speed (σ ∘ F) z = advance σ (phase F z) := by
  rw [speed, jac_comp _ hs h, ← Matrix.mulVec_mulVec]
  rfl

/-- A bit of row on which the clock is increasing. -/
structure Run (W : Wall M) (O : Set M) (F : cyl → M) (σ : M → ℝ)
    (a b : ℝ) (x : sph 2) : Prop where
  arc : Arc W O (row F x) (fun t => dot F (t, x)) a b
  mono : StrictMonoOn (σ ∘ row F x) (Icc a b)

private lemma around_time {P : cyl → Prop}
    (h : ∀ᶠ y in 𝓝 z, P y) :
    ∃ a b : ℝ, z.1 ∈ Ioo a b ∧
      ∀ᶠ x in 𝓝 z.2, ∀ t ∈ Icc a b, P (t, x) := by
  obtain ⟨U, hU, V, hV, sub⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨a, b, _, hz, sub'⟩ := exists_Icc_mem_subset_of_mem_nhds hU
  rw [← mem_interior_iff_mem_nhds, interior_Icc] at hz
  refine ⟨a, b, hz, ?_⟩
  filter_upwards [hV] with x hx
  exact fun t ht => sub ⟨sub' ht, hx⟩

end

variable {K : Set M} {σ : M → ℝ}

lemma Snap.run (h : Snap W K k F z) (hk : 2 ≤ k)
    (hr : W.h.Regular 2 O) (hK : K ⊆ O) (hp : 0 < W.Ω (F z))
    (hs : CdAt M line 1 σ (F z)) (ha : 0 < advance σ (phase F z)) :
    ∃ a b : ℝ, z.1 ∈ Ioo a b ∧ ∀ᶠ x in 𝓝 z.2, Run W O F σ a b x := by
  have c := h.cd.of_le hk
  have c' := c.of_le (by decide : (1 : ℕ∞ω) ≤ 2)
  have cs := hs.comp z c'
  rw [← speed_comp c' hs] at ha
  have m := c.continuousAt.eventually (hr.isOpen.eventually_mem (hK h.mem))
  have cd := c.eventually reg_cyl hr.reg₂ (by decide)
  have i := h.inj.eventually c'
  have g := (h.germ hp).eventually_nhds
  have sc := cs.eventually reg_cyl reg_line (by decide)
  have sp := (continuousAt_speed cs).eventually (lt_mem_nhds ha)
  obtain ⟨a, b, hz, ev⟩ := around_time (((m.and cd).and (i.and g)).and (sc.and sp))
  refine ⟨a, b, hz, ?_⟩
  filter_upwards [ev] with x hx
  refine ⟨arc_row hr (hz.1.trans hz.2) (fun t ht => (hx t ht).1.1.1)
    (fun t ht => (hx t ht).1.1.2) (fun t ht => (hx t ht).1.2.1)
    (fun t ht => (hx t ht).1.2.2.self_of_nhds)
    (fun t ht => (hx t (Ioo_subset_Icc_self ht)).1.2.2), ?_⟩
  exact mono_speed (τ := σ ∘ F) (fun t ht => (hx t ht).2.1) (fun t ht => (hx t ht).2.2)

/-! ## Finding the overlap -/

variable {f : sph 2 → sph 2} {G : cyl → M}

section

omit [ConnectAPI] [VariationAPI]

private lemma tune (hk : 1 ≤ k) {θ ρ : cyl → ℝ}
    (hθ : CdAt cyl line k θ (0, f z.2)) (hρ : CdAt cyl line k ρ z)
    (hf : CdAt (sph 2) (sph 2) k f z.2)
    (he : ρ z = θ (0, f z.2)) (hs : speed θ (0, f z.2) ≠ 0) :
    ∃ τ, CdAt cyl line k τ z ∧ τ z = 0 ∧
      ∀ᶠ y in 𝓝 z, ρ y = θ (τ y, f y.2) := by
  have d : (jac cyl cyl (bend θ id) (0, f z.2)).det ≠ 0 := by
    refine mulVec_injective_iff_det_ne.mp (inj_bend (hθ.of_le hk) (sph.reg ..) hs ?_)
    intro u v e
    rwa [jac_id, Matrix.one_mulVec, Matrix.one_mulVec] at e
  obtain ⟨e, m, eq, cd⟩ := (cd_bend hθ (sph.reg ..)).local_inverse' hk d
  have ae : bend ρ f z = bend θ id (0, f z.2) := Prod.ext he rfl
  rw [← ae] at cd
  have bc := cd_bend hρ hf
  refine ⟨_, (cd.comp z bc).fst, ?_, ?_⟩
  · rw [Function.comp_apply, ae, eq, e.left_inv m]
  · have m' : bend ρ f z ∈ e.target := by rw [ae, eq]; exact e.map_source m
    filter_upwards [bc.continuousAt.eventually (e.open_target.eventually_mem m')] with y hy
    have w := (e.right_inv hy).symm
    rw [← eq] at w
    have w' : f y.2 = (e.symm (bend ρ f y)).2 := congrArg Prod.snd w
    rw [w']
    exact congrArg Prod.fst w

/-- Select the parameter of smallest magnitude satisfying an overlap
condition (with arbitrary fallback). -/
private def nearest (P : ℝ → Prop) : ℝ :=
  Classical.epsilon fun t => P t ∧ ∀ s, P s → |t| ≤ |s|

private lemma nearest_eq {P : ℝ → Prop} (ht : P t)
    (hu : ∀ s, P s → |s| ≤ |t| → s = t) :
    nearest P = t := by
  have m (s : ℝ) (hs : P s) : |t| ≤ |s| := by
    rcases le_total |t| |s| with h|h
    · exact h
    · rw [hu s hs h]
  have h : P (nearest P) ∧ ∀ s, P s → |nearest P| ≤ |s| :=
    Classical.epsilon_spec (p := fun t => P t ∧ ∀ s, P s → |t| ≤ |s|) ⟨t, ht, m⟩
  exact hu _ h.1 (h.2 t ht)

private def seat (F G : cyl → M) (f : sph 2 → sph 2) (z : cyl) : ℝ :=
  nearest fun t => F (bend fast id z) = G (t, f z.2)

end

namespace Matched

variable [ParallelAPI] [Lor.GeoCore]

omit [VariationAPI] in
private lemma seat_eq (h : Matched W K k F G f)
    {a' b' : ℝ}
    (hr : Run W O F σ a b z.2) (hs : Run W O G σ a' b' (f z.2))
    (hr₁ : 1 ∈ Icc a b) (hs₀ : 0 ∈ Icc a' b')
    (ht : fast z ∈ Icc a b)
    (ht' : t ∈ Icc a' b') (ht'' : -t ∈ Icc a' b')
    (he : σ (F (bend fast id z)) = σ (G (t, f z.2))) :
    seat F G f z = t ∧ F (bend fast id z) = G (t, f z.2) := by
  obtain ⟨d, hd, hp⟩ := h.velocity z.2
  have e : F (bend fast id z) = G (t, f z.2) :=
    hr.arc.agree hs.arc hr₁ hs₀ ht ht' hd hp hr.mono hs.mono he
  refine ⟨nearest_eq e ?_, e⟩
  intro s es small
  have mem : s ∈ Icc a' b' := by
    obtain ⟨lo, hi⟩ := abs_le.mp small
    rcases abs_cases t with w|w
    · rw [w.1] at lo hi
      exact ⟨ht''.1.trans lo, hi.trans ht'.2⟩
    · rw [w.1, neg_neg] at lo
      rw [w.1] at hi
      exact ⟨ht'.1.trans lo, hi.trans ht''.2⟩
  exact hs.mono.injOn mem ht' (congrArg σ (es.symm.trans e))

section

omit [ConnectAPI] [VariationAPI] [ParallelAPI] [Lor.GeoCore]

lemma bend_mid (x : sph 2) : bend fast id (mid, x) = (1, x) := Prod.ext (fast_mid x) rfl

lemma left_snap (h : Matched W K k F G f) (x : sph 2) :
    Snap W K k F (1, x) :=
  h.left.snap ⟨zero_le_one, le_rfl⟩

lemma right_snap (h : Matched W K k F G f) (x : sph 2) :
    Snap W K k G (0, f x) :=
  h.right.snap ⟨le_rfl, zero_le_one⟩

private lemma clock (h : Matched W K k F G f) (x : sph 2) :
    ∃ σ,
      CdAt M line k σ (F (1, x)) ∧ 0 < advance σ (phase F (1, x)) ∧
      CdAt M line k σ (G (0, f x)) ∧ 0 < advance σ (phase G (0, f x)) := by
  obtain ⟨_, hw, hK⟩ := h.around
  obtain ⟨_, hu, hr⟩ := hw.regularNear
  have m := hu (hK (h.right_snap x).mem)
  have reg := hr.reg.cdAt (hr.isOpen.mem_nhds m)
  obtain ⟨σ, cd, hs⟩ := (h.right_snap x).inj.clock
    (reg.of_le (le_self_add ..)) h.one_le
  obtain ⟨d, hd, e⟩ := h.velocity x
  rw [e, h.eqn x]
  exact ⟨σ, cd, (advance_smul ..).symm ▸ mul_pos hd hs, cd, hs⟩

private lemma seam_speed (h : Matched W K k F G f)
    (ht : CdAt cyl line k τ (mid, x)) (hz : τ (mid, x) = 0)
    (he : F ∘ bend fast id =ᶠ[𝓝 (mid, x)] G ∘ bend τ f) :
    0 < speed τ (mid, x) := by
  obtain ⟨d, hd, ed⟩ := h.velocity x
  have br : bend τ f (mid, x) = (0, f x) := Prod.ext hz rfl
  have e := phase_congr he
  rw [phase_bend cd_fast (sph.reg ..),
    phase_bend (ht.of_le h.one_le) (h.cd.cdAt.of_le h.one_le),
    br, bend_mid, ed, ← mul_smul] at e
  · have eq := congrArg Tangent.vec e
    rw [Tangent.smul_vec, Tangent.smul_vec] at eq
    rw [← smul_left_injective ℝ (h.right_snap x).light.2.2 eq]
    exact mul_pos (speed_fast _) hd
  · rw [br]
    exact (h.right_snap x).cd.of_le h.one_le
  · rw [bend_mid]
    exact (h.left_snap x).cd.of_le h.one_le

end

private lemma seat_local (h : Matched W K k F G f) (x : sph 2) :
    CdAt cyl line k (seat F G f) (mid, x) ∧ seat F G f (mid, x) = 0 ∧
    F ∘ bend fast id =ᶠ[𝓝 (mid, x)] G ∘ bend (seat F G f) f := by
  obtain ⟨σ, cl, pl, cr, pr⟩ := h.clock x
  have l := h.left_snap x
  have r := h.right_snap x
  -- Solve for right parameter matching the left reading.
  have cl' : CdAt cyl line k (σ ∘ F) (bend fast id (mid, x)) := by
    rw [bend_mid]
    exact cl.comp _ l.cd
  have c := cl'.comp (mid, x) (cd_bend cd_fast (sph.reg ..))
  have e : ((σ ∘ F) ∘ bend fast id) (mid, x) = (σ ∘ G) (0, f x) := by
    rw [Function.comp_apply, bend_mid, Function.comp_apply, h.eqn x]; rfl
  have sr : speed (σ ∘ G) (0, f x) ≠ 0 := by
    rw [speed_comp (r.cd.of_le h.one_le) (cr.of_le h.one_le)]
    exact pr.ne'
  obtain ⟨τ, ct, tz, et⟩ := tune h.one_le (cr.comp _ r.cd) c h.cd.cdAt e sr

  -- Both sides can be compared by this clock throughout little collars.
  obtain ⟨_, hK, hr⟩ := regularAround h.around
  have low := around_low h.around
  have ph := h.right.phys (0, f x) ⟨le_rfl, zero_lt_one⟩
  obtain ⟨a, b, u, le⟩ :=
    l.run low hr hK ((h.eqn x).symm ▸ ph) (cl.of_le h.one_le) pl
  obtain ⟨a', b', v, re⟩ := r.run low hr hK ph (cr.of_le h.one_le) pr

  have tl := (cd_fast (z := (mid, x)) (k := k)).continuousAt.tendsto
  rw [fast_mid x] at tl
  have tr : Tendsto τ (𝓝 (mid, x)) (𝓝 0) := tz ▸ ct.continuousAt.tendsto
  have tn : Tendsto (fun z => -τ z) (𝓝 (mid, x)) (𝓝 0) :=
    (neg_zero (G := ℝ)) ▸ tr.neg
  have ts : Tendsto Prod.snd (𝓝 (mid, x)) (𝓝 x) := continuous_snd.continuousAt
  have ev : ∀ᶠ z in 𝓝 (mid, x),
      seat F G f z = τ z ∧ F (bend fast id z) = G (τ z, f z.2) := by
    filter_upwards [ts.eventually le,
      ts.eventually (h.cd.cdAt.continuousAt.eventually re),
      tl.eventually (Icc_mem_nhds u.1 u.2),
      tr.eventually (Icc_mem_nhds v.1 v.2),
      tn.eventually (Icc_mem_nhds v.1 v.2), et] with z hl hr fl fr fn eq
    exact h.seat_eq hl hr (Ioo_subset_Icc_self u) (Ioo_subset_Icc_self v) fl fr fn eq

  refine ⟨ct.congr_of_eventuallyEq (ev.mono fun _ hz => hz.1),
    ev.self_of_nhds.1.trans tz, ?_⟩
  filter_upwards [ev] with z hz
  change F (bend fast id z) = G (seat F G f z, f z.2)
  rw [hz.1]
  exact hz.2

lemma sew (h : Matched W K k F G f) (hk : k ≠ ∞) :
    ∃ H, Sewn W K k F G f H := by
  have high : k ≤ ∞ :=
    let ⟨_, hw, _⟩ := h.around
    hw.high
  obtain ⟨_, hov⟩ := overlap_local h.one_le high
    (by
      intro x
      obtain ⟨cd, m, e⟩ := h.seat_local x
      exact (cd.eventually reg_cyl reg_line hk).and
        ((continuousAt_speed (cd.of_le h.one_le)).eventually
          (lt_mem_nhds (h.seam_speed cd m e))))
    (fun x => (h.seat_local x).2.1) (fun x => (h.seat_local x).2.2)
  exact hov.sew h

end Matched

/-! ## Concatenating sheets -/

variable [ParallelAPI] [Lor.GeoCore]
  {a b c : cyl → M} {d d' d'' δ : sph 2 → ℝ} {β : cyl → cyl}

lemma sail_sail (h : Sail W K k a d b d') (h' : Sail W K k b d' c d'')
    (hw : W.Around k K) (hk : k ≠ ∞) : Sail W K k a d c d'' := by
  obtain ⟨_, hF, l, _, hf, sf, r⟩ := h
  obtain ⟨_, hG, l', _, hg, sg, r'⟩ := h'
  obtain ⟨_, s⟩ := (Matched.of_cut hw hF hG hf r l').sew hk
  exact s.sail l r' hf sf hg sg

lemma sail_land (h : Sail W K k a d b d') (h' : Land W K k b d' β δ)
    (hw : W.Around k K) (hk : k ≠ ∞) : Land W K k a d β δ := by
  obtain ⟨_, hF, l, _, hf, sf, r⟩ := h
  obtain ⟨_, hG, l', r'⟩ := h'
  obtain ⟨_, s⟩ := (Matched.of_cut hw hF hG hf r l').sew hk
  exact s.land l r' sf

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ray
