module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Tip.Rig.Flywheel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS.ExteriorEllSSLinear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.ZoomDiff

/-!
# Thrust fields; torque flux

Conclusion of TiltTheory:

* Loom: covariance, width extension and the first thrust fields.
* Drive: identification, estimates, leading torque calculation.
* Integration by parts, torque flux and conclusion.

Also develops some tools for the stationary solver (especially rise/fall
and flux balance).
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Tip.Rig

set_option autoImplicit false

noncomputable section

section

open ZoomCalc AxK
open scoped Matrix

open Ext Ext.G.Tide Filter

-- As in Flywheel, working with fixed prerequisites in blocks.

set_option linter.unusedSectionVars false

/-! ## Loom

### End expansions for the volume element -/

section

variable [Zoom] {P : Pilot} {w p q s r : ℝ} {T : K} {x : X4} {k l : ℤ}
    {f : SS.Ten}

lemma tune (h : 0 ≤ w) : Tuned w 0 1 := ⟨le_rfl,h,le_rfl⟩

abbrev μ (P : Pilot) := EE.Spot.vol P.g
abbrev G (P : Pilot) := fun x => (P.g x)⁻¹

variable [EarTheory] [SS.ToolsTheory] [SS.EarOpsTheory]

lemma ops (hp : SS.Okay P w) (t : Tuned w p T) : SS.EarOps P w p T :=
  SS.EarOpsTheory.ops hp t.nonneg t.le t.one_le

lemma g_ear (hp : SS.Okay P w) (t : Tuned w p T) : Ear w p T 0 P.g :=
  (((ops hp t).metric.up t (by decide : (-1:ℤ) ≤ 0)).add (.const (keta 4))).congr t
    (fun _ _ => sub_add_cancel _ _)

lemma G_ear (hp : SS.Okay P w) (t : Tuned w p T) : Ear w p T 0 (G P) :=
  (((ops hp t).inv_metric.up t (by decide : (-1:ℤ) ≤ 0)).add (.const (keta 4))).congr t
    (fun _ _ => sub_add_cancel _ _)

lemma mul_ear {g : SS.Ten} (hf : Ear w p T k f) (hg : Ear w p T l g) :
    Ear w p T (k+l) (fun x => f x * g x) :=
  Ear.matrix fun i j => Ear.sum (s := Finset.univ) fun a _ => (hf.entry i a).mul (hg.entry a j)

lemma det_ear (hf : Ear w p T 0 f) : Ear w p T 0 (fun x => (f x).det) := by
  simp only [Matrix.det_apply']
  apply Ear.sum
  intro σ _
  rw [show (0:ℤ) = 0+0 by decide]
  apply Ear.mul (.const _)
  simp only [Fin.prod_univ_four]
  exact (((hf.entry _ _).mul (hf.entry _ _)).mul (hf.entry _ _)).mul (hf.entry _ _)

lemma ratio (t : Tuned w p T) : Price 0 (1/T) :=
  Price.one.of_le (one_div_nonneg.mpr (zero_le_one.trans t.one_le))
    (one_div_le_one_div_of_le zero_lt_one t.one_le |>.trans_eq (div_one _))

lemma retune {E R : Type} [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Cart E]
    [Reps E R] [AddCommGroup R] [Module ℝ R] [RepsCart E R]
    {h : X4 → E} (hh : Ear w 0 1 k h) (t : Tuned w p T) : Ear w p T k h :=
  hh.mono (tune t.nonneg') t le_rfl t.nonneg (ratio t) le_rfl

variable [EE.Theory] [Cal.ZoomTheory] [AFTheory]

lemma μ_exact (hp : SS.Okay P w) (hx : x ∈ extAF w) : ExactPrice 0 (μ P x) := by
  have t : ExactPrice 0 (μ P x ^ 2) := by
    rw [μ, EE.Spot.vol_sq]
    exact (hp.facts.det hx).2.abs
  have h := t.sqrt (sq_nonneg _)
  rwa [zero_div, K.sqrt_sq (hp.facts.metric hx).vol_pos.le] at h

lemma μ_hol [ElemTheory] {U : Set X4} (hp : SS.Okay P w) (i : U ⊆ extAF w)
    (h : Hol P.g U) : Hol (μ P) U :=
  EE.Spot.hol_vol h (fun _ hx => (hp.facts.det (i hx)).2)

variable [ElemTheory] [ArcTheory] [AxK.Theory]

lemma lofty (hx : x ∈ extAF w) (hw : 0 ≤ w) (hr : High 0 (1 / srad x)) :
    ∃ s > 0, ExactPrice (-s) (srad x) := by
  obtain ⟨_,t⟩ := Reed.rate (srad_pos hw hx).ne'
  exact ⟨_, by rw [one_div,t.inv.high_iff,neg_neg] at hr; exact hr, t⟩

lemma lofty_disc (hx : x ∈ extAF w) (hw : 0 ≤ w) (hr : High 0 (1 / srad x)) :
    discAF 0 x ⊆ extAF w := by
  obtain ⟨_,s,t⟩ := lofty hx hw hr
  exact fun _ hy => Or.inl (le_trans (by norm_num) (huge (cost_discAF t le_rfl hy) s).le)

lemma μ_wide (hp : SS.Okay P w) (hx : x ∈ extAF w) (hr : High 0 (1 / srad x)) :
    Hol (μ P) (discAF 0 x) :=
  μ_hol hp (lofty_disc hx hp.facts.width hr)
    ((g_ear hp (tune hp.facts.width)).wide x hx hr)

variable [KmanTheory] [Neck.TateTheory]

lemma ray_pt (hw : 0 ≤ w) (n : KS2) {z : K} (hz : z ∈ Neck.belt 0) :
    Reed.point 1 n z ∈ extAF w ∧ High 0 (1 / srad (Reed.point 1 n z)) :=
  Reed.point_far (tune hw) n hz

lemma μ_high (hp : SS.Okay P w) (n : KS2) {z : K} (hz : z ∈ Neck.belt 0) :
    High 0 (μ P (Reed.point 1 n z) - 1) := by
  obtain ⟨hx,h⟩ := ray_pt hp.facts.width n hz
  obtain ⟨s,pos,t⟩ := lofty hx hp.facts.width h
  exact ⟨s,pos, by simpa using hp.facts.vol_flat.val hx t⟩

lemma ray_zero (h : X4 → K) (n : KS2) :
    Ear.ray 1 0 h n = fun z => h (Reed.point 1 n z) := by
  funext z; simp [Reed.ray_def]

variable [Neck.ExpansionTheory] [Neck.FamilyTheory]

lemma sq_μ (hp : SS.Okay P w) : Ear w 0 1 0 (fun x => (μ P x)^2) := by
  have t := tune hp.facts.width
  refine (det_ear (g_ear hp t)).neg.congr t fun x hx => ?_
  change -_ = (μ P x)^2
  rw [μ, EE.Spot.vol_sq, abs_of_neg (hp.facts.det hx).1]

lemma μ_sta (hp : SS.Okay P w) (hx : x ∈ extAF w) (z : K) :
    μ P (shiftT z x) = μ P x :=
  congrArg (fun g => Cal.rt g.det) ((hp.good.toric _ (extAF_mono hp.width hx)).time z)

lemma base_μ (hp : SS.Okay P w) : Ear w 0 1 0 (μ P) := by
  refine ⟨hp.facts.vol_reg, fun _ hx => μ_sta hp hx, ⟨0,?_⟩, ?_, fun _ hx => μ_wide hp hx⟩
  · simpa [μ] using hp.facts.vol.order (Nat.zero_le 2)
  intro n
  rw [ray_zero]
  have h := (sq_μ hp).neck n
  rw [ray_zero] at h
  have s := hol_sqrt (show ExactPrice 0 (1:K) from ExactPrice.one).low
  refine (h.hol_comp s (fun z hz => ?_) ⟨0,fun y hy => ?_⟩).congr ?_
  · show High 0 (μ P (Reed.point 1 n z)^2 - 1)
    rw [show ∀ y : K, y^2 - 1 = (y - 1)*(y + 1) by intro; ring]
    have b := (μ_exact hp (ray_pt hp.facts.width n hz).1).price
    simpa using (μ_high hp n hz).mul_price (b.add Price.one)
  · have b : Price 0 y := by simpa using (show High 0 _ from hy).price.add Price.one
    simpa using b.sqrt
  · intro z hz
    exact K.sqrt_sq (hp.facts.metric (ray_pt hp.facts.width n hz).1).vol_pos.le

lemma base_μ_inv (hp : SS.Okay P w) : Ear w 0 1 0 (fun x => (μ P x)⁻¹) := by
  obtain ⟨reg,t⟩ := hp.facts.vol_inv
  refine ⟨reg, fun _ hx z => congrArg Inv.inv (μ_sta hp hx z), ⟨0,?_⟩, ?_, ?_⟩
  · simpa [μ] using t.order (Nat.zero_le 2)
  · intro n
    have h := (base_μ hp).neck n
    rw [ray_zero] at h ⊢
    exact h.inv_of_near_one fun _ => μ_high hp n
  · exact fun _ hx hr => (μ_wide hp hx hr).inv
      (fun _ h => μ_exact hp (lofty_disc hx hp.facts.width hr h))

/-! ### Converting covariant tensors and densities -/

/-- A pointwise operation of the form scalar multiplication
and moving both indices. -/
structure Weave where
  weight : X4 → K
  form : SS.Ten

def Weave.atX (m : Weave) (x : X4) : T4 →ₗ[K] T4 where
  toFun v := m.weight x • EE.raise (m.form x) v
  map_add' _ _ := by rw [EE.raise_add, smul_add]
  map_smul' _ _ := by rw [EE.raise_smul, smul_comm]; rfl

def Weave.lm (m : Weave) : SS.Ten →ₗ[K] SS.Ten where
  toFun h x := m.atX x (h x)
  map_add' h g := funext fun x => map_add (m.atX x) (h x) (g x)
  map_smul' c h := funext fun x => map_smul (m.atX x) c (h x)

lemma Weave.eq (m : Weave) (f : SS.Ten) (x : X4) :
    m.lm f x = m.weight x • (m.form x * f x * m.form x) := rfl

def turnBy (Q : T4) (v : T4) : T4 := Qᵀ * v * Q

lemma turnBy_mul {Q : T4} (h : Qᵀ * Q = 1) (u v : T4) :
    turnBy Q (u*v) = turnBy Q u * turnBy Q v := by
  rw [turnBy, turnBy, turnBy, mul_assoc (_ * u), ← mul_assoc Q, ← mul_assoc Q,
    mul_eq_one_comm.mp h, one_mul]
  simp [mul_assoc]

lemma turnBy_inv {Q : T4} (h : Qᵀ * Q = 1) (u : T4) :
    turnBy Q u⁻¹ = (turnBy Q u)⁻¹ := by
  rw [turnBy, turnBy, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.inv_eq_left_inv h,
    Matrix.inv_eq_right_inv h, mul_assoc]

lemma turnBy_det {Q : T4} (h : Qᵀ * Q = 1) (u : T4) :
    (turnBy Q u).det = u.det := by
  rw [turnBy, Matrix.det_mul, Matrix.det_mul, mul_comm _ u.det, mul_assoc, ← Matrix.det_mul,
    h, Matrix.det_one, mul_one]

lemma turnBy_smul (Q : T4) (z : K) (u : T4) : turnBy Q (z • u) = z • turnBy Q u := by
  rw [turnBy, Matrix.mul_smul, Matrix.smul_mul]; rfl

lemma parOrth : parityMᵀ * parityM = 1 := by rw [transpose_parityM, parityM_mul_self]

lemma even_iff : EvenAt f x ↔ turnBy parityM (f (parity x)) = f x := by
  rw [EvenAt, turnBy, transpose_parityM]
  constructor
  · intro e
    rw [e, ← mul_assoc, ← mul_assoc, parityM_mul_self, one_mul, mul_assoc,
      parityM_mul_self, mul_one]
  · intro e
    rw [← e, ← mul_assoc, ← mul_assoc, parityM_mul_self, one_mul, mul_assoc,
      parityM_mul_self, mul_one]

structure Balanced (m : Weave) (P : Pilot) (w : ℝ) : Prop where
  hp : SS.Okay P w
  weight : Ear w 0 1 0 m.weight
  form : Ear w 0 1 0 m.form
  symm : ∀ x ∈ extAF w, (m.form x).IsSymm
  cost : ∀ x ∈ extAF w, Price 0 (m.weight x) ∧ Price 0 (m.form x)
  cov {x y} {Q : T4} : Qᵀ * Q = 1 → turnBy Q (P.g y) = P.g x →
    m.weight y = m.weight x ∧ turnBy Q (m.form y) = m.form x

namespace Balanced

variable {m : Weave}

lemma cov_lm (h : Balanced m P w) {y} {Q : T4} (ho : Qᵀ * Q = 1)
    (hg : turnBy Q (P.g y) = P.g x) (f : SS.Ten) :
    turnBy Q (m.lm f y) = m.atX x (turnBy Q (f y)) := by
  obtain ⟨a,b⟩ := h.cov ho hg
  rw [m.eq, turnBy_smul, turnBy_mul ho, turnBy_mul ho, a, b]
  rfl

lemma turn (h : Balanced m P w) (hx : x ∈ extAF w) (f : SS.Ten) (z : K) :
    SS.turnTen z (m.lm f) x = m.lm (SS.turnTen z f) x :=
  h.cov_lm (rot_orth z) (g_turn h.hp.good (extAF_mono h.hp.width hx) z) f

lemma pipe (h : Balanced m P w) (t : Tuned w p T) (hf : Pipe w p T k f) :
    Pipe w p T k (m.lm f) := by
  refine ⟨?_, fun _ hx => (EE.raise_isSymm (h.symm _ hx) (hf.symm _ hx)).smul (m.weight _), ?_⟩
  · have g := retune h.form t
    have e := (retune h.weight t).smul (mul_ear (mul_ear g hf.toEar) g)
    rw [zero_add, zero_add, add_zero] at e
    exact e
  · intro x hx
    rw [even_iff, h.cov_lm parOrth
      (even_iff.mp (h.hp.good.even _ (extAF_mono h.hp.width hx))), even_iff.mp (hf.even _ hx)]
    rfl

lemma price (h : Balanced m P w) (hx : x ∈ extAF w) (hf : Price q (f x)) :
    Price q (m.lm f x) := by
  obtain ⟨a,b⟩ := h.cost x hx
  rw [m.eq]
  simpa using a.smul ((b.matMul hf).matMul b)

lemma bound (h : Balanced m P w) (hf : BoundAF w 0 r q f) :
    BoundAF w 0 r q (m.lm f) :=
  .of_val fun _ hx _ ht => h.price hx (hf.val hx ht)

end Balanced

def warp (P : Pilot) : Weave := ⟨fun x => 2 * μ P x, G P⟩
def weft (P : Pilot) : Weave := ⟨fun x => 2⁻¹ * (μ P x)⁻¹, P.g⟩

abbrev rise (P : Pilot) := (warp P).lm
abbrev fall (P : Pilot) := (weft P).lm

lemma μ_cov {y} {Q : T4} (h : Qᵀ * Q = 1) (e : turnBy Q (P.g y) = P.g x) :
    μ P y = μ P x := by
  simp only [μ, EE.Spot.vol, ← e, turnBy_det h]

lemma warp_bal (hp : SS.Okay P w) : Balanced (warp P) P w := by
  refine ⟨hp, (Ear.const 2).mul (base_μ hp), G_ear hp (tune hp.facts.width),
    fun _ hx => (hp.facts.metric hx).isSymm.inv, ?_, ?_⟩
  · intro x hx
    obtain ⟨_,t⟩ := Reed.rate (srad_pos hp.facts.width hx).ne'
    exact ⟨zero_add (0:ℝ) ▸ (Price.ofNat 2).mul (μ_exact hp hx).price, by
      simpa [warp, G] using hp.facts.inv.val hx t⟩
  · intro x y Q h e
    simp [warp, G, μ_cov h e, turnBy_inv h, e]

lemma half_price : Price 0 (2⁻¹ : K) :=
  Price.one.of_le (by norm_num) (by norm_num)

lemma weft_bal (hp : SS.Okay P w) : Balanced (weft P) P w := by
  refine ⟨hp, (Ear.const _).mul (base_μ_inv hp), g_ear hp (tune hp.facts.width),
    fun _ hx => (hp.facts.metric hx).isSymm, ?_, ?_⟩
  · intro x hx
    exact ⟨by simpa [weft] using half_price.mul (μ_exact hp hx).inv.price,
      g_price hp.good (extAF_mono hp.width hx)⟩
  · intro x y Q h e
    simp [weft, μ_cov h e, e]

lemma rise_eq (P : Pilot) (f : SS.Ten) (x : X4) :
    rise P f x = (2 * μ P x) • EE.raise (P.g x)⁻¹ (f x) := rfl

lemma fall_eq (P : Pilot) (f : SS.Ten) (x : X4) :
    fall P f x = (2⁻¹ * (μ P x)⁻¹) • EE.raise (P.g x) (f x) := rfl

lemma rise_fall (hp : SS.Okay P w) (hx : x ∈ extAF w) (f : SS.Ten) :
    rise P (fall P f) x = f x := by
  rw [rise_eq, fall_eq, EE.raise_smul, (hp.facts.metric hx).isMetric.raise_lower,
    smul_smul, mul_mul_mul_comm, mul_inv_cancel₀ (μ_exact hp hx).ne_zero,
    mul_inv_cancel₀ (by norm_num), mul_one, one_smul]

lemma fall_rise (hp : SS.Okay P w) (hx : x ∈ extAF w) (f : SS.Ten) :
    fall P (rise P f) x = f x := by
  rw [fall_eq, rise_eq, EE.raise_smul, (hp.facts.metric hx).isMetric.lower_raise,
    smul_smul, mul_mul_mul_comm, inv_mul_cancel₀ (μ_exact hp hx).ne_zero,
    inv_mul_cancel₀ (by norm_num), mul_one, one_smul]

lemma chop_eq (hp : SS.Okay P w) (hx : x ∈ extAF w) (f : SS.Ten) :
    chop P.g f x = rise P (SS.A P f) x := by
  have h := (hp.facts.metric hx).isMetric
  have v : EE.Spot.ricci P.g x = (0:K) • P.g x := by
    rw [zero_smul, hp.good.ricci _ (extAF_mono hp.width hx)]
  unfold EE.Spot.ricci at v
  rw [rise_eq, chop, SS.A, EE.Spot.linDensity, EE.Spot.linEinstein,
    h.linDensity_vac (by decide) v, h.linEinstein_vac (by decide) v]

lemma chop_hol {U : Set X4} (hp : SS.Okay P w) (i : U ⊆ extAF w) (j : WideZ U)
    (h : Hol P.g U) (hf : Hol f U) :
    Hol (chop P.g f) U :=
  EE.Spot.hol_linDensity h j (fun _ hx => (hp.facts.det (i hx)).2) 0 hf

lemma fall_hol {U : Set X4} (hp : SS.Okay P w) (i : U ⊆ extAF w)
    (h : Hol P.g U) (hf : Hol f U) :
    Hol (fall P f) U :=
  ((Hol.const 2⁻¹).mul ((μ_hol hp i h).inv (fun _ hx => μ_exact hp (i hx)))).smul
    ((h.bilinear hf (LinearMap.mul K _)).bilinear h (LinearMap.mul K _))

lemma fall_chop (hp : SS.Okay P w) (hx : x ∈ extAF w) (f : SS.Ten) :
    fall P (chop P.g f) x = SS.A P f x :=
  (congrArg ((weft P).atX x) (chop_eq hp hx f)).trans (fall_rise hp hx (SS.A P f))

lemma A_hol {U : Set X4} (hp : SS.Okay P w) (i : U ⊆ extAF w) (j : WideZ U)
    (h : Hol P.g U) (hf : Hol f U) :
    Hol (SS.A P f) U :=
  (fall_hol hp i h (chop_hol hp i j h hf)).congr fun _ hx => fall_chop hp (i hx) f

lemma symmAt (hp : SS.Okay P w) (hx : x ∈ extAF w)
    (hf : RegAF w f) (hs : ∀ y ∈ extAF w, (f y).IsSymm) :
    EE.Spot.IsSymmAt f x := by
  refine ⟨Cal.niceM_zoom.mpr (hf.holAt hx), ?_⟩
  rw [Cal.hood_zoom]
  exact mem_of_superset (extAF_mem hp.facts.width hx) (fun _ => hs _)

lemma div_chop (hp : SS.Okay P w) (hx : x ∈ extAF w) (hf : EE.Spot.IsSymmAt f x) :
    EE.Spot.divDen P.g (chop P.g f) x = 0 := by
  have g := hp.facts.metric hx
  have h : EE.Spot.density 0 (μ P) P.g x = 0 := by
    rw [EE.Spot.density, g.isMetric.density_zero_iff 0
        (isUnit_iff_ne_zero.mpr (μ_exact hp hx).ne_zero),
      g.isMetric.einstein_zero_iff (by decide), zero_smul]
    exact hp.good.ricci _ (extAF_mono hp.width hx)
  rw [chop, g.divDen_linDensity 0 g.isVolumeAt hf, EE.Spot.varDivDen, h]
  ext i
  simp [EE.divDen]

/-! ### Cutoff in the Ear class -/

lemma cut_ear (t : Tuned w p T) : Ear w p T 0 SS.yCut := by
  have h : Ear 0 0 1 0 SS.yCut := by
    have hol (x) (hx : x ∈ extAF 0) := cut_hol (srad_pos le_rfl hx)
    refine ⟨⟨LiftsOn.restrict cut_lifts _,hol⟩, ?_, ⟨0,.of_val fun x _ _ _ => ?_⟩, ?_,
      fun x hx _ => hol x hx⟩
    · intro x _ z; simp only [SS.yCut, srad_shiftT]
    · simpa using cut_price x
    · intro n
      rw [ray_zero]
      have e := (Ear.const (w := 0) (p := 0) (T := 1) (1:K)).neck n
      rw [ray_zero] at e
      apply e.congr
      intro z hz
      obtain ⟨hx,q⟩ := ray_pt le_rfl n hz
      obtain ⟨_,v,r⟩ := lofty hx le_rfl q
      exact (cut_one (huge r v).le).symm
  exact h.mono (tune le_rfl) t t.nonneg' t.nonneg (ratio t) le_rfl

lemma kill_ear (t : Tuned w p T) (v : X4) : Ear w p T 1 (SS.kill v) := by
  have e : Ear w p T 1 ksp :=
    Ear.pi (fun i => (Note.coord i).ear t)
  refine (((Ear.const (ktx (v 0) 0)).up t (by decide : (0:ℤ) ≤ 1)).add
    (e.linear (inc.comp (crossProduct (ksp v))))).congr t ?_
  intro x _
  change ktx (v 0) 0 + ktx 0 (ksp v ⨯₃ ksp x) = _
  rw [← ktx_add, add_zero, zero_add, SS.kill, cross_eq]

lemma Y_ear (t : Tuned w p T) (v : X4) : Ear w p T 1 (SS.Y v) :=
  (cut_ear t).smul (kill_ear t v)

/-! ### The width-extension device

We record data needed outside muted regions (where any width domains apply);
inside muted regions, values through width zero are simply zero. Thus
lifts, symmetries as well as holomorphy extend.
-/

structure Audible (f : SS.Ten) : Prop where
  silent {x : X4} : 0 < srad x → Muted x → f x = 0
  loud {x : X4} : 0 < srad x → ¬ Muted x → Hol f (discAF 0 x)

lemma Audible.local_zero (h : Audible f) (hx : 0 < srad x) (m : Muted x) :
    Set.EqOn f 0 (discAF 0 x) :=
  fun _ hy => h.silent (forward hx hy).1 (m.forward hx hy)

lemma Audible.hol (h : Audible f) (hx : 0 < srad x) : Hol f (discAF 0 x) := by
  by_cases m : Muted x
  · exact (Hol.const _).congr (h.local_zero hx m).symm
  exact h.loud hx m

def reset (x : X4) : X4 := (max 6 (srad x) / srad x) • x

lemma reset_rad (hx : 0 < srad x) : srad (reset x) = max 6 (srad x) := by
  have e (y : X4) : srad y = krad (ksp y) := (krad_def _).symm
  rw [reset, e, ksp_smul, krad_smul, ← e, abs_of_nonneg (by positivity),
    div_mul_cancel₀ _ hx.ne']

lemma reset_mem (hx : 0 < srad x) : reset x ∈ extAF w :=
  Or.inl (by rw [reset_rad hx]; exact le_trans (by norm_num) (le_max_left _ _))

lemma lifts_reset : LiftsOn reset (extAF 0) := by
  have a := LiftsOn.restrict Reed.lifts_rad (extAF 0)
  exact (((LiftsOn.const _).max a).div a (fun _ hx => (srad_pos le_rfl hx).ne')).smul LiftsOn.id

lemma rim (hx : x ∈ extAF 0) : x ∈ extAF w ∨ (0 < srad x ∧ srad x ≤ 7) := by
  rcases le_total (srad x) 7 with g|g
  · exact .inr ⟨srad_pos le_rfl hx,g⟩
  · exact .inl (.inl (le_trans (by norm_num) g))

namespace Audible

lemma off (h : Audible f) (hx : 0 < srad x) (g : srad x ≤ 7) :
    f x = 0 := h.silent hx (muted hx g)

lemma reg (h : Audible f) (l : LiftsOn f (extAF w)) : RegAF 0 f := by
  have t := l.comp lifts_reset (fun _ hx => reset_mem (srad_pos le_rfl hx))
  refine ⟨t.congr ?_,fun _ hx => h.hol (srad_pos le_rfl hx)⟩
  intro x hx
  have p := srad_pos le_rfl hx
  change f (reset x) = f x
  rcases le_total 6 (srad x) with g|g
  · rw [reset, max_eq_right g, div_self p.ne', one_smul]
  · have e : srad (reset x) = 6 := by rw [reset_rad p, max_eq_left g]
    rw [h.off (by rw [e]; norm_num) (by rw [e]; norm_num), h.off p (g.trans (by norm_num))]

lemma ok (h : Audible f) (t : SS.TenOK w f) : SS.TenOK 0 f := by
  refine ⟨h.reg t.lifts, ?_, ?_, ?_⟩
  · intro x hx
    rcases rim (w := w) hx with p|⟨p,g⟩
    · exact t.sta x p
    intro z
    rw [h.off p g]
    exact h.off (by rwa [srad_shiftT]) (by rwa [srad_shiftT])
  · intro x hx
    rcases rim (w := w) hx with p|⟨p,g⟩
    · exact t.symm x p
    rw [h.off p g]
    exact Matrix.isSymm_zero
  · intro x hx
    rcases rim (w := w) hx with p|⟨p,g⟩
    · exact t.even x p
    rw [EvenAt, h.off p g, mul_zero, zero_mul]
    exact h.off (by rwa [srad_parity]) (by rwa [srad_parity])

end Audible

/-- Value cost for extending at order k. -/
def Rate (k : ℤ) (q : ℝ) (f : SS.Ten) : Prop :=
  ∀ {x}, x ∈ extAF 0 → ∀ {s}, ExactPrice (-s) (srad x) → Price (q + (-k : ℝ)*s) (f x)

lemma Rate.bound (h : Rate k q f) : BoundAF 0 0 (-(k:ℝ)) q f :=
  .of_val fun _ hx _ => h hx

lemma bound_more (h : BoundAF 0 0 r q f) (g : RegAF 0 f) (j : ℕ) :
    BoundAF 0 j r q f := by simpa using h.more g le_rfl j

/-- The end expansion can come from a different field. -/
def HasNeck (l : ℤ) (f : SS.Ten) : Prop :=
  ∀ n, Neck.End (Ear.ray 1 l f n)

lemma neck_of {g : SS.Ten} (hw : 0 ≤ w) (h : Ear w 0 1 l g)
    (e : ∀ x ∈ extAF w, ∀ s > 0, ExactPrice (-s) (srad x) → f x = g x) :
    HasNeck l f :=
  fun n => (h.neck n).congr fun z hz => by
    obtain ⟨hx,a⟩ := ray_pt hw n hz
    obtain ⟨_,b,c⟩ := lofty hx hw a
    rw [Reed.ray_def, Reed.ray_def, e _ hx _ b c]

lemma from_neck (hl : k ≤ l) (g : Rate k q f) (t : SS.TenOK 0 f) (n : HasNeck l f) :
    Pipe 0 0 1 k f := by
  have h : Ear 0 0 1 l f :=
    ⟨t.toRegAF,t.sta,⟨_,g.bound.decay le_rfl
      (neg_le_neg (by exact_mod_cast hl))⟩,n,fun _ hx _ => t.hol _ hx⟩
  exact ⟨h.improve (tune le_rfl) g.bound (lt_add_one _),t.symm,t.even⟩

lemma restrict_pipe (h : Pipe 0 0 1 k f) (t : Tuned w p T) : Pipe w p T k f :=
  ⟨h.mono (tune le_rfl) t t.nonneg' t.nonneg (ratio t) le_rfl,
    fun _ hx => h.symm _ (extAF_mono t.nonneg' hx),
    fun _ hx => h.even _ (extAF_mono t.nonneg' hx)⟩

/-- Building a thrust from narrow-width data, with wide holomorphy. -/
structure Lever (w : ℝ) (k : ℤ) (F : KV 2 → SS.Ten) : Prop where
  audible (a) : Audible (F a)
  ok (a) : SS.TenOK w (F a)
  neck (a) : ∃ l, k ≤ l ∧ HasNeck l (F a)
  price {a : KV 2} {q : ℝ} : Price q a → Rate k q (F a)
  turn (z a) : Set.EqOn (SS.turnTen z (F a)) (F (rot2 (-z) a)) (extAF w)
  linear : ∀ x ∈ extAF w, IsLinearMap K (fun a => F a x)

lemma Audible.rate (h : Audible f)
    (t : ∀ x ∈ extAF w, ∀ s, ExactPrice (-s) (srad x) → Price (q + (-k : ℝ)*s) (f x)) :
    Rate k q f := by
  intro x hx s hr
  rcases rim (w := w) hx with p|⟨p,g⟩
  · exact t x p s hr
  rw [h.off p g]
  exact Price.zero

namespace Lever

variable {F : KV 2 → SS.Ten}

lemma pipe (h : Lever w k F) (a : KV 2) : Pipe 0 0 1 k (F a) := by
  obtain ⟨_,p⟩ := exists_price a
  obtain ⟨_,t,n⟩ := h.neck a
  exact from_neck t (h.price p) ((h.audible a).ok (h.ok a)) n

lemma ext_linear (h : Lever w k F) (hx : x ∈ extAF 0) :
    IsLinearMap K (fun a => F a x) := by
  rcases rim (w := w) hx with p|⟨p,g⟩
  · exact h.linear x p
  constructor
  · intro; simp [(h.audible _).off p g]
  · intro; simp [(h.audible _).off p g]

lemma thrust (h : Lever w k F) : Thrust k F := by
  refine ⟨h.pipe,fun a _ hx => (h.audible a).off (srad_pos le_rfl hx),
    fun ha => bound_more (Rate.bound (h.price ha)) (h.pipe _).reg, ?_,fun _ => h.ext_linear, ?_⟩
  · intro z a x hx
    rcases rim (w := w) hx with p|⟨p,g⟩
    · exact h.turn z a p
    rw [SS.turnTen, (h.audible _).off p g, (h.audible _).off (by rwa [srad_rot])
      (by rwa [srad_rot]), mul_zero, zero_mul]
  have t : LiftsOn (fun p : KV 2 × X4 => ∑ i, p.1 i • F (Pi.single i 1) p.2)
      (Set.univ ×ˢ extAF 0) :=
    LiftsOn.sum fun i _ => (LiftsOn.id.fst.apply i).smul
      ((h.pipe _).reg.lifts.comp LiftsOn.id.snd (fun _ hp => hp.2))
  apply t.congr
  rintro ⟨a,x⟩ hp
  let L := (h.ext_linear hp.2).mk'
  change ∑ i, a i • L (Pi.single i 1) = L a
  simp only [← map_smul, ← map_sum]
  congr 1
  ext i
  simp [Finset.sum_apply, Pi.single_apply]

end Lever

/-! ### Application to finite rotations -/

variable {a b : KV 2}

lemma sections {F : KV 2 → SS.Ten} {U : Set X4}
    (h : Hol (Function.uncurry F) (ball ×ˢ U)) :
    (∀ a ∈ ball, Hol (F a) U) ∧ (∀ x ∈ U, Hol (fun a => F a x) ball) :=
  ⟨fun a ha => h.comp ((Hol.const a).pair Hol.id) (fun _ hx => ⟨ha,hx⟩),
   fun x hx => h.comp (Hol.id.pair (Hol.const x)) (fun _ ha => ⟨ha,hx⟩)⟩

lemma bob_aud (hp : P.Good) (ha : Price 0 a) : Audible (bob P a) where
  silent _ m := sub_eq_zero.mpr (m.rest P a)
  loud hx _ := (sections (bob_wide hp hx)).1 _ ha

lemma bob_ok (hp : P.Good) (ha : Price 0 a) : SS.TenOK P.width (bob P a) where
  lifts :=
    ((sigma_lifts hp).comp ((LiftsOn.const a).pair LiftsOn.id) (fun _ h => ⟨ha,h⟩)).sub
      hp.reg.lifts
  hol _ hx := ((bob_aud hp ha).hol (srad_pos hp.width hx)).mono (discAF_mono hp.width _)
  sta x hx z := congrArg₂ (· - ·) (sigma_sta hp hx ha z) ((hp.toric x hx).time z)
  symm _ hx := (sigma_symm hp hx a).sub (hp.symm _ hx)
  even x hx := by
    simp only [EvenAt, bob, Pi.sub_apply, mul_sub, sub_mul]
    rw [hp.even x hx, sigma_even hp hx ha]

lemma bob_pipe (hp : P.Good) (ha : Price 0 a) : Pipe 0 0 1 (-2) (bob P a) := by
  have g := g_ear (okay hp) (tune hp.width)
  let M := block (pinion a)
  have e : Ear P.width 0 1 0 (fun x => Mᵀ * P.g (action (pinion a) x) * M - P.g x) :=
    (mul_ear (mul_ear (Ear.const Mᵀ)
      (g.comp_action (tune hp.width) (pinion_orth a))) (Ear.const M)).sub g
  refine from_neck (by decide : (-2:ℤ) ≤ 0) (q := 0) (by intro x hx s r; simpa using bob_price hp r ha)
    ((bob_aud hp ha).ok (bob_ok hp ha))
    (neck_of hp.width e (fun x _ _ hs r => congrArg (· - P.g x) (sigma_far P a r hs)))

lemma param_hol (hp : P.Good) (hx : x ∈ extAF 0) :
    Hol (fun b => bob P b x) ball :=
  (sections (bob_wide hp (srad_pos le_rfl hx))).2 x (center x _)

lemma sigma_bound (hp : P.Good) (ha : Price 0 a) (hb : Price 0 b) (t : Price q (a-b)) :
    ∀ j, BoundAF 0 j 2 q (sigma P a - sigma P b) := by
  rw [← sub_sub_sub_cancel_right (sigma P a) (sigma P b) P.g]
  refine bound_more (.of_val fun x hx s r => ?_) ((bob_pipe hp ha).reg.sub (bob_pipe hp hb).reg)
  rw [add_comm]
  exact ball_sub (param_hol hp hx) (fun _ => bob_price hp r) ha hb t

/-! ### The first lever -/

lemma sway_price (hp : P.Good) (ha : Price q a) : Rate (-2) q (sway P a) := by
  intro x hx s r
  have h := ball_dif (param_hol hp hx) (fun _ => bob_price hp r) ha
  rw [bob_deriv hp (srad_pos le_rfl hx), add_comm] at h
  simpa using h

lemma Y_ok (hw : 0 ≤ w) (v : X4) : SS.VecOK w (SS.Y v) := by
  have e := Y_ear (tune hw) v
  refine ⟨e.reg,e.sta,?_⟩
  intro x _
  rw [SS.Y, SS.Y, SS.yCut, SS.yCut, srad_parity]
  nth_rw 2 [← parityM_mulVec]
  rw [Matrix.mulVec_smul, parityM_mulVec]
  simp [SS.kill, parity, kcross3_neg]

lemma Y_turn (a : KV 2) (z : K) :
    SS.turnVec z (SS.Y (lift2 a)) = SS.Y (lift2 (rot2 (-z) a)) := by
  funext x
  obtain ⟨Q,h,d,e⟩ := rot_block (-z)
  have u : Q *ᵥ ksp (rot z x) = ksp x := by
    have v := congrArg ksp (rot_rot_neg (-z) x)
    rwa [neg_neg,e,action,ksp_ktx] at v
  rw [SS.turnVec, SS.Y, SS.Y, SS.yCut, SS.yCut, srad_rot, Matrix.mulVec_smul,
    transpose_rotM, rotM_mulVec, SS.kill, SS.kill, lift_rot, e]
  simp only [action, ksp_ktx, ktx_zero, cross_eq, ← orth_cross h d, u]

lemma sway_linear (hp : P.Good) (hx : x ∈ extAF 0) :
    IsLinearMap K (fun a => sway P a x) := by
  have h := ((param_hol hp hx).mono (within Price.zero)).at_disc mem_disc_self
  have e : (fun a => sway P a x) = ⇑h.difZLinear :=
    funext fun _ => (bob_deriv hp (srad_pos le_rfl hx) _).symm
  rw [e]
  exact LinearMap.isLinear _

lemma sway_disc (hp : P.Good) (hx : 0 < srad x) (a : KV 2) :
    Hol (sway P a) (discAF 0 x) := by
  have h := (bob_wide hp hx).hol_difZ_const (ball_wide.prod (af_wide hx _)) (a,0)
  refine (h.comp ((Hol.const (0:KV 2)).pair Hol.id) (fun _ hy => ⟨?_,hy⟩)).congr ?_
  · exact show Price 0 (0:KV 2) from .zero
  · intro y hy
    refine Eq.trans ?_ (bob_deriv hp (forward hx hy).1 a)
    apply difZ_congr_line
    exact Eventually.of_forall fun t => by simp

variable [SS.LinearTheory]

lemma sway_lever (hp : P.Good) : Lever P.width (-2) (sway P) where
  audible a := ⟨fun hx m => m.sway_zero hx P a,fun hx _ => sway_disc hp hx a⟩
  ok a := (okay hp).facts.L_ok (Y_ok hp.width (lift2 a))
  neck a := ⟨_,le_rfl,((ops (okay hp) (tune hp.width)).LY_ear (lift2 a)).neck⟩
  price := sway_price hp
  turn z a := by
    intro x hx
    rw [sway, ← (okay hp).linear.turn_L (Y_ok hp.width (lift2 a)).toRegAF z hx, Y_turn]
    rfl
  linear _ hx := sway_linear hp (extAF_mono hp.width hx)

lemma sigma_tangent {v : ℝ} (hp : P.Good) (hv : 0 ≤ v)
    (ha : Price v a) (hb : Price v b) (t : Price q (a-b)) :
    ∀ j, BoundAF 0 j 2 (q + v) (sigma P a - sigma P b - sway P (a-b)) := by
  rw [← sub_sub_sub_cancel_right (sigma P a) (sigma P b) P.g]
  refine bound_more (.of_val fun x hx s r => ?_)
    (((bob_pipe hp (ha.mono hv)).reg.sub (bob_pipe hp (hb.mono hv)).reg).sub
      ((sway_lever hp).pipe _).reg)
  have u := tangent (param_hol hp hx) (fun _ => bob_price hp r) hv ha hb t
  rw [bob_deriv hp (srad_pos le_rfl hx), add_assoc, add_comm] at u
  exact u

/-! ### The lapse-shift term -/

lemma transom_eq (P : Pilot) (a : KV 2) (x : X4) :
    transom P a x = duo (P.g x *ᵥ SS.Y (lift2 a) x) := rfl

lemma duo_symm (v : X4) : (duo v).IsSymm := by
  ext i j
  change dt j * v i + v j * dt i = dt i * v j + v i * dt j
  ring

lemma transom_cov {y Q}
    (ho : (Q:T4)ᵀ * Q = 1) (dt' : Qᵀ *ᵥ dt = dt)
    (hg : turnBy Q (P.g y) = P.g x)
    (h : Qᵀ *ᵥ SS.Y (lift2 a) y = SS.Y (lift2 b) x) :
    turnBy Q (transom P a y) = transom P b x := by
  have v : Qᵀ *ᵥ (P.g y *ᵥ SS.Y (lift2 a) y) = P.g x *ᵥ SS.Y (lift2 b) x := by
    rw [← h, ← hg, turnBy, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      mul_assoc _ Q, mul_eq_one_comm.mp ho, mul_one]
  simp only [transom_eq, duo_eq, turnBy, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.mulVec_transpose, dt', v]

lemma transom_turn (hp : P.Good) (hx : x ∈ extAF P.width) (a : KV 2) (z : K) :
    SS.turnTen z (transom P a) x = transom P (rot2 (-z) a) x := by
  refine transom_cov (rot_orth z) ?_ (g_turn hp hx z) (congrFun (Y_turn a z) x)
  obtain ⟨Q,-,-,e⟩ := rot_block z
  have v : rotM z = block Q :=
    Matrix.ext_of_mulVec_single fun _ => by rw [rotM_mulVec, block_vec, e]
  rw [v, block_dt]

lemma transom_pipe (hp : P.Good) (a : KV 2) : Pipe P.width 0 1 1 (transom P a) := by
  have t := tune hp.width
  have y : Ear P.width 0 1 1 (fun x => P.g x *ᵥ SS.Y (lift2 a) x) :=
    Ear.pi fun i => Ear.sum (s := Finset.univ) fun j _ =>
      ((g_ear (okay hp) t).entry i j).mul ((Y_ear t (lift2 a)).apply j)
  refine ⟨y.linear duo, fun _ _ => duo_symm _, ?_⟩
  intro x hx
  rw [even_iff]
  refine transom_cov parOrth ?_ (even_iff.mp (hp.even x hx)) ?_
  · rw [transpose_parityM, parityM_mulVec]
    have e : dt = ktx 1 0 := by ext i; fin_cases i <;> rfl
    simp [parity, e]
  · rw [(Y_ok hp.width (lift2 a)).even x hx, transpose_parityM, parityM_mulVec, parity_parity]

lemma farSix (hx : 0 < srad x) (m : ¬ Muted x) : 6 ≤ srad x :=
  le_trans (by norm_num) (seven hx m).le

lemma transom_aud (hp : P.Good) (a : KV 2) : Audible (transom P a) where
  silent _ m := by rw [transom_eq, m.y, Matrix.mulVec_zero, map_zero]
  loud {x} hx m :=
    ((hp.far x (farSix hx m)).bilinear ((Y_ok le_rfl (lift2 a)).hol x
      (extAF_mono hp.width (valid hx m P))) Matrix.toLin'.toLinearMap).linear duo

lemma transverse (a : KV 2) (x : X4) :
    SS.kill (lift2 a) x = inc (arm a ⨯₃ ksp x) := by rw [SS.kill,cross_eq]; rfl

lemma transom_price (hp : P.Good) (hx : x ∈ extAF P.width)
    (ha : Price q a) (t : ExactPrice (-s) (srad x)) : Price (q - s) (transom P a x) := by
  have v : Price (q + -s) (SS.kill (lift2 a) x) :=
    price_ktx.mpr ⟨show Price (q + -s) (0:K) from .zero,
      (price_lift.mpr ha).ksp.kcross3 (price_srad_iff.mp t.price)⟩
  rw [transom_eq, SS.Y, sub_eq_add_neg]
  simpa using duo_price ((g_price hp hx).mulVec ((cut_price x).smul v))

lemma transom_linear (P : Pilot) (x : X4) : IsLinearMap K (fun a => transom P a x) := by
  let L := inc.comp ((crossProduct.flip (ksp x)).comp arm)
  simp only [transom_eq, SS.Y, transverse]
  exact LinearMap.isLinear (duo.comp ((Matrix.mulVecLin (P.g x)).comp (SS.yCut x • L)))

lemma transom_lever (hp : P.Good) : Lever P.width 1 (transom P) where
  audible := transom_aud hp
  ok a := (transom_pipe hp a).tenOK
  neck a := ⟨_,le_rfl,(transom_pipe hp a).neck⟩
  price {a} _ ha := (transom_aud hp a).rate (w := P.width) fun _ hx _ r =>
    by simpa [sub_eq_add_neg] using transom_price hp hx ha r
  turn z a := fun _ hx => transom_turn hp hx a z
  linear x _ := transom_linear P x

end

/-! ## Drive: load of the tilt -/

section

variable [Zoom] {P : Pilot} {x : X4} {w q s : ℝ} {a : KV 2} {f : SS.Ten}

abbrev drive (P : Pilot) (a : KV 2) := SS.A P (transom P a)

section

variable [AFTheory] [ElemTheory] [ArcTheory] [AxK.Theory] [Cal.ZoomTheory] [EE.Theory]

abbrev clock (x : X4) := x 0

lemma clock_reg : RegAF w clock :=
  ⟨LiftsOn.id.apply 0,fun _ _ => Hol.id.apply 0⟩

lemma jac_slow {Y : SS.Vec} (h : HolAt Y x) :
    Cal.Jac (fun y => clock y • Y y) x = clock x • Cal.Jac Y x + Matrix.vecMulVec (Y x) dt := by
  ext i j
  rw [Matrix.add_apply, Matrix.smul_apply]
  simp only [Cal.Jac, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Cal.D_zoom]
  rw [(HolAt.id.apply 0).difZ_mul (h.apply i), (HasDifZ.id.apply 0).difZ, add_comm,
    Matrix.vecMulVec_apply, dt_eq, mul_comm (Y x i), Pi.single_apply, Pi.single_apply]
  simp [clock, eq_comm]

variable [EarTheory] [SS.ToolsTheory] [Neck.FamilyTheory]

lemma L_slow {Y : SS.Vec} (h : HolAt Y x) (hg : (P.g x).IsSymm) :
    SS.L P (fun y => clock y • Y y) x =
      clock x • SS.L P Y x + duo (P.g x *ᵥ Y x) := by
  simp only [lie_eq, jac_slow h, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_vecMulVec, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.vecMulVec_mul, Matrix.mul_vecMulVec, ← Matrix.mulVec_transpose,
    hg.eq, Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, smul_add, duo_eq]
  abel

lemma jet_disc (h : Hol f (disc (-s) x)) (b : ∀ y ∈ disc (-s) x, Price q (f y)) (k : ℕ) :
    AFJet k s q f x := by
  suffices ∀ n, ∀ v : Fin n → X4, Price 0 v → Price (q+n*s) (iterZ n f x v) from
    fun n _ => this n
  intro n
  induction n generalizing f q with
  | zero => intro; simpa using fun _ => b x mem_disc_self
  | succ n ih =>
    intro v t
    rw [iterZ_succ', show q+(n+1:ℕ)*s = q + 0 - -s + n*s by push_cast; ring]
    exact ih (h.hol_difZ_const (.disc _ _) _) (fun _ hy => h.price_difZ_disc b hy (t.apply _))
      _ (price_pi_iff.mpr (fun _ => t.apply _))

variable [KmanTheory] [Neck.TateTheory] [Neck.ExpansionTheory] [SS.EarOpsTheory] [SS.LinearTheory]

lemma slow_reg (hp : P.Good) (a : KV 2) : RegAF P.width (slow P a) :=
  clock_reg.smul ((sway_lever hp).ok a).toRegAF

lemma A_slow (hp : P.Good) (a : KV 2) :
    Set.EqOn (SS.A P (slow P a)) (-drive P a) (extAF P.width) := by
  have y := (Y_ok hp.width (lift2 a)).toRegAF
  have l := (okay hp).linear
  intro x hx
  apply eq_neg_of_add_eq_zero_left
  rw [drive, ← Pi.add_apply, ← l.A.add (slow_reg hp a) (transom_pipe hp a).reg hx]
  exact Eq.trans (l.A.congr (fun z hz => (L_slow (y.holAt hz) (hp.symm z hz)).symm) hx)
    (l.A_L_zero (clock_reg.smul y) hx)

lemma slow_aud (hp : P.Good) (a : KV 2) : Audible (slow P a) where
  silent hx m := by rw [slow, m.sway_zero hx, smul_zero]
  loud hx _ := (Hol.id.apply 0).smul (sway_disc hp hx a)

lemma clock_price {y} (t : ExactPrice (-s) (srad x)) (z : x 0 = 0) (hy : y ∈ discAF 0 x) :
    Price (-s) (y 0) := by
  rw [disc0 t] at hy
  simpa [z] using (show High _ _ from hy).price.apply 0

lemma slow_jet (hp : P.Good) (ha : Price q a) (hx : x ∈ extAF P.width)
    (t : ExactPrice (-s) (srad x)) (z : x 0 = 0) :
    AFJet 2 s (q+s) (slow P a) x := by
  apply jet_disc
  · rw [← disc0 t]; exact (slow_aud hp a).hol (srad_pos hp.width hx)
  rw [← disc0 t]
  intro y hy
  have v := sway_price hp ha (discAF_subset le_rfl (extAF_mono hp.width hx) hy)
    (cost_discAF t le_rfl hy)
  exact ((clock_price t z hy).smul v).mono (by push_cast; linarith)

lemma far_disc (hx : 0 < srad x) (m : ¬ Muted x) : discAF 0 x ⊆ extAF w :=
  fun _ hy => Or.inl (le_trans (by norm_num) (sounds hx m hy).le)

lemma mute_local {A : SS.Ten → SS.Ten} (h : EE.Spot.LocalLinear A)
    (hf : Audible f) (hx : 0 < srad x) (m : Muted x) : A f x = 0 := by
  refine Eq.trans (h.congr (Cal.niceM_zoom.mpr ((hf.hol hx).atZ (discAF_mem _ _))) ?_) (h.zero x)
  rw [Cal.hood_zoom]
  exact mem_of_superset (discAF_mem _ _) (hf.local_zero hx m)

lemma drive_aud (hp : P.Good) (a : KV 2) : Audible (drive P a) where
  silent hx m := mute_local (EE.Spot.linEinstein_linear 0 P.g) (transom_aud hp a) hx m
  loud hx m := A_hol (okay hp) (far_disc hx m) (af_wide hx _)
    (hp.far _ (farSix hx m)) ((transom_aud hp a).hol hx)

lemma drive_ok (hp : P.Good) (a : KV 2) : SS.TenOK P.width (drive P a) :=
  (okay hp).facts.A_ok (transom_pipe hp a).tenOK

lemma drive_price₀ (hp : P.Good) (ha : Price q a) (hx : x ∈ extAF P.width)
    (t : ExactPrice (-s) (srad x)) (z : x 0 = 0) :
    Price (q+3*s) (drive P a x) := by
  have v := ((okay hp).facts.jetA hx t ((slow_reg hp a).holAt hx)
    (slow_jet hp ha hx t z)).1
  rw [A_slow hp a hx, show q+s+2*s = q+3*s by ring] at v
  simpa using v.neg

lemma shifted (hx : x ∈ extAF w) (z : K) : shiftT z x ∈ extAF w := by
  simpa [extAF,srad_shiftT] using hx

lemma drive_rate (hp : P.Good) (ha : Price q a) : Rate (-3) q (drive P a) := by
  refine (drive_aud hp a).rate (w := P.width) fun x hx _ t => ?_
  rw [← (drive_ok hp a).sta x hx (-(x 0))]
  simpa using drive_price₀ hp ha (shifted hx (-(x 0))) (by rwa [srad_shiftT])
    (by simp [shiftT_eq_add_smul, dt_eq])

lemma drive_lever (hp : P.Good) : Lever P.width (-3) (drive P) where
  audible := drive_aud hp
  ok := drive_ok hp
  neck a := ⟨1-2,by decide,((ops (okay hp) (tune hp.width)).A_ear
    (transom_pipe hp a).toEar).1.neck⟩
  price := drive_rate hp
  turn z a := by
    intro x hx
    have t := transom_pipe hp a
    rw [drive, ← (okay hp).linear.turn_A t.reg t.symm z hx]
    exact (okay hp).linear.A.congr ((transom_lever hp).turn z a) hx
  linear x hx := by
    have t := (okay hp).linear.A
    constructor
    · intro a b
      have e : transom P (a+b) = transom P a + transom P b :=
        funext fun y => (transom_linear P y).map_add a b
      rw [drive, e]
      exact t.add (transom_pipe hp a).reg (transom_pipe hp b).reg hx
    · intro c a
      have e : transom P (c • a) = c • transom P a :=
        funext fun y => (transom_linear P y).map_smul c a
      rw [drive, e]
      exact t.smul (transom_pipe hp a).reg c hx

lemma parity_mem (hx : x ∈ extAF w) : parity x ∈ extAF w := by
  simpa [extAF,srad_parity] using hx

lemma rot_mem (hx : x ∈ extAF w) (z : K) : rot z x ∈ extAF w := by
  simpa [extAF,srad_rot] using hx

variable {p : ℝ} {T : K} {k : ℤ} {g : SS.Ten}

lemma pipe_congr (t : Tuned w p T) (h : Pipe w p T k f) (e : Set.EqOn f g (extAF w)) :
    Pipe w p T k g :=
  ⟨h.congr t e,fun x hx => e hx ▸ h.symm x hx,fun x hx => by
    rw [EvenAt, ← e hx, ← e (parity_mem hx)]
    exact h.even x hx⟩

lemma pipe_neg (h : Pipe w p T k f) : Pipe w p T k (-f) :=
  ⟨h.neg,fun x hx => (h.symm x hx).neg,fun x hx => by
    simpa [EvenAt] using h.even x hx⟩

lemma tilt_eq (hp : P.Good) (a : KV 2) (hx : x ∈ extAF P.width) :
    tilt P a x = -(rise P (drive P a) x) := by
  rw [tilt, chop_eq (okay hp) hx]
  exact (congrArg ((warp P).atX x) (A_slow hp a hx)).trans (map_neg _ _)

lemma tilt_pipe (hp : P.Good) (a : KV 2) : Pipe P.width 0 1 (-3) (tilt P a) :=
  let t := tune hp.width
  pipe_congr t (pipe_neg ((warp_bal (okay hp)).pipe t
    (restrict_pipe ((drive_lever hp).pipe a) t))) (fun _ hx => (tilt_eq hp a hx).symm)

lemma tilt_aud (hp : P.Good) (a : KV 2) : Audible (tilt P a) where
  silent hx m := mute_local (EE.Spot.linDensity_linear 0 _ P.g) (slow_aud hp a) hx m
  loud hx m := chop_hol (okay hp) (far_disc hx m) (af_wide hx _)
    (hp.far _ (farSix hx m)) ((slow_aud hp a).hol hx)

lemma tilt_lever (hp : P.Good) : Lever P.width (-3) (tilt P) where
  audible := tilt_aud hp
  ok a := (tilt_pipe hp a).tenOK
  neck a := ⟨_,le_rfl,(tilt_pipe hp a).neck⟩
  price {a} _ ha := (tilt_aud hp a).rate (w := P.width) fun _ hx _ r => by
    rw [tilt_eq hp a hx]
    exact ((warp_bal (okay hp)).price hx (drive_rate hp ha (extAF_mono hp.width hx) r)).neg
  turn z a := by
    intro x hx
    rw [SS.turnTen, tilt_eq hp _ hx, tilt_eq hp a (rot_mem hx z), mul_neg, neg_mul]
    rw [neg_inj]
    exact ((warp_bal (okay hp)).turn hx _ z).trans
      (congrArg ((warp P).atX x) ((drive_lever hp).turn z a hx))
  linear x hx := by
    simp only [tilt_eq hp _ hx]
    exact LinearMap.isLinear (-(((warp P).atX x).comp ((drive_lever hp).linear x hx).mk'))

lemma tilt_div (hp : P.Good) (a : KV 2) (hx : x ∈ extAF P.width) :
    EE.Spot.divDen P.g (tilt P a) x = 0 :=
  div_chop (okay hp) hx (symmAt (okay hp) hx (slow_reg hp a)
    (fun y hy => (((sway_lever hp).ok a).symm y hy).smul (y 0)))

/-! ### Leading torque calculation

At time zero we need only the mixed derivatives of the slow
spin term. In the symmetrized gradient of a radial multiplier
times an infinitesimal rotation, only derivatives on the multiplier
contribute.
-/

def whisper (Y : X4 → KV 3) (x : X4) : T4 :=
  x 0 • duo (inc (Y x))

abbrev whisperRic (Y : X4 → KV 3) (x : X4) :=
  hessianRic (EE.Spot.ddm (whisper Y) x)

lemma clock_mix {h : X4 → K} (t : Cal.nice h x) (z : x 0 = 0) (j : Fin 3) :
    Cal.D 0 (Cal.D j.succ (fun y => y 0 * h y)) x = Cal.D j.succ h x := by
  have e : Cal.D j.succ (fun y => y 0 * h y) =ᶠ[Cal.hood x] fun y => y 0 * Cal.D j.succ h y :=
    t.eventually.mono fun _ g => by simp [Cal.D_mul (Cal.nice_proj 0) g, Cal.D_proj]
  rw [Cal.D_congr (((Cal.nice_proj 0).mul t).diff _) e, Cal.D_mul (Cal.nice_proj 0) (t.diff _)]
  simp [Cal.D_proj,z]

lemma whisperRic_sp {Y : X4 → KV 3} (t : HolAt Y x) (z : x 0 = 0) (i j : Fin 3) :
    2 * whisperRic Y x i.succ j.succ =
      -(Cal.D j.succ (fun y => Y y i) x + Cal.D i.succ (fun y => Y y j) x) := by
  have c := Cal.niceV_zoom.mpr t
  rw [whisperRic,hessianRic_apply,Fin.sum_univ_succ]
  have e (i : I4) : Cal.D i (fun _ : X4 => (0:K)) = fun _ => 0 := funext fun _ => Cal.D_const _ _
  simp [EE.Spot.ddm_apply, whisper, duo_eq, dt_eq, inc, e, Matrix.vecMulVec_apply,
    clock_mix (c _) z, sgn_zero]

def curve (b : KV 3) : X4 →ₗ[K] KV 3 :=
  (crossProduct b).comp (⟨⟨ksp,ksp_add⟩,ksp_smul⟩ : X4 →ₗ[K] KV 3)

lemma curve_D (b : KV 3) (x : X4) (i j : Fin 3) :
    Cal.D j.succ (fun y => curve b y i) x = (b ⨯₃ Pi.single j 1) i := by
  have e : ksp (Pi.single j.succ 1 : X4) = Pi.single j 1 := by ext; simp [ksp_apply,Pi.single_apply]
  rw [Cal.D_zoom, ← e]
  exact ((HasDifZ.id.linear (curve b)).apply i).difZ

def curl (P : Pilot) (b : KV 3) (x : X4) :=
  (-2 * P.spin * (srad x)⁻¹ ^ 3) • curve b x

lemma curl_hol (hx : 0 < srad x) (P : Pilot) (b : KV 3) :
    Hol (curl P b) (discAF 0 x) := by
  obtain ⟨_,r⟩ := Reed.rate hx.ne'
  have h : Hol srad (discAF 0 x) := by rw [disc0 r]; exact hol_srad r.low
  exact ((Hol.const _).mul ((h.inv (fun _ hy => cost_discAF r le_rfl hy)).pow _)).smul
    (Hol.id.linear (curve b))

variable {b : KV 3}

lemma curl_D (hx : 0 < srad x) (P : Pilot) (b : KV 3) (i j : Fin 3) :
    Cal.D j.succ (fun y => curl P b y i) x =
      (6 * P.spin * (srad x)⁻¹ ^ 4 * dr x j.succ) * curve b x i +
      (-2 * P.spin * (srad x)⁻¹ ^ 3) * (b ⨯₃ Pi.single j 1) i := by
  obtain ⟨_,p⟩ := Reed.rate hx.ne'
  have r := Cal.nice_zoom.mpr ((hol_srad p.low).at_disc mem_disc_self)
  have u := r.inv hx.ne'
  have v : Cal.nice (fun y => curve b y i) x :=
    Cal.nice_zoom.mpr ((HolAt.id.linear (curve b)).apply i)
  simp only [curl, Pi.smul_apply, smul_eq_mul]
  rw [Cal.D_mul ((Cal.nice_const _).mul (u.pow _)) v, Cal.D_const_mul _ (u.pow _),
    Cal.D_pow u, Cal.D_inv r hx.ne', D_srad hx, curve_D]
  rw [div_eq_mul_inv, ← inv_pow]
  ring

lemma skew_curve (b u v : KV 3) : (b ⨯₃ v) ⬝ᵥ u = - ((b ⨯₃ u) ⬝ᵥ v) := by
  simp only [← cross_eq, kcross3_dot]
  rw [kcross3_swap, dotProduct_neg]

abbrev head (P : Pilot) (b : KV 3) := whisper (curl P b)

lemma curl_ric (hx : 0 < srad x) (P : Pilot) (b : KV 3) (z : x 0 = 0) (i j : Fin 3) :
    ((2:K) • whisperRic (curl P b) x) i.succ j.succ =
      ((-6 * P.spin * (srad x)⁻¹ ^ 4) • EE.sym (dr x) (inc (curve b x))) i.succ j.succ := by
  have h : (b ⨯₃ Pi.single j 1) i = -(b ⨯₃ Pi.single i 1) j := by
    simpa using skew_curve b (Pi.single i 1) (Pi.single j 1)
  simp only [Matrix.smul_apply, smul_eq_mul, EE.sym, Matrix.of_apply]
  rw [whisperRic_sp ((curl_hol hx P b).atZ (discAF_mem _ _)) z, curl_D hx, curl_D hx, h]
  simp [inc]
  ring

lemma spatial {u v : X4} (a : u 0 = 0) (b : v 0 = 0) {M N : T4}
    (h : ∀ i j : Fin 3, M i.succ j.succ = N i.succ j.succ) :
    u ⬝ᵥ (M *ᵥ v) = u ⬝ᵥ (N *ᵥ v) := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ (n := 3), a, b, zero_mul, mul_zero, h]

lemma eta_inc (u : KV 3) : keta 4 *ᵥ inc u = inc u := by
  change keta (3+1) *ᵥ ktx 0 u = _
  rw [keta_mulVec_ktx,neg_zero]
  rfl

lemma inc_dot (u v : KV 3) : inc u ⬝ᵥ inc v = u ⬝ᵥ v := by simp [inc,ktx_dotProduct]

lemma tangent_curve (u : KV 3) (x : X4) :
    dr x ⬝ᵥ inc (curve u x) = 0 := by
  change inc ((srad x)⁻¹ • ksp x) ⬝ᵥ inc (u ⨯₃ ksp x) = 0
  rw [inc_dot, smul_dotProduct, ← cross_eq, dot_kcross3_right, smul_zero]

lemma sym_apply (u v z : X4) (h : u ⬝ᵥ z = 0) :
    EE.sym u v *ᵥ z = (v ⬝ᵥ z) • u := by
  change (Matrix.vecMulVec _ _ + Matrix.vecMulVec _ _) *ᵥ z = _
  rw [Matrix.add_mulVec, Matrix.vecMulVec_mulVec, Matrix.vecMulVec_mulVec, h]
  ext
  simp [mul_comm]

lemma curl_pair (hx : 0 < srad x) (P : Pilot) (b u : KV 3) (z : x 0 = 0) :
    2 * (dr x ⬝ᵥ (SS.AFlat (head P b) x *ᵥ inc (curve u x))) =
      -6 * P.spin * (srad x)⁻¹ ^ 4 * (curve b x ⬝ᵥ curve u x) := by
  rw [aFlat_eq,hessianA_eq,EE.rev,Matrix.sub_mulVec,Matrix.smul_mulVec,eta_inc,dotProduct_sub,
    dotProduct_smul,tangent_curve,smul_zero,sub_zero]
  change (2:K) • (dr x ⬝ᵥ (whisperRic (curl P b) x *ᵥ inc (curve u x))) = _
  rw [← dotProduct_smul, ← Matrix.smul_mulVec, spatial (by rfl) (by rfl) (curl_ric hx P b z),
    Matrix.smul_mulVec, dotProduct_smul, sym_apply _ _ _ (tangent_curve _ _), dotProduct_smul,
    dr_dot_self hx, inc_dot, smul_eq_mul, smul_eq_mul, mul_one]

lemma head_pair {r : K} (hr : 0 < r) (P : Pilot) (b u : KV 3) (n : KS2) :
    let x := SS.ring r n
    r^2 * -(2 * (dr x ⬝ᵥ (SS.AFlat (head P b) x *ᵥ inc (curve u x)))) =
      6 * P.spin * (cross3 b n.val ⬝ᵥ cross3 u n.val) := by
  intro x
  have e : srad x = r := Reed.emit_rad n hr
  have v (a) : curve a x = r • cross3 a n.val := by
    change a ⨯₃ ksp (ktx 0 (r • n.val)) = _
    rw [ksp_ktx,map_smul,cross_eq]
  rw [curl_pair (by rwa [e]) P b u rfl, e, v, v, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul]
  field_simp

/-! ### Gain over the leading term -/

lemma head_eq (P : Pilot) (b : KV 3) (x : X4) :
    head P b x = x 0 • plume P x b := by
  rw [head,whisper,curl,map_smul,map_smul,plume_eq]
  rfl

lemma head_hol (hx : 0 < srad x) (P : Pilot) (b : KV 3) :
    Hol (head P b) (discAF 0 x) :=
  (Hol.id.apply 0).smul ((curl_hol hx P b).linear (duo.comp inc))

lemma flat_price (hp : P.Good) (hx : x ∈ extAF P.width) (t : ExactPrice (-s) (srad x))
    (hs : 0 ≤ s) (h : HolAt f x) (j : AFJet 2 s q f x) :
    Price (q+2*s) (SS.AFlat f x) := by
  obtain ⟨u,v⟩ := (okay hp).facts.jetA hx t h j
  simpa using u.sub (v.mono (by linarith))

lemma head_price (hp : P.Good) (ha : Price q a) (hx : x ∈ extAF P.width)
    (t : ExactPrice (-s) (srad x)) (hs : 0 < s) (z : x 0 = 0) :
    Price (q+4*s) (drive P a x + SS.AFlat (head P (liftPole a)) x) := by
  have f := ((slow_aud hp a).hol (srad_pos hp.width hx))
  have g := head_hol (srad_pos hp.width hx) P (liftPole a)
  have u := f.atZ (discAF_mem _ _)
  have v := g.atZ (discAF_mem _ _)
  have wa := ((okay hp).facts.jetA hx t u (slow_jet hp ha hx t z)).2
  rw [A_slow hp a hx, show q+s+3*s=q+4*s by ring] at wa
  have j : AFJet 2 s (q+2*s) (fun y => slow P a y - head P (liftPole a) y) x := by
    apply jet_disc (by rw [← disc0 t]; exact f.sub g)
    rw [← disc0 t]
    intro y hy
    rw [head_eq,slow,← smul_sub]
    exact ((clock_price t z hy).smul (sway_tail hp (cost_discAF t le_rfl hy) hs ha)).mono
      (by linarith)
  have wb := flat_price hp hx t hs.le (u.sub v) j
  have l : EE.Spot.LocalLinear SS.AFlat := EE.Spot.linEinstein_linear _ _
  rw [l.sub (Cal.niceM_zoom.mpr u) (Cal.niceM_zoom.mpr v), show q+2*s+2*s=q+4*s by ring] at wb
  simpa [add_comm] using (wa.add wb).neg

def normal (P : Pilot) (x : X4) : X4 := μ P x • ((P.g x)⁻¹ *ᵥ dr x)

lemma rise_dot (hp : P.Good) (hx : x ∈ extAF P.width) (f : SS.Ten) (u : X4) :
    dr x ⬝ᵥ (rise P f x *ᵥ (P.g x *ᵥ u)) = 2 * (normal P x ⬝ᵥ (f x *ᵥ u)) := by
  have m := ((okay hp).facts.metric hx).isMetric
  rw [rise_eq, Matrix.smul_mulVec, dotProduct_smul, EE.raise,Matrix.mulVec_mulVec,
    mul_assoc,m.inv_mul,mul_one,← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose,m.inv_isSymm.eq, normal,smul_dotProduct,
    smul_eq_mul,smul_eq_mul,mul_assoc]

lemma normal_price (hp : P.Good) (hx : x ∈ extAF P.width) (t : ExactPrice (-s) (srad x)) :
    Price s (normal P x - dr x) := by
  have i : Price s ((P.g x)⁻¹ *ᵥ dr x - dr x) := by
    have e : keta 4 *ᵥ dr x = dr x := eta_inc _
    simpa [Matrix.sub_mulVec,e] using ((okay hp).facts.inv_flat.val hx t).mulVec (price_dr x)
  have d : Price s (μ P x - 1) := by simpa [μ] using (okay hp).facts.vol_flat.val hx t
  have a := (μ_exact (okay hp) hx).price.smul i
  have b := d.smul (price_dr x)
  rw [zero_add,smul_sub] at a
  rw [add_zero,sub_smul,one_smul] at b
  simpa [normal] using a.add b

variable {u : ℝ} {v : X4}

lemma curve_price (hv : Price u v) (t : ExactPrice (-s) (srad x)) :
    Price (u-s) (inc (curve (ksp v) x)) := by
  change Price (u-s) (ktx 0 (ksp v ⨯₃ ksp x))
  rw [price_ktx, ← cross_eq]
  exact ⟨Price.zero,hv.ksp.kcross3 (price_srad_iff.mp t.price)⟩

lemma kill_price (hv : Price u v) (t : ExactPrice (-s) (srad x)) (hs : 0 ≤ s) :
    Price (u-s) (SS.kill v x) :=
  price_ktx.mpr ⟨(hv.apply 0).mono (by linarith), hv.ksp.kcross3 (price_srad_iff.mp t.price)⟩

lemma time_price (hv : Price u v) (x : X4) :
    Price u (SS.kill v x - inc (curve (ksp v) x)) := by
  rw [SS.kill,cross_eq]
  change Price u (ktx _ _ - ktx 0 (ksp v ⨯₃ ksp x))
  rw [← ktx_sub, price_ktx, sub_self, sub_zero]
  exact ⟨hv.apply 0,Price.zero⟩

lemma charge_price (hp : P.Good) (ha : Price q a) (hv : Price u v) (hx : x ∈ extAF P.width)
    (t : ExactPrice (-s) (srad x)) (hs : 0 < s) (z : x 0 = 0) :
    Price (q+u+3*s)
      (dr x ⬝ᵥ (rise P (drive P a) x *ᵥ (P.g x *ᵥ SS.kill v x)) -
        -(2 * (dr x ⬝ᵥ (SS.AFlat (head P (liftPole a)) x *ᵥ inc (curve (ksp v) x))))) := by
  rw [rise_dot hp hx, sub_neg_eq_add, ← mul_add, ← zero_add (q+u+3*s)]
  apply (Price.ofNat 2).mul
  have d := drive_price₀ hp ha hx t z
  have c := (normal_price hp hx t).kdot (d.mulVec (kill_price hv t hs.le))
  have e := (price_dr x).kdot (d.mulVec (time_price hv x))
  have g := (price_dr x).kdot ((head_price hp ha hx t hs z).mulVec (curve_price hv t))
  rw [sub_dotProduct] at c
  rw [Matrix.mulVec_sub,dotProduct_sub] at e
  rw [Matrix.add_mulVec,dotProduct_add] at g
  simpa [← add_assoc] using ((c.mono (show q+u+3*s ≤ _ by linarith)).add
    (e.mono (by linarith))).add (g.mono (by linarith))

def traceAt (g f : SS.Ten) (X : SS.Vec) (r : K) (n : KS2) :=
  let x := SS.ring r n
  r^2 * (dr x ⬝ᵥ (f x *ᵥ (g x *ᵥ X x)))

def expected (P : Pilot) (a : KV 2) (v : X4) (n : KS2) :=
  6 * P.spin * (cross3 (liftPole a) n.val ⬝ᵥ cross3 (ksp v) n.val)

lemma trace_price {r : K} (hp : P.Good) (ha : Price q a) (hv : Price u v) (hr : 0 < r)
    (t : ExactPrice (-s) r) (hs : 0 < s) (n : KS2) :
    Price (q+u+s)
      (traceAt P.g (rise P (drive P a)) (SS.Y v) r n - expected P a v n) := by
  have j : ExactPrice (-s) (srad (SS.ring r n)) := by
    rwa [show srad (SS.ring r n) = r from Reed.emit_rad n hr]
  have hx : SS.ring r n ∈ extAF P.width :=
    Or.inl (le_trans (by norm_num) (huge j hs).le)
  simp only [traceAt, expected, SS.Y, cut_one (huge j hs).le, one_smul]
  rw [← head_pair hr, ← mul_sub]
  exact ((t.price.pow 2).mul (charge_price hp ha hv hx j hs rfl)).mono (by push_cast; linarith)

end

/-! ### Reading the coefficient by integration -/

variable [KAreaSym]

def moment (i j : Fin 3) := ∫ᶻ n : KS2, n.val i * n.val j ∂kArea2

lemma sign_perm (σ : Equiv.Perm (Fin 3)) (d : KV 3) (h : ∀ i, d i * d i = 1)
    (i j : Fin 3) :
    d i * d j * moment (σ i) (σ j) = moment i j := by
  let v (n : KS2) : KV 3 := fun a => d a * n.val (σ a)
  have e (n) : v n ⬝ᵥ v n = 1 := by
    simp only [dotProduct,v,mul_mul_mul_comm (d _) _ (d _),h,one_mul]
    exact (Equiv.sum_comp σ (fun i => n.val i * n.val i)).trans n.property
  have l : Lifts (fun n : KS2 => n.val i * n.val j) :=
    (LiftsOn.id.ksph_val.apply i).mul (LiftsOn.id.ksph_val.apply j)
  rw [moment,moment, ← integralZ_const_mul]
  refine Eq.trans ?_ (kArea_comp_matrix (n := 2)
    (Matrix.of fun a b => if σ a = b then d a else 0) (fun n => ⟨v n,e n⟩) l ?_)
  · exact congrArg (integralZ kArea2) (funext fun n => mul_mul_mul_comm _ _ _ _)
  · intro n
    ext a
    simp [Matrix.mulVec,dotProduct,v]

lemma moment_diag (i : Fin 3) : moment i i = kArea2.mass / 3 := by
  have e (j : Fin 3) : moment j j = moment i i := by
    simpa using sign_perm (Equiv.swap i j) (fun _ => 1) (fun _ => mul_one _) i i
  have z : ∑ j, moment j j = kArea2.mass := by
    simp only [moment, ← integralZ_sum]
    simpa [integralZ_const,dotProduct] using congrArg (integralZ kArea2) (funext fun n : KS2 => n.property)
  rw [Finset.sum_congr rfl (fun j _ => e j)] at z
  simp at z
  rw [← z]
  ring

lemma moment_val (i j : Fin 3) :
    moment i j = if j = i then kArea2.mass / 3 else 0 := by
  split
  · subst j; exact moment_diag i
  · rename_i h
    have e := sign_perm (Equiv.refl _) (fun a => if a = i then -1 else 1)
      (fun _ => by split <;> norm_num) i j
    simp [h] at e
    linear_combination -e/2

lemma moment_dot (u v : KV 3) :
    (∫ᶻ n : KS2, (u ⬝ᵥ n.val) * (v ⬝ᵥ n.val) ∂kArea2) = u ⬝ᵥ v * (kArea2.mass / 3) := by
  have m (i j) : (∫ᶻ n : KS2, u i * n.val i * (v j * n.val j) ∂kArea2) =
      u i * v j * moment i j := by
    simp only [mul_mul_mul_comm (u i) _ (v j), integralZ_const_mul, moment]
  simp [dotProduct,Finset.sum_mul,Finset.mul_sum,integralZ_sum,m,moment_val]

lemma cross_dot (u v : KV 3) (n : KS2) :
    cross3 u n.val ⬝ᵥ cross3 v n.val =
      u ⬝ᵥ v - (u ⬝ᵥ n.val) * (v ⬝ᵥ n.val) := by
  rw [kcross3_dot, kcross3_cross3, n.property, one_smul, dotProduct_sub,
    dotProduct_smul, dotProduct_comm _ v, smul_eq_mul, dotProduct_comm n.val v]
  ring

lemma expected_lifts (P : Pilot) (a : KV 2) (v : X4) : Lifts (expected P a v) := by
  have t (u : KV 3) : Lifts (fun n : KS2 => u ⬝ᵥ n.val) :=
    LiftsOn.sum (fun i _ => (LiftsOn.const _).mul (LiftsOn.id.ksph_val.apply i))
  unfold expected
  simp only [cross_dot]
  exact (LiftsOn.const _).mul ((LiftsOn.const _).sub ((t _).mul (t _)))

lemma coefficient [KAreaRender] (P : Pilot) (a : KV 2) (v : X4) :
    integralZ kArea2 (expected P a v) =
      16 * K.pi * P.spin * (a 0 * v 2 - a 1 * v 1) := by
  have d : liftPole a ⬝ᵥ ksp v = a 0 * v 2 - a 1 * v 1 := by
    have h : arm a 0 = a 0 := rfl
    have k : arm a 1 = a 1 := rfl
    simp [h,k,liftPole,pole,← cross_eq,cross3,dotProduct,Fin.sum_univ_three,ksp_apply]
    ring
  unfold expected
  simp only [cross_dot, integralZ_const_mul, integralZ_sub, integralZ_const, moment_dot, d,
    kArea2_mass, smul_eq_mul]
  ring

end

/-! ## Integration by parts and torque -/

section

variable [Zoom] {P : Pilot} {w : ℝ} {R r : K} {x : X4}
    {F : SS.Ten} {J X : SS.Vec}

/-- Exterior spatial integral up to R. -/
def shell (c : X4 → K) (R : K) :=
  ∫ᶻ r in 3..R, r^2 * (∫ᶻ n, c (SS.ring r n) ∂kArea2)

lemma shell_add (c d : X4 → K) (R : K) :
    shell (c+d) R = shell c R + shell d R := by
  simp [shell,integralZ_add,mul_add]

lemma shell_zero (R : K) : shell 0 R = 0 := by
  have h := shell_add 0 0 R
  rw [add_zero] at h
  exact (add_left_cancel (h.symm.trans (add_zero _).symm))

lemma pos3 (hr : 3 ≤ r) : 0 < r := lt_of_lt_of_le (by norm_num) hr

def edge (J : SS.Vec) (r : K) := r^2 *
  (∫ᶻ n, dr (SS.ring r n) ⬝ᵥ J (SS.ring r n) ∂kArea2)

lemma box3 (hR : 3 ≤ R) {r} (hr : r ∈ (boxZ 3 R).set) : 3 ≤ r := by
  rw [boxZ_set_k, Set.uIcc_of_le hR] at hr
  exact hr.1

def πsp : X4 →ₗ[K] KV 3 := ⟨⟨ksp,ksp_add⟩,ksp_smul⟩
def spat (J : SS.Vec) (y : KV 3) := πsp (J (inc y))

variable [AxK.Theory] [AFTheory] [ArcTheory]

lemma ring_rad (hr : 0 < r) (n : KS2) : srad (SS.ring r n) = r := Reed.emit_rad n hr

lemma ring_mem (hr : 3 ≤ r) (n : KS2) : SS.ring r n ∈ extAF w :=
  Or.inl (by rwa [ring_rad (pos3 hr)])

lemma shell_congr (hR : 3 ≤ R) {c d : X4 → K} (e : Set.EqOn c d (extAF w)) :
    shell c R = shell d R :=
  integralZ_congr' fun _ hr => congrArg (fun t : K => _ * t)
    (integralZ_congr' fun n _ => e (ring_mem (box3 hR hr) n))

lemma edge_eq (hr : 0 < r) (J : SS.Vec) :
    edge J r = r^2 * (∫ᶻ n : KS2, n.val ⬝ᵥ spat J (r • n.val) ∂kArea2) := by
  refine congrArg (r^2 * ·) (integralZ_congr' fun n _ => ?_)
  have d : dr (SS.ring r n) = ktx 0 n.val := by
    rw [dr,ring_rad hr,SS.ring,ksp_ktx,inv_smul_smul₀ hr.ne']
  rw [d, ← ktx_ksp (J _),ktx_dotProduct,zero_mul,zero_add]
  rfl

lemma spat_smooth (hw : 0 ≤ w) (h : RegAF w J) (R : K) :
    SmoothZ (spat J) (krad ⁻¹' Set.Icc (3:K) R) := by
  let U : Set (KV 3) := krad ⁻¹' Set.Icc (3:K) R
  have m (y) (hy : y ∈ U) : inc y ∈ extAF w := by
    have e : srad (inc y) = krad y := by rw [inc]; simp [srad,krad_def]
    exact Or.inl (e.symm ▸ hy.1)
  have b (y) (hy : y ∈ U) : Set.MapsTo inc (kBall w y) (discAF w (inc y)) := by
    obtain ⟨s,a,q⟩ := exists_cost hw (m y hy)
    rw [discAF_eq q]
    intro z hz
    change High _ (inc z - inc y)
    rw [← map_sub]
    exact (High.ktx High.zero (show High _ _ from hz)).mono (by linarith)
  refine ⟨w, ⟨(h.lifts.comp (LiftsOn.id.linear inc) ?_).linear πsp,
      fun y hy => ((h.hol _ (m y hy)).comp (Hol.id.linear inc) (b y hy)).linear πsp⟩⟩
  rintro z ⟨y,hy,hz⟩
  exact discAF_subset hw (m y hy) (b y hy hz)

variable [Cal.ZoomTheory]

lemma spat_div {y : KV 3} (h : HolAt J (inc y)) (t : StationaryAt J (inc y)) :
    EE.Spot.div J (inc y) = ∑ i, difZ (spat J) y (Pi.single i 1) i := by
  have v : difZ J (inc y) (Pi.single 0 1) = 0 := by
    refine Eq.trans (difZ_congr_line ?_) (difZ_const (J (inc y)) (inc y) (Pi.single 0 1))
    exact Eventually.of_forall (fun s => by simpa [shiftT_eq_add_smul,dt_eq] using t s)
  change (∑ i, Cal.D i (fun x => J x i) (inc y)) = _
  simp only [← (Cal.niceV_zoom.mpr h).difZ_D]
  rw [Fin.sum_univ_succ,v,Pi.zero_apply,zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  have a : HolAt (fun u => inc u) y := HolAt.id.linear inc
  have e : inc (Pi.single i 1) = Pi.single i.succ 1 := by
    change ktx 0 _ = _
    ext j
    cases j using Fin.cases <;> simp [Pi.single_apply]
  unfold spat
  rw [(h.comp a).difZ_linear,h.difZ_comp a,(HasDifZ.id.linear inc).difZ,e]
  rfl

variable [KAnnulus]

lemma shell_div (hw : 0 ≤ w) (h : RegAF w J) (t : ∀ x ∈ extAF w, StationaryAt J x)
    (hR : 3 ≤ R) :
    shell (EE.Spot.div J) R = edge J R - edge J 3 := by
  rw [edge_eq (pos3 hR), edge_eq (by norm_num)]
  refine Eq.trans ?_ (kAnnulus_div (n := 2) (spat_smooth hw h R) (by norm_num) hR)
  refine integralZ_congr' (fun r hr => congrArg (r^2 * ·) (integralZ_congr' (fun n _ => ?_)))
  have m := ring_mem (w := w) (box3 hR hr) n
  exact spat_div (h.holAt m) (t _ m)

/-- Local gauge pairing. -/
def pay (P : Pilot) (F : SS.Ten) (X : SS.Vec) (x : X4) :=
  EE.pair (F x) (SS.L P X x) / 2

def debt (P : Pilot) (F : SS.Ten) (X : SS.Vec) (x : X4) :=
  EE.Spot.divDen P.g F x ⬝ᵥ (P.g x *ᵥ X x)

def current (P : Pilot) (F : SS.Ten) (X : SS.Vec) (x : X4) :=
  F x *ᵥ (P.g x *ᵥ X x)

lemma reg_vec (h : RegAF w F) (t : RegAF w X) :
    RegAF w (fun x => F x *ᵥ X x) :=
  ⟨h.lifts.mulVec t.lifts,fun x hx => (h.hol x hx).bilinear (t.hol x hx)
    Matrix.toLin'.toLinearMap⟩

variable [EarTheory] [SS.ToolsTheory] [SS.EarOpsTheory] [EE.Theory] [ElemTheory]
  [KmanTheory] [Neck.TateTheory] [Neck.ExpansionTheory] [Neck.FamilyTheory]

lemma charge_eq (P : Pilot) (F : SS.Ten) (X : SS.Vec) (x : X4) :
    SS.charge P F (SS.L P X) x = pay P (rise P F) X x := by
  rw [SS.charge,pay,rise_eq,EE.smul_pair]
  unfold μ
  ring

lemma current_reg (hp : SS.Okay P w) (h : RegAF w F) (t : RegAF w X) :
    RegAF w (current P F X) :=
  reg_vec h (reg_vec hp.facts.reg t)

lemma flux_edge (P : Pilot) (F : SS.Ten) (X : SS.Vec) (r : K) :
    flux P.g F X r = edge (current P F X) r := by
  unfold flux edge current
  rfl

lemma balance (hp : SS.Okay P w) (h : SS.TenOK w F) (t : RegAF w X)
    (sta : ∀ x ∈ extAF w, StationaryAt X x) (hR : 3 ≤ R) :
    shell (pay P F X) R + shell (debt P F X) R = flux P.g F X R - flux P.g F X 3 := by
  rw [← shell_add, flux_edge, flux_edge]
  refine Eq.trans (shell_congr (w := w) hR ?_)
    (shell_div hp.facts.width (current_reg hp h.toRegAF t) ?_ hR)
  · intro x hx
    rw [Pi.add_apply,pay,SS.L,(hp.facts.metric hx).pair_lieCov
      (symmAt hp hx h.toRegAF h.symm) (Cal.niceV_zoom.mpr (t.holAt hx))]
    unfold debt current
    ring
  · intro x hx z
    simp only [current]
    rw [sta x hx,h.sta x hx,(hp.good.toric x (extAF_mono hp.width hx)).time]

lemma flux_trace (P : Pilot) (F : SS.Ten) (X : SS.Vec) (r : K) :
    flux P.g F X r = integralZ kArea2 (traceAt P.g F X r) :=
  (integralZ_const_mul _ _ _).symm

lemma trace_lifts (hp : SS.Okay P w) (h : RegAF w F) (t : RegAF w X) (hr : 3 ≤ r) :
    Lifts (traceAt P.g F X r) := by
  have l : Lifts (SS.ring r) := Reed.lifts_emit .id (.const _)
  have c := (current_reg hp h t).lifts.comp l (fun n _ => ring_mem hr n)
  have d := model_dr.lifts.comp l (fun n _ => Reed.emit_pos n (pos3 hr))
  exact (LiftsOn.const _).mul (LiftsOn.sum fun i _ => (d.apply i).mul (c.apply i))

lemma Y_base (P : Pilot) (F : SS.Ten) (v : X4) :
    flux P.g F (SS.Y v) 3 = 0 := by
  rw [flux_trace]
  have e : traceAt P.g F (SS.Y v) 3 = fun _ => 0 := by
    funext n
    have r := ring_rad (by norm_num : (0:K) < 3) n
    have m := muted (x := SS.ring 3 n) (by rw [r]; norm_num) (by rw [r]; norm_num)
    simp [traceAt,m.y]
  rw [e,integralZ_const,smul_zero]

variable [SS.LinearTheory] {a : KV 2} {v : X4}

abbrev load (P : Pilot) (a : KV 2) := chop P.g (transom P a)

lemma load_eq (hp : P.Good) (a : KV 2) :
    Set.EqOn (load P a) (rise P (drive P a)) (extAF P.width) :=
  fun _ hx => chop_eq (okay hp) hx _

lemma load_ok (hp : P.Good) (a : KV 2) : SS.TenOK P.width (load P a) :=
  let t := tune hp.width
  (pipe_congr t ((warp_bal (okay hp)).pipe t
    (restrict_pipe ((drive_lever hp).pipe a) t)) (load_eq hp a).symm).tenOK

lemma toll (hp : P.Good) (hR : 3 ≤ R) (a : KV 2) (v : X4) :
    SS.toll P (drive P a) v R = flux P.g (load P a) (SS.Y v) R := by
  have t := Y_ok hp.width v
  have e := balance (okay hp) (load_ok hp a) t.toRegAF t.sta hR
  rw [Y_base,sub_zero,← shell_add] at e
  rw [← e]
  change shell (SS.charge P (drive P a) (SS.L P (SS.Y v))) R = _
  refine shell_congr (w := P.width) hR ?_
  intro x hx
  have g := transom_pipe hp a
  have d : EE.Spot.divDen P.g (load P a) x = 0 :=
    div_chop (okay hp) hx (symmAt (okay hp) hx g.reg g.symm)
  rw [Pi.add_apply,debt,d,zero_dotProduct,add_zero,charge_eq,pay,pay,load_eq hp a hx]

lemma lofty_filter (u : ℝ) :
    ∀ᶠ R : K in atTop, 3 ≤ R ∧ ∃ s ≥ u, ExactPrice (-s) R := by
  filter_upwards [eventually_ge_atTop 3, eventually_ge_atTop |mon (-u)|] with R h g
  obtain ⟨s,v⟩ : ∃ s, ExactPrice (-s) R :=
    let ⟨s,q⟩ := exists_exact (pos3 h).ne'
    ⟨-s,by simpa using q⟩
  exact ⟨h,s,neg_le_neg_iff.mp (v.low_iff.mp
    ((ExactPrice.mon _).low.of_abs_le (g.trans (le_abs_self R)))),v⟩

variable [GenericAPI.BoundTheory] [KAreaSym] [KAreaRender]

lemma torque (hp : P.Good) (a : KV 2) (v : X4) :
    SS.mark P (drive P a) v = 16 * K.pi * P.spin * (a 0 * v 2 - a 1 * v 1) := by
  rw [← coefficient]
  suffices h : LimZ atTop (SS.toll P (drive P a) v) (integralZ kArea2 (expected P a v)) from
    h.uniq (Classical.epsilon_spec ⟨_,h⟩) |>.symm
  obtain ⟨q,hq⟩ := exists_price a
  obtain ⟨u,hu⟩ := exists_price v
  intro p
  obtain ⟨b,pb,k⟩ := exists_gt (max 0 (p-(q+u))) |>.imp (fun _ e => max_lt_iff.mp e)
  filter_upwards [lofty_filter b] with R ⟨h,s,g,t⟩
  rw [toll hp h,flux_trace,← integralZ_sub]
  refine Indicial.sphere_price ((trace_lifts (okay hp) (load_ok hp a).toRegAF
    (Y_ok hp.width v).toRegAF h).sub (expected_lifts P a v)) (fun n => ?_)
  rw [traceAt]
  simp only [load_eq hp a (ring_mem h n)]
  exact (trace_price hp hq hu (pos3 h) t (pb.trans_le g) n).mono (by linarith)

lemma gimbal (hp : P.Good) : Gimbal P where
  sway_thrust := (sway_lever hp).thrust
  transom_thrust := (transom_lever hp).thrust
  tilt_thrust := (tilt_lever hp).thrust
  A_thrust := (drive_lever hp).thrust
  tilt_eq a _ hx := (tilt_eq hp a hx).trans (congrArg Neg.neg (load_eq hp a hx).symm)
  div_tilt a _ hx := tilt_div hp a hx
  torque := torque hp
  base := bob_pipe hp
  near _ _ hx r := (muted (srad_pos le_rfl hx) r).rest P _
  zero := sigma_zero P
  turn z _ ha _ hx := sigma_turn hp hx ha z
  lifts := sigma_lifts hp
  hol ha _ hx := (sigma_hol hp hx).mono (Set.prod_mono (within ha) Set.Subset.rfl)
  deriv _ hx a := (sigma_deriv hp (srad_pos hp.width hx) a).difZ
  bound := sigma_bound hp
  tangent := sigma_tangent hp
  metric ha _ hx := sigma_metric hp ha hx
  vacuum ha _ hx := sigma_vacuum hp ha hx

end

theorem tiltTheory [AxK.Theory] [AFTheory] [ArcTheory] [Cal.ZoomTheory]
    [EarTheory] [SS.ToolsTheory] [SS.EarOpsTheory] [EE.Theory] [ElemTheory]
    [KmanTheory] [Neck.TateTheory] [Neck.ExpansionTheory] [Neck.FamilyTheory]
    [SS.LinearTheory] [GenericTheory] [KBridgeTheory] :
    TiltTheory where
  gimbal := gimbal
  pinion_zero := pinion_zero
  pinion_neg := pinion_neg
  pinion_orth := pinion_orth
  pinion_det := pinion_det
  pinion_price := pinion_price
  pinion_rot := pinion_rot
  pinion_hol ha := pinion_hol.mono (within ha)
  pinion_lifts := pinion_lifts
  srad_orientate := srad_orientate
  orientate_neg := orientate_neg
  orientate_rot := orientate_rot
  orientate_hol ha _ hx := (orientate_hol hx).mono (Set.prod_mono (within ha) Set.Subset.rfl)
  orientate_lifts := orientate_lifts
  restrict_pipe h _ _ _ t := restrict_pipe h t

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Screen.Tip.Rig.tiltTheory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Tip.Rig
