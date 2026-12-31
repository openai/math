module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Adia.Flow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# The two horizon strips: lanes

Geometry of the signed flights used in the strip gas (CLK S5).
Take both strips of half-width 2ε around their moving centers.
There are three lanes of injections: the transverse lane (`none`),
and two tail lanes indexed by the edge of injection. Within the wedge
of late exactness, these flights stay within the wedge.

Time `s` is observation time, `t` is injection time. On each lane we
bound momentum u at injection, and signed age t−s. The gas is
defined by transport on the disjoint images of these lanes (and
extended by zero). This also enables the label comparisons, even
for flights skimming the strip boundaries.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Adia.Strip

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped RealArith

open Set Filter
open scoped Topology ContDiff FastInstances

/-! ## Scalar inequalities -/

variable {f : ℝ → ℝ} {s t r w : ℝ}

-- If the derivative is positive and ≥ c once a threshold has been reached.

lemma grow (hst : s ≤ t) {c : ℝ} (hc : 0 ≤ c) (hf : Continuous f)
    (hd : ∀ x ∈ Icc s t, f s ≤ f x → ∃ d > c, HasDerivAt f d x) :
    f s + c*(t-s) ≤ f t := by
  have h : IsClosed {x | f s + c*(x-s) ≤ f x} := isClosed_le (by fun_prop) hf
  refine (h.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin (by simp) ?_
    (right_mem_Icc.mpr hst)
  rintro x ⟨(hx : f s + c*(x-s) ≤ f x), hx1,hx2⟩
  obtain ⟨_,hd1,hd2⟩ := hd x ⟨hx1,hx2.le⟩ (by rarith [hx,hc * hx1])
  filter_upwards [self_mem_nhdsWithin,
    (hd2.tendsto_slope.mono_left (nhdsGT_le_nhdsNE x)).eventually (lt_mem_nhds hd1)] with y hy hy'
  rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr hy)] at hy'
  rarith [hx, hy']

variable {b B A : ℝ}

lemma stable_upper (hb : b ∈ Ioc 0 1) (hA : 0 ≤ A) (hs : f s ≤ A) (hf : Continuous f)
    (hd : ∀ x ∈ uIcc s t, ∃ k ∈ Icc b 2, ∃ e, |e| ≤ A*b ∧ HasDerivAt f (k*f x + e) x) :
    f t ≤ A * Real.exp (3 * max (t-s) 0) := by
  rcases le_total t s with h|h
  · rw [max_eq_right (sub_nonpos.mpr h), mul_zero, Real.exp_zero,mul_one]
    by_contra! ht
    have hh := grow h (le_refl 0) hf fun x hx hx' => by
      obtain ⟨k,hk,e,he,hd'⟩ := hd x (by rwa [uIcc_of_ge h])
      refine ⟨_, ?_, hd'⟩
      rarith [hb.1 * (ht.trans_le hx'), hk.1 * (hA.trans_lt (ht.trans_le hx')), abs_le.mp he]
    rarith [hs,ht,hh]
  rw [max_eq_left (sub_nonneg.mpr h)]
  let g (x : ℝ) := f (-x)*Real.exp (3*(s+x))
  by_contra! ht
  have ht' : A < g (-t) := by
    dsimp [g]
    rwa [neg_neg, show 3*(s + -t) = -(3*(t-s)) by rarith, Real.exp_neg, ← div_eq_mul_inv,
      lt_div_iff₀ (Real.exp_pos _)]
  suffices g (-t) + 0*(-s - -t) ≤ g (-s) from
    (ht'.not_ge (by simpa [g] using this.trans (by simpa [g] using hs : g (-s) ≤ A)))
  apply grow (neg_le_neg h) le_rfl (by unfold g; fun_prop)
  intro x hx hx'
  obtain ⟨k,hk,e,he,hd'⟩ := hd (-x) (by rw [uIcc_of_le h]; constructor <;> rarith [hx.1,hx.2])
  have hx'': A < f (-x) := by
    refine lt_of_mul_lt_mul_right ?_ (Real.exp_nonneg (3*(s+x)))
    have he' := Real.exp_le_one_iff.mpr (by rarith [hx.1,hx.2] : 3*(s+x) ≤ 0)
    exact lt_of_le_of_lt (by rarith [hA * he']) (ht'.trans_le hx')
  refine ⟨(3*f (-x) - (k*f (-x)+e))*Real.exp (3*(s+x)), mul_pos ?_ (Real.exp_pos _), ?_⟩
  · rarith [hA * hb.2, hk.2 * (hA.trans_lt hx''), abs_le.mp he, hx'']
  · exact ((hd'.comp x (hasDerivAt_id' x).neg).mul
      (((hasDerivAt_id' x).const_add s).const_mul 3).exp).congr_deriv (by simp only [Function.comp_apply]; rarith)

/-- Contractive in negative time, with finite-time Gronwall forward. -/
lemma stable (hb : b ∈ Ioc 0 1) (hs : |f s| ≤ A) (hf : Continuous f)
    (hd : ∀ x ∈ uIcc s t, ∃ k ∈ Icc b 2, ∃ e, |e| ≤ A*b ∧ HasDerivAt f (k*f x + e) x) :
    |f t| ≤ A * Real.exp (3 * max (t-s) 0) := by
  have hA := (abs_nonneg _).trans hs
  refine abs_le'.mpr ⟨stable_upper hb hA (abs_le'.mp hs).1 hf hd,
    stable_upper (f:=fun x => -f x) hb hA (abs_le'.mp hs).2 hf.neg ?_⟩
  intro x hx
  obtain ⟨k,hk,e,he,h⟩ := hd x hx
  exact ⟨k,hk,-e,by rwa [abs_neg], h.neg.congr_deriv (by rarith)⟩

lemma between (hx : r ∈ uIcc s t) : |r-s| + |t-r| = |t-s| := by
  rcases mem_uIcc.mp hx with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h.1), abs_of_nonneg (sub_nonneg.mpr h.2),
        abs_of_nonneg (sub_nonneg.mpr (h.1.trans h.2))]
    rarith
  · rw [abs_of_nonpos (sub_nonpos.mpr h.2), abs_of_nonpos (sub_nonpos.mpr h.1),
        abs_of_nonpos (sub_nonpos.mpr (h.1.trans h.2))]
    rarith

lemma improve (hf : Continuous f) (hs : f s < A)
    (h : ∀ x ∈ uIcc s t, (∀ y ∈ uIcc s x, f y ≤ A) → f x < A) :
    f t < A := by
  by_contra! ht
  obtain ⟨x,⟨hx,hx'⟩,hmin⟩ := (isCompact_uIcc.inter_right (isClosed_le continuous_const hf)).exists_isMinOn
    ⟨t,right_mem_uIcc (a:=s),ht⟩ (f:=fun y => |y-s|) (by fun_prop)
  refine (h x hx ?_).not_ge hx'
  intro y hy
  by_contra! hy'
  obtain ⟨z,hz,hz'⟩ := intermediate_value_uIcc hf.continuousOn (mem_uIcc.mpr (.inl ⟨hs.le,hy'.le⟩))
  have hxz : |x-s| ≤ |z-s| := hmin ⟨uIcc_subset_uIcc_left hx (uIcc_subset_uIcc_left hy hz),hz'.ge⟩
  have : y = z := by rarith [between hy,between hz,hxz, abs_nonneg (x-y), abs_le.mp (le_refl |y-z|)]
  exact hy'.ne' (this ▸ hz')

/-! ## Strip and lanes -/

abbrev Lane := Option Side

-- Decidable finite for sums and topology

scoped instance : Fintype Side where
  elems := {.I, .E}
  complete := by rintro (_|_) <;> simp

def sign : Side → ℝ
  | .I => -1
  | .E => 1

variable {ε x y u : ℝ} {a i j : Side} {l : Lane}

def onEdge (ε : ℝ) (C : ℝ → ℝ) (i : Side) (s : ℝ) := C s + sign i * ε

def box (ε : ℝ) (C : ℝ → ℝ) (a : Side) : Box where
  a := onEdge ε C a
  left s := C s - 2*ε
  right s := C s + 2*ε

def here (C : ℝ → ℝ) (p : Phase) := p.1.2 - C p.1.1

def T (b : ℝ) := 100/b
def M (b : ℝ) := 100000000/b^2
def K (b : ℝ) := 500 * M b ^ 2 + Real.exp (3 * T b) + 10

-- Age intervals and square-root momentum ranges

def ages (b ε : ℝ) : Lane → Set ℝ
  | none => Icc (-(100*ε)) (100*ε)
  | some _ => Ici (-T b)

def lo (b ε : ℝ) : Lane → ℝ
  | none => 1
  | some _ => ε / M b

def scale (ε : ℝ) : Lane → ℝ
  | none => 1
  | some _ => ε

def hi (b ε : ℝ) (l : Lane) := M b * scale ε l

def rangeU (b ε : ℝ) (l : Lane) := Icc (lo b ε l ^ 2) (hi b ε l ^ 2)

def side (a : Side) (l : Lane) := l.getD a

/-- A flight from the moving injection edge to observer `p`. -/
structure Hit (b ε : ℝ) (C : ℝ → ℝ) (a : Side) (v : Pot) (p : Phase) (l : Lane) (t : ℝ) : Prop where
  edge : v.Y p t = onEdge ε C (side a l) t
  inj : v.U p t ∈ rangeU b ε l
  age : t-p.1.1 ∈ ages b ε l

structure Small (b ε : ℝ) : Prop where
  bnd : b ∈ Ioc 0 1
  pos : 0 < ε
  tiny : ε ≤ 1/100000
  narrow : K b * ε ≤ 1/1000
  slow : M b ^ 2 * Real.exp (3*T b) * ε ≤ b/100

structure Fine (b ε : ℝ) (C : ℝ → ℝ) (B : ℝ) (v : Pot) : Prop extends Small b ε where
  diff : Differentiable ℝ C
  deriv_le : ∀ s, |deriv C s| ≤ ε
  good : v.Good B
  rate : ∀ s y, |y - C s| ≤ K b * ε → -v.k (s,y) ∈ Icc b (3/2)
  drift : ∀ s, |v.q (s,C s) - deriv C s| ≤ b*ε/100

variable {C : ℝ → ℝ} {v : Pot} {p : Phase}

lemma eventually_small (hb : b ∈ Ioc 0 1) : ∀ᶠ ε in 𝓝[>] (0:ℝ), Small b ε := by
  have h : ∀ d e : ℝ, 0 < e → ∀ᶠ x in 𝓝[>] (0:ℝ), d*x ≤ e :=
    fun d e he => (continuousWithinAt_const.mul continuousWithinAt_id).eventually
      (ge_mem_nhds (by simpa using he))
  filter_upwards [self_mem_nhdsWithin, h 1 (1/100000) (by rarith),
    h (K b) (1/1000) (by rarith),
    h (M b ^ 2 * Real.exp (3*T b)) (b/100) (by rarith [hb.1])]
    with x hx h1 h2 h3
  exact ⟨hb,hx, by simpa using h1,h2,h3⟩

lemma mem_seg : y ∈ (box ε C a).seg s ↔ |y - C s| ≤ 2*ε := by
  change (_ - _ ≤ _ ∧ _ ≤ _ + _) ↔ _
  rw [abs_le]; constructor <;> intro h <;> constructor <;> rarith [h]

lemma mem_inside : y ∈ (box ε C a).inside s ↔ |y - C s| < 2*ε := by
  change (_ - _ < _ ∧ _ < _ + _) ↔ _
  rw [abs_lt]; constructor <;> intro h <;> constructor <;> rarith [h]

lemma box_width (ε : ℝ) (C : ℝ → ℝ) (a : Side) (s : ℝ) : (box ε C a).width s = 4*ε := by
  unfold Box.width box
  dsimp; rarith

lemma abs_sign (i : Side) (x : ℝ) : |sign i * x| = |x| := by cases i <;> simp [sign]

lemma sign_le (i : Side) (x : ℝ) : sign i*x ≤ |x| := by
  exact (le_abs_self _).trans_eq (abs_sign ..)

lemma sign_exists (x : ℝ) : ∃ i, sign i*x = |x| := by
  rcases le_total x 0 with h|h
  · exact ⟨.I, by simp [sign,abs_of_nonpos h]⟩
  · exact ⟨.E, by simp [sign,abs_of_nonneg h]⟩

lemma sign_inv (i : Side) (x : ℝ) : sign i*(sign i*x) = x := by cases i <;> simp [sign]

lemma sign_eq (h : 0 < ε) (h' : sign i * ε = sign j * ε) : i = j := by
  cases i <;> cases j <;> try rfl
  all_goals simp only [sign] at h'; exfalso; rarith [h,h']

lemma abs_between (hy : y ∈ uIcc s t) (hs : |s-x| ≤ A) (ht : |t-x| ≤ A) : |y-x| ≤ A := by
  rw [abs_le] at *
  rcases mem_uIcc.mp hy with h|h <;> constructor <;> rarith [hs,ht,h]

lemma closed_ages (b ε : ℝ) (l : Lane) : IsClosed (ages b ε l) := by
  cases l
  · exact isClosed_Icc
  · exact isClosed_Ici

lemma T_mul (hb : 0 < b) : T b * b = 100 := div_mul_cancel₀ _ hb.ne'

lemma T_big (hb : b ∈ Ioc 0 1) : 100 ≤ T b :=
  (le_div_iff₀ hb.1).mpr (by rarith [hb.2])

lemma M_mul (hb : 0 < b) : M b * b^2 = 100000000 :=
  div_mul_cancel₀ _ (pow_ne_zero _ hb.ne')

lemma M_big (hb : b ∈ Ioc 0 1) : 100000000 ≤ M b :=
  (le_div_iff₀ (pow_pos hb.1 _)).mpr (by rarith [hb.2 * hb.1,hb.2])

lemma K_big (b : ℝ) : 10 + 500 * M b ^ 2 < K b := by
  unfold K
  rarith [Real.exp_pos (3*T b)]

namespace Small

variable (h : Small b ε)
include h

lemma T100 : 100 ≤ T b := T_big h.bnd

lemma Mpos : 0 < M b := by rarith [M_big h.bnd]

lemma expK : Real.exp (3*T b) * ε < K b * ε := by
  apply mul_lt_mul_of_pos_right _ h.pos
  unfold K; rarith [sq_nonneg (M b)]

lemma large : 2*ε < K b * ε := by
  exact mul_lt_mul_of_pos_right (by rarith [K_big b, sq_nonneg (M b)]) h.pos

lemma bε : 0 < b*ε := mul_pos h.bnd.1 h.pos

lemma bε_le : b*ε ≤ ε := by rarith [h.bnd.2 * h.pos]

lemma short : 100*ε < T b := by rarith [h.tiny,h.T100]

lemma age0 (l : Lane) : 0 ∈ ages b ε l := by
  cases l
  · constructor <;> rarith [h.pos]
  · exact mem_Ici.mpr (by rarith [h.T100])

lemma age_lower (ht : t ∈ ages b ε l) : -T b ≤ t := by
  cases l
  · rarith [ht.1, h.short]
  · exact ht

lemma age_between (ht : t-s ∈ ages b ε l) (hr : r ∈ uIcc s t) : t-r ∈ ages b ε l := by
  cases l
  · rcases mem_uIcc.mp hr with h'|h' <;> constructor <;> rarith [ht.1,ht.2,h',h.pos]
  · rcases mem_uIcc.mp hr with h'|h' <;> apply mem_Ici.mpr <;>
      rarith [mem_Ici.mp ht,h',h.T100]

lemma scale_mem (l : Lane) : scale ε l ∈ Ioc 0 1 := by
  cases l <;> simp only [scale] <;> constructor <;> rarith [h.pos,h.tiny]

lemma lo_pos (l : Lane) : 0 < lo b ε l := by
  cases l
  · exact zero_lt_one
  · exact div_pos h.pos h.Mpos

lemma scale_lo (l : Lane) : scale ε l ≤ M b * lo b ε l := by
  cases l <;> simp only [scale,lo]
  · rarith [M_big h.bnd]
  · exact (mul_div_cancel₀ ε h.Mpos.ne').symm.le

lemma hi_mem (l : Lane) : hi b ε l ∈ Ioc 0 (M b) :=
  ⟨mul_pos h.Mpos (h.scale_mem l).1, mul_le_of_le_one_right h.Mpos.le (h.scale_mem l).2⟩

lemma u_mem (hu : u ∈ rangeU b ε l) : u ∈ Ioc 0 (M b ^ 2) :=
  ⟨(pow_pos (h.lo_pos _) _).trans_le hu.1,
    hu.2.trans (pow_le_pow_left₀ (h.hi_mem l).1.le (h.hi_mem l).2 _)⟩

lemma u_tail (hu : u ∈ rangeU b ε (some i)) : u * Real.exp (3*T b) ≤ b*ε/100 := by
  refine (mul_le_mul_of_nonneg_right hu.2 (Real.exp_pos _).le).trans ?_
  simp only [hi,scale]
  rarith [h.slow * h.pos]

lemma abs_edge (i : Side) : |sign i * ε| = ε := (abs_sign ..).trans (abs_of_pos h.pos)

end Small

/-! ## Moving-center flight geometry -/

def speed (C : ℝ → ℝ) (v : Pot) (p : Phase) :=
  v.q p.1 - deriv C p.1.1 + p.2 / 2

def X (C : ℝ → ℝ) (v : Pot) (p : Phase) (s : ℝ) := v.Y p s - C s

lemma X_self : X C v p p.1.1 = here C p := by rw [X,v.Y_self,here]

lemma X_fly (hv : v.Good B) : X C v (v.fly p r) s = X C v p s := by
  rw [X,X,hv.Y_fly]

lemma Hit.X_edge (g : Hit b ε C a v p l t) : X C v p t = sign (side a l) * ε := by
  rw [X,g.edge,onEdge]; rarith

namespace Fine

variable (h : Fine b ε C B v)
include h

lemma deriv_X (p : Phase) (s : ℝ) :
    HasDerivAt (X C v p) (speed C v (v.fly p s)) s :=
  ((h.good.deriv_Y p s).sub (h.diff s).hasDerivAt).congr_deriv (by
    simp only [speed,Pot.fly]; rarith)

lemma contX (p : Phase) : Continuous (X C v p) :=
  continuous_iff_continuousAt.mpr fun s => (h.deriv_X p s).continuousAt

lemma q_mvt (hx : |x - C s| ≤ K b * ε) (hy : |y - C s| ≤ K b * ε) :
    ∃ k ∈ Icc b (3/2), v.q (s,x)-v.q (s,y) = k*(x-y) := by
  obtain ⟨r,hr,e⟩ := mvt _ _ y x (fun r _ => h.good.dq s r)
  exact ⟨_, h.rate _ _ (abs_between hr hy hx), e⟩

lemma q_split (hx : |x - C s| ≤ K b * ε) :
    ∃ k ∈ Icc b (3/2), v.q (s,x)-v.q (s,C s) = k*(x-C s) :=
  h.q_mvt hx (by rw [sub_self,abs_zero]; rarith [h.pos,h.large])

lemma q_bound (hx : |x - C s| ≤ K b * ε) :
    |v.q (s,x)| ≤ (2 + 2*K b)*ε := by
  obtain ⟨k,hk,e⟩ := h.q_split hx
  have hr : |k*(x - C s)| ≤ (3/2)*(K b * ε) := by
    rw [abs_mul,abs_of_pos (h.bnd.1.trans_le hk.1)]
    exact mul_le_mul hk.2 hx (abs_nonneg _) (by rarith)
  rw [abs_le]; constructor <;>
    rarith [e, abs_le.mp hr, abs_le.mp (h.deriv_le s), abs_le.mp (h.drift s), h.bε_le,
      h.large,h.pos]

lemma q_small (hx : |x - C s| ≤ K b * ε) : |v.q (s,x)| ≤ 1/100 := by
  rarith [h.q_bound hx,h.tiny,h.narrow]

lemma shift (g : Hit b ε C a v p l t) (hr : t-r ∈ ages b ε l) :
    Hit b ε C a v (v.fly p r) l t := by
  exact ⟨by rw [h.good.Y_fly,g.edge],by rw [h.good.U_fly]; exact g.inj, hr⟩

lemma along (g : Hit b ε C a v p l t) (hr : r ∈ uIcc p.1.1 t) :
    Hit b ε C a v (v.fly p r) l t :=
  h.shift g (h.age_between g.age hr)

lemma momentum (g : Hit b ε C a v p l t) : 0 < p.2 :=
  (h.good.U_pos p t).mp (h.u_mem g.inj).1

end Fine

def Stays (b ε : ℝ) (C : ℝ → ℝ) (v : Pot) (p : Phase) (t : ℝ) : Prop :=
  ∀ r ∈ uIcc p.1.1 t, |X C v p r| ≤ K b * ε

lemma Stays.now (g : Stays b ε C v p t) : |p.1.2-C p.1.1| ≤ K b * ε := by
  have := g _ left_mem_uIcc
  rwa [X,v.Y_self] at this

lemma Stays.along (g : Stays b ε C v p t) (hv : v.Good B) (hr : r ∈ uIcc p.1.1 t) :
    Stays b ε C v (v.fly p r) t := fun x hx => by
  rw [X_fly hv]
  exact g _ (uIcc_subset_uIcc_right hr hx)

namespace Fine

variable (h : Fine b ε C B v)
include h

private lemma rate_mvt (g : Stays b ε C v p t) :
    ∃ k ∈ Icc b (3/2), v.age p t = k*(t-p.1.1) := by
  obtain ⟨r,hr,e⟩ := h.good.age_mvt p t
  exact ⟨_,h.rate _ _ (g _ hr),e⟩

lemma endpoint (p : Phase) (t : ℝ) : p.2 = v.U p t * Real.exp (-2*v.age p t) := by
  rw [h.good.U_eq,mul_assoc,← Real.exp_add, show 2*v.age p t + -2*v.age p t = 0 by rarith,
    Real.exp_zero,mul_one]

private lemma fast_aux (g : Hit b ε C a v p none t) (hz : Stays b ε C v p t) :
    3/4 ≤ p.2 ∧ p.2 ≤ 2 * M b ^ 2 ∧ speed C v p ∈ Icc (1/4) (2 * M b ^ 2) := by
  obtain ⟨k,hk,e⟩ := h.rate_mvt hz
  have hk' := h.bnd.1.trans_le hk.1
  have ha : -1/100 ≤ v.age p t ∧ v.age p t ≤ 1/100 := by
    have hm : -(100*ε) ≤ t-p.1.1 ∧ t-p.1.1 ≤ 100*ε := g.age
    constructor <;> rarith [e,hk' * hm.1,hk' * hm.2, hk.2 * h.pos,h.tiny]
  have low : 3/4 ≤ p.2 := by
    rw [h.endpoint p t]
    have hl : 1 ≤ v.U p t := by simpa [lo] using g.inj.1
    rarith [hl * Real.exp_pos (-2*v.age p t), Real.add_one_le_exp (-2*v.age p t), ha]
  have high : p.2 ≤ 2 * M b ^ 2 := by
    have hm := (h.u_mem g.inj).2
    rw [h.good.U_eq] at hm
    have he : 1/2 ≤ Real.exp (2*v.age p t) := by rarith [Real.add_one_le_exp (2*v.age p t), ha]
    rarith [hm,he * h.momentum g]
  refine ⟨low,high,?_⟩
  change v.q p.1 - deriv C p.1.1 + p.2/2 ∈ _
  constructor <;> rarith [low,high,abs_le.mp (h.q_small hz.now),
    abs_le.mp (h.deriv_le p.1.1), h.tiny]

private lemma tail_aux (g : Hit b ε C a v p (some i) t) (hz : Stays b ε C v p t) :
    p.2 ≤ b*ε/100 := by
  obtain ⟨k,hk,e⟩ := h.rate_mvt hz
  rw [h.endpoint p t]
  refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    (h.u_mem g.inj).1.le) (h.u_tail g.inj)
  have ht : 0 ≤ T b := by rarith [h.T100]
  rarith [(h.bnd.1.trans_le hk.1) * h.age_lower g.age, hk.2 * ht,e]

private lemma tail_speed_aux (g : Hit b ε C a v p (some i) t) (hz : Stays b ε C v p t) :
    ∃ k ∈ Icc b 2, ∃ e, |e| ≤ b*ε/50 ∧ speed C v p = k*here C p + e := by
  obtain ⟨k,hk,hq⟩ := h.q_split hz.now
  refine ⟨k,⟨hk.1,by rarith [hk.2]⟩, speed C v p - k*here C p, ?_, by rarith⟩
  unfold speed here
  rw [abs_le]
  constructor <;> rarith [h.momentum g, h.tail_aux g hz, hq, abs_le.mp (h.drift p.1.1)]

private lemma strict (g : Hit b ε C a v p l t) (hz : Stays b ε C v p t) :
    |here C p| < K b * ε := by
  have hx : |X C v p t| ≤ ε := by rw [g.X_edge,h.abs_edge]
  rw [← X_self (v:=v)]
  cases l with
  | none =>
    have hd := mvt_abs _ (a:=p.1.1) (b:=t) (C:=2*M b^2) (fun r _ => h.deriv_X p r)
      (fun r hr => by
        have hs := (h.fast_aux (h.along g hr) (hz.along h.good hr)).2.2
        rw [abs_of_pos (by rarith [hs.1])]
        exact hs.2)
    rw [abs_lt]; constructor <;>
      rarith [abs_le.mp hd, abs_le.mp hx, sq_nonneg (M b) * (show |t-p.1.1| ≤ 100*ε from
        abs_le.mpr g.age), K_big b * h.pos, sq_nonneg (M b) * h.pos,h.pos]
  | some i =>
    refine lt_of_le_of_lt (stable h.bnd hx (h.contX p) ?_) ?_
    · rw [uIcc_comm]
      intro r hr
      obtain ⟨k,hk,e,he,he'⟩ := h.tail_speed_aux (h.along g hr) (hz.along h.good hr)
      exact ⟨k,hk,e, by rarith [he,h.bε], (h.deriv_X p r).congr_deriv he'⟩
    · rw [mul_comm]
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) h.pos.le) h.expK
      have : max (p.1.1-t) 0 ≤ T b := max_le (by rarith [h.age_lower g.age]) (by rarith [h.T100])
      rarith [this]

lemma stays (g : Hit b ε C a v p l t) : Stays b ε C v p t := by
  intro r hr
  have hx : |X C v p t| < K b * ε := by rw [g.X_edge,h.abs_edge]; rarith [h.pos,h.large]
  refine (improve (h.contX p).abs hx ?_).le
  intro x hx hstay
  rw [uIcc_comm] at hx
  refine h.strict (h.along g (uIcc_subset_uIcc_right hr hx)) ?_
  intro y hy
  rw [X_fly h.good]
  exact hstay y (by rwa [uIcc_comm])

lemma rate_age (g : Hit b ε C a v p l t) :
    ∃ k ∈ Icc b (3/2), v.age p t = k*(t-p.1.1) := h.rate_mvt (h.stays g)

lemma fast (g : Hit b ε C a v p none t) : 3/4 ≤ p.2 := (h.fast_aux g (h.stays g)).1

lemma tail (g : Hit b ε C a v p (some i) t) : p.2 ≤ b*ε/100 := h.tail_aux g (h.stays g)

lemma momentum_le (g : Hit b ε C a v p l t) : p.2 ≤ 2*M b^2 := by
  cases l with
  | none => exact (h.fast_aux g (h.stays g)).2.1
  | some i => rarith [h.tail g,h.bε_le,h.tiny,sq_nonneg (M b - 1),M_big h.bnd]

lemma fast_speed (g : Hit b ε C a v p none t) : 1/4 ≤ speed C v p :=
  (h.fast_aux g (h.stays g)).2.2.1

lemma slow_speed (g : Hit b ε C a v p (some i) t) : |speed C v p| ≤ 1/10 := by
  unfold speed; rw [abs_le]
  constructor <;> rarith [abs_le.mp (h.q_small (h.stays g).now), abs_le.mp (h.deriv_le p.1.1),
    h.momentum g, h.tail g, h.bε_le,h.tiny]

lemma outward (g : Hit b ε C a v p (some i) t) (hx : ε/4 ≤ sign j*here C p) :
    b*ε/10 < sign j*speed C v p := by
  obtain ⟨k,hk,e,he,he'⟩ := h.tail_speed_aux g (h.stays g)
  have hm := mul_le_mul hk.1 hx (by rarith [h.pos]) (h.bnd.1.trans_le hk.1).le
  have herr : |sign j*e| ≤ b*ε/50 := (abs_sign j e).trans_le he
  rarith [he' * sign j, hm, abs_le.mp herr, h.bε]

lemma transverse (g : Hit b ε C a v p l t) : b*ε/10 ≤ |speed C v (v.fly p t)| := by
  have g' := h.along g right_mem_uIcc
  cases l with
  | none => exact le_trans (by rarith [h.fast_speed g',h.bε_le,h.tiny]) (le_abs_self _)
  | some i =>
    refine le_trans (h.outward g' (j:=i) ?_).le (sign_le ..)
    change ε/4 ≤ sign i * X C v p t
    rw [g.X_edge]
    change ε/4 ≤ sign i*(sign i*ε)
    rw [sign_inv]; rarith [h.pos]

/-! ## Crossings -/

lemma fast_inc (g : Hit b ε C a v p none t)
    (hr : r ∈ uIcc p.1.1 t) (hw : w ∈ uIcc p.1.1 t) :
    ∃ k ≥ 1/4, X C v p w - X C v p r = k*(w-r) := by
  obtain ⟨x,hx,e⟩ := mvt _ _ r w (fun x _ => h.deriv_X p x)
  exact ⟨_, h.fast_speed (h.along g (uIcc_subset_uIcc hr hw hx)), e⟩

lemma fast_offset (g : Hit b ε C a v p none t) :
    ∃ k ≥ 1/4, here C p - sign a*ε = k*(p.1.1-t) := by
  have z := h.fast_inc g right_mem_uIcc left_mem_uIcc
  rw [X_self,g.X_edge] at z
  exact z

lemma fast_between (g : Hit b ε C a v p none t) (hr : r ∈ uIcc p.1.1 t) :
    X C v p r ∈ uIcc (here C p) (sign a*ε) ∧
    |r-p.1.1|/4 ≤ |X C v p r - here C p| := by
  obtain ⟨k,hk,e⟩ := h.fast_inc g left_mem_uIcc hr
  obtain ⟨k',hk',e'⟩ := h.fast_inc g hr right_mem_uIcc
  rw [X_self] at e
  rw [g.X_edge, show side a none = a from rfl] at e'
  constructor
  · rw [mem_uIcc]
    rcases mem_uIcc.mp hr with h'|h'
    · left; constructor <;> rarith [hk*h'.1, hk'*h'.2,h'.1,h'.2,e,e']
    · right; constructor <;> rarith [hk*h'.2, hk'*h'.1,h'.1,h'.2,e,e']
  · rw [e, abs_mul, abs_of_nonneg (by rarith [hk] : 0 ≤ k)]
    rarith [hk * abs_nonneg (r-p.1.1)]

lemma tail_inc (g : Hit b ε C a v p (some i) t)
    (hr : r ∈ uIcc p.1.1 t) (hw : w ∈ uIcc p.1.1 t) (hlt : r ≤ w)
    (hx : ε/4 ≤ sign j*X C v p r) :
    sign j*X C v p r + b*ε/10*(w-r) ≤ sign j*X C v p w := by
  refine grow (f:=fun x => sign j*X C v p x) hlt (by rarith [h.bε])
    ((h.contX p).const_mul _) ?_
  intro x hx' hx''
  exact ⟨_, h.outward (h.along g (uIcc_subset_uIcc hr hw (Icc_subset_uIcc hx')))
    (hx.trans hx''), (h.deriv_X p x).const_mul _⟩

lemma tail_inside (g : Hit b ε C a v p (some i) t) (hlt : p.1.1 ≤ t)
    (hx : ε/4 ≤ |here C p|) :
    |here C p| + b*ε/10*(t-p.1.1) ≤ ε := by
  obtain ⟨j,e⟩ := sign_exists (here C p)
  have z := h.tail_inc g left_mem_uIcc right_mem_uIcc hlt (j:=j)
  rw [X_self,e,g.X_edge] at z
  exact (z hx).trans ((sign_le _ _).trans_eq (h.abs_edge _))

lemma tail_inner (g : Hit b ε C a v p (some i) t) (hlt : p.1.1 < t) :
    |here C p| < ε := by
  by_contra! hf
  rarith [h.tail_inside g hlt.le (by rarith [hf,h.pos]), h.bε * hlt,hf]

lemma tail_inner_le (g : Hit b ε C a v p (some i) t) (hlt : p.1.1 ≤ t) :
    |here C p| ≤ ε := by
  by_contra! hf
  rarith [h.tail_inside g hlt (by rarith [hf,h.pos]), h.bε * hlt,hf]

lemma tail_outer (g : Hit b ε C a v p (some i) t) (hlt : t ≤ p.1.1) :
    ε + b*ε/10*(p.1.1-t) ≤ sign i*here C p := by
  have z := h.tail_inc g right_mem_uIcc left_mem_uIcc hlt (j:=i)
  rw [X_self,g.X_edge,show side a (some i) = i from rfl, sign_inv] at z
  exact z (by rarith [h.pos])

lemma tail_outer_le (g : Hit b ε C a v p (some i) t) (hlt : t ≤ p.1.1) :
    ε ≤ sign i*here C p := by rarith [h.tail_outer g hlt,h.bε * hlt]

lemma tail_forward (g : Hit b ε C a v p (some i) t) (hlt : p.1.1 ≤ t)
    (hr : r ∈ uIcc p.1.1 t) :
    |X C v p r| ≤ ε ∧ |X C v p r - here C p| ≤ (r-p.1.1)/10 := by
  obtain ⟨hl,hu⟩ : r ∈ Icc p.1.1 t := by rwa [← uIcc_of_le hlt]
  refine ⟨h.tail_inner_le (h.along g hr) hu,?_⟩
  have z := mvt_abs _ (a:=p.1.1) (b:=r) (fun x _ => h.deriv_X p x)
    (fun x hx => h.slow_speed (h.along g (uIcc_subset_uIcc_left hr hx)))
  rw [X_self,abs_of_nonneg (sub_nonneg.mpr hl)] at z
  rarith [z]

lemma tail_backward (g : Hit b ε C a v p (some i) t) (hlt : t ≤ p.1.1)
    (hr : r ∈ uIcc p.1.1 t) :
    ε ≤ |X C v p r| ∧ |X C v p r| + b*ε/10*(p.1.1-r) ≤ |here C p| ∧
      |X C v p r - sign a*ε| ≤ |here C p - sign a*ε| := by
  obtain ⟨hl,hu⟩ : r ∈ Icc t p.1.1 := by rwa [← uIcc_of_ge hlt]
  have hx : ε ≤ sign i * X C v p r := h.tail_outer_le (h.along g hr) hl
  have z := h.tail_inc g hr left_mem_uIcc hu (j:=i) (by rarith [hx,h.pos])
  rw [X_self] at z
  rw [← abs_sign i (X C v p r), abs_of_pos (h.pos.trans_le hx)]
  refine ⟨hx,z.trans (sign_le _ _),?_⟩
  rw [← abs_sign i, abs_of_nonneg]
  · exact le_trans (by rarith [z,h.bε * hu]) (sign_le i _)
  · rarith [hx, (sign_le i _).trans_eq (h.abs_edge a)]

lemma path (g : Hit b ε C a v p l t) (hr : r ∈ uIcc p.1.1 t) :
    |X C v p r| ≤ max |here C p| ε := by
  cases l with
  | none =>
    have z := (h.fast_between g hr).1
    simpa only [sub_zero] using abs_between (x:=0) z (by rw [sub_zero]; exact le_max_left _ ε)
      (by rw [sub_zero,h.abs_edge]; exact le_max_right ..)
  | some i =>
    rcases le_total p.1.1 t with hl|hl
    · exact (h.tail_forward g hl hr).1.trans (le_max_right ..)
    · have z := (h.tail_backward g hl hr).2.1
      rw [uIcc_of_ge hl] at hr
      exact le_trans (by rarith [z,h.bε * hr.2]) (le_max_left ..)

lemma path_le (g : Hit b ε C a v p l t) (hp : |here C p| ≤ 2*ε)
    (hr : r ∈ uIcc p.1.1 t) : |X C v p r| ≤ 2*ε :=
  (h.path g hr).trans (max_le hp (by rarith [h.pos]))

lemma path_lt (g : Hit b ε C a v p l t) (hp : |here C p| < 2*ε)
    (hr : r ∈ uIcc p.1.1 t) : |X C v p r| < 2*ε :=
  (h.path g hr).trans_lt (max_lt hp (by rarith [h.pos]))

lemma interior_age (g : Hit b ε C a v p l t) (hp : |here C p| ≤ 2*ε) :
    t-p.1.1 ∈ interior (ages b ε l) := by
  cases l with
  | none =>
    have z := (h.fast_between g right_mem_uIcc).2
    rw [g.X_edge] at z
    have z' := z.trans (abs_sub _ _)
    rw [h.abs_edge] at z'
    rw [ages,interior_Icc]
    exact abs_lt.mp (by rarith [z',hp,h.pos])
  | some i =>
    rw [ages,interior_Ici,mem_Ioi]
    by_contra! ht
    rarith [h.tail_outer g (by rarith [ht,h.T100]), sign_le i (here C p), hp,h.pos,
      T_mul h.bnd.1 * ε, h.bε * ht]

lemma old (g : Hit b ε C a v p l t) (ht : T b ≤ t-p.1.1) :
    (∃ i, l = some i) ∧ |here C p| < ε/4 := by
  cases l with
  | none => exact (h.short.not_ge (ht.trans g.age.2)).elim
  | some i =>
    refine ⟨⟨_,rfl⟩, ?_⟩
    by_contra! hf
    rarith [hf,h.tail_inside g (by rarith [ht,h.T100]) hf,
      T_mul h.bnd.1 * ε,h.bε * ht,h.pos]

/-! ## Disjointness and anchor -/

lemma tail_disjoint (g : Hit b ε C a v p (some i) t)
    (g' : Hit b ε C a v p (some j) r) : t ≤ r := by
  by_contra! ht
  have he : t-r ∈ ages b ε (some i) :=
    mem_Ici.mpr (by rarith [ht,h.T100])
  have z : |X C v p r| < ε := h.tail_inner (h.shift g he) ht
  rw [g'.X_edge,h.abs_edge] at z
  exact lt_irrefl _ z

lemma fast_disjoint (g : Hit b ε C a v p none t)
    (g' : Hit b ε C a v p none r) : t ≤ r := by
  by_contra! ht
  obtain ⟨x,hx,e⟩ := mvt _ _ r t (fun x _ => h.deriv_X p x)
  rw [g.X_edge,g'.X_edge] at e
  have : 1/4 ≤ speed C v (v.fly p x) := by
    rcases uIcc_subset_uIcc_union_uIcc (b:=p.1.1) hx with hx|hx
    · exact h.fast_speed (h.along g' (by rwa [uIcc_comm]))
    · exact h.fast_speed (h.along g hx)
  rarith [this * ht,ht,e]

lemma unique (g : Hit b ε C a v p l t)
    {l' : Lane} (g' : Hit b ε C a v p l' r) : l = l' ∧ t = r := by
  cases l <;> cases l'
  · exact ⟨rfl,(h.fast_disjoint g g').antisymm (h.fast_disjoint g' g)⟩
  · exfalso; rarith [h.fast g,h.tail g',h.bε_le,h.tiny]
  · exfalso; rarith [h.fast g',h.tail g,h.bε_le,h.tiny]
  · obtain rfl := (h.tail_disjoint g g').antisymm (h.tail_disjoint g' g)
    exact ⟨congrArg _ (sign_eq h.pos (g.X_edge.symm.trans g'.X_edge)),rfl⟩

lemma anchor_hit (g : Hit b ε C a v p l t) (hp : here C p = sign a*ε) :
    side a l = a ∧ t = p.1.1 := by
  suffices ht : t = p.1.1 by
    subst t
    exact ⟨sign_eq h.pos (by rw [← g.X_edge, X_self,hp]), rfl⟩
  cases l with
  | none =>
    obtain ⟨k,hk,e⟩ := h.fast_offset g
    rw [hp,sub_self] at e
    exact (sub_eq_zero.mp (by
      rcases mul_eq_zero.mp e.symm with hh|hh
      · rarith [hh,hk]
      · exact hh)).symm
  | some i =>
    have hx : |here C p| = ε := by rw [hp,h.abs_edge]
    rcases lt_trichotomy p.1.1 t with ht|ht|ht
    · rarith [hx,h.tail_inner g ht]
    · exact ht.symm
    · rarith [hx,h.tail_outer g ht.le,sign_le i (here C p),h.bε * ht]

lemma self (hp : p.1.2 = onEdge ε C (side a l) p.1.1)
    (hu : p.2 ∈ rangeU b ε l) : Hit b ε C a v p l p.1.1 :=
  ⟨by rwa [v.Y_self], by rwa [v.U_self], by rw [sub_self]; exact h.age0 _⟩

-- Same-age, same-lane comparison

lemma no_cross {v' : Pot} {p' : Phase} (h' : Fine b ε C B v')
    (g : Hit b ε C a v p l t) (g' : Hit b ε C a v' p' l t) (hs : p.1.1 = p'.1.1)
    (hx : sign a * ε ∈ uIcc (here C p) (here C p')) :
    here C p = here C p' := by
  by_cases ht : t = p.1.1
  · have e := g.X_edge
    have e' := g'.X_edge
    rw [ht,X_self] at e
    rw [ht.trans hs,X_self] at e'
    exact e.trans e'.symm
  exfalso

  cases l with
  | none =>
    obtain ⟨k,hk,e⟩ := h.fast_offset g
    obtain ⟨k',hk',e'⟩ := h'.fast_offset g'
    rw [← hs] at e'
    rcases lt_or_gt_of_ne ht with ht|ht <;> rcases mem_uIcc.mp hx with hm|hm <;>
      rarith [ht,hk * ht,hk' * ht,e,e',hm]
  | some i =>
    rcases lt_or_gt_of_ne ht with ht|ht
    · have hm : ε < sign i*here C p :=
        by rarith [h.tail_outer g ht.le, h.bε * ht]
      rw [hs] at ht
      have hm' : ε < sign i*here C p' :=
        by rarith [h'.tail_outer g' ht.le, h.bε * ht]
      have ha : sign i*(sign a*ε) ≤ ε := (sign_le _ _).trans_eq (h.abs_edge a)
      cases i <;> simp only [sign] at hm hm' ha hx <;>
        rcases mem_uIcc.mp hx with hz|hz <;> rarith [hz,hm,hm',ha]
    · have hm := abs_lt.mp (h.tail_inner g ht)
      rw [hs] at ht
      have hm' := abs_lt.mp (h'.tail_inner g' ht)
      cases a <;> simp only [sign] at hx <;> rcases mem_uIcc.mp hx with hz|hz <;>
        rarith [hz,hm,hm']

end Fine

/-! ## Exactness wedge -/

def price (b ε : ℝ) (a : Side) (x : ℝ) :=
  4 * |x - sign a*ε| + (10/(b*ε)) * max (|x| - ε) 0

def wedge (b ε : ℝ) (C : ℝ → ℝ) (a : Side) (H : ℝ) : Set (ℝ × ℝ) :=
  {p | |p.2 - C p.1| ≤ 2*ε ∧ H + price b ε a (p.2 - C p.1) ≤ p.1}

lemma cont_price (b ε : ℝ) (a : Side) : Continuous (price b ε a) := by
  unfold price; fun_prop

variable {H : ℝ}

namespace Small

variable (h : Small b ε)
include h

lemma price_nonneg (a : Side) (x : ℝ) : 0 ≤ price b ε a x :=
  add_nonneg (mul_nonneg (by rarith) (abs_nonneg _))
    (mul_nonneg (div_nonneg (by rarith) h.bε.le) (le_max_right ..))

lemma price_between (hx : x ∈ uIcc y (sign a*ε)) :
    price b ε a x + 4 * |x-y| ≤ price b ε a y := by
  have hx' : |x| ≤ max |y| ε := by
    simpa only [sub_zero] using abs_between (x:=0) hx (by rw [sub_zero]; exact le_max_left _ ε)
      (by rw [sub_zero,h.abs_edge]; exact le_max_right ..)
  have hm : max (|x|-ε) 0 ≤ max (|y|-ε) 0 := by
    apply max_le _ (le_max_right ..)
    rwa [sub_le_iff_le_add, ← max_add_add_right, sub_add_cancel, zero_add]
  unfold price
  have e := between hx
  rw [abs_sub_comm _ x, abs_sub_comm (sign a*ε) y] at e
  rarith [e,(show 0 ≤ 10/(b*ε) by exact div_nonneg (by rarith) h.bε.le) * hm]

lemma isWedge (C : ℝ → ℝ) (a : Side) (H : ℝ) :
    IsWedge (box ε C a) H (wedge b ε C a H) where
  subset s y hy := ⟨(le_add_of_nonneg_right (h.price_nonneg ..)).trans hy.2,mem_seg.mpr hy.1⟩
  radial := by
    intro s y hy r hr
    change r ∈ uIcc (C s + sign a*ε) y at hr
    have hx : r-C s ∈ uIcc (y-C s) (sign a*ε) := by
      rw [mem_uIcc]
      rcases mem_uIcc.mp hr with h'|h'
      · right; constructor <;> rarith [h']
      · left; constructor <;> rarith [h']
    exact ⟨abs_between hr (by rw [add_sub_cancel_left,h.abs_edge]; rarith [h.pos]) hy.1,
      le_trans (by
        apply add_le_add le_rfl
        exact (le_add_of_nonneg_right (mul_nonneg (by rarith) (abs_nonneg _))).trans
          (h.price_between hx)) hy.2⟩
  late := by
    obtain ⟨q,hq⟩ := isCompact_Icc (a:=-(2*ε)) (b:=2*ε) |>.image (cont_price b ε a) |>.bddAbove
    filter_upwards [eventually_ge_atTop (H+q)] with s hs y hy
    exact ⟨mem_seg.mp hy, (add_le_add le_rfl (hq
      (mem_image_of_mem _ (abs_le.mp (mem_seg.mp hy))))).trans hs⟩

end Small

lemma Fine.path_wedge (h : Fine b ε C B v) (g : Hit b ε C a v p l t)
    (hp : p.1 ∈ wedge b ε C a H) (hr : r ∈ uIcc p.1.1 t) :
    (r,v.Y p r) ∈ wedge b ε C a H := by
  refine ⟨h.path_le g hp.1 hr, ?_⟩
  have hp' : H + price b ε a (here C p) ≤ p.1.1 := hp.2
  change H + price b ε a (X C v p r) ≤ r
  cases l with
  | none =>
    obtain ⟨hx,hd⟩ := h.fast_between g hr
    rarith [h.price_between hx,hp',hd,neg_abs_le (r-p.1.1)]
  | some i =>
    unfold price at hp' ⊢
    rcases le_total p.1.1 t with ht|ht
    · obtain ⟨hx,hd⟩ := h.tail_forward g ht hr
      rw [max_eq_right (sub_nonpos.mpr hx)]
      rw [max_eq_right (sub_nonpos.mpr (h.tail_inner_le g ht))] at hp'
      rarith [hp',abs_sub_le (X C v p r) (here C p) (sign a*ε), hd,abs_nonneg (X C v p r-here C p)]
    · obtain ⟨hx,hd,he⟩ := h.tail_backward g ht hr
      have hy := (h.tail_outer_le g ht).trans (sign_le ..)
      rw [max_eq_left (sub_nonneg.mpr hx)]
      rw [max_eq_left (sub_nonneg.mpr hy)] at hp'
      rarith [hp',he,inv_mul_cancel₀ h.bε.ne' * (p.1.1-r), inv_pos.mpr h.bε * hd]

/-! ## Reverse coverage

For both freezing arguments it is important not to *miss* any would-be
population: to recover an observer even if not already on a lane image.

Work in a (convex) corridor and continue from the edge. Truncate the
corridor away from zero momentum so hits form a closed set. For openness
the criterion is that the boundary injection momenta don't reach this corridor.
-/

lemma closed_proj {D : Type*} [TopologicalSpace D] {p : D → ℝ → Prop} {J : Set ℝ}
    (hc : IsCompact J) (hp : IsClosed {q : D × ℝ | p q.1 q.2}) :
    IsClosed {x | ∃ t ∈ J, p x t} := by
  have := isCompact_iff_compactSpace.mp hc
  have h : IsClosed {q : D × J | p q.1 q.2} := hp.preimage
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  convert isClosedMap_fst_of_compactSpace _ h using 1
  ext x; simp

namespace Fine

variable (h : Fine b ε C B v)
include h

lemma closed_hit (a : Side) (l : Lane) :
    IsClosed {q : Phase × ℝ | Hit b ε C a v q.1 l q.2} := by
  have h1 := isClosed_eq h.good.cd_Y.continuous
    (((h.diff.continuous.add_const (sign (side a l)*ε)).comp continuous_snd))
  have h2 := (show IsClosed (rangeU b ε l) from isClosed_Icc).preimage h.good.cd_U.continuous
  have h3 := (closed_ages b ε l).preimage (show Continuous (fun q : Phase × ℝ => q.2-q.1.1.1)
    by fun_prop)
  refine (Set.ext fun x => ?_ : {q : Phase × ℝ | Hit b ε C a v q.1 l q.2} = _).symm ▸
    h1.inter (h2.inter h3)
  constructor <;> rintro ⟨x,y,z⟩ <;> exact ⟨x,y,z⟩

lemma nearby_hit (g : Hit b ε C a v p l t) (hp : |here C p| ≤ 2*ε)
    (hu : v.U p t ∈ interior (rangeU b ε l)) :
    ∀ᶠ w : Phase × ℝ in 𝓝 (p,t), v.Y w.1 w.2 = onEdge ε C (side a l) w.2 →
      Hit b ε C a v w.1 l w.2 := by
  have ht : ContinuousAt (fun w : Phase × ℝ => w.2 - w.1.1.1) (p,t) := by fun_prop
  filter_upwards [h.good.cd_U.continuous.continuousAt (x:=(p,t)) (mem_interior_iff_mem_nhds.mp hu),
    ht (mem_interior_iff_mem_nhds.mp (h.interior_age g hp))]
    with w hw hw' e
  exact ⟨e,hw,hw'⟩

lemma persists (hc : ContDiff ℝ 1 C)
    (g : Hit b ε C a v p l t) (hp : |here C p| ≤ 2*ε)
    (hu : v.U p t ∈ interior (rangeU b ε l)) :
    ∀ᶠ w in 𝓝 p, ∃ t', Hit b ε C a v w l t' := by
  let f (w : Phase × ℝ) := X C v w.1 w.2 - sign (side a l)*ε
  have hf : ContDiff ℝ 1 f :=
    (h.good.cd_Y.sub (hc.comp contDiff_snd)).sub contDiff_const
  obtain ⟨u,du,eu,he⟩ := implicit_real le_rfl hf.contDiffAt (sub_eq_zero.mpr g.X_edge)
    ((h.deriv_X p t).sub_const _) (abs_pos.mp (lt_of_lt_of_le (by rarith [h.bε])
      (h.transverse g)))
  subst t
  filter_upwards [he,(tendsto_id.prodMk_nhds du.continuousAt).eventually (h.nearby_hit g hp hu)]
    with z hz hz'
  refine ⟨_,hz' ?_⟩
  simp only [f,X] at hz
  simp only [id,onEdge]
  rarith [hz]

lemma age_bound (g : Hit b ε C a v p l t) {d : ℝ} (hd : 0 < d) (hu : d ≤ p.2) :
    t-p.1.1 ∈ Icc (-T b) (M b^2/(d*b)) := by
  refine ⟨h.age_lower g.age, (le_div_iff₀ (mul_pos hd h.bnd.1)).mpr ?_⟩
  rcases le_total t p.1.1 with ht|ht
  · rarith [ht * hd * h.bnd.1,sq_nonneg (M b)]
  obtain ⟨k,hk,e⟩ := h.rate_age g
  have he : b*(t-p.1.1) ≤ Real.exp (2*v.age p t) := by
    rarith [Real.add_one_le_exp (2*v.age p t),e,hk.1 * ht,h.bnd.1 * ht]
  rarith [hd*he,h.good.U_eq p t, (h.u_mem g.inj).2, hu*Real.exp_pos (2*v.age p t)]

lemma closed_window (a : Side) (l : Lane) {J : Set ℝ} (hc : IsCompact J) :
    IsClosed {p | ∃ t, Hit b ε C a v p l t ∧ t-p.1.1 ∈ J} := by
  have he : {p | ∃ t, Hit b ε C a v p l t ∧ t-p.1.1 ∈ J} =
      {p | ∃ d ∈ J, Hit b ε C a v p l (d+p.1.1)} := by
    ext p
    constructor
    · rintro ⟨t,hg,hj⟩
      exact ⟨_,hj, by simpa using hg⟩
    · rintro ⟨d,hj,hg⟩
      exact ⟨_,hg,by simpa using hj⟩
  rw [he]
  exact closed_proj hc ((h.closed_hit a l).preimage
    (continuous_fst.prodMk (continuous_snd.add continuous_fst.fst.fst)))

lemma persist_path (hc : ContDiff ℝ 1 C)
    {D : Set Phase} (hD : IsPreconnected D) {d : ℝ} (hd : 0 < d)
    (bounds : ∀ p ∈ D, |here C p| ≤ 2*ε ∧ d ≤ p.2)
    (hex : ∃ p ∈ D, ∃ t, Hit b ε C a v p l t)
    (gap : ∀ p ∈ D, ∀ t, Hit b ε C a v p l t → v.U p t ∈ interior (rangeU b ε l)) :
    ∀ p ∈ D, ∃ t, Hit b ε C a v p l t := by
  let I := {p | ∃ t, Hit b ε C a v p l t}
  let K := {p | ∃ t, Hit b ε C a v p l t ∧ t-p.1.1 ∈ Icc (-T b) (M b^2/(d*b))}
  have hK : IsClosed K := h.closed_window a l isCompact_Icc
  have op : D ∩ I ⊆ interior I := by
    rintro p ⟨hp,t,g⟩
    exact mem_interior_iff_mem_nhds.mpr (h.persists hc g (bounds _ hp).1 (gap _ hp _ g))
  have cover : D ⊆ interior I ∪ Kᶜ := by
    intro p hp
    by_cases hk : p ∈ K
    · obtain ⟨t,g,_⟩ := hk
      exact .inl (op ⟨hp,t,g⟩)
    · exact .inr hk
  intro p hp
  by_contra hf
  have hk : p ∈ Kᶜ := by rintro ⟨t,g,-⟩; exact hf ⟨_,g⟩
  obtain ⟨q,hq,hg⟩ := hex
  obtain ⟨p,hp,hi,hn⟩ := hD _ _ isOpen_interior hK.isOpen_compl cover
    ⟨_,hq,op ⟨hq,hg⟩⟩ ⟨p,hp,hk⟩
  obtain ⟨t,g⟩ := interior_subset hi
  exact hn ⟨_,g,h.age_bound g hd (bounds _ hp).2⟩

end Fine

def laneZ (ε : ℝ) : Lane → ℝ
  | none => 2
  | some _ => ε

/-- Corridor in moving displacement and square-root momentum. -/
def corridor (b : ℝ) : Lane → Set (ℝ × ℝ)
  | none => {p | p.2 ∈ Icc (3/2) 10000}
  | some i => {p | b*(sign i * p.1) ≤ 20000*p.2 ∧ p.2 ≤ 10*(sign i * p.1)}

def slope (b x q : ℝ) : Prop := |q| ∈ Icc (b*|x|) (2*|x|)

def window (b : ℝ) : Lane → Set ℝ
  | none => {E | |E| ∈ Icc (7/10) 20000}
  | some _ => {E | b/20 ≤ |E| ∧ b*|E| ≤ 50000}

lemma closed_corridor (b : ℝ) (l : Lane) : IsClosed (corridor b l) := by
  cases l
  · exact isClosed_Icc.preimage continuous_snd
  · rw [corridor,ofPred_and]
    apply IsClosed.inter <;> apply isClosed_le <;> fun_prop

lemma convex_corridor (b : ℝ) (l : Lane) : Convex ℝ (corridor b l) := by
  intro x hx y hy m n hm hn h
  cases l
  · exact convex_Icc _ _ hx hy hm hn h
  · simp only [corridor,mem_ofPred_eq, Prod.fst_add,Prod.snd_add, Prod.smul_fst,Prod.smul_snd,
      smul_eq_mul] at *
    constructor
    · rarith [hx.1*hm,hy.1*hn]
    · rarith [hx.2*hm,hy.2*hn]

variable {q z : ℝ}

lemma energy_mul (q : ℝ) (hz : 0 < z) :
    |Radial.energy q z| * z = |z^2/2-q| := by
  rw [Radial.energy,abs_div,abs_of_pos hz, div_mul_cancel₀ _ hz.ne']

lemma energy_est (q : ℝ) (hz : 0 < z) :
    let c := |Radial.energy q z|
    c*z ≤ z^2/2 + |q| ∧ z^2/2 - |q| ≤ c*z ∧ |q| ≤ c*z + z^2/2 := by
  dsimp
  rw [energy_mul q hz]
  have he := sq_nonneg z
  exact ⟨abs_le.mpr (by constructor <;> rarith [neg_abs_le q,le_abs_self q,he]),
    by rarith [le_abs_self (z^2/2-q), le_abs_self q], by
      rw [abs_le]
      constructor
      · rarith [le_abs_self (z^2/2-q),he]
      · rarith [neg_abs_le (z^2/2-q)]⟩

lemma slope.base (hq : slope b (sign i*ε) q) (h : Small b ε) :
    |q| ∈ Icc (b*ε) (2*ε) := by unfold slope at hq; rwa [h.abs_edge] at hq

namespace Small

variable (h : Small b ε)
include h

lemma slow' : M b * ε ≤ b/100 := by
  have h1 := Real.one_le_exp (by rarith [h.T100] : 0 ≤ 3*T b)
  have h2 : M b ≤ M b^2 := by rarith [sq_nonneg (M b - 1), M_big h.bnd]
  rarith [h.slow, h1 * sq_nonneg (M b) * h.pos, h2 * h.pos]

lemma bM : 100000000 ≤ b*M b := by rarith [M_mul h.bnd.1, h.bnd.2 * h.bnd.1 * h.Mpos]

lemma on_corridor (hx : |x| ≤ 2*ε) (hq : slope b x q)
    (hz : 0 < z) (hn : Band q z) : ∃ l, (x,z) ∈ interior (corridor b l) := by
  have hq' : q ≤ 20 := by rarith [le_abs_self q,hq.2,hx,h.tiny]
  by_cases hfast : 3/2 < z
  · refine ⟨none, mem_interior_iff_mem_nhds.mpr ?_⟩
    exact continuous_snd.continuousAt (Icc_mem_nhds hfast (hn.upper hq'))
  obtain ⟨i,e⟩ := sign_exists x
  refine ⟨some i, mem_interior_iff_mem_nhds.mpr ?_⟩
  rw [corridor,ofPred_and]
  have ev {f g : ℝ × ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (he : f (x,z) < g (x,z)) :
      {p | f p ≤ g p} ∈ 𝓝 (x,z) :=
    mem_of_superset ((isOpen_lt hf hg).mem_nhds he) (fun p hp => show f p ≤ g p from le_of_lt hp)
  refine inter_mem (ev (by fun_prop) (by fun_prop) ?_) (ev (by fun_prop) (by fun_prop) ?_)
  · dsimp; rw [e]; rarith [hn.gap hq', hz, hq.1]
  · dsimp; rw [e]
    rarith [(energy_est q hz).1, energy_mul q hz, hn.1, not_lt.mp hfast * hz,hz,hq.2]

lemma tail_corridor (hc : (x,z) ∈ corridor b (some i)) :
    0 ≤ sign i * x ∧ 0 ≤ z ∧ |x| = sign i * x := by
  have hm : 0 ≤ sign i*x := by
    by_contra! hx
    rarith [hc.1,hc.2,hx,h.bnd.2 * hx]
  exact ⟨hm,by rarith [hc.1, h.bnd.1 * hm], by rw [← abs_sign i,abs_of_nonneg hm]⟩

lemma corridor_z (hc : (x,z) ∈ corridor b l) (hx : |x| ≤ 2*ε) : z ∈ Icc 0 10000 := by
  cases l with
  | none => exact ⟨by rarith [hc.1], hc.2⟩
  | some i =>
    obtain ⟨-,hz,e⟩ := h.tail_corridor hc
    exact ⟨hz, by rarith [hc.2,hx,e,h.tiny]⟩

lemma corridor_side (hc : (sign i * ε,z) ∈ corridor b (some j)) : j = i := by
  have e := (h.tail_corridor hc).2.2
  rw [h.abs_edge] at e
  exact sign_eq h.pos (by rarith [e * sign j, sign_inv j (sign i * ε)])

lemma seed (a : Side) (l : Lane) :
    ε ≤ laneZ ε l ∧ (sign (side a l)*ε,laneZ ε l) ∈ corridor b l := by
  cases l with
  | none =>
    change ε ≤ 2 ∧ (2:ℝ) ∈ Icc (3/2) 10000
    exact ⟨by rarith [h.tiny], by constructor <;> rarith⟩
  | some i =>
    change ε ≤ ε ∧ b*(sign i*(sign i*ε)) ≤ 20000*ε ∧ ε ≤ 10*(sign i*(sign i*ε))
    rw [sign_inv]
    exact ⟨le_rfl, by rarith [h.bε_le,h.pos], by rarith [h.pos]⟩

lemma base_momentum (hc : (sign i * ε,z) ∈ corridor b l) :
    z ∈ Ioo (lo b ε l) (hi b ε l) := by
  cases l with
  | none =>
    change 1 < z ∧ z < M b * 1
    exact ⟨by rarith [hc.1], by rarith [hc.2,M_big h.bnd]⟩
  | some j =>
    have e := (h.tail_corridor hc).2.2
    rw [h.abs_edge] at e
    simp only [corridor,mem_ofPred_eq] at hc
    change ε / M b < z ∧ z < M b * ε
    constructor
    · rw [div_lt_iff₀ h.Mpos]
      rarith [hc.1 * h.Mpos, e * (b*M b), h.bM * h.pos,h.pos]
    · rarith [hc.2,e,M_big h.bnd * h.pos,h.pos]

lemma range_interior (hz : z ∈ Ioo (lo b ε l) (hi b ε l)) :
    z^2 ∈ interior (rangeU b ε l) := by
  rw [rangeU,interior_Icc]
  exact ⟨pow_lt_pow_left₀ hz.1 (h.lo_pos _).le (by decide),
    pow_lt_pow_left₀ hz.2 ((h.lo_pos _).trans hz.1).le (by decide)⟩

lemma sqrt_range (hu : u ∈ rangeU b ε l) :
    √u ∈ Icc (lo b ε l) (hi b ε l) := by
  have hl := Real.sqrt_le_sqrt hu.1
  have hr := Real.sqrt_le_sqrt hu.2
  rw [Real.sqrt_sq (h.lo_pos _).le] at hl
  rw [Real.sqrt_sq (h.hi_mem _).1.le] at hr
  exact ⟨hl,hr⟩

lemma energy_corridor (hx : |x| ≤ 2*ε) (hq : slope b x q)
    (hz : 0 < z) (hc : (x,z) ∈ corridor b l) :
    Radial.energy q z ∈ window b l := by
  obtain ⟨h1,h2,h3⟩ := energy_est q hz
  have hu : |q| ≤ 4*ε := by rarith [hq.2,hx]
  cases l with
  | none =>
    constructor
    · apply le_of_mul_le_mul_right ?_ hz
      rarith [h2,hc.1 * hz,hc.1,hu,h.tiny]
    · apply le_of_mul_le_mul_right ?_ hz
      rarith [h1,hc.2 * hz,hc.1,hu,h.tiny]
  | some i =>
    have e := (h.tail_corridor hc).2.2
    have hs : z ≤ b/100 := by
      rarith [hc.2,hx,e,h.slow',M_big h.bnd * h.pos,h.pos]
    constructor
    · apply le_of_mul_le_mul_right ?_ hz
      rarith [hs*hz,h3,hq.1,hc.2 * h.bnd.1,e*b, h.bnd.1 * hz]
    · apply le_of_mul_le_mul_right ?_ hz
      have hz' : z ≤ 1 := by rarith [hs,h.bnd.2]
      rarith [h.bnd.1 * h1,h.bnd.1 * hq.2,e*b,hc.1,hz' * h.bnd.1 * hz,h.bnd.2 * hz,hz]

lemma energy_gap (hq : slope b (sign i*ε) q)
    (hz : z ∈ Icc (lo b ε l) (hi b ε l)) (he : Radial.energy q z ∈ window b l) :
    z ∈ Ioo (lo b ε l) (hi b ε l) := by
  have hp := (h.lo_pos l).trans_le hz.1
  obtain ⟨hl,hu⟩ := hq.base h
  obtain ⟨h1,h2,h3⟩ := energy_est q hp
  cases l with
  | none =>
    change z ∈ Icc 1 (M b * 1) at hz
    change z ∈ Ioo 1 (M b * 1)
    constructor
    · by_contra! hf
      rarith [he.1 * hp,h1,hf*hp,hz.1,hu,h.tiny]
    · by_contra! hf
      have hx : 100000000 ≤ z := by rarith [M_big h.bnd,hf]
      rarith [he.2 * hp,h2,hx*hp,hx,hu,h.tiny]
  | some j =>
    change z ∈ Icc (ε/M b) (M b * ε) at hz
    change z ∈ Ioo (ε/M b) (M b * ε)
    have hs := hz.2.trans h.slow'
    constructor
    · have hs' : z ≤ 1 := by rarith [hs,h.bnd.2]
      have hf : b^2*ε ≤ 100000*z := by
        rarith [hl*h.bnd.1,h3*h.bnd.1,he.2 * hp,hs' * h.bnd.1 * hp,h.bnd.2 * hp, hp]
      rw [div_lt_iff₀ h.Mpos]
      rarith [hf * h.Mpos,M_mul h.bnd.1 * ε,h.pos]
    · by_contra! hf
      rarith [he.1*hp,h1,hu,hs*hp,hf*h.bnd.1,h.bM*h.pos,h.pos]

end Small

lemma Fine.cover {τ : ℝ → ℝ} (h : Fine b ε C B v) (hc : ContDiff ℝ 1 C) (a : Side)
    (hτ : Continuous τ) {d : ℝ} (hd : d ∈ Ioc 0 ε)
    (gap : ∀ x z, |x| ≤ 2*ε → d ≤ z → (x,z) ∈ corridor b l →
      ∀ t, Hit b ε C a v ((τ x, C (τ x) + x), z^2) l t →
        v.U ((τ x, C (τ x) + x), z^2) t ∈ interior (rangeU b ε l))
    (hx : |x| ≤ 2*ε) (hz : d ≤ z) (hcorr : (x,z) ∈ corridor b l) :
    ∃ t, Hit b ε C a v ((τ x, C (τ x) + x), z^2) l t := by
  let D := (Icc (-(2*ε)) (2*ε) ×ˢ Ici d) ∩ corridor b l
  have hD : Convex ℝ D :=
    ((convex_Icc _ _).prod (convex_Ici _)).inter (convex_corridor ..)
  let f (w : ℝ × ℝ) : Phase := ((τ w.1,C (τ w.1) + w.1),w.2^2)
  have hf : Continuous f := by have := hc.continuous; unfold f; fun_prop
  refine h.persist_path hc (hD.isPreconnected.image _ hf.continuousOn)
    (pow_pos hd.1 2) ?_ ?_ ?_ _ ⟨(x,z), ⟨⟨abs_le.mp hx,hz⟩,hcorr⟩,rfl⟩
  · rintro _ ⟨⟨x,z⟩,⟨⟨hx,hz⟩,_⟩,rfl⟩
    simpa [here,f] using And.intro (abs_le.mpr hx) (pow_le_pow_left₀ hd.1.le hz 2)
  · obtain ⟨hs,hg⟩ := h.seed a l
    refine ⟨_,⟨_,⟨⟨abs_le.mp ?_,hd.2.trans hs⟩,hg⟩,rfl⟩,_,h.self rfl
      (interior_subset (h.range_interior (h.base_momentum hg)))⟩
    rw [h.abs_edge]
    rarith [h.pos]
  · rintro _ ⟨⟨x,z⟩,⟨⟨hx,hz⟩,hg⟩,rfl⟩
    exact gap _ _ (abs_le.mpr hx) hz hg

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Adia.Strip
