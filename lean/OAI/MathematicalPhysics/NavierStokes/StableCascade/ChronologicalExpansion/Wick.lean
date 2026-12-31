module

public import OAI.Analysis.AsymptoticField.DirectionalJets
public import OAI.Analysis.AsymptoticField.Ultrametric
public import OAI.Analysis.AsymptoticField.Vector
public import OAI.Analysis.AsymptoticField.SeparatedParameters.Definition
public import OAI.Analysis.AsymptoticField.VectorOps
public import OAI.Analysis.AsymptoticField.VectorIdentities
public import OAI.Analysis.AsymptoticField.Taylor
import OAI.Analysis.AsymptoticField.Glue


open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.ChronologicalExpansion
open Analysis.AsymptoticField Set Function
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

abbrev Plume := AsymptoticVector3 → AsymptoticVector3

/-- Field with first variation. -/
abbrev Flame := AsymptoticVector3 → AsymptoticVector3 × AsymptoticVector3

/-- Ordinary component. -/
abbrev stem (z : Flame) (u : AsymptoticVector3) := (z u).1

/-- Variation. -/
abbrev tip (z : Flame) (u : AsymptoticVector3) := (z u).2

/-- Pair up fields as value and variation. -/
abbrev light (z z' : Plume) (u : AsymptoticVector3) := (z u, z' u)

/-- Weighted norm for dual numbers. Weight on variation (second entry). -/
def dm {E : Type*} [Norm E] (d : ℝ) (x : E × E) : ℝ := max ‖x.1‖ (d * ‖x.2‖)

abbrev wickRadius [p : Params] (a : ℝ) := Real.exp (a * p.S 146)

abbrev pitch : Set AsymptoticVector3 := {v | ‖v‖ ≤ 1}

/-- Smooth with a unit-pitch bound. No particular cost specified;
reprice at local value sup by `Soft.reprice`. -/
abbrev Soft (S : Set AsymptoticVector3) (z : Plume) := JReg S pitch z

section
variable [Params]

/-- Sharp ball housing support. -/
def tight : Set AsymptoticVector3 := {u | ‖u‖ ≤ wickRadius 0.25}

/-- Buffer ball for velocities. -/
def buffer : Set AsymptoticVector3 := {u | ‖u‖ < wickRadius 0.30}

/-- Packet vorticity: smooth, tightly supported and solenoidal. -/
structure Wick (z : Plume) : Prop extends Soft univ z where
  out : ∀ ⦃u⦄, u ∉ tight → z u = 0
  closed : ∀ u, cdiv univ z u = 0

/-- Dual Wick. -/
structure Lit (z : Flame) : Prop where
  stem : Wick (stem z)
  tip : Wick (tip z)

abbrev Air (v : Plume) : Prop := Soft buffer v

/-- Admissible dual velocity. No support condition; unit pitch on the buffer suffices. -/
structure Gas (v : Flame) : Prop where
  stem : Air (stem v)
  tip : Air (tip v)

/-- Weighted price bound (on the tight ball). -/
def Price (d : ℝ) (z : Flame) (B : ℝ) := ∀ u ∈ tight, dm d (z u) ≤ B

/-- Best price (use only on bounded fields or if `Lit` or `Gas`). -/
def price (d : ℝ) (z : Flame) : ℝ := ⨆ u : tight, dm d (z u)

/-- Single-component price bound. -/
def WickBound (z : Plume) (B : ℝ) := ∀ u ∈ tight, ‖z u‖ ≤ B

end

/-- Lie derivative via curl of cross product (no solenoidality needed on `v`). -/
def lie (v z : Plume) := ccurl univ (fun u => z u ⨯₃ v u)

/-- Dual Lie derivative. -/
def burn (v z : Flame) : Flame :=
  light (lie (stem v) (stem z)) (lie (stem v) (tip z) + lie (tip v) (stem z))

/-- Covariance-contracted Laplacian. -/
def diffuse (A : AsymptoticMatrix3) (z : Plume) : Plume :=
  ∑ i, ∑ j, A i j • dirDerivWithin univ (asymptoticUnitVec i)
    (dirDerivWithin univ (asymptoticUnitVec j) z)

/-- Dual diffusion. -/
def melt (A : AsymptoticMatrix3 × AsymptoticMatrix3) (z : Flame) : Flame :=
  light (diffuse A.1 (stem z)) (diffuse A.1 (tip z) + diffuse A.2 (stem z))

/-- Dual generator. -/
def sear (v : Flame) (A : AsymptoticMatrix3 × AsymptoticMatrix3)
    (z : Flame) : Flame := melt A z - burn v z

/-! ### Dual norm -/

section dm
omit [Scale]
variable {E : Type*} [NormedAddCommGroup E]
variable {d B : ℝ} {x y : E × E}

lemma norm_fst_le_dm (d : ℝ) (x : E × E) : ‖x.1‖ ≤ dm d x := le_max_left ..

lemma dm_nonneg (d : ℝ) (x : E × E) : 0 ≤ dm d x :=
  (norm_nonneg _).trans (norm_fst_le_dm d x)

lemma mul_norm_snd_le_dm (d : ℝ) (x : E × E) : d * ‖x.2‖ ≤ dm d x := le_max_right ..

lemma dm_le_iff (hd : 0 < d) :
    dm d x ≤ B ↔ ‖x.1‖ ≤ B ∧ ‖x.2‖ ≤ B / d := by
  rw [dm, max_le_iff, le_div_iff₀' hd]

@[simp] lemma dm_zero (d : ℝ) : dm (E := E) d 0 = 0 := by simp [dm]

@[simp] lemma dm_one (x : E × E) : dm 1 x = ‖x‖ := by rw [Prod.norm_def, dm, one_mul]

@[simp] lemma dm_neg (d : ℝ) (x : E × E) : dm d (-x) = dm d x := by simp [dm]

lemma dm_le_zero_iff (hd : 0 < d) : dm d x ≤ 0 ↔ x = 0 := by
  rw [dm_le_iff hd, zero_div, norm_le_zero_iff, norm_le_zero_iff]
  rw [Prod.ext_iff]
  rfl

lemma dm_mono {d' : ℝ} (h : d ≤ d') (x : E × E) : dm d x ≤ dm d' x :=
  max_le_max le_rfl (mul_le_mul_of_nonneg_right h (norm_nonneg _))

lemma dm_smul {R : Type*} [NormedField R] [NormedSpace R E]
    (a : R) (d : ℝ) (x : E × E) : dm d (a • x) = ‖a‖ * dm d x := by
  rw [dm, dm, Prod.smul_fst, Prod.smul_snd, norm_smul, norm_smul, mul_left_comm d,
    mul_max_of_nonneg _ _ (norm_nonneg a)]

variable [IsUltrametricDist E]

lemma dm_add_le (hx : dm d x ≤ B) (hy : dm d y ≤ B) : dm d (x + y) ≤ B := by
  refine max_le (um_add ((norm_fst_le_dm _ _).trans hx) ((norm_fst_le_dm _ _).trans hy)) ?_
  by_cases hd : 0 < d
  · exact (le_div_iff₀' hd).mp (um_add ((dm_le_iff hd).mp hx).2 ((dm_le_iff hd).mp hy).2)
  exact (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hd) (norm_nonneg _)).trans
    ((dm_nonneg _ _).trans hx)

lemma dm_sub_le (hx : dm d x ≤ B) (hy : dm d y ≤ B) : dm d (x - y) ≤ B := by
  rw [sub_eq_add_neg]
  exact dm_add_le hx ((dm_neg ..).le.trans hy)

end dm

section
open Filter Metric Topology

variable {S T : Set AsymptoticVector3} {z y v : Plume}
  {A B d : ℝ} {x x' : Flame} {u : AsymptoticVector3}

/-! ### Soft fields -/

lemma Soft.mono (h : Soft S z) (ht : T ⊆ S) : Soft T z :=
  ⟨h.reg.mono ht, h.jetNorm.imp fun _ j u hu => j u (ht hu)⟩

lemma Soft.smul (h : Soft S z) (a : 𝓡) : Soft S (a • z) := by
  obtain ⟨_, j⟩ := h.jetNorm
  exact ⟨(RegularOn.const a).smul h.reg, _, fun u hu => (JetBound.const a).smul (j u hu)⟩

lemma Soft.cross (h : Soft S z) (g : Soft S y) : Soft S (fun u => z u ⨯₃ y u) := by
  obtain ⟨_, j⟩ := h.jetNorm
  obtain ⟨_, k⟩ := g.jetNorm
  exact ⟨h.reg.cross g.reg, _, fun u hu => (j u hu).cross (k u hu)⟩

lemma pitch_mem : pitch ∈ 𝓝 0 :=
  um_box_mem_nhds zero_lt_one

lemma asymptoticUnitVec_pitch (i : Fin 3) :
    asymptoticUnitVec i ∈ pitch := (norm_asymptoticUnitVec i).le

/-- Reprice derivative bounds at regional value sup. -/
lemma Soft.reprice (h : Soft S z) (hs : IsOpen S) (ht : T ⊆ S)
    (hw : JetThick T pitch) (hb : ∀ u ∈ T, ‖z u‖ ≤ B) :
    ∀ u ∈ T, JetBound pitch z u B := by
  obtain ⟨_, j⟩ := h.jetNorm
  exact h.reg.interp hs ht hw.step (fun u hu => j u (ht hu)) hb

variable [p : Params]

/-! ### Geometry and gluing -/

omit [Scale] in
lemma wickRadius_mono : StrictMono wickRadius :=
  fun _ _ h => Real.exp_strictMono (mul_lt_mul_of_pos_right h (p.S_pos _))

lemma zero_mem_tight : 0 ∈ tight := by
  show ‖(0 : AsymptoticVector3)‖ ≤ wickRadius 0.25
  rw [norm_zero]
  exact (Real.exp_pos _).le

lemma tight_subset_buffer : tight ⊆ buffer :=
  fun _ hu => lt_of_le_of_lt hu (wickRadius_mono (by norm_num))

lemma tight_closed : IsClosed tight := isClosed_le continuous_norm continuous_const

lemma buffer_open : IsOpen buffer := isOpen_lt continuous_norm continuous_const

lemma pitch_tight : JetThick tight pitch := by
  intro u hu v hv t ht
  have hr : 1 ≤ wickRadius 0.25 := Real.one_le_exp (mul_nonneg (by norm_num) (p.S_pos _).le)
  exact step_box hu (hv.trans hr) ht.le

lemma tight_open : IsOpen tight := pitch_tight.isOpen pitch_mem

lemma exists_mask {b : ℝ} (hb : wickRadius 0.25 < b) :
    ∃ χ : AsymptoticVector3 → 𝓡, Regular χ ∧ (∀ ⦃u⦄, χ u ≠ 0 → u ∈ ball 0 b) ∧
      (∀ ⦃u⦄, χ u ≠ 1 → u ∉ tight) := by
  obtain ⟨r, h₁, h₂⟩ := exists_between hb
  obtain ⟨χ, reg, _, nz, one⟩ := exists_ballCut (0 : AsymptoticVector3) ((Real.exp_pos _).trans h₁)
  exact ⟨χ, reg, fun _ h => closedBall_subset_ball h₂ (nz h),
    fun u h hu => h (one u (mem_ball_zero_iff.mpr (lt_of_le_of_lt hu h₁)))⟩

lemma buffer_eq_ball : buffer = ball 0 (wickRadius 0.30) :=
  Set.ext fun _ => mem_ball_zero_iff.symm

omit [Scale] in
lemma buffer_gap : wickRadius 0.25 < wickRadius 0.30 := wickRadius_mono (by norm_num)

lemma eventually_out {E : Type*} [Zero E] {f : AsymptoticVector3 → E}
    (h : ∀ ⦃u⦄, u ∉ tight → f u = 0) (hu : u ∉ tight) :
    f =ᶠ[𝓝 u] (fun _ => 0) :=
  mem_of_superset (tight_closed.isOpen_compl.mem_nhds hu) fun _ hv => h hv

/-- Zero-extension of tightly supported fields. -/
lemma Soft.extend (h : Soft buffer z) (hout : ∀ ⦃u⦄, u ∉ tight → z u = 0) : Soft univ z := by
  obtain ⟨B, j⟩ := h.jetNorm
  refine ⟨?_, B, fun u _ => ?_⟩
  · obtain ⟨χ, reg, inside, outside⟩ := (buffer_eq_ball.symm ▸ exists_mask buffer_gap)
    exact regularOn_split_mask uniqueDiffOn_univ reg.ni reg.continuousOn
      (h.reg.mono fun _ hu => inside hu.2)
      ((RegularOn.const _).congr fun _ hu => hout (outside hu.2))
  · by_cases hu : u ∈ tight
    · exact j _ (tight_subset_buffer hu)
    refine ((JetBound.const _).mono ?_).congr (eventually_out hout hu)
    rw [norm_zero]
    exact (j _ (tight_subset_buffer zero_mem_tight)).nonneg

lemma Wick.air (h : Wick z) : Air z := Soft.mono h.toJReg (subset_univ _)

lemma Lit.gas (h : Lit x) : Gas x := ⟨h.stem.air, h.tip.air⟩

/-! ### Wick operations -/

lemma Wick.atPt (h : Wick z) (u) : RegularAt z u := h.reg.regAt univ_mem

lemma Wick.zero : Wick 0 := ⟨JReg.zero, fun _ _ => rfl, fun _ => cdiv_const ..⟩

lemma Wick.add (h : Wick z) (g : Wick y) : Wick (z + y) :=
  ⟨h.toJReg.add g.toJReg, fun _ hu => by rw [Pi.add_apply, h.out hu, g.out hu, add_zero],
   fun u => ((h.atPt u).cdiv_add (g.atPt u)).trans (by rw [h.closed, g.closed, add_zero])⟩

lemma Wick.smul (h : Wick z) (a : 𝓡) : Wick (a • z) := by
  refine ⟨Soft.smul h.toJReg a, fun _ hu => by rw [Pi.smul_apply, h.out hu, smul_zero], fun u => ?_⟩
  exact (cdiv_smul_post _ a u).trans (by rw [h.closed, smul_zero])

lemma Wick.neg (h : Wick z) : Wick (-z) := by rw [← neg_one_smul 𝓡]; exact h.smul _

lemma Wick.sub (h : Wick z) (g : Wick y) : Wick (z - y) := by
  rw [sub_eq_add_neg]; exact h.add g.neg

lemma Wick.diff (h : Wick z) {v} (hv : v ∈ pitch) : Wick (dirDerivWithin univ v z) := by
  refine ⟨h.toJReg.cd isOpen_univ hv, fun u hu => ?_, fun u => ?_⟩
  · change cds univ [v] z u = 0
    rw [cds_congr_nhds (eventually_out h.out hu)]
    exact dirDerivWithin_const ..
  · rw [← (h.atPt u).dirDerivWithin_cdiv, show cdiv univ z =
      (fun _ => 0) from funext h.closed, dirDerivWithin_const]

lemma Wick.sum {ι : Type*} {s : Finset ι} {f : ι → Plume} (h : ∀ i ∈ s, Wick (f i)) :
    Wick (∑ i ∈ s, f i) := Finset.sum_induction _ Wick (fun _ _ => Wick.add) Wick.zero h

lemma Lit.zero : Lit 0 := ⟨Wick.zero, Wick.zero⟩

lemma Lit.add (h : Lit x) (g : Lit x') : Lit (x + x') :=
  ⟨h.stem.add g.stem, h.tip.add g.tip⟩

lemma Lit.neg (h : Lit x) : Lit (-x) := ⟨h.stem.neg, h.tip.neg⟩

lemma Lit.sub (h : Lit x) (g : Lit x') : Lit (x - x') := by
  rw [sub_eq_add_neg]; exact h.add g.neg

lemma Lit.smul (h : Lit x) (a : 𝓡) : Lit (a • x) := ⟨h.stem.smul a, h.tip.smul a⟩

lemma Gas.zero : Gas 0 := ⟨JReg.zero, JReg.zero⟩

lemma Gas.add (h : Gas x) (g : Gas x') : Gas (x + x') :=
  ⟨h.stem.add g.stem, h.tip.add g.tip⟩

lemma Gas.neg (h : Gas x) : Gas (-x) := ⟨h.stem.neg, h.tip.neg⟩

lemma Gas.sub (h : Gas x) (g : Gas x') : Gas (x - x') := by
  rw [sub_eq_add_neg]; exact h.add g.neg

lemma Gas.smul (h : Gas x) (a : 𝓡) : Gas (a • x) := ⟨h.stem.smul a, h.tip.smul a⟩

lemma Lit.reg (h : Lit x) : Regular x := h.stem.reg.prod h.tip.reg

lemma Gas.reg (h : Gas x) : RegularOn x buffer := h.stem.reg.prod h.tip.reg

lemma Lit.out (h : Lit x) (hu : u ∉ tight) : x u = 0 :=
  Prod.ext (h.stem.out hu) (h.tip.out hu)

/-! ### Prices -/

lemma WickBound.nonneg (h : WickBound z B) : 0 ≤ B :=
  (norm_nonneg _).trans (h _ zero_mem_tight)

lemma WickBound.zero (h : 0 ≤ B) : WickBound 0 B := fun _ _ => (norm_zero).le.trans h

lemma WickBound.mono (h : WickBound z A) (h' : A ≤ B) : WickBound z B :=
  fun u hu => (h u hu).trans h'

lemma price_pair_iff (hd : 0 < d) :
    Price d x B ↔ WickBound (stem x) B ∧ WickBound (tip x) (B / d) := by
  unfold Price WickBound
  simp_rw [dm_le_iff hd, forall_and]

lemma Price.nonneg (h : Price d x B) : 0 ≤ B :=
  (dm_nonneg ..).trans (h _ zero_mem_tight)

lemma Price.mono (h : Price d x A) (h' : A ≤ B) : Price d x B :=
  fun u hu => (h u hu).trans h'

lemma Price.stem (h : Price d x B) : WickBound (stem x) B :=
  fun u hu => (norm_fst_le_dm ..).trans (h u hu)

lemma Price.tip (h : Price d x B) (hd : 0 < d) : WickBound (tip x) (B / d) :=
  ((price_pair_iff hd).mp h).2

lemma Price.mono_weight {d' : ℝ} (h : Price d x B) (hd : d' ≤ d) : Price d' x B :=
  fun u hu => (dm_mono hd _).trans (h u hu)

lemma Price.zero (h : 0 ≤ B) : Price d 0 B := fun _ _ => (dm_zero d).le.trans h

lemma Price.neg (h : Price d x B) : Price d (-x) B :=
  fun u hu => (dm_neg ..).le.trans (h u hu)

lemma Price.add (h : Price d x B) (g : Price d x' B) : Price d (x + x') B :=
  fun u hu => dm_add_le (h u hu) (g u hu)

lemma Price.sub (h : Price d x B) (g : Price d x' B) : Price d (x - x') B :=
  fun u hu => dm_sub_le (h u hu) (g u hu)

lemma Price.smul (h : Price d x B) (a : 𝓡) : Price d (a • x) (‖a‖ * B) :=
  fun u hu => (dm_smul ..).le.trans (mul_le_mul_of_nonneg_left (h u hu) (norm_nonneg _))

lemma Price.all (h : Price d x B) (hx : Lit x) (u) : dm d (x u) ≤ B := by
  by_cases hu : u ∈ tight
  · exact h u hu
  · rw [hx.out hu, dm_zero]
    exact h.nonneg

lemma Price.eq_zero (h : Price d x 0) (hd : 0 < d) (hx : Lit x) : x = 0 :=
  funext fun u => (dm_le_zero_iff hd).mp (h.all hx u)

lemma Price.price_le (h : Price d x B) : price d x ≤ B :=
  letI : Nonempty tight := ⟨⟨_, zero_mem_tight⟩⟩
  ciSup_le fun u => h _ u.2

lemma Price.best (h : Price d x B) : Price d x (price d x) := by
  intro u hu
  exact le_ciSup (f := fun u : tight => dm d (x u)) ⟨B, forall_mem_range.mpr fun u => h _ u.2⟩
    ⟨u, hu⟩

lemma Soft.exists_wickBound (hz : Air z) : ∃ B, WickBound z B :=
  hz.jetNorm.imp fun _ j u hu => (j u (tight_subset_buffer hu)).norm

lemma Gas.best (hx : Gas x) (d) : Price d x (price d x) := by
  obtain ⟨A, h⟩ := hx.stem.exists_wickBound
  obtain ⟨B, g⟩ := hx.tip.exists_wickBound
  refine Price.best (B := max A (|d| * B)) (fun u hu => ?_)
  exact max_le_max (h u hu) (mul_le_mul (le_abs_self _) (g u hu) (norm_nonneg _) (abs_nonneg _))

lemma Lit.best (hx : Lit x) (d) : Price d x (price d x) := hx.gas.best d

lemma Soft.jet_tight (hz : Air z) (hb : WickBound z B) (u) (hu : u ∈ tight) :
    JetBound pitch z u B := hz.reprice buffer_open tight_subset_buffer pitch_tight hb u hu

lemma Soft.jet_all (hz : Soft univ z) (hout : ∀ ⦃u⦄, u ∉ tight → z u = 0)
    (hb : WickBound z B) (u) : JetBound pitch z u B := by
  refine hz.reprice isOpen_univ Subset.rfl JetThick.univ (fun v _ => ?_) u trivial
  by_cases hv : v ∈ tight
  · exact hb v hv
  · rw [hout hv, norm_zero]
    exact hb.nonneg

lemma Wick.jet_all (hz : Wick z) (hb : WickBound z B) (u) : JetBound pitch z u B :=
  Soft.jet_all hz.toJReg hz.out hb u

lemma WickBound.diff (hb : WickBound z B) (hz : Air z) {v} (hv : v ∈ pitch) :
    WickBound (dirDerivWithin univ v z) B := fun u hu => ((hz.jet_tight hb u hu).cd hv).norm

end

/-!
## Wick operators

The packet generator is diffusion minus Lie. The Lie derivative also
provides the insertion operators (Paper IV §CA). These are dual-linear
operators on Wick fields, composed through legs. We use `Torch` for the
unpriced operator and separately `Watt` as price bound.
-/

lemma light_add (x y z w : Plume) : light (x + y) (z + w) = light x z + light y w := rfl

lemma light_smul (a : 𝓡) (x y : Plume) : light (a • x) (a • y) = a • light x y := rfl

lemma stem_add (X Y : Flame) : stem (X + Y) = stem X + stem Y := rfl

lemma stem_smul (a : 𝓡) (X : Flame) : stem (a • X) = a • stem X := rfl

lemma tip_add (X Y : Flame) : tip (X + Y) = tip X + tip Y := rfl

lemma tip_smul (a : 𝓡) (X : Flame) : tip (a • X) = a • tip X := rfl

/-- Multiply by the dual variable. -/
def flick (z : Flame) : Flame := light 0 (stem z)

lemma flick_add (x y : Flame) : flick (x + y) = flick x + flick y :=
  funext fun _ => Prod.ext (zero_add _).symm rfl

lemma flick_sub (x y : Flame) : flick (x - y) = flick x - flick y :=
  funext fun _ => Prod.ext (sub_zero _).symm rfl

lemma flick_smul (a : 𝓡) (x : Flame) : flick (a • x) = a • flick x :=
  funext fun _ => Prod.ext (smul_zero _).symm rfl

variable {z y v w : Plume} {X Y V W : Flame}
  {G H : AsymptoticMatrix3 × AsymptoticMatrix3} {g h : AsymptoticMatrix3}
variable {d A B C : ℝ} {u : AsymptoticVector3}

/-! ### Single operators -/

/-- Product inside Lie. -/
def stir (v z : Plume) : Plume := fun u => z u ⨯₃ v u

lemma jet_curl (hz : JetBound pitch z u B) : JetBound pitch (ccurl univ z) u B :=
  JetBound.pi hz.nonneg fun _ => by
    simp_rw [ccurl_apply]
    exact (((hz.cd (asymptoticUnitVec_pitch _)).apply _).sub
      ((hz.cd (asymptoticUnitVec_pitch _)).apply _)).mono (max_self _).le

lemma jet_lie (hv : JetBound pitch v u A) (hz : JetBound pitch z u B) :
    JetBound pitch (lie v z) u (A * B) :=
  jet_curl ((hz.cross hv).mono (mul_comm ..).le)

private lemma jet_sum {ι : Type} {s : Finset ι} {f : ι → Plume} (hb : 0 ≤ B)
    (hf : ∀ i ∈ s, JetBound pitch (f i) u B) : JetBound pitch (∑ i ∈ s, f i) u B := by
  rw [show ∑ i ∈ s, f i = (fun x => ∑ i ∈ s, f i x) from funext fun _ => Finset.sum_apply ..]
  exact JetBound.sum hb hf

lemma jet_diffuse (hg : ‖g‖ ≤ A) (hz : JetBound pitch z u B) :
    JetBound pitch (diffuse g z) u (A * B) := by
  have hc := mul_nonneg ((norm_nonneg _).trans hg) hz.nonneg
  exact jet_sum hc fun i _ => jet_sum hc fun j _ =>
    ((JetBound.const _).mono ((Matrix.norm_entry_le_entrywise_sup_norm g).trans hg)).smul
      ((hz.cd (asymptoticUnitVec_pitch j)).cd (asymptoticUnitVec_pitch i))

lemma diffuse_add_left (g h : AsymptoticMatrix3) (z : Plume) :
    diffuse (g + h) z = diffuse g z + diffuse h z := by
  simp only [diffuse, Matrix.add_apply, add_smul, Finset.sum_add_distrib]

lemma diffuse_smul_left (a : 𝓡) (g : AsymptoticMatrix3) (z : Plume) :
    diffuse (a • g) z = a • diffuse g z := by
  simp only [diffuse, Matrix.smul_apply, smul_assoc, Finset.smul_sum]

lemma lie_smul_left (v z : Plume) (a : 𝓡) :
    lie (a • v) z = a • lie v z := by
  simp only [lie, Pi.smul_apply, map_smul]
  exact funext fun u => ccurl_smul_post _ a u

lemma lie_smul (v z : Plume) (a : 𝓡) :
    lie v (a • z) = a • lie v z := by
  simp only [lie, Pi.smul_apply, map_smul, LinearMap.smul_apply]
  exact funext fun u => ccurl_smul_post _ a u

lemma diffuse_smul (g : AsymptoticMatrix3) (z : Plume) (a : 𝓡) :
    diffuse g (a • z) = a • diffuse g z := by
  have hd (z : Plume) (v) : dirDerivWithin univ v (a • z) = a • dirDerivWithin univ v z :=
    funext fun u => dirDerivWithin_smul_post ..
  simp only [diffuse, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hd, hd, smul_comm]

lemma lie_zero_left (z : Plume) : lie 0 z = 0 := by
  simp only [lie, Pi.zero_apply, map_zero]
  exact funext fun _ => ccurl_const ..

lemma burn_flick_left (V X : Flame) : burn (flick V) X = flick (burn V X) := by
  change light (lie 0 _) (lie 0 _ + lie (stem V) _) = light 0 _
  rw [lie_zero_left, lie_zero_left, zero_add]
  rfl

lemma burn_smul_left (V X) (a : 𝓡) : burn (a • V) X = a • burn V X := by
  simp only [burn, stem_smul, tip_smul, lie_smul_left, ← smul_add, light_smul]

lemma melt_add_left (G H X) : melt (G + H) X = melt G X + melt H X := by
  simp only [melt, Prod.fst_add, Prod.snd_add, diffuse_add_left, ← light_add]
  rw [add_add_add_comm (diffuse _ _) (diffuse _ _) (diffuse _ _)]

lemma melt_smul_left (G X) (a : 𝓡) : melt (a • G) X = a • melt G X := by
  simp only [melt, Prod.smul_fst, Prod.smul_snd, diffuse_smul_left, ← smul_add, light_smul]

variable [Params]

lemma Wick.stir_out (hz : Wick z) (v : Plume) : ∀ ⦃u⦄, u ∉ tight → stir v z u = 0 := by
  intro u hu
  simp [stir, hz.out hu]

lemma Wick.stir (hz : Wick z) (hv : Air v) : Soft univ (stir v z) :=
  (hz.air.cross hv).extend (hz.stir_out v)

lemma Wick.lie (hz : Wick z) (hv : Air v) : Wick (lie v z) := by
  change Wick (ccurl univ (ChronologicalExpansion.stir v z))
  have s := hz.stir hv
  refine ⟨⟨s.reg.ccurl_univ isOpen_univ, s.jetNorm.imp ?_⟩, fun u hu => ?_, fun u => ?_⟩
  · exact fun _ j u hu => jet_curl (j u hu)
  · rw [ccurl_congr (eventually_out (hz.stir_out v) hu), ccurl_const]
  · exact (s.reg.regAt Filter.univ_mem).cdiv_ccurl

lemma Wick.diffuse (hz : Wick z) (g : AsymptoticMatrix3) : Wick (diffuse g z) :=
  Wick.sum fun i _ => Wick.sum fun j _ => ((hz.diff (asymptoticUnitVec_pitch j)).diff
    (asymptoticUnitVec_pitch i)).smul _

lemma lie_add_left (hv : Air v) (hw : Air w) (hz : Wick z) :
    lie (v + w) z = lie v z + lie w z := by
  simp only [lie, Pi.add_apply, map_add]
  exact funext fun u => ((hz.stir hv).reg.regAt Filter.univ_mem).ccurl_add
    ((hz.stir hw).reg.regAt Filter.univ_mem)

lemma lie_add (hv : Air v) (hz : Wick z) (hy : Wick y) :
    lie v (z + y) = lie v z + lie v y := by
  simp only [lie, Pi.add_apply, map_add, LinearMap.add_apply]
  exact funext fun u => ((hz.stir hv).reg.regAt Filter.univ_mem).ccurl_add
    ((hy.stir hv).reg.regAt Filter.univ_mem)

lemma diffuse_add (g : AsymptoticMatrix3) (hz : Wick z) (hy : Wick y) :
    diffuse g (z + y) = diffuse g z + diffuse g y := by
  simp only [diffuse, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact (congrArg (_ • ·) (funext fun u =>
    (hz.atPt u).cdr.cds_add (hy.atPt u).cdr [asymptoticUnitVec i, asymptoticUnitVec j])).trans
      (smul_add ..)

/-! ### Torches -/

/-- Linear operator (over dual numbers) on lit flames. Values outside
the subspace are immaterial; avoids coercions in NI expressions. -/
structure Torch (T : Flame → Flame) : Prop where
  lit : ∀ {X}, Lit X → Lit (T X)
  add : ∀ {X Y}, Lit X → Lit Y → T (X + Y) = T X + T Y
  smul : ∀ {X}, Lit X → ∀ a : 𝓡, T (a • X) = a • T X
  comm : ∀ {X}, Lit X → T (flick X) = flick (T X)

/-- Price bound on operator. -/
def Watt (d : ℝ) (T : Flame → Flame) (A : ℝ) :=
  ∀ ⦃X B⦄, Lit X → Price d X B → Price d (T X) (A * B)

variable {S T : Flame → Flame}

lemma Torch.id : Torch id where
  lit := fun h => h
  add _ _ := rfl
  smul _ _ := rfl
  comm _ := rfl

lemma Torch.map_zero (ht : Torch T) : T 0 = 0 := by
  simpa only [zero_smul] using ht.smul Lit.zero 0

lemma Torch.neg (ht : Torch T) (hx : Lit X) : T (-X) = -T X := by
  simpa only [neg_one_smul] using ht.smul hx (-1)

lemma Torch.sub (ht : Torch T) (hx : Lit X) (hy : Lit Y) : T (X - Y) = T X - T Y := by
  rw [sub_eq_add_neg, ht.add hx hy.neg, ht.neg hy, sub_eq_add_neg]

lemma Torch.comp (hs : Torch S) (ht : Torch T) : Torch (S ∘ T) where
  lit hx := hs.lit (ht.lit hx)
  add hx hy := (congrArg S (ht.add hx hy)).trans (hs.add (ht.lit hx) (ht.lit hy))
  smul hx a := (congrArg S (ht.smul hx a)).trans (hs.smul (ht.lit hx) a)
  comm hx := (congrArg S (ht.comm hx)).trans (hs.comm (ht.lit hx))

lemma Torch.plus (hs : Torch S) (ht : Torch T) : Torch (S + T) where
  lit hx := (hs.lit hx).add (ht.lit hx)
  add hx hy := by
    simp only [Pi.add_apply, hs.add hx hy, ht.add hx hy]
    exact add_add_add_comm ..
  smul hx a := by simp only [Pi.add_apply, hs.smul hx, ht.smul hx, smul_add]
  comm hx := by simp only [Pi.add_apply, hs.comm hx, ht.comm hx, flick_add]

lemma Torch.scale (ht : Torch T) (c : 𝓡) : Torch (c • T) where
  lit hx := (ht.lit hx).smul c
  add hx hy := by simp only [Pi.smul_apply, ht.add hx hy, smul_add]
  smul hx a := by
    simp only [Pi.smul_apply, ht.smul hx]
    exact smul_comm ..
  comm hx := by simp only [Pi.smul_apply, ht.comm hx, flick_smul]

lemma Torch.minus (hs : Torch S) (ht : Torch T) : Torch (S - T) := by
  rw [sub_eq_add_neg, ← neg_one_smul 𝓡]; exact hs.plus (ht.scale _)

lemma Watt.id (d) : Watt d id 1 := fun _ _ _ hb => hb.mono (one_mul _).ge

lemma Watt.nonneg (ht : Watt d T A) : 0 ≤ A :=
  (ht Lit.zero (Price.zero zero_le_one)).nonneg.trans (mul_one _).le

lemma Watt.mono (ht : Watt d T A) (h : A ≤ B) : Watt d T B :=
  fun _ _ hx hb => (ht hx hb).mono (mul_le_mul_of_nonneg_right h hb.nonneg)

lemma Watt.comp (hs : Watt d S A) (ht : Watt d T B) (htt : Torch T) :
    Watt d (S ∘ T) (A * B) :=
  fun _ _ hx hb => (hs (htt.lit hx) (ht hx hb)).mono (mul_assoc ..).ge

lemma Watt.add (hs : Watt d S A) (ht : Watt d T A) : Watt d (S + T) A :=
  fun _ _ hx hb => (hs hx hb).add (ht hx hb)

lemma Watt.sub (hs : Watt d S A) (ht : Watt d T A) : Watt d (S - T) A :=
  fun _ _ hx hb => (hs hx hb).sub (ht hx hb)

lemma Watt.smul (ht : Watt d T A) (c : 𝓡) : Watt d (c • T) (‖c‖ * A) :=
  fun _ _ hx hb => ((ht hx hb).smul c).mono (mul_assoc ..).ge

lemma Lit.flick (hx : Lit X) : Lit (flick X) := ⟨Wick.zero, hx.stem⟩

lemma Price.flick (hb : Price d X B) (hd : 0 ≤ d) : Price d (flick X) (d * B) :=
  fun u hu => max_le
    ((norm_zero).le.trans (mul_nonneg hd hb.nonneg))
    (mul_le_mul_of_nonneg_left (hb.stem u hu) hd)

/-! ### Dual operators -/

private lemma dual {α : Type} (f : α → Plume → Plume) (i j : α)
    (wick : ∀ k {x}, Wick x → Wick (f k x))
    (add : ∀ k {x y}, Wick x → Wick y → f k (x + y) = f k x + f k y)
    (smul : ∀ k x (a : 𝓡), f k (a • x) = a • f k x) :
    Torch (fun z => light (f i (stem z)) (f i (tip z) + f j (stem z))) where
  lit hx := ⟨wick i hx.stem, (wick i hx.tip).add (wick j hx.stem)⟩
  add hx hy := by
    rw [stem_add, tip_add, add i hx.stem hy.stem, add i hx.tip hy.tip, add j hx.stem hy.stem,
      ← light_add, add_add_add_comm (f i _) (f i _) (f j _)]
  smul _ a := by rw [stem_smul, tip_smul, smul, smul, smul, ← smul_add, light_smul]
  comm {X} _ := by
    have zero k : f k 0 = 0 := by simpa using smul k 0 0
    change light (f i 0) (f i (stem X) + f j 0) = light 0 _
    rw [zero, zero, add_zero]

lemma Torch.burn (hv : Gas V) : Torch (burn V) :=
  dual (fun v : {v // Air v} => lie v) ⟨_, hv.stem⟩ ⟨_, hv.tip⟩
    (fun v _ h => h.lie v.2) (fun v => lie_add v.2) (fun v => lie_smul v)

lemma Torch.melt (G) : Torch (melt G) :=
  dual diffuse G.1 G.2 (fun _ _ h => h.diffuse _) (fun g => diffuse_add g) diffuse_smul

lemma Torch.sear (hv : Gas V) (G) : Torch (sear V G) :=
  (Torch.melt _).minus (Torch.burn hv)

lemma burn_add_left (hv : Gas V) (hw : Gas W) (hx : Lit X) :
    burn (V + W) X = burn V X + burn W X := by
  unfold burn
  rw [stem_add, tip_add, lie_add_left hv.stem hw.stem hx.stem,
    lie_add_left hv.stem hw.stem hx.tip, lie_add_left hv.tip hw.tip hx.stem,
    ← light_add, add_add_add_comm (lie _ _) (lie _ _) (lie _ _)]

lemma burn_sub_left (hv : Gas V) (hw : Gas W) (hx : Lit X) :
    burn (V - W) X = burn V X - burn W X :=
  eq_sub_of_add_eq (by rw [← burn_add_left (hv.sub hw) hw hx, sub_add_cancel])

lemma sear_add_left (hv : Gas V) (hw : Gas W) (G H) (hx : Lit X) :
    sear (V + W) (G + H) X = sear V G X + sear W H X := by
  unfold sear
  rw [melt_add_left, burn_add_left hv hw hx, add_sub_add_comm]

lemma sear_sub_left (hv : Gas V) (hw : Gas W) (G H) (hx : Lit X) :
    sear (V - W) (G - H) X = sear V G X - sear W H X :=
  eq_sub_of_add_eq (by rw [← sear_add_left (hv.sub hw) hw _ _ hx, sub_add_cancel, sub_add_cancel])

/-! ### Prices, including pointwise -/

/-- Both components have pitch, repriced at weighted value bound. -/
def Glow (d : ℝ) (X : Flame) (u : AsymptoticVector3) (B : ℝ) :=
  JetBound pitch (stem X) u B ∧ JetBound pitch (tip X) u (B / d)

section
omit [Params]

lemma Glow.dm_le (hx : Glow d X u B) (hd : 0 < d) : dm d (X u) ≤ B :=
  (dm_le_iff hd).mpr ⟨hx.1.norm, hx.2.norm⟩

lemma Glow.burn (hx : Glow d X u B) (hv : Glow d V u A) :
    Glow d (burn V X) u (A * B) :=
  ⟨jet_lie hv.1 hx.1, ((jet_lie hv.1 hx.2).add (jet_lie hv.2 hx.1)).mono
    (max_le (mul_div_assoc ..).ge (div_mul_eq_mul_div ..).le)⟩

lemma Glow.melt (hx : Glow d X u B) (hg : dm d G ≤ A) (hd : 0 < d) :
    Glow d (melt G X) u (A * B) :=
  let hg' := (dm_le_iff hd).mp hg
  ⟨jet_diffuse hg'.1 hx.1, ((jet_diffuse hg'.1 hx.2).add (jet_diffuse hg'.2 hx.1)).mono
    (max_le (mul_div_assoc ..).ge (div_mul_eq_mul_div ..).le)⟩

lemma Glow.sub (hx : Glow d X u B) (hy : Glow d Y u B) : Glow d (X - Y) u B :=
  ⟨(hx.1.sub hy.1).mono (max_self _).le, (hx.2.sub hy.2).mono (max_self _).le⟩

lemma Glow.sear (hx : Glow d X u B) (hv : Glow d V u A) (hg : dm d G ≤ A) (hd : 0 < d) :
    Glow d (sear V G X) u (A * B) :=
  (hx.melt hg hd).sub (hx.burn hv)

end

lemma Gas.glow (hv : Gas V) (hb : Price d V B) (hd : 0 < d) (hu : u ∈ tight) :
    Glow d V u B :=
  ⟨hv.stem.jet_tight hb.stem u hu, hv.tip.jet_tight (hb.tip hd) u hu⟩

lemma Lit.glow (hx : Lit X) (hb : Price d X B) (hd : 0 < d) (u) : Glow d X u B :=
  ⟨hx.stem.jet_all hb.stem u, hx.tip.jet_all (hb.tip hd) u⟩

lemma Watt.burn (hd : 0 < d) (hv : Gas V) (ha : Price d V A) : Watt d (burn V) A :=
  fun _ _ hx hb u hu => ((hx.glow hb hd u).burn (hv.glow ha hd hu)).dm_le hd

lemma Watt.melt (hd : 0 < d) (hg : dm d G ≤ A) : Watt d (melt G) A :=
  fun _ _ hx hb u _ => ((hx.glow hb hd u).melt hg hd).dm_le hd

lemma Watt.sear (hd : 0 < d) (hv : Gas V) (ha : Price d V A) (hg : dm d G ≤ A) :
    Watt d (sear V G) A :=
  (Watt.melt hd hg).sub (Watt.burn hd hv ha)

/-! ### Linear algebra interface

Extension to all velocity fields is purely algebraic (no estimates,
regularity or NI outside the competent subspace).
-/

def litSpace : Submodule 𝓡 Flame where
  carrier := {x | Lit x}
  add_mem' := Lit.add
  zero_mem' := Lit.zero
  smul_mem' a _ h := Lit.smul h a

def Torch.linearMap (ht : Torch T) : Module.End 𝓡 litSpace where
  toFun x := ⟨T x, ht.lit x.2⟩
  map_add' x y := Subtype.ext (ht.add x.2 y.2)
  map_smul' a x := Subtype.ext (ht.smul x.2 a)

def gasSpace : Submodule 𝓡 Flame where
  carrier := {x | Gas x}
  add_mem' := Gas.add
  zero_mem' := Gas.zero
  smul_mem' a _ h := Gas.smul h a

def gasProject : Module.End 𝓡 Flame :=
  gasSpace.subtype.comp (LinearMap.exists_extend
    (LinearMap.id : gasSpace →ₗ[𝓡] gasSpace)).choose

lemma gasProject_eq (hv : Gas V) : gasProject V = V :=
  congrArg Subtype.val (LinearMap.congr_fun (LinearMap.exists_extend
    (LinearMap.id : gasSpace →ₗ[𝓡] gasSpace)).choose_spec ⟨V, hv⟩)

lemma gasProject_gas (V) : Gas (gasProject V) :=
  ((LinearMap.exists_extend (LinearMap.id : gasSpace →ₗ[𝓡] gasSpace)).choose V).2

end StableCascade.ChronologicalExpansion

end

end OAI.MathematicalPhysics.NavierStokes
