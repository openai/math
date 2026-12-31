module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.CubeInterpolation
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ultra.GBound

open scoped Names

open_stabilization_methods

/-!
# Cube gauges, jet bounds and convergence

* `GBound.cube_jet`, `GBound.cube_of_jet`: cube bounds control pointwise
  jets (one order less), and conversely jet bounds yield cube bounds on
  convex open domains.
* Specializations for spacetime: `GBound.iso_jet`, `GBound.iso_of_jet`,
  etc. The latter also works on slabs up to and including endpoints.
* `GBound.cube_tendsCOn`, `GBound.iso_tendsCOn`: convergence one or two
  orders lower.
* `GBound.cube_interp`, `GBound.iso_gn`: interpolation.

Here cube gauge means `Gauge.ofNorm.cube`.
-/

set_option autoImplicit false

public section

open scoped SmoothBranching.FilterAll
open SmoothBranching SmoothBranching.Ultra SmoothBranching.Ultra.GBound

open Filter Set Branching.Ground SmoothBranching.Ground SmoothBranching.Gauge
open scoped Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {E F : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {f : Hy (E → F)} {u : Hy (Ground F)} {T : Hy (Set ℝ)} {X : Hy (Set (V 3))}

section Jet

variable {s : Hy (Set E)} {x : Hy E} {z : Hy (V 4)}
variable {k : Hy ℕ} {b : Budget} {A : Hy ℝ}

section FromCube

variable {R : Hy ℝ → Hy ℝ → Prop}

private theorem jnr [GRel R b] {p : Hy ℝ}
    (ha : R p A) (h : Ev (jnorm k f x ≤ p)) : R (jnorm k f x) A :=
  GRel.pre (.of_le (.of_forall (jnorm_nonneg ..)) h) ha

theorem cube_jet_rel [CompleteSpace F] [GRel R b]
    (h : GBound R (ofNorm.cube (k+1) s) f A)
    (hs : Ev (IsOpen s)) (hx : Ev (x ∈ s)) :
    Ev (ContDiffAt ℝ k f x) ∧ R (jnorm k f x) A :=
  let ⟨_, hf, ha⟩ := h
  ⟨filter_all _i => (cube_contDiffOn ¡hf ¡hs).contDiffAt ((¡hs).mem_nhds ¡hx),
   jnr ha (filter_all _i => cube_jnorm ¡hf ¡hs ¡hx)⟩

/-- Cube bounds control jets one order lower. -/
theorem cube_jet [CompleteSpace F] (h : f ≲g[b, ofNorm.cube (k+1) s] A)
    (hs : Ev (IsOpen s)) (hx : Ev (x ∈ s)) : JetAt b k A f x :=
  let ⟨hd,hj⟩ := h.cube_jet_rel hs hx
  ⟨hd,hj⟩

/-- No loss if regularity known. -/
theorem isoOn_jet_class (h : u ≲g[b, IsoOn k T X] A)
    (hT : Ev (Span T)) (hX : Ev (IsOpen X)) (hv : Ev (Convex ℝ X))
    (hc : Ev (u.ClassOn k T X)) (hz : Ev (z ∈ slabOn T X)) :
    JetAt b k A u.uncurry z :=
  let ⟨_, hu, ha⟩ := h
  ⟨filter_all _i => (¡hc).at ¡hz,
    jnr ha (filter_all _i =>
      ((IsoOn_jnorm_iff ¡hT ¡hX ¡hv ¡hc).mp ¡hu).2 _ ¡hz)⟩

theorem iso_jet_class (h : u ≲g[b, Iso k T] A)
    (hT : Ev (Span T)) (hc : Ev (u.Class k T)) (hz : Ev (z 0 ∈ T)) :
    JetAt b k A u.uncurry z :=
  let ⟨_, hu, ha⟩ := h
  ⟨filter_all _i => (¡hc).at ¡hz,
    jnr ha (filter_all _i => ((Iso_jnorm_iff ¡hT ¡hc).mp ¡hu).2 _ ¡hz)⟩

variable [CompleteSpace F]

theorem isoOn_jet (h : u ≲g[b, IsoOn (k+1) T X] A)
    (hT : Ev (IsOpen T)) (hX : Ev (IsOpen X)) (hz : Ev (z ∈ slabOn T X)) :
    JetAt b k A u.uncurry z :=
  cube_jet h (filter_all _i => isOpen_slabOn ¡hT ¡hX) hz

theorem iso_jet (h : u ≲g[b, Iso (k+1) T] A)
    (hT : Ev (IsOpen T)) (hz : Ev (z 0 ∈ T)) :
    JetAt b k A u.uncurry z :=
  cube_jet (s := {z : V 4 | z 0 ∈ T}) h (hT.mono (·.preimage (continuous_apply 0))) hz

theorem iso_univ_jet (h : u ≲g[b, Iso (k+1) univ] A) (z : Hy (V 4)) :
    JetAt b k A u.uncurry z :=
  h.iso_jet (.of_forall isOpen_univ) (.of_forall (mem_univ _))

end FromCube

section ToCube

variable {R : Hy ℝ → Hy ℝ → Prop}

private theorem of_jet_rel [GRel R b]
    (hiff : Ev (∀ {r}, (∀ x ∈ s, ContDiffAt ℝ k f x) → 0 ≤ r →
      (∀ x ∈ s, jnorm k f x ≤ r) → ofNorm.cube k s f r))
    (h : ∀ x : Hy E, Ev (x ∈ s) → Ev (ContDiffAt ℝ k f x) ∧ R (jnorm k f x) A) :
    GBound R (ofNorm.cube k s) f A := by
  have hd : Ev (∀ x ∈ s, ContDiffAt ℝ k f x) :=
    ev_forall.mpr fun x => ev_imp.mpr fun hx => (h x hx).1
  obtain ⟨C,hC,hp,g⟩ := GRel.uniform (R := R) (· ∈ s) (jnorm k f) (fun _ => A)
    fun x hx => (h x hx).2
  exact ⟨_, filter_all _i => (¡hiff) ¡hd (mul_nonneg (¡hp).le (abs_nonneg A))
    (fun x hx => (le_abs_self _).trans ((¡g) x hx)), GRel.scale hC A⟩

theorem cube_of_jet_rel [GRel R b] (hs : Ev (IsOpen s)) (hv : Ev (Convex ℝ s))
    (h : ∀ x : Hy E, Ev (x ∈ s) → Ev (ContDiffAt ℝ k f x) ∧ R (jnorm k f x) A) :
    GBound R (ofNorm.cube k s) f A :=
  of_jet_rel (filter_all _i => fun hd hp hb =>
    (cube_jnorm_open_iff ¡hv ¡hs fun x hx => (hd x hx).contDiffWithinAt).mpr ⟨hp,hb⟩) h

theorem cube_of_jet (hs : Ev (IsOpen s)) (hv : Ev (Convex ℝ s))
    (h : ∀ x : Hy E, Ev (x ∈ s) → JetAt b k A f x) :
    f ≲g[b, ofNorm.cube k s] A :=
  cube_of_jet_rel hs hv fun x hx => ⟨(h x hx).cd,(h x hx).bound⟩

theorem cube_univ_of_jet (h : ∀ x : Hy E, JetAt b k A f x) : f ≲g[b, ofNorm.cube k univ] A :=
  cube_of_jet (.of_forall isOpen_univ) (.of_forall (fun [_] => convex_univ)) fun x _ => h x

theorem isoOn_of_jet_rel [GRel R b] (hT : Ev (Span T)) (hX : Ev (IsOpen X))
    (hv : Ev (Convex ℝ X)) (h : ∀ z : Hy (V 4), Ev (z ∈ slabOn T X) →
      Ev (ContDiffAt ℝ k u.uncurry z) ∧ R (jnorm k u.uncurry z) A) :
    GBound R (IsoOn k T X) u A :=
  of_jet_rel (filter_all _i => fun hd hp hb =>
    (IsoOn_jnorm_iff ¡hT ¡hX ¡hv fun _ ht _ hx => hd _ (tx_mem_slabOn.mpr ⟨ht,hx⟩)).mpr
      ⟨hp,hb⟩) h

theorem isoOn_of_jet (hT : Ev (Span T)) (hX : Ev (IsOpen X)) (hv : Ev (Convex ℝ X))
    (h : ∀ z : Hy (V 4), Ev (z ∈ slabOn T X) → JetAt b k A u.uncurry z) :
    u ≲g[b, IsoOn k T X] A :=
  isoOn_of_jet_rel hT hX hv fun z hz => ⟨(h z hz).cd,(h z hz).bound⟩

theorem iso_of_jet_rel [GRel R b] (hT : Ev (Span T))
    (h : ∀ z : Hy (V 4), Ev (z 0 ∈ T) →
      Ev (ContDiffAt ℝ k u.uncurry z) ∧ R (jnorm k u.uncurry z) A) :
    GBound R (Iso k T) u A :=
  of_jet_rel (s := {z : V 4 | z 0 ∈ T}) (filter_all _i => fun hd hp hb =>
    (Iso_jnorm_iff ¡hT fun _ ht _ => hd _ ht).mpr ⟨hp,hb⟩) h

theorem iso_of_jet (hT : Ev (Span T))
    (h : ∀ z : Hy (V 4), Ev (z 0 ∈ T) → JetAt b k A u.uncurry z) :
    u ≲g[b, Iso k T] A :=
  iso_of_jet_rel hT fun z hz => ⟨(h z hz).cd,(h z hz).bound⟩

theorem iso_univ_of_jet (h : ∀ z : Hy (V 4), JetAt b k A u.uncurry z) :
    u ≲g[b, Iso k univ] A :=
  iso_of_jet (.of_forall Span.univ) fun z _ => h z

end ToCube

end Jet

section Convergence

variable {j k : ℕ} {s : Set E} {x : E} {g : E → F} {v : Ground F}

section Ascoli

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- Local upgrade; the last argument asks that `s` eventually contains
a fixed neighbourhood of `x`. -/
theorem cube_tendsCAt {s : Hy (Set E)} (h : f ≲g[ofNorm.cube k s] 1)
    (hj : j+2 ≤ k)
    (hpt : ∀ᶠ y in 𝓝 x, Filter.Tendsto (fun i => @f i y) uf (𝓝 (g y)))
    (hx : ∃ w ∈ 𝓝 x, Ev (w ⊆ s)) :
    TendsCAt j uf @f g x := by
  obtain ⟨w,hw,hs⟩ := hx
  obtain ⟨C,-,hb⟩ := (ofNorm_valid.evValid.cube _ _).bound_one.mp h
  refine .ascoli_of_pointwise (B := C) ?_ hpt
  have hi := isOpen_interior (s := w)
  filter_upwards [tendsto_fst.eventually (hb.and hs), tendsto_snd.eventually
    (eventually_mem_set.mpr (interior_mem_nhds.mpr hw))] with ⟨i,y⟩ ⟨hb,hs⟩ hy
  have ht := cube_mono (cube_of_le hb hj) (interior_subset.trans hs)
  rw [← Nat.cast_add_one]
  exact ⟨(cube_contDiffOn ht hi).contDiffAt (hi.mem_nhds hy), cube_jnorm ht hi hy⟩

theorem cube_tendsCOn (h : f ≲g[ofNorm.cube k s] 1)
    (hj : j+2 ≤ k) (hs : IsOpen s)
    (hpt : ∀ x ∈ s, Filter.Tendsto (fun i => @f i x) uf (𝓝 (g x))) :
    TendsCOn j uf @f g s :=
  fun _ hx => h.cube_tendsCAt hj
    ((hs.eventually_mem hx).mono hpt)
    ⟨s, hs.mem_nhds hx, .of_forall id⟩

theorem iso_tendsCAt {z : V 4} (h : u ≲g[Iso k T] 1) (hj : j+2 ≤ k)
    (hpt : ∀ᶠ y in 𝓝 z, Filter.Tendsto (fun i => (@u i).uncurry y) uf (𝓝 (v.uncurry y)))
    (hz : ∃ w ∈ 𝓝 (z 0), Ev (w ⊆ T)) :
    TendsCAt j uf (fun i => (@u i).uncurry) v.uncurry z :=
  let ⟨_,hw,hT⟩ := hz
  cube_tendsCAt (s := {z : V 4 | z 0 ∈ T}) h hj hpt
    ⟨_, (continuous_apply 0).continuousAt.preimage_mem_nhds hw,
     hT.mono (fun ht _ hy => ht hy)⟩

theorem iso_tendsCOn (h : u ≲g[Iso k univ] 1) (hj : j+2 ≤ k)
    (hpt : ∀ z, Filter.Tendsto (fun i => (@u i).uncurry z) uf (𝓝 (v.uncurry z))) :
    TendsCOn j uf (fun i => (@u i).uncurry) v.uncurry univ :=
  fun _ _ => h.iso_tendsCAt hj (.of_forall hpt) ⟨univ, univ_mem, .of_forall id⟩

theorem isoOn_tendsCOn {T : Set ℝ} {X : Set (V 3)} (h : u ≲g[IsoOn k T X] 1)
    (hj : j+2 ≤ k) (hT : IsOpen T) (hX : IsOpen X)
    (hpt : ∀ z ∈ slabOn T X, Filter.Tendsto (fun i => (@u i).uncurry z) uf (𝓝 (v.uncurry z))) :
    TendsCOn j uf (fun i => (@u i).uncurry) v.uncurry (slabOn T X) :=
  cube_tendsCOn h hj (isOpen_slabOn hT hX) hpt

end Ascoli

section Little

variable [CompleteSpace F]

/-- Difference small in cube gauge; only one order lost, no Ascoli needed. -/
theorem cube_tendsCOn_sub (h : f - g ≺₀g[ofNorm.cube k s] 1) (hj : j+1 ≤ k)
    (hs : IsOpen s) (hg : (ofNorm.cube k s).mem g) :
    TendsCOn j uf @f g s := by
  obtain ⟨_,hg⟩ := hg
  have hg := cube_of_le hg hj
  intro x hx
  have hx' := hs.eventually_mem hx
  refine .of_tendsto_jnorm_sub ((cube_contDiffOn hg hs).contDiffAt (hs.mem_nhds hx)) ?_ ?_
  · filter_upwards [tendsto_fst.eventually h.mem, tendsto_snd.eventually hx']
      with ⟨i,y⟩ ⟨_,hb⟩ hy
    have hf := (ofNorm_valid.cube _ _).add (cube_of_le hb hj) hg
    rw [sub_add_cancel] at hf
    exact (cube_contDiffOn hf hs).contDiffAt (hs.mem_nhds hy)
  · refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    have he := (ofNorm_valid.evValid.cube _ _).little_one.mp h _ (half_pos hε)
    filter_upwards [tendsto_fst.eventually he, tendsto_snd.eventually hx'] with ⟨i,y⟩ hb hy
    rw [Real.dist_0_eq_abs, abs_of_nonneg (jnorm_nonneg ..)]
    exact lt_of_le_of_lt (cube_jnorm (cube_of_le hb hj) hs hy) (half_lt_self hε)

theorem iso_tendsCOn_sub (h : u - v ≺₀g[Iso k univ] 1) (hj : j+1 ≤ k)
    (hv : (Iso k univ).mem v) :
    TendsCOn j uf (fun i => (@u i).uncurry) v.uncurry univ :=
  cube_tendsCOn_sub h hj isOpen_univ hv

end Little

end Convergence

section Interpolation

variable {m j k : ℕ} {θ : ℝ} {b : Budget} {A B : Hy ℝ}

/-- Cube interpolation on the whole space. -/
theorem cube_interp (ha : f ≲g[b, ofNorm.cube m univ] A)
    (hb : f ≲g[b, ofNorm.cube (m+k) univ] B)
    (hθ : θ ∈ Icc (0 : ℝ) 1) (hj : j ≤ k*θ) :
    f ≲g[b, ofNorm.cube (m+j) univ] |A|^(1-θ) * |B|^θ := by
  obtain ⟨C,hC,hc,ha⟩ := (ofNorm_valid.evValid.cube _ _).out ha
  obtain ⟨D,hD,hd,hb⟩ := (ofNorm_valid.evValid.cube _ _).out hb
  have hF := Budget.Bound.const (b := b) (interpC k+1)
  refine ⟨_, ?_, hF.mul_left ((hC.add hD).mul_left .rfl)⟩
  filter_upwards [ha,hb,hc,hd] with i ha hb hc hd
  obtain ⟨hp,ha⟩ := cube_ofNorm_iff.mp ((ofNorm_valid.cube _ _).mono ha
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hd.le) (abs_nonneg A)))
  obtain ⟨hq,hb⟩ := cube_ofNorm_iff.mp ((ofNorm_valid.cube _ _).mono hb
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hc.le) (abs_nonneg B)))
  have hs := add_pos hc hd
  have h0 := interpC_pos k
  have hi := ha.interpolate_rpow hb zero_le_one hp hq convex_univ convex_univ
    (fun _ _ => subset_univ _) hθ hj
  rw [Real.mul_rpow hs.le (abs_nonneg _), Real.mul_rpow hs.le (abs_nonneg _),
    mul_mul_mul_comm ((C+D) ^ _), ← Real.rpow_add hs, sub_add_cancel, Real.rpow_one] at hi
  exact cube_ofNorm_iff.mpr ⟨by positivity, hi⟩

/-- Low hypothesis only pointwise. -/
theorem cube_gn (hb : f ≲g[b, ofNorm.cube k univ] B)
    (ha : ∀ x : Hy E, ‖f x‖ ≲[b] A) (hθ : θ ∈ Icc (0 : ℝ) 1) (hj : j ≤ k*θ) :
    f ≲g[b, ofNorm.cube j univ] |A|^(1-θ) * |B|^θ := by
  rw [← zero_add k] at hb
  rw [← zero_add j]
  apply cube_interp _ hb hθ hj
  obtain ⟨r,hr,hp,h⟩ := ofNorm_valid.evValid.uniform_const (R := b.Bound) (· ∈ univ) f A
    fun x _ => gbound_ofNorm_iff.mpr (ha x)
  exact ⟨r, filter_all _i => cube_zero_iff.mpr ⟨¡hp,¡h⟩, hr⟩

theorem iso_interp (ha : u ≲g[b, Iso m univ] A) (hb : u ≲g[b, Iso (m+k) univ] B)
    (hθ : θ ∈ Icc (0 : ℝ) 1) (hj : j ≤ k*θ) :
    u ≲g[b, Iso (m+j) univ] |A|^(1-θ) * |B|^θ :=
  cube_interp (f := u.uncurry) ha hb hθ hj

theorem iso_gn (hb : u ≲g[b, Iso k univ] B)
    (ha : ∀ z : Hy (V 4), ‖u.uncurry z‖ ≲[b] A) (hθ : θ ∈ Icc (0 : ℝ) 1) (hj : j ≤ k*θ) :
    u ≲g[b, Iso j univ] |A|^(1-θ) * |B|^θ :=
  cube_gn hb ha hθ hj

end Interpolation

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ultra.GBound
