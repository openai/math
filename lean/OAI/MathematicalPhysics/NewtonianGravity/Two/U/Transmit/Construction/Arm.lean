module

public import OAI.MathematicalPhysics.NewtonianGravity.TransmitBasic
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.U.Transmit.Construction

open Filter Set Symp Choice
open scoped ContDiff Topology RealInnerProductSpace OAI.MathematicalPhysics.NewtonianGravity.FastNormed

section Arms

variable {P Z : Type}

section
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {f : E → F} {x : E}

lemma adiff (h : ContDiffAt ℝ ω f x) : DifferentiableAt ℝ f x :=
  h.differentiableAt (by simp)

lemma aevent (h : ContDiffAt ℝ ω f x) : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ω f y :=
  h.eventually (by simp)

lemma aslice {g : E × F → G} {y : F} (h : ContDiffAt ℝ ω g (x, y)) :
    ContDiffAt ℝ ω (fun t => g (x, t)) y :=
  ccomp h (contDiffAt_const.prodMk contDiffAt_id)

end

/-! ## Transversality -/

section
variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {v : E → F} {x : E}

def PointLip (v : E → F) (x : E) :=
  (fun y => v y - v x) =O[𝓝 x] (fun y => y - x)

lemma PointLip.cont (h : PointLip v x) : Tendsto v (𝓝 x) (𝓝 (v x)) :=
  tendsto_sub_nhds_zero_iff.mp (h.trans_tendsto (tendsto_sub_nhds_zero_iff.mpr tendsto_id))

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

/-- A function vanishing on the graph, with vanishing vertical derivative, must also
have vanishing horizontal derivative. -/
private lemma flat (hv : PointLip v x) (L : E →L[ℝ] ℝ) {g : E × F → ℝ}
    (hg : HasFDerivAt g (L.comp (.fst ℝ E F)) (x, v x))
    (hz : ∀ᶠ y in 𝓝 x, g (y, v y) = 0) : L = 0 := by
  have h : HasFDerivAt (fun y => g (y, v y)) L x :=
    hasFDerivAt_iff_isLittleO.mpr <|
      ((hasFDerivAt_iff_isLittleO.mp hg).comp_tendsto (tendsto_id.prodMk_nhds hv.cont)).trans_isBigO
        ((Asymptotics.isBigO_refl _ _).prod_left hv)
  exact h.unique ((hasFDerivAt_const _ _).congr_of_eventuallyEq hz)

end

/-! Use an oriented pair: `duo b s t` puts `s` on the axis specified by `b`. -/

def duo (b : Bool) (s t : Z) : Z × Z :=
  match b with
  | false => (s, t)
  | true => (t, s)

lemma duo_eta (b : Bool) (z : Z × Z) : duo b (pr b z) (pr (!b) z) = z := by cases b <;> rfl

variable [NormedAddCommGroup Z]

lemma duo_zero (b : Bool) (s : Z) : duo b s 0 = axis b s := by cases b <;> rfl

lemma axis_zero (b : Bool) : axis b (0 : Z) = 0 := by cases b <;> rfl

lemma pr_zero (b : Bool) : pr b (0 : Z × Z) = 0 := by cases b <;> rfl

lemma axis_pr {b : Bool} {z : Z × Z} (h : pr (!b) z = 0) : axis b (pr b z) = z := by
  rw [← duo_zero, ← h, duo_eta]

variable [InnerProductSpace ℝ Z]

def prL (b : Bool) : Z × Z →L[ℝ] Z :=
  ContinuousLinearMap.copy (if b then .snd ℝ Z Z else .fst ℝ Z Z)
    (pr b) (by cases b <;> rfl)

def axL (b : Bool) : Z →L[ℝ] Z × Z :=
  ContinuousLinearMap.copy (if b then .inr ℝ Z Z else .inl ℝ Z Z)
    (axis b) (by cases b <;> rfl)

lemma isotropic (b : Bool) (u v : Z) : canon Z (axis b u) (axis b v) = 0 := by
  cases b <;> simp only [axis, canon_apply, inner_zero_left, inner_zero_right, sub_self]

lemma iso_pair {b : Bool} {u v : Z × Z} (hu : pr (!b) u = 0) (hv : pr (!b) v = 0) :
    canon Z u v = 0 := by
  rw [← axis_pr hu, ← axis_pr hv, isotropic]

/-- If a canonical transformation sends a pointwise Lipschitz graph into
one axis, the image of the vertical is transverse to that axis. -/
private lemma vertical [FiniteDimensional ℝ Z] {v : Z → Z} {x : Z}
    {g : Z × Z → Z × Z} {b : Bool}
    (hv : PointLip v x)
    (hg : DifferentiableAt ℝ g (x, v x))
    (hp : Preserves (canon Z) (canon Z) (fderiv ℝ g (x, v x)))
    (hz : ∀ᶠ y in 𝓝 x, pr (!b) (g (y, v y)) = 0) :
    (fderiv ℝ (fun w => pr (!b) (g (x, w))) (v x)).IsInvertible := by
  refine isInvertible_of_injective ?_ rfl
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro w hw
  let d := fderiv ℝ g (x, v x)
  let u := d (0, w)
  have hu : pr (!b) u = 0 := by
    have a := hg.hasFDerivAt.comp (v x) (hasFDerivAt_prodMk_right x (v x))
    have h := Vary.of_has ((prL (!b)).hasFDerivAt.comp (v x) a) w
    exact h.eq.symm.trans hw
  -- pair with u; the resulting scalar differential depends only on positions
  let L : Z →L[ℝ] ℝ := (canon Z (0, w)).comp (.inl ℝ Z Z)
  have hL (z : Z) : L z = -⟪z, w⟫ := by
    change canon Z (0, w) (z, 0) = _
    rw [canon_apply, inner_zero_left, zero_sub]
  have e : (canon Z u).comp d = L.comp (.fst ℝ Z Z) :=
    ContinuousLinearMap.ext fun z => (hp (0, w) z).trans <| by
      change canon Z (0, w) z = L z.1
      rw [canon_apply, inner_zero_left, zero_sub, hL]
  have a := (canon Z u).hasFDerivAt.comp _ hg.hasFDerivAt
  change HasFDerivAt _ ((canon Z u).comp d) _ at a
  rw [e] at a
  have f := flat hv L a (hz.mono (fun _ hy => iso_pair hu hy))
  refine ext_inner_left ℝ fun z => ?_
  rw [inner_zero_right, ← neg_eq_zero, ← hL, f]
  rfl

/-! ## Chart and reference tip -/

variable [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- A station with a reference tip. Only the reference slice of the momentum
function is required to make sense here; that will suffice to construct arms. -/
structure Tip (S : Saddle P Z) (b : Bool) where
  A : Station P Z
  x : Z
  family : Family S.p0 A.g
  lip : PointLip (A.v S.p0) x
  tends : Tendsto (fun z : ℕ × Z => saddleOrbit S b A S.p0 z.2 z.1)
    (atTop ×ˢ 𝓝 x) (𝓝 (S.o S.p0))

variable {S : Saddle P Z} {b : Bool}

def ofBranch {A : Station P Z} {x : Z} (h : Branch S b A x) : Tip S b :=
  let s : Tendsto (fun z : ℕ × Z => (z.1, S.p0, z.2))
      (atTop ×ˢ 𝓝 x) (atTop ×ˢ 𝓝 (S.p0, x)) :=
    tendsto_fst.prodMk (tendsto_const_nhds.prodMk_nhds tendsto_snd)
  ⟨A, x, h.family, (adiff (aslice h.smooth)).isBigO_sub, (h.tendsto.comp s : _)⟩

namespace Tip

variable (T : Tip S b)

def pin : Z := T.A.v S.p0 T.x
def base : P × Z × Z := (S.p0, T.x, T.pin)
def root : P × Z × Z := (S.p0, T.x, 0)

/-- The fixed passage of length `a`. -/
def walk (a : ℕ) (p : P) : M Z :=
  (T.A.g p).trans (iter (either b (S.f p)) a)

lemma walk_add (n a : ℕ) (p : P) (z : Z × Z) :
    (either b (S.f p))^[n] (T.walk a p z) = T.walk (n + a) p z :=
  (Function.iterate_add_apply _ n a (T.A.g p z)).symm

lemma tends_pin :
    Tendsto (fun a => T.walk a S.p0 (T.x, T.pin)) atTop (𝓝 (S.o S.p0)) :=
  (T.tends.comp (tendsto_id.prodMk tendsto_const_nhds) : _)

lemma walk_family [FiniteDimensional ℝ P] [FiniteDimensional ℝ Z]
    (hf : Family S.p0 S.f) (a : ℕ) :
    Family S.p0 (T.walk a) :=
  T.family.trans ((hf.either b).iter a)

end Tip

variable [CompleteSpace Z]

/-- Choice of local chart from `LocalDwell`. -/
structure Chart (S : Saddle P Z) where
  valid : Valid S
  w : P → Z × Z → Z × Z
  u : P → Z × Z → Z × Z
  ok : HasLocalChart S w u

namespace Chart

variable (C : Chart S)

lemma w_zero : C.w S.p0 0 = S.o S.p0 := C.ok.center.self_of_nhds.1

lemma u_center : C.u S.p0 (S.o S.p0) = 0 := by
  rw [← C.w_zero]
  exact C.ok.uw.self_of_nhds

variable (T : Tip S b)

/-- Read the saddle coordinates at the end of the arm. -/
def read (a : ℕ) (p : P) (z : Z × Z) : Z × Z :=
  C.u p (T.walk a p z)

/-- Transverse coordinate. -/
def last (a : ℕ) (z : P × Z × Z) : Z :=
  pr (!b) (C.read T a z.1 z.2)

/-- Axis coordinate at reference tip. -/
def seed (a : ℕ) : Z :=
  pr b (C.read T a S.p0 (T.x, T.pin))

end Chart

/-! Some filter helpers. -/

lemma retarget {X ι : Type} [TopologicalSpace X] {x y : X} {l : Filter ι} {f : ι → X}
    (h : Tendsto f l (𝓝 x)) (e : x = y) : Tendsto f l (𝓝 y) := e ▸ h

lemma tail {ι : Type} {l : Filter ι} {F : ℕ × ι → Prop}
    (h : ∀ᶠ z in atTop ×ˢ l, F z) :
    ∀ᶠ a : ℕ in atTop, ∀ᶠ i in l, ∀ j ≥ a, F (j, i) := by
  obtain ⟨_, u, _, v, w⟩ := eventually_prod_iff.mp h
  obtain ⟨n, hn⟩ := eventually_atTop.mp u
  exact (eventually_ge_atTop n).mono fun _ ha =>
    v.mono fun _ hi j hj => w (hn j (ha.trans hj)) hi

namespace Chart

variable (C : Chart S) (T : Tip S b)

lemma small : Tendsto (C.seed T) atTop (𝓝 0) :=
  let h := retarget (C.ok.smooth_u.continuousAt.tendsto.comp
    (tendsto_const_nhds.prodMk_nhds T.tends_pin)) C.u_center
  retarget (((prL b).continuous.tendsto _).comp h) (map_zero _)

/-- Any family with orbit tails tending into the saddle has transverse coordinate
exactly zero at the end of a sufficiently long arm. -/
lemma horizontal {ι : Type} {l : Filter ι} {p : ι → P} {z : ι → Z × Z}
    (hp : Tendsto p l (𝓝 S.p0))
    (ht : Tendsto (fun i : ℕ × ι => T.walk i.1 (p i.2) (z i.2))
      (atTop ×ˢ l) (𝓝 (S.o S.p0))) :
    ∀ᶠ a in atTop, ∀ᶠ i in l, C.last T a (p i, z i) = 0 := by
  obtain ⟨V, hV, h⟩ := C.ok.stable b
  have u := ((hp.comp tendsto_snd).prodMk_nhds ht).eventually h
  have v := ht.eventually (show ∀ᶠ y in 𝓝 (S.o S.p0), y ∈ V from hV)
  refine (tail (u.and v)).mono fun a ha => ha.mono fun i hi => (hi a le_rfl).1 fun n => ?_
  change (either b (S.f (p i)))^[n] (T.walk a (p i) (z i)) ∈ V
  rw [T.walk_add]
  exact (hi _ (Nat.le_add_left ..)).2

lemma horizontal_ref :
    ∀ᶠ a in atTop, ∀ᶠ y in 𝓝 T.x, C.last T a (S.p0, y, T.A.v S.p0 y) = 0 :=
  C.horizontal T tendsto_const_nhds T.tends

end Chart

/-! ## Existence of arms -/

/-- An arm regular in mixed variables. Its function `mom` returns initial
momentum given parameter, initial position and final transverse coordinate. -/
structure Arm (C : Chart S) (T : Tip S b) (a : ℕ) where
  mom : P × Z × Z → Z
  smooth : ContDiffAt ℝ ω mom T.root
  pin : mom T.root = T.pin
  smooth_read : ContDiffAt ℝ ω (Function.uncurry (C.read T a)) T.base
  canonical : ∀ᶠ z : P × Z × Z in 𝓝 T.base,
    Preserves (canon Z) (canon Z) (fderiv ℝ (C.read T a z.1) z.2)
  write : ∀ᶠ z : P × Z × Z in 𝓝 T.base,
    T.walk a z.1 z.2 = C.w z.1 (C.read T a z.1 z.2)
  hit : ∀ᶠ z : P × Z × Z in 𝓝 T.root,
    C.last T a (z.1, z.2.1, mom z) = z.2.2
  back : ∀ᶠ z : P × Z × Z in 𝓝 T.base,
    mom (z.1, z.2.1, C.last T a z) = z.2.2

omit [CompleteSpace Z] in
lemma canon_of_chart {g : M Z} (h : IsChart (canon Z) (canon Z) g 1) (x : Z × Z) :
    Preserves (canon Z) (canon Z) (fderiv ℝ g x) := by
  have p := h.preserves x
  rwa [one_smul] at p

/-- All sufficiently long arms are regular. -/
lemma Chart.arms [FiniteDimensional ℝ P] [FiniteDimensional ℝ Z] (C : Chart S) (T : Tip S b) :
    ∀ᶠ a in atTop, Nonempty (Arm C T a) := by
  -- Pull the good coordinate neighborhood back by the fixed passage.
  have h := (aevent C.ok.smooth_u).and (C.ok.canonical.and C.ok.wu)
  have hpin := (tendsto_const_nhds.prodMk_nhds T.tends_pin).eventually h.eventually_nhds
  refine (hpin.and (C.horizontal_ref T)).mono ?_
  intro a ha
  obtain ⟨hcoord, hz⟩ := ha
  have family := T.walk_family C.valid.family a
  have walk : ContDiffAt ℝ ω (fun z : P × Z × Z => (z.1, T.walk a z.1 z.2)) T.base :=
    contDiffAt_fst.prodMk (family.smooth _)
  have hr : ContDiffAt ℝ ω (Function.uncurry (C.read T a)) T.base :=
    (ccomp hcoord.self_of_nhds.1 walk : _)
  have good := walk.continuousAt.eventually hcoord
  have canon : ∀ᶠ z : P × Z × Z in 𝓝 T.base,
      Preserves (Symp.canon Z) (Symp.canon Z) (fderiv ℝ (C.read T a z.1) z.2) := by
    refine (good.and ((continuousAt_fst (p := T.base)).eventually family.chart)).mono ?_
    rintro ⟨p, x⟩ ⟨⟨hu, hp, _⟩, hg⟩
    change Preserves _ _ (fderiv ℝ (C.u p ∘ T.walk a p) x)
    have d : DifferentiableAt ℝ (C.u p) (T.walk a p x) := (adiff (aslice hu) : _)
    rw [fderiv_comp x d (hg.differentiable _)]
    exact hp.comp (canon_of_chart hg x)
  -- Solve for the momentum by transverse regularity.
  let F : (P × Z × Z) × Z → Z := fun z =>
    C.last T a (z.1.1, z.1.2.1, z.2) - z.1.2.2
  have hl : ContDiffAt ℝ ω (C.last T a) T.base :=
    (ccomp (prL (!b)).contDiff.contDiffAt hr : _)
  have hF : ContDiffAt ℝ ω F (T.root, T.pin) :=
    (ccomp hl (contDiffAt_fst.fst.prodMk
      (contDiffAt_fst.snd.fst.prodMk contDiffAt_snd))).sub contDiffAt_fst.snd.snd
  have inv : (fderiv ℝ (fun w => F (T.root, w)) T.pin).IsInvertible := by
    dsimp only [F]
    rw [fderiv_sub_const]
    exact (vertical T.lip (adiff (aslice hr)) canon.self_of_nhds hz : _)
  have := FiniteDimensional.complete ℝ P
  obtain ⟨f, hf, hs, hhit, hb⟩ :=
    implicit_zero (by simp) hF (sub_eq_zero.mpr hz.self_of_nhds) inv
  refine ⟨⟨f, hs, hf, hr, canon, good.mono (fun _ h => h.2.2.symm),
    hhit.mono (fun _ h => sub_eq_zero.mp h), ?_⟩⟩
  have hg := retarget hl.continuousAt.tendsto hz.self_of_nhds
  have u : Tendsto (fun z : P × Z × Z => ((z.1, z.2.1, C.last T a z), z.2.2))
      (𝓝 T.base) (𝓝 (T.root, T.pin)) :=
    (tendsto_id.fst_nhds.prodMk_nhds
      (tendsto_id.snd_nhds.fst_nhds.prodMk_nhds hg)).prodMk_nhds tendsto_id.snd_nhds.snd_nhds
  exact (u.eventually hb).mono fun _ h => h.mp (sub_self _)

namespace Arm

variable {C : Chart S} {T : Tip S b} {a : ℕ} (R : Arm C T a)

def start (z : P × Z × Z) : P × Z × Z := (z.1, z.2.1, R.mom z)

lemma start_root : R.start T.root = T.base :=
  congrArg (fun w => (S.p0, T.x, w)) R.pin

lemma smooth_start : ContDiffAt ℝ ω R.start T.root :=
  contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk R.smooth)

lemma tendsto_start : Tendsto R.start (𝓝 T.root) (𝓝 T.base) :=
  retarget R.smooth_start.continuousAt R.start_root

/-- The coordinate on the chosen axis at the end of the arm. -/
def entry (z : P × Z × Z) : Z :=
  pr b (C.read T a z.1 (z.2.1, R.mom z))

lemma smooth_entry : ContDiffAt ℝ ω R.entry T.root :=
  (ccomp (prL b).contDiff.contDiffAt (ccomp R.smooth_read R.smooth_start R.start_root) : _)

lemma entry_root : R.entry T.root = C.seed T a :=
  congrArg (fun w => pr b (C.read T a S.p0 (T.x, w))) R.pin

lemma landing : ∀ᶠ z : P × Z × Z in 𝓝 T.root,
    C.read T a z.1 (z.2.1, R.mom z) = duo b (R.entry z) z.2.2 :=
  R.hit.mono fun _ h =>
    (duo_eta b _).symm.trans (congrArg (duo b _) h)

lemma lands : ∀ᶠ z : P × Z × Z in 𝓝 T.root,
    T.walk a z.1 (z.2.1, R.mom z) = C.w z.1 (duo b (R.entry z) z.2.2) :=
  ((R.tendsto_start.eventually R.write).and R.landing).mono fun _ h =>
    h.1.trans (congrArg _ h.2)

include R in
lemma tendsto_last : Tendsto (C.last T a) (𝓝 T.base) (𝓝 0) := by
  have h : C.last T a (R.start T.root) = 0 := R.hit.self_of_nhds
  rw [R.start_root] at h
  exact (retarget ((prL (!b)).continuous.continuousAt.tendsto.comp
    R.smooth_read.continuousAt) h : _)

end Arm

/-! ## First variations

Vary the two arm parameters separately and pair via the canonical form.
-/

def signed {E : Type} [Neg E] (b : Bool) (z : E) : E :=
  match b with
  | false => z
  | true => -z

private lemma paired_linear [FiniteDimensional ℝ Z] (L : Op (Z × Z)) (A B H K : Op Z)
    (hp : Preserves (canon Z) (canon Z) L)
    (ha : ∀ u, L (u, A u) = axis b (B u))
    (hh : ∀ v, L (0, H v) = duo b (K v) v) :
    adj A = A ∧ B.IsInvertible ∧ ∀ v, H v = signed b (adj B v) := by
  refine ⟨adj_eq_self.mpr fun u v => ?_, isInvertible_of_injective ?_ rfl,
    fun v => ext_inner_left ℝ fun u => ?_⟩
  · have h := (hp (u, A u) (v, A v)).symm
    rw [ha, ha, isotropic, canon_apply] at h
    rw [real_inner_comm]
    exact (sub_eq_zero.mp h).symm
  · intro u v h
    have e : L (u, A u) = L (v, A v) := by rw [ha, ha, h]
    exact congrArg Prod.fst (hp.injective (isSymp_canon Z) e)
  · have h := (hp (u, A u) (0, H v)).symm
    rw [ha, hh, canon_apply, inner_zero_left, sub_zero, canon_apply] at h
    refine h.trans ?_
    cases b <;>
      simp only [signed, duo, axis, inner_zero_left, inner_zero_right, inner_neg_right,
        sub_zero, zero_sub, adj_inner_right, real_inner_comm v]

omit [CompleteSpace Z] in
private lemma vary_duo (b : Bool) {f g : Z → Z} {x u v w : Z}
    (hf : Vary f x u v) (hg : Vary g x u w) :
    Vary (fun y => duo b (f y) (g y)) x u (duo b v w) := by
  cases b
  · exact hf.prod hg
  · exact hg.prod hf

namespace Arm

variable {C : Chart S} {T : Tip S b} {a : ℕ} (R : Arm C T a)

/-- On the horizontal locus. -/
def graph (p : P) (q : Z) := R.mom (p, q, 0)
def coord (p : P) (q : Z) := R.entry (p, q, 0)

lemma smooth_graph : ContDiffAt ℝ ω (Function.uncurry R.graph) (S.p0, T.x) :=
  (ccomp R.smooth (contDiffAt_fst.prodMk (contDiffAt_snd.prodMk contDiffAt_const)) : _)

lemma smooth_coord : ContDiffAt ℝ ω (Function.uncurry R.coord) (S.p0, T.x) :=
  (ccomp R.smooth_entry (contDiffAt_fst.prodMk (contDiffAt_snd.prodMk contDiffAt_const)) : _)

lemma on_axis : ∀ᶠ z : P × Z in 𝓝 (S.p0, T.x),
    T.walk a z.1 (z.2, R.graph z.1 z.2) = C.w z.1 (axis b (R.coord z.1 z.2)) :=
  let h : Tendsto (fun z : P × Z => (z.1, z.2, (0 : Z))) (𝓝 (S.p0, T.x)) (𝓝 T.root) :=
    tendsto_id.fst_nhds.prodMk_nhds (tendsto_id.snd_nhds.prodMk_nhds tendsto_const_nhds)
  (h.eventually R.lands).mono fun _ h => h.trans (congrArg _ (duo_zero ..))

/-- At zero transverse coordinate: symmetric graph derivative,
and the two mixed derivatives are invertible and (signed) adjoints. -/
lemma pairing [FiniteDimensional ℝ Z] :
    ∀ᶠ z : P × Z in 𝓝 (S.p0, T.x),
      adj (fderiv ℝ (R.graph z.1) z.2) = fderiv ℝ (R.graph z.1) z.2 ∧
      (fderiv ℝ (R.coord z.1) z.2).IsInvertible ∧
      ∀ v, dv (fun t => R.mom (z.1, z.2, t)) 0 v =
        signed b (adj (fderiv ℝ (R.coord z.1) z.2) v) := by
  have h : Tendsto (fun z : P × Z => (z.1, z.2, (0 : Z))) (𝓝 (S.p0, T.x)) (𝓝 T.root) :=
    tendsto_id.fst_nhds.prodMk_nhds (tendsto_id.snd_nhds.prodMk_nhds tendsto_const_nhds)
  have hs := (R.tendsto_start.comp h).eventually ((aevent R.smooth_read).and R.canonical)
  have hg := (aevent R.smooth_graph).and (aevent R.smooth_coord)
  have hm := h.eventually ((aevent R.smooth).and (aevent R.smooth_entry))
  refine (((h.eventually R.landing.eventually_nhds).and hs).and (hg.and hm)).mono ?_
  rintro ⟨p, q⟩ ⟨⟨hl, hR, hp⟩, ⟨hg, hc⟩, hs, he⟩
  have d : DifferentiableAt ℝ (C.read T a p) (q, R.graph p q) := (adiff (aslice hR) : _)
  refine paired_linear (fderiv ℝ (C.read T a p) (q, R.graph p q))
    _ _ (fderiv ℝ (fun t => R.mom (p, q, t)) 0) (fderiv ℝ (fun t => R.entry (p, q, t)) 0)
    hp (fun u => ?_) (fun v => ?_)
  · have i := (Vary.id q u).prod (Vary.of_diff (adiff (aslice hg)) u)
    have o := vary_duo b (Vary.of_diff (adiff (aslice hc)) u) (Vary.const _ _ 0)
    have w : Tendsto (fun y => (p, y, (0 : Z))) (𝓝 q) (𝓝 (p, q, 0)) :=
      tendsto_const_nhds.prodMk_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds)
    exact (i.chain o d (w.eventually hl)).trans (duo_zero ..)
  · have i := (Vary.const _ _ q).prod (Vary.of_diff (adiff (aslice (aslice hs))) v)
    have o := vary_duo b (Vary.of_diff (adiff (aslice (aslice he))) v) (Vary.id _ v)
    have w : Tendsto (fun t : Z => (p, q, t)) (𝓝 0) (𝓝 (p, q, 0)) :=
      tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_id)
    exact i.chain o d (w.eventually hl)

end Arm

namespace Chart

variable (C : Chart S) (T : Tip S b) {ι : Type} {l : Filter ι}
  {p : ι → P} {q w : ι → Z}

/-! ### Recognition of an infinite passage

Given a family of orbits tending to the saddle, with the right limiting
station data, they must be on the horizontal graph of any sufficiently
long arm. This also applies to an existing branch. -/

private lemma match_graph
    (hp : Tendsto p l (𝓝 S.p0)) (hq : Tendsto q l (𝓝 T.x))
    (hw : Tendsto w l (𝓝 T.pin))
    (ht : Tendsto (fun i : ℕ × ι => T.walk i.1 (p i.2) (q i.2, w i.2))
      (atTop ×ˢ l) (𝓝 (S.o S.p0))) :
    ∀ᶠ a in atTop, ∀ R : Arm C T a, ∀ᶠ i in l, w i = R.graph (p i) (q i) := by
  have h : Tendsto (fun i => (p i, q i, w i)) l (𝓝 T.base) :=
    hp.prodMk_nhds (hq.prodMk_nhds hw)
  refine (C.horizontal T (z := fun i => (q i, w i)) hp ht).mono fun a ha R =>
    (ha.and (h.eventually R.back)).mono fun i hi =>
      hi.2.symm.trans (congrArg (fun t => R.mom (p i, q i, t)) hi.1)

lemma ref_graph :
    ∀ᶠ a in atTop, ∀ R : Arm C T a,
      T.A.v S.p0 =ᶠ[𝓝 T.x] R.graph S.p0 :=
  C.match_graph T tendsto_const_nhds tendsto_id T.lip.cont T.tends

lemma branch_graph (hb : Branch S b T.A T.x) :
    ∀ᶠ a in atTop, ∀ R : Arm C T a,
      ∀ᶠ z : P × Z in 𝓝 (S.p0, T.x), T.A.v z.1 z.2 = R.graph z.1 z.2 :=
  C.match_graph T tendsto_id.fst_nhds tendsto_id.snd_nhds hb.smooth.continuousAt hb.tendsto

include C in
/-- Uniqueness of infinite passages with the given tail behavior. -/
lemma unique [FiniteDimensional ℝ P] [FiniteDimensional ℝ Z]
    {A : Station P Z} {x : Z} (hb : Branch S b A x)
    (hp : Tendsto p l (𝓝 S.p0)) (hq : Tendsto q l (𝓝 x))
    (hw : Tendsto w l (𝓝 (A.v S.p0 x)))
    (ht : Tendsto (fun z : ℕ × ι =>
        (either b (S.f (p z.2)))^[z.1] (A.g (p z.2) (q z.2, w z.2)))
        (atTop ×ˢ l) (𝓝 (S.o S.p0))) :
    ∀ᶠ i in l, w i = A.v (p i) (q i) := by
  let T := ofBranch hb
  obtain ⟨a, ⟨R⟩, h₁, h₂⟩ := ((C.arms T).and
    ((C.match_graph T hp hq hw ht).and (C.branch_graph T hb))).exists
  exact ((h₁ R).and ((hp.prodMk_nhds hq).eventually (h₂ R))).mono fun _ h =>
    h.1.trans h.2.symm

end Chart

end Arms

/-!
# Selection and shadowing

After joining arms, we will need to know that the local solutions are the
same solutions, no matter the arm length (once sufficiently long), or
the choice of local coordinates, auxiliary neighborhoods used in the
estimates, etc.

`Choice.pick` encodes the solution as a canonical function using a shadowing
test; here we give tools to identify it. The shadowing test is satisfied
to arbitrarily small tolerance if the endpoint momenta converge and the
tails tend into the saddle. Conversely, this convergence along any
family satisfying the tests lets us apply local uniqueness.
-/

/-! ## Abstract selector -/

section
variable {I X : Type}

/-- A selection forced by increasingly strict tests: all families satisfying
them eventually agree with this selection. -/
def Forced (l : Filter I) (R : I → ℝ → X → Prop) (s : I → X) : Prop :=
  ∀ {ι : Type} {m : Filter ι} {k : ι → I} {x : ι → X}, Tendsto k m l →
    (∀ ε > 0, ∀ᶠ i in m, R (k i) ε (x i)) →
    ∀ᶠ i in m, x i = s (k i)

variable {l : Filter I} {R : I → ℝ → X → Prop} {s : I → X}

private lemma Forced.finite_test (h : Forced l R s) (hm : ∀ i, Monotone (R i)) :
    ∃ ε > 0, ∀ᶠ i in l, ∀ x, R i ε x → x = s i := by
  -- Test the tautological family on the filter where the radius tends to zero.
  let f : Filter (ℝ × I × X) := (𝓝[>] 0 ×ˢ l ×ˢ ⊤) ⊓ 𝓟 {z | R z.2.1 z.1 z.2.2}
  have hk : Tendsto (fun z => z.2.1) f l := tendsto_inf_left tendsto_snd.fst
  have he : ∀ ε > 0, ∀ᶠ z in f, R z.2.1 ε z.2.2 := by
    intro ε hε
    apply eventually_inf_principal.mpr
    have lt : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < ε := (eventually_lt_nhds hε).filter_mono nhdsWithin_le_nhds
    exact (tendsto_fst.eventually lt).mono fun _ h => hm _ h.le _
  have hw := eventually_inf_principal.mp (h (x := fun z => z.2.2) hk he)
  obtain ⟨ε, hε, he⟩ := (eventually_mem_nhdsWithin.and hw.curry).exists
  exact ⟨ε, hε, he.curry.mono fun _ he => eventually_top.mp he⟩

variable [Zero X]

private lemma pick_unique {r : ℝ → X → Prop} {ε : ℝ} {x : X}
    (hm : Monotone r) (hx : r ε x) (hu : ∀ y, r ε y → y = x) :
    pick r = x := by
  have he : ∃ x, ∃ a, r a x ∧ ∀ y, r a y → y = x := ⟨x, ε, hx, hu⟩
  rw [pick, dite_eq_left he]
  obtain ⟨a, ha, hb⟩ := he.choose_spec
  rcases le_total a ε with h | h
  · exact hu _ (hm h _ ha)
  · exact (hb _ (hm h _ hx)).symm

lemma Forced.select (h : Forced l R s) (hm : ∀ i, Monotone (R i))
    (hex : ∀ ε > 0, ∀ᶠ i in l, ∃ x, R i ε x) :
    ((fun i => pick (R i)) =ᶠ[l] s) ∧ (∀ ε > 0, ∀ᶠ i in l, R i ε (pick (R i))) := by
  obtain ⟨δ, hδ, hu⟩ := h.finite_test hm
  have hs : ∀ ε > 0, ∀ᶠ i in l, R i ε (s i) := by
    intro ε hε
    refine ((hex _ (lt_min hε hδ)).and hu).mono ?_
    rintro i ⟨⟨x, hx⟩, hb⟩
    rw [← hb x (hm i (min_le_right ..) _ hx)]
    exact hm i (min_le_left ..) _ hx
  have e : ∀ᶠ i in l, pick (R i) = s i :=
    ((hs δ hδ).and hu).mono fun i h => pick_unique (hm i) h.1 h.2
  exact ⟨e, fun ε hε => (e.and (hs ε hε)).mono fun _ h => h.1.symm ▸ h.2⟩

end

/-! ## Shadowing one tip -/

private lemma via {X : Type} [PseudoMetricSpace X] {x y z : X} {ε : ℝ}
    (h : dist x y < ε / 2) (k : dist y z < ε / 2) : dist x z < ε :=
  (dist_triangle x y z).trans_lt ((add_lt_add h k).trans_eq (add_halves ε))

private lemma close {X ι : Type} [PseudoMetricSpace X] {l : Filter ι}
    {x y : ι → X} {z : X} (hx : Tendsto x l (𝓝 z)) (hy : Tendsto y l (𝓝 z))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ i in l, dist (x i) (y i) < ε :=
  (retarget (hx.dist hy) (dist_self _)).eventually_lt_const hε

variable {P Z : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  {S : Saddle P Z} {b : Bool}

namespace Tip

def shadow (T : Tip S b) (p : P) (q : Z) (J : Set ℕ) :=
  Shadows S b T.A.g (T.A.v S.p0) p q J

lemma mono_shadow (T : Tip S b) (p : P) (q : Z) (J : Set ℕ) :
    Monotone (T.shadow p q J) :=
  fun _ _ h _ h' => ⟨h'.1.trans_le h, fun j hj => (h'.2 j hj).trans_le h⟩

def Tracks (T : Tip S b) {ι : Type} (l : Filter ι) (p : ι → P)
    (q : ι → Z) (J : ι → Set ℕ) (w : ι → Z) : Prop :=
  ∀ ε > 0, ∀ᶠ i in l, T.shadow (p i) (q i) (J i) ε (w i)

def Inside (T : Tip S b) (V : Set (Z × Z)) (a : ℕ) (p : P) (q : Z)
    (J : Set ℕ) (w : Z) : Prop :=
  ∀ j ≥ a, j ∈ J → T.walk j p (q, w) ∈ V

/-- The index `a` suffices to get into `V` for any tracking family. -/
def Deep (T : Tip S b) (V : Set (Z × Z)) (a : ℕ) : Prop :=
  ∀ {ι : Type} {l : Filter ι} {p : ι → P} {q w : ι → Z} {J : ι → Set ℕ},
    Tendsto q l (𝓝 T.x) → T.Tracks l p q J w →
    ∀ᶠ i in l, T.Inside V a (p i) (q i) (J i) (w i)

lemma deep (T : Tip S b) {V} (hV : V ∈ 𝓝 (S.o S.p0)) :
    ∀ᶠ a in atTop, T.Deep V a := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV
  refine (tail (Metric.tendsto_nhds.mp T.tends _ (half_pos hε))).mono ?_
  intro a ha ι l p q w J hq ht
  refine ((hq.eventually ha).and (ht _ (half_pos hε))).mono fun i h j hj hj' =>
    hball (via (h.2.2 j hj') (h.1 j hj))

variable {T : Tip S b} {ι : Type} {l : Filter ι} {p : ι → P} {q w : ι → Z} {J : ι → Set ℕ}

lemma Tracks.tendsto (ht : T.Tracks l p q J w) (hq : Tendsto q l (𝓝 T.x)) :
    Tendsto w l (𝓝 T.pin) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hv := Metric.tendsto_nhds.mp (T.lip.cont.comp hq) _ (half_pos hε)
  exact (hv.and (ht _ (half_pos hε))).mono fun _ h => via h.2.1 h.1

lemma Tracks.inside (ht : T.Tracks l p q J w) (hq : Tendsto q l (𝓝 T.x))
    (V : Set (Z × Z)) (hV : V ∈ 𝓝 (S.o S.p0)) :
    ∃ a, ∀ᶠ i in l, T.Inside V a (p i) (q i) (J i) (w i) :=
  let ⟨a, ha⟩ := (T.deep hV).exists
  ⟨a, ha hq ht⟩

variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ Z]

lemma shadow_of (hf : Family S.p0 S.f)
    (hp : Tendsto p l (𝓝 S.p0)) (hq : Tendsto q l (𝓝 T.x)) (hw : Tendsto w l (𝓝 T.pin))
    {ε : ℝ} (hε : 0 < ε) {a : ℕ}
    (h : ∀ᶠ i in l,
      T.Inside (Metric.ball (S.o S.p0) (ε / 2)) a (p i) (q i) (J i) (w i)) :
    ∀ᶠ i in l, T.shadow (p i) (q i) (J i) ε (w i) := by
  have hv := T.lip.cont.comp hq
  obtain ⟨n, hn, htail⟩ := ((eventually_ge_atTop a).and
    (tail (Metric.tendsto_nhds.mp T.tends _ (half_pos hε)))).exists
  -- Initial finitely many points by continuity; the rest are inside the box.
  have initial : ∀ᶠ i in l, ∀ j ∈ Iio n,
      dist (T.walk j (p i) (q i, w i)) (T.walk j S.p0 (q i, T.A.v S.p0 (q i))) < ε := by
    refine (eventually_all_finite (finite_Iio n)).mpr fun j _ => ?_
    have g := ((T.walk_family hf j).smooth (T.x, T.pin)).continuousAt.tendsto
    exact (close (g.comp (hp.prodMk_nhds (hq.prodMk_nhds hw)))
      (g.comp (tendsto_const_nhds.prodMk_nhds (hq.prodMk_nhds hv))) hε : _)
  filter_upwards [close hw hv hε, hq.eventually htail, h, initial] with i hm ht hi h0
  refine ⟨hm, fun j hj => ?_⟩
  rcases lt_or_ge j n with hj' | hj'
  · exact h0 j hj'
  · apply via (Metric.mem_ball.mp (hi j (hn.trans hj') hj))
    rw [dist_comm]
    exact ht j hj'

lemma tracks_of (hf : Family S.p0 S.f)
    (hp : Tendsto p l (𝓝 S.p0)) (hq : Tendsto q l (𝓝 T.x)) (hw : Tendsto w l (𝓝 T.pin))
    (ht : ∀ V ∈ 𝓝 (S.o S.p0), ∃ a, ∀ᶠ i in l, T.Inside V a (p i) (q i) (J i) (w i)) :
    T.Tracks l p q J w :=
  fun _ hε =>
    let ⟨_, ha⟩ := ht _ (Metric.ball_mem_nhds _ (half_pos hε))
    shadow_of hf hp hq hw hε ha

end Tip

/-! ## Selection of an infinite passage -/

lemma branch_congr {A : Station P Z} {x : Z} (ha : Branch S b A x) {v : P → Z → Z}
    (he : ∀ᶠ z : P × Z in 𝓝 (S.p0, x), v z.1 z.2 = A.v z.1 z.2) :
    Branch S b ⟨A.g, v⟩ x :=
  ⟨ha.family, ha.smooth.congr_of_eventuallyEq he,
    ha.tendsto.congr' ((tendsto_snd.eventually he).mono fun z h =>
      congrArg (fun w => (either b (S.f z.2.1))^[z.1] (A.g z.2.1 (z.2.2, w))) h.symm)⟩

section

variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ Z] [CompleteSpace Z]
  (C : Chart S)
include C

lemma continuation_eq (T : Tip S b) {v : P → Z → Z}
    (hv : Branch S b ⟨T.A.g, v⟩ T.x) (hp : v S.p0 T.x = T.pin) :
    ∀ᶠ z : P × Z in 𝓝 (S.p0, T.x),
      continued S b T.A.g (T.A.v S.p0) z.1 z.2 = v z.1 z.2 := by
  let R := fun z : P × Z => T.shadow z.1 z.2 univ
  let l := 𝓝 (S.p0, T.x)
  let s := Function.uncurry v
  have ht : T.Tracks l Prod.fst Prod.snd (fun _ => univ) s := by
    refine Tip.tracks_of C.valid.family continuousAt_fst continuousAt_snd
      (retarget hv.smooth.continuousAt hp) fun V hV => ?_
    obtain ⟨a, h⟩ := (tail (hv.tendsto.eventually (show ∀ᶠ y in _, y ∈ V from hV))).exists
    exact ⟨a, h.mono fun _ hi j hj _ => hi j hj⟩
  have hf : Forced l R s := by
    intro ι m k x hk hw
    change T.Tracks m (fun i => (k i).1) (fun i => (k i).2) (fun _ => univ) x at hw
    refine C.unique hv hk.fst_nhds hk.snd_nhds
      (retarget (hw.tendsto hk.snd_nhds) hp.symm) ?_
    refine tendsto_def.mpr fun V hV => ?_
    obtain ⟨a, h⟩ := hw.inside hk.snd_nhds V hV
    exact ((tendsto_fst.eventually (eventually_ge_atTop a)).and (tendsto_snd.eventually h)).mono
      fun z hz => hz.2 z.1 hz.1 (mem_univ _)
  have he := (hf.select (fun _ => T.mono_shadow ..)
    (fun ε hε => (ht ε hε).mono fun z h => ⟨s z, h⟩)).1
  exact he.mono fun _ h => by rw [continued]; exact h

end

/-! ## Selection of finite passages

Two tests: `joins` is based purely on shadowing, while `Crosses` is the
condition to which local dwell existence/uniqueness applies.
-/

/-- Index of a finite passage (length, parameter and the two positions). -/
abbrev Idx (P Z : Type) := ℕ × P × Z × Z

namespace Idx

variable {P Z : Type}

/-- First (or last) half, as an index set. -/
def half (i : Idx P Z) : Set ℕ := Iic (i.1 / 2)

def p (i : Idx P Z) := i.2.1
def left (i : Idx P Z) := i.2.2.1
def right (i : Idx P Z) := i.2.2.2

end Idx

variable (A : Tip S false) (B : Tip S true)

def center : P × Z × Z := (S.p0, A.x, B.x)

def germs : Filter (Idx P Z) := atTop ×ˢ 𝓝 (center A B)

def spans (i : Idx P Z) (v : Z × Z) : Prop :=
  Spans (passage S A.A B.A i.1 i.p) i.2.2 v

def joins (i : Idx P Z) (ε : ℝ) (v : Z × Z) : Prop :=
  spans A B i v ∧
    A.shadow i.p i.left i.half ε v.1 ∧ B.shadow i.p i.right i.half ε v.2

lemma mono_joins (i : Idx P Z) : Monotone (joins A B i) :=
  fun _ _ h _ ht =>
    ⟨ht.1, A.mono_shadow _ _ _ h _ ht.2.1, B.mono_shadow _ _ _ h _ ht.2.2⟩

/-- Cross between stations with the middle part of the orbit in `U`.
We check this by halves, walking in opposite directions from each station;
`a` is the length of each arm (before the middle part starts). -/
def Crosses (U : Set (Z × Z)) (a : ℕ) (i : Idx P Z) (v : Z × Z) : Prop :=
  spans A B i v ∧
    A.Inside U a i.p i.left i.half v.1 ∧ B.Inside U a i.p i.right i.half v.2

def picked (i : Idx P Z) := link S A.A B.A i.1 i.p i.2.2

lemma picked_eq (i : Idx P Z) : picked A B i = pick (joins A B i) := by
  rw [picked, link]
  rfl

/-- Local uniqueness characterization of the link. -/
structure Tracking : Prop where
  left : A.Tracks (germs A B) Idx.p Idx.left Idx.half (fun i => (picked A B i).1)
  right : B.Tracks (germs A B) Idx.p Idx.right Idx.half (fun i => (picked A B i).2)
  spans : ∀ᶠ i in germs A B, spans A B i (picked A B i)
  forced : Forced (germs A B) (joins A B) (picked A B)

lemma germ_left : Tendsto Idx.left (germs A B) (𝓝 A.x) :=
  tendsto_snd.snd_nhds.fst_nhds

lemma germ_right : Tendsto Idx.right (germs A B) (𝓝 B.x) :=
  tendsto_snd.snd_nhds.snd_nhds

lemma germ_p : Tendsto Idx.p (germs A B) (𝓝 S.p0) :=
  tendsto_snd.fst_nhds

variable {A B}

lemma forced_of_crosses {U : Set (Z × Z)} {a : ℕ} {v : Idx P Z → Z × Z}
    (ha : A.Deep U a) (hb : B.Deep U a)
    (h : ∀ {ι : Type} {l : Filter ι} {k : ι → Idx P Z} {w : ι → Z × Z},
      Tendsto k l (germs A B) → Tendsto w l (𝓝 (A.pin, B.pin)) →
      (∀ᶠ i in l, Crosses A B U a (k i) (w i)) → ∀ᶠ i in l, w i = v (k i)) :
    Forced (germs A B) (joins A B) v := by
  intro ι l k w hk hw
  have hx : A.Tracks l (fun i => (k i).p) (fun i => (k i).left)
      (fun i => (k i).half) (fun i => (w i).1) :=
    fun ε h => (hw ε h).mono fun _ h => h.2.1
  have hy : B.Tracks l (fun i => (k i).p) (fun i => (k i).right)
      (fun i => (k i).half) (fun i => (w i).2) :=
    fun ε h => (hw ε h).mono fun _ h => h.2.2
  have sx := (germ_left A B).comp hk
  have sy := (germ_right A B).comp hk
  exact h hk ((hx.tendsto sx).prodMk_nhds (hy.tendsto sy))
    (((hw 1 one_pos).mono (fun _ h => h.1)).and ((ha sx hx).and (hb sy hy)))

lemma tracking_of_crosses [FiniteDimensional ℝ P] [FiniteDimensional ℝ Z]
    (hf : Family S.p0 S.f)
    (h : ∀ U ∈ 𝓝 (S.o S.p0), ∃ a v,
      Tendsto v (germs A B) (𝓝 (A.pin, B.pin)) ∧
      (∀ᶠ i in germs A B, Crosses A B U a i (v i)) ∧
      Forced (germs A B) (joins A B) v) :
    Tracking A B := by
  have hex (ε : ℝ) (hε : 0 < ε) : ∀ᶠ i in germs A B, ∃ w, joins A B i ε w := by
    obtain ⟨a, v, hv, hc, _⟩ := h _ (Metric.ball_mem_nhds _ (half_pos hε))
    have ha := Tip.shadow_of hf (germ_p A B) (germ_left A B) hv.fst_nhds hε
      (J := Idx.half) (a := a) (hc.mono fun _ h => h.2.1)
    have hb := Tip.shadow_of hf (germ_p A B) (germ_right A B) hv.snd_nhds hε
      (J := Idx.half) (a := a) (hc.mono fun _ h => h.2.2)
    exact (hc.and (ha.and hb)).mono fun i h => ⟨v i, h.1.1, h.2⟩
  obtain ⟨_, v, _, _, hv⟩ := h univ univ_mem
  obtain ⟨eq, ht⟩ := hv.select (mono_joins A B) hex
  have hw : picked A B =ᶠ[germs A B] v :=
    eq.mono fun i hi => (picked_eq A B i).trans hi
  have hj (ε : ℝ) (hε : 0 < ε) : ∀ᶠ i in germs A B, joins A B i ε (picked A B i) :=
    (ht ε hε).mono fun _ h => by rw [picked_eq]; exact h
  refine ⟨fun ε h => (hj ε h).mono (fun _ h => h.2.1),
    fun ε h => (hj ε h).mono (fun _ h => h.2.2),
    (hj 1 one_pos).mono (fun _ h => h.1), ?_⟩
  intro ι l k w hk ht
  exact ((hv hk ht).and (hk.eventually hw)).mono fun _ h => h.1.trans h.2.symm

lemma Tracking.eq {v} (h : Tracking A B) (hv : Forced (germs A B) (joins A B) v) :
    picked A B =ᶠ[germs A B] v :=
  hv tendsto_id fun ε hε => h.spans.and ((h.left ε hε).and (h.right ε hε))

/-! ## Dwell versus crossing -/

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
lemma spans_iff {A B : Station P Z} {n : ℕ} {p : P} {q w : Z × Z} :
    Spans (passage S A B n p) q w ↔
      (S.f p)^[n] (A.g p (q.1, w.1)) = B.g p (q.2, w.2) :=
  (B.g p).symm_apply_eq

private lemma meet {i : Idx P Z} {v : Z × Z} (j k : ℕ) (h : k + j = i.1) :
    spans A B i v ↔ A.walk j i.p (i.left, v.1) = B.walk k i.p (i.right, v.2) := by
  change _ ↔ _ = (iter (S.f i.p) k).symm (B.A.g i.p _)
  rw [Equiv.eq_symm_apply]
  have e := A.walk_add k j i.p (i.left, v.1)
  rw [h] at e
  exact spans_iff.trans ⟨fun h => e.trans h, fun h => e.symm.trans h⟩

/-- Dwell length for the two arms of length `a`. -/
def rest (a n : ℕ) : ℕ := n - 2 * a

lemma rest_sum {a n : ℕ} (h : 2 * a ≤ n) : a + (rest a n + a) = n := by
  unfold rest
  omega

lemma crosses_iff {U : Set (Z × Z)} {i : Idx P Z} {v x y : Z × Z} {a : ℕ}
    {w : P → Z × Z → Z × Z} (hn : 2 * a ≤ i.1)
    (ha : A.walk a i.p (i.left, v.1) = w i.p (x.1, y.1))
    (hb : B.walk a i.p (i.right, v.2) = w i.p (y.2, x.2)) :
    Crosses A B U a i v ↔ Dwell S w U (rest a i.1) i.p x y := by
  have go (k : ℕ) :
      (S.f i.p)^[k] (w i.p (x.1, y.1)) = A.walk (k + a) i.p (i.left, v.1) := by
    rw [← ha]
    exact A.walk_add k a _ _
  have e := rest_sum hn
  constructor
  · rintro ⟨hs, l, r⟩
    refine ⟨?_, fun k hk => ?_⟩
    · rw [go, ← hb]
      exact (meet _ _ e).mp hs
    rw [go]
    by_cases h : k + a ≤ i.1 / 2
    · exact l _ (Nat.le_add_left ..) h
    · rw [(meet (k + a) (i.1 - (k + a)) (by omega)).mp hs]
      exact r _ (by omega) (show _ ≤ i.1 / 2 from by omega)
  · rintro ⟨he, h⟩
    rw [go, ← hb] at he
    have hs := (meet _ _ e).mpr he
    refine ⟨hs, fun j hj hj' => ?_, fun j hj hj' => ?_⟩
    · change j ≤ i.1 / 2 at hj'
      have l := h (j - a) (by omega)
      rwa [go, Nat.sub_add_cancel hj] at l
    · change j ≤ i.1 / 2 at hj'
      rw [← (meet ((i.1 - j - a) + a) j (by omega)).mp hs, ← go]
      exact h _ (by omega)

end OAI.MathematicalPhysics.NewtonianGravity.Two.U.Transmit.Construction
