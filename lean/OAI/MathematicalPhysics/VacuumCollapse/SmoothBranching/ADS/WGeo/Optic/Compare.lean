module


public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Optic.Motion
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.PrismCutAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.PrismDoubleAPI

/-!
# Comparing true cuts with cone graphs
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Optic

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Set Matrix ZoomCalc Wave Wave.Lab Screen
open Echo hiding band
open Screen.Channel (Cool Color)
open Echo.Rays (Dir)
open Glass (band)

-- We work internally with the full toolbox as indicated throughout.

set_option linter.unusedSectionVars false
open Sensor

/-! ## Slightly displaced vertex

To use moved cuts as probes for angular drift, we pull back by
a spatial displacement which is fixed to first order at the wall.
As small as the displacement will be, the metric palette is preserved
by Taylor expansion.
-/

section Abstract
section
variable {F : Type} [Field F]

def gap (x : Fin 3 → F) := 1 - x ⬝ᵥ x

def shiftBy (a x : Fin 3 → F) := x + gap x ^ 2 • a

variable [LinearOrder F] [IsStrictOrderedRing F]

theorem shiftBy_disk {a x : Fin 3 → F} (p : a ⬝ᵥ a ≤ 1/16) (h : 0 ≤ gap x) :
    0 ≤ gap (shiftBy a x) := by
  have nn (u : Fin 3 → F) : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hx : gap x ≤ 1 := sub_le_self _ (nn _)
  have v : 2 * (x ⬝ᵥ a) ≤ 1/2 := by
    have e := nn (x - (4 : F) • a)
    rw [dotProduct_sub,sub_dotProduct,smul_dotProduct,dotProduct_comm a x,
      dotProduct_smul,sub_dotProduct,smul_dotProduct] at e
    simp only [smul_eq_mul] at e
    unfold gap at h
    linear_combination e/4 + h/4 + 4*p
  have b : 2 * (x ⬝ᵥ a) + gap x ^ 2 * (a ⬝ᵥ a) ≤ 1 :=
    (add_le_add v (mul_le_mul (pow_le_one₀ h hx) p (nn _) zero_le_one)).trans
      (by norm_num)
  have i := mul_le_mul_of_nonneg_left b (sq_nonneg (gap x))
  rw [mul_one] at i
  have t := i.trans (show gap x ^ 2 ≤ gap x from by rw [sq]; exact mul_le_of_le_one_right h hx)
  unfold shiftBy
  simp only [gap] at *
  simp only [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,dotProduct_comm a x]
  linear_combination t

end

variable [Request] [Design] [Block] [Loom]
variable [ArcTheory] [GenericTheory] [IntegrationTheory] [KmanTheory] [KBridgeTheory]
variable [Channel.Theory] [Channel.Transfer]
variable [ElemTheory] [PhasePaletteTheory] [PaletteTheory]

variable [Box.StepTheory]

def mask (p : Space) := gap (space p) ^ 2
def push (a : KV 3) (p : Space) := p + mask p • ktx 0 a

def cov (x : KV 3) := (-4 * gap x) • x

def jet (a x : KV 3) : Mat :=
  1 + vecMulVec (ktx 0 a) (ktx 0 (cov x))

def shifted (a : KV 3) (g : LabTen) : LabTen := fun θ p =>
  (jet a (space p))ᵀ * g θ (push a p) * jet a (space p)

/-- Displacements can be much larger than the metric perturbation. -/
abbrev weight := 0.002 * (s 600 : ℝ)

theorem le_weight : threshold ≤ weight := by price []
theorem weight_le : weight ≤ strength := by price []

theorem push_apply (a x : KV 3) (t : K) :
    push a (ktx t x) = ktx t (shiftBy a x) := by
  unfold push mask
  rw [← ktx_smul,mul_zero,← ktx_add,add_zero]
  rw [show space (ktx t x) = x from ksp_ktx ..]
  rfl

theorem push_zero (a : KV 3) (p : Space) : push a p 0 = p 0 := by simp [push]

theorem stamp_shifted (a : KV 3) (g : LabTen) (ν θ : Phase) (p : Space) :
    stamp ν (shifted a g) θ p =
      (jet a (space p))ᵀ * stamp ν g θ (push a p) * jet a (space p) := by
  rw [stamp,shifted,stamp,push_zero]

variable {a : KV 3} {p : Space}

theorem tiny_sq (v : Price weight a) : a ⬝ᵥ a ≤ 1/16 := by
  zprice +sign [v.kdot v]

theorem maps_push (v : Price weight a) (h : p ∈ kTube) : push a p ∈ kTube := by
  have t := shiftBy_disk (tiny_sq v) (x := ksp p) (sub_nonneg.mpr h)
  rw [← ktx_ksp p,push_apply]
  change (ksp _ ⬝ᵥ ksp _) ≤ 1
  rw [ksp_ktx]
  exact sub_nonneg.mp t

theorem gap_price {x : KV 3} (v : Price 0 x) : Price 0 (gap x) :=
  Price.one.sub ((v.kdot v).mono (by price []))

theorem jet_small (v : Price weight a) {x : KV 3} (h : Price 0 x) :
    Price weight (jet a x - 1) := by
  have c : Price 0 (cov x) := by unfold cov; zprice [gap_price h,h]
  rw [jet,add_sub_cancel_left]
  intro i j
  exact (((Price.zero.ktx v).apply i).mul ((Price.zero.ktx c).apply j)).mono (by price [])

theorem reg_gap : RegularZ 0 (fun p => gap (space p)) kTube :=
  (RegularZ.const _).sub (reg_space.bilinear reg_space (dotProductBilin K K))

theorem reg_jet (a : KV 3) : RegularZ 0 (fun p => jet a (space p)) kTube := by
  have c := (((RegularZ.const (-4 : K)).mul reg_gap).smul reg_space)
  have b := ((RegularZ.const (0 : K)).pair c).linear Gauge.assemble
  exact (RegularZ.const _).add
    (RegularZ.matrix fun i j => (RegularZ.const _).mul (b.apply j))

variable {P : Plan} {k : ℝ} {g : LabTen}

theorem jet_bulk (s : P.Valid k) (a : KV 3) : P.Bulk k (fun _ p => jet a (space p)) :=
  PaletteTheory.unit_bulk s ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩ (reg_jet a)

theorem mask_bulk (s : P.Valid k) : P.Bulk k (fun _ => mask) :=
  PaletteTheory.unit_bulk s ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩ (reg_gap.pow 2)

theorem hol_bulk (b : P.Bulk k g) (θ : Phase) (h : p ∈ kThick (2*k) kTube) :
    Hol (g θ) (disc (2*k) p) :=
  ((b.regularZ.right (fun _ h => ⟨trivial,h⟩)).thick).hol _ h

theorem dif_bulk (s : P.Valid k) (b : P.Bulk k g) (v : Space) :
    P.Bulk k (fun θ p => difZ (g θ) p v) := by
  have t := Plan.Bulk.sum (s := Finset.univ)
    (f := fun i θ p => v i • kDderiv i (g θ) p)
    (fun i _ => (b.kDderiv s i).const_smul _)
  exact t.congr s fun θ _ h => (expand ((hol_bulk b θ h).at_disc mem_kBall) v).symm

theorem iter_bulk (s : P.Valid k) (b : P.Bulk k g) (v : Space) (n : ℕ) :
    P.Bulk k (fun θ p => iterZ n (g θ) p (fun _ => v)) := by
  induction n with
  | zero => simpa only [iterZ_zero]
  | succ n ih =>
    simp only [iterZ_succ]
    exact dif_bulk s ih v

theorem coeff_bulk (s : P.Valid k) (b : P.Bulk k g) (v : Space) (n : ℕ) :
    P.Bulk k (fun θ p => coeffZ (fun t => g θ (p + t • v)) n) := by
  simp only [coeffZ_line]
  exact (iter_bulk s b v n).const_smul _

theorem mask_price (h : p ∈ kTube) : Price 0 (mask p) := by
  unfold mask; zprice [gap_price (price_kTube h)]

theorem push_bulk (s : P.Valid k) (m : 2*k ≤ fee) (b : P.Bulk k g)
    (h : Price weight a) :
    P.Bulk k (fun θ p => g θ (push a p)) := by
  let v := (mon 1)⁻¹ • ktx 0 a
  have pv : Price (2*k) v := by unfold v; zprice [Price.zero.ktx h,m]
  let T p := mask p * mon 1
  have t : P.Bulk k (fun _ => T) :=
    (mask_bulk s).mul (Plan.Bulk.const s _) s
  have tt (i : ℕ) : P.Bulk k (fun _ p => T p ^ i) := by
    induction i with
    | zero => simp only [pow_zero]; exact Plan.Bulk.const s _
    | succ _ ih =>
      simp only [pow_succ]
      exact ih.mul t s
  obtain ⟨w,pw⟩ := b.exists_price
  let F (i : ℕ) θ p := T p ^ i • coeffZ (fun u => g θ (p + u • v)) i
  apply Plan.Bulk.limit s
  intro r
  obtain ⟨n,l⟩ := exists_nat_gt (r-w)
  refine ⟨_, Plan.Bulk.sum (s := Finset.range n) (f := F)
    (fun i _ => (tt i).smul (coeff_bulk s b v i) s),?_⟩
  intro θ p hp
  have bnd u (hu : u ∈ delta) : Price w (g θ (p+u • v)) := by
    apply b.price_thick s pw
    rw [← kThick_idem]
    refine ⟨p,hp,show High _ (_-p) from ?_⟩
    rw [add_sub_cancel_left]
    zprice [mem_delta.mp hu,pv]
  have pt : Price 1 (T p) :=
    t.price_thick s (fun _ _ h => by unfold T; zprice [mask_price h]) θ p hp
  have e := ((hol_bulk b θ hp).line pv).price_sub_sum_range bnd zero_lt_one pt n
  have tv : T p • v = mask p • ktx 0 a := by
    unfold T v
    rw [smul_smul,mul_inv_cancel_right₀ (mon_pos _).ne']
  rw [tv,mul_one] at e
  exact e.sub_symm.mono (by price [l])

theorem shifted_bulk (s : P.Valid k) (m : 2*k ≤ fee) (b : P.Bulk k g)
    (h : Price weight a) :
    P.Bulk k (shifted a g) :=
  let j := jet_bulk s a
  ((j.linear (Matrix.transposeLinearEquiv _ _ _ _).toLinearMap).mul
    (push_bulk s m b h) s).mul j s

variable {σ : Speed}

theorem bg_shift (v : Price weight a) (h : p ∈ kTube) :
    Price weight (kBg (push a p) - kBg p) := by
  have w : Price weight (push a p - p) := by
    rw [push,add_sub_cancel_left]
    exact ((mask_price h).smul (Price.zero.ktx v)).mono (by price [])
  exact (((tightZ_kBg.regularZ le_rfl).hol _ h).price_sub_disc
    (fun _ _ => price_bg _) (w.high (by price [])) mem_kBall w).mono (by price [])

theorem shifted_radiant (c : Chord P k σ g) (v : Price weight a) :
    Radiant P k weight σ.ν (shifted a g) := by
  have r := radiant c
  refine ⟨r.valid,r.good,r.width,le_weight,r.rate,shifted_bulk r.valid r.width r.bulk v,
    ?_,?_⟩
  · intro θ p h
    have q := maps_push v h
    have s := (r.small θ _ q).mono weight_le
    have b := (s.mono (show 0 ≤ weight by price [])).add (price_bg (push a p))
    rw [sub_add_cancel] at b
    exact ((pull_close b (jet_small v (price_kTube h)) (by price [])).sub_trans s).sub_trans
      (bg_shift v h)
  · intro θ p h
    rw [shifted]
    rw [Matrix.IsSymm,transpose_mul,transpose_mul,(r.sym θ _ (maps_push v h)).eq,transpose_transpose,Matrix.mul_assoc]

def pullShift (G : Form) (a : KV 3) : Form := fun p =>
  (jet a (space p))ᵀ * G (push a p) * jet a (space p)

structure Edge (G : Form) (a : KV 3) (t : K) (d : Dir) (A : Face) : Prop where
  light : Light weight (pullShift G a)
  tiny : Price weight a
  fresh : Fresh weight d A
  center (n) : A 0 n = t
  null : nullOn (pullShift G a) A

theorem pull_zero (G : Form) : pullShift G 0 = G := by
  have e : ktx 0 (0 : KV 3) = 0 := ktx_ksp 0
  funext p
  simp [pullShift,jet,push,e]

theorem glass_edge (h : Sensor.Good σ g) (θ : Phase) (d : Dir) :
    Edge (stamp σ.ν g θ) 0 (glass σ.ν g).vertex d ((glass σ.ν g).face d θ) := by
  have s := solves (adjusted h) θ
  have l := light h θ
  refine ⟨?_, Price.zero, ⟨(s.fresh d).toRound,
    fun _ b _ => ((s.fresh d).cost _ b _).mono weight_le⟩,
    s.start d, by rw [pull_zero]; exact s.eqn d⟩
  rw [pull_zero]
  exact ⟨le_weight,l.hol,fun _ b => (l.small _ b).mono weight_le,l.sym⟩

/-- Common arrival cut for all stamps, including displaced. -/
def moved (ν : Phase) (g : LabTen) (a : KV 3) (t : K) (d : Dir) : KS2 → K :=
  final (some t) (stamp ν (shifted a g) 0) d endpt

theorem moved_edge (h : Sensor.Good σ g) (v : Price weight a) {t : K}
    (w : Price weight t) (θ : Phase) (d : Dir) :
    ∃ A, Edge (stamp σ.ν g θ) a t d A ∧ A endpt = moved σ.ν g a t d := by
  obtain ⟨_,_,c⟩ := h
  have r := shifted_radiant c v
  have s := r.solves_at w θ
  have i : Allow weight (some t) := w
  have e : stamp σ.ν (shifted a g) θ = pullShift (stamp σ.ν g θ) a :=
    funext (stamp_shifted a g σ.ν θ)
  refine ⟨_,⟨by rw [← e]; exact r.light _, v,s.fresh d,s.start d,?_⟩,
    funext (cool_wall (r.final_cool i d) θ 0)⟩
  rw [← e]
  exact s.eqn d

theorem vertex_price (h : Sensor.Good σ g) :
    Price strength (glass σ.ν g).vertex := by
  have s := solves (adjusted h) 0
  have a := (s.fresh .plus).cost _ start pole
  simpa only [Pi.sub_apply,bare,mul_zero,sub_zero,s.start] using a

/-! ## The contact estimate

Take contact of a true cut function with the rendered eikonal graph.
In K the two angular derivatives match, and in the radial derivative
there is a (signed) jump. The maximizing test is chosen so the gap in
value is priced at worst one power lower than this jump. Here we show
the two null equations imply small jump. This uses that the true and
model metrics correspond at equal times even though the contact
values may differ. -/

variable {u : Par} {A : Face}

def radial (u : Par) := ktx 0 (scale u.1 • u.dir.val)

theorem radial_der (e : u.covers) (v : Par) :
    (scale u.1 • u.dir.val) ⬝ᵥ difZ Par.spatial u v = v.1 := by
  rw [(Par.spatial_der e v).difZ,smul_dotProduct,dotProduct_add,dotProduct_smul,
    u.dir.property,dotProduct_smul,Par.tangent_dot e,smul_zero,add_zero]
  simp [mul_div_cancel₀ _ (exact_scale e.1.1).ne_zero]

theorem radial_ray (e : u.covers) (d : Dir) :
    radial u ⬝ᵥ ray d u.1 u.dir = d.val := by
  rw [radial,ray,ktx_dotProduct,zero_mul,zero_add,smul_dotProduct,dotProduct_smul,u.dir.property]
  simp [mul_div_cancel₀ _ (exact_scale e.1.1).ne_zero]

theorem normal_jump (s : Smooth A) (e : u.covers) {η : KV 3} {j : K}
    (h : ∀ v, difZ (Par.time A) u v - η ⬝ᵥ difZ Par.spatial u v = j * v.1) :
    ξ A u.1 u.dir - ktx (-1) η = j • radial u := by
  rw [ξ,← ktx_sub,sub_self,radial,← ktx_smul,mul_zero]
  congr 1
  funext i
  obtain ⟨v,v'⟩ := Par.onto e (Pi.single i 1)
  apply (show ∀ a b : KV 3, a ⬝ᵥ difZ Par.spatial u v = b ⬝ᵥ difZ Par.spatial u v → a i = b i from
    fun a b t => by simpa [v'] using t)
  rw [sub_dotProduct,smul_dotProduct,radial_der e,← (Par.key e s v).difZ,h,smul_eq_mul]

theorem polarization {M H : Mat} (s : Safe M) (sym : M.IsSymm)
    {X Y N : Space} {j : K} {w : ℝ} (l : 0 < w)
    (a : quad M X = 0) (b : quad H Y = 0) (p : Price w (M-H))
    (n : Price 0 N) (v : Price 0 (raised M X))
    (d : ExactPrice 0 (N ⬝ᵥ raised M X))
    (h : X-Y = j • N) (q : High 0 j) :
    Price w j := by
  have sh : Safe H := s.sub (p.sub_symm.high l)
  obtain ⟨z,lz,jz⟩ := q
  have t : Price (min w z) (raised M X - raised H Y) := by
    apply sh.reflect
    rw [mulVec_sub,sh.lower,← sub_sub_sub_cancel_left _ _ X]
    have y := p.mulVec v
    rw [sub_mulVec,s.lower] at y
    rw [h]
    exact ((jz.smul n).mono (by price [])).sub (y.mono (by price []))
  have y : Price 0 (raised H Y) :=
    sub_sub_cancel (raised M X) (raised H Y) ▸ v.sub (t.mono (le_min l.le lz.le))
  have r : ExactPrice 0 (N ⬝ᵥ (raised M X + raised H Y)) := by
    rw [dotProduct_add,show ∀ a b : K, a+b = 2*a - (a-b) by intros; ring, ← dotProduct_sub]
    zprice [d,n.kdot t,l,lz]
  have k := quad_diff s sh sym X Y
  rw [h,a,b,sub_self,smul_dotProduct,eq_comm,sub_eq_zero,smul_eq_mul] at k
  have m := v.kdot (p.mulVec y)
  rw [← k] at m
  zprice [r,m]

theorem contact {g : Form} {d : Dir} (L : Light weight g)
    (fresh : Fresh weight d A) (eqn : nullOn g A)
    (e : u.covers) {η : KV 3} {j b : K}
    (jump : ∀ v, difZ (Par.time A) u v - η ⬝ᵥ difZ Par.spatial u v = j * v.1)
    (small : High 0 j)
    (maximal : ∀ w, Price w j → Price (w-1) (A u.1 u.dir - b))
    {H : Mat} (null : quad H (ktx (-1) η) = 0)
    {r : ℝ} (r0 : 0 < r)
    (err : Price r (g (ktx b (Par.spatial u)) - H)) :
    Price (r-1) (A u.1 u.dir - b) := by
  have x := e.1.1
  have n : Price 0 (radial u) :=
    Price.zero.ktx (((exact_scale x).price.smul u.dir.exactPrice_val.price).mono (by price []))
  have v := L.velocity_cost fresh x u.dir
  have dot : ExactPrice 0 (radial u ⬝ᵥ velocity g A u.1 u.dir) := by
    have t := n.kdot (L.velocity_diff fresh x u.dir)
    rw [dotProduct_sub, radial_ray e] at t
    have q : ExactPrice 0 d.val := by cases d <;> simp only [Dir.val] <;> zprice []
    zprice [q,t]
  apply maximal
  by_cases j0 : j = 0
  · rw [j0]; exact Price.zero
  obtain ⟨w,h⟩ := exists_exact j0
  have l : 0 < w := by zprice [h,small]
  have p : Price (min (w+1) r) (g (loc A u.1 u.dir) - H) :=
    ((L.time_diff (B := fun _ _ => b) x (maximal w h.price)).mono (by price [])).sub_trans
      (err.mono (min_le_right ..))
  have t := polarization (L.safe A x u.dir) (L.sym _ (loc_mem _ x _))
    (lt_min (add_pos l one_pos) r0) (eqn _ x e.1.2 _) null p n v dot
    (normal_jump fresh.smooth e jump) small
  zprice [h,t]

/-! ## Real contact data -/

end Abstract
namespace View
open scoped Extensions.Matrix

open Ray Filter
open scoped Real ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

variable [FlowTheory] [Ray.GaugeTheory]

abbrev Tensor := Matrix (Fin 4) (Fin 4) ℝ
abbrev Param := ℝ × V 3

section RealData
open SmoothBranching.Extensions

def sky : V 3 → S3 := (sph.stereo true).symm

theorem cont_sky : Continuous sky := sph.continuous_stereo_symm _

theorem sky_eq (t : ℝ) (x : V 3) :
    ESU.stereo.symm (tx t x) = (t, sky x) := by
  rw [ESU.stereo_symm, ← Ray.vecT_eq_tx]
  simp [sky]

def path : V 3 → V 4 := fun x => (sky x).1

theorem tan_incl (p v : V 4) :
    HasTan p v (incl ∘ ESU.stereo.symm) (boxFrame (ESU.stereo.symm p) (diskCo p *ᵥ v)) := by
  have hg := cm_incl (k := 1) (ESU.stereo.symm p)
  have hp := ESU.cd_stereo_symm (k := 1) p
  refine ⟨(cmAt_flat_iff.mp (hg.comp (p := ESU.stereo.symm) p hp)).differentiableAt one_ne_zero, ?_⟩
  rw [← mderiv_flat]
  refine (mderiv_comp (M := flat 4) (p := ESU.stereo.symm) p hg hp v).trans ?_
  rw [← incl_frame,diskCo,mulVec_mulVec,
    ← Matrix.mul_assoc, ESU.isDFrame.fr_co, one_mul]

theorem tan_sky (u v : Param) :
    HasTan u v (fun y => (y.1, path y.2))
      (boxFrame (u.1, sky u.2) (diskCo (tx u.1 u.2) *ᵥ tx v.1 v.2)) := by
  have t := HasTan.id u v
  have e := (t.fst.tx t.snd).comp (tan_incl ..)
  rw [sky_eq] at e
  rw [show (fun y : Param => (y.1,path y.2)) =
      (fun y => (incl ∘ ESU.stereo.symm) (tx y.1 y.2)) from funext fun _ => by
        rw [Function.comp_apply,sky_eq]; rfl]
  exact e

theorem diff_path (x : V 3) : DifferentiableAt ℝ path x :=
  (((HasTan.const x 0 (0:ℝ)).prod (HasTan.id x 0)).comp (tan_sky ..)).snd.diff

theorem diskCo_eq (x w : V 3) (t r : ℝ) :
    diskCo (tx t x) *ᵥ tx r w = tx r (coframe (sky x).1 (fderiv ℝ path x w)) := by
  have h := HasTan.id (t,x) (r,w)
  have a := h.fst.prod (h.snd.comp (g := path) ⟨diff_path x,rfl⟩)
  have e := (tan_sky (t,x) (r,w)).eq.symm.trans a.eq
  refine (boxCo_boxFrame (t,sky x) _).symm.trans ?_
  rw [e,boxCo,Ray.vecT_eq_tx]

def jetR (a x : V 3) : Tensor :=
  1 + vecMulVec (tx 0 a) (tx 0 ((-4 * gap x) • x))

theorem tx_dot (t s : ℝ) (v w : V 3) :
    tx t v ⬝ᵥ tx s w = t*s + v ⬝ᵥ w := by
  simp [dotProduct, Fin.sum_univ_succ]

theorem tan_shift (a x w : V 3) :
    HasTan x w (shiftBy a) (w + (-4 * gap x * (x ⬝ᵥ w)) • a) := by
  have h := HasTan.id x w
  have t := ((HasTan.const _ _ (1:ℝ)).sub (h.dot h)).pow 2
  rw [dotProduct_comm w, show (↑(2:ℕ):ℝ) * (1-x ⬝ᵥ x)^(2-1:ℕ) *
    (0 - (x ⬝ᵥ w + x ⬝ᵥ w)) = -4 * gap x * (x ⬝ᵥ w) by unfold gap; ring] at t
  have e := t.smul (HasTan.const _ _ a)
  rw [smul_zero,add_zero] at e
  exact h.add e

theorem jetR_eq (a x w : V 3) (r : ℝ) :
    jetR a x *ᵥ tx r w = tx r (fderiv ℝ (shiftBy a) x w) := by
  rw [jetR,add_mulVec,one_mulVec,vecMulVec_mulVec,tx_dot,zero_mul,zero_add,smul_dotProduct,
    smul_eq_mul,op_smul_eq_smul,← tx_smul,← tx_add,mul_zero,add_zero,(tan_shift ..).eq]

def co (a x : V 3) := diskCo (tx 0 (shiftBy a x)) * jetR a x

def back (a x f : V 3) : V 3 := sp (tx (-1) f ᵥ* co a x)

theorem tx_back (a x f : V 3) :
    tx (-1) (back a x f) = tx (-1) f ᵥ* co a x := by
  let v := tx (-1) f ᵥ* co a x
  have e : v ⬝ᵥ tx 1 0 = -1 := by
    unfold v co
    rw [← dotProduct_mulVec,← mulVec_mulVec,jetR_eq,diskCo_eq,tx_dot,map_zero,map_zero,
      coframe_zero,dotProduct_zero,add_zero,mul_one]
  rw [← tx_sp v,tx_dot,dotProduct_zero,add_zero,mul_one] at e
  exact (congrArg (tx · (sp v)) e.symm).trans (tx_sp v)

theorem back_dot (a x f w : V 3) :
    back a x f ⬝ᵥ w = f ⬝ᵥ coframe (sky (shiftBy a x)).1
      (fderiv ℝ path (shiftBy a x) (fderiv ℝ (shiftBy a) x w)) := by
  have e := tx_dot (-1) 0 (back a x f) w
  rw [tx_back,← dotProduct_mulVec,co,← mulVec_mulVec,jetR_eq,diskCo_eq,tx_dot] at e
  exact add_left_cancel e.symm

theorem null_pull (H C : Tensor) (v : V 4) (e : v ⬝ᵥ (H⁻¹ *ᵥ v) = 0) :
    (v ᵥ* C) ⬝ᵥ ((pull H C)⁻¹ *ᵥ (v ᵥ* C)) = 0 := by
  rw [pull,Matrix.mul_inv_rev,Matrix.mul_inv_rev,← dotProduct_mulVec,← mulVec_transpose,
    mulVec_mulVec,mulVec_mulVec]
  by_cases hc : IsUnit C.det
  · have ht : IsUnit Cᵀ.det := by rwa [det_transpose]
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,mul_nonsing_inv C hc,one_mul,
      Matrix.mul_assoc,nonsing_inv_mul _ ht,mul_one,e]
  · rw [nonsing_inv_apply_not_isUnit _ hc,zero_mul,mul_zero,zero_mul,zero_mulVec,dotProduct_zero]

def material (h : Rep) (a : V 3) (b : ℝ) (x : V 3) : Tensor :=
  pull (h (tx b (shiftBy a x))) (jetR a x)

theorem material_eq {a x : V 3} (h : Rep) (d : shiftBy a x ∈ ADS.disk) (b : ℝ) :
    material h a b x =
      pull (doubled h (b,sky (shiftBy a x))) (co a x) := by
  have m : tx b (shiftBy a x) ∈ ADS.tube := show sp (tx b _) ∈ ADS.disk from by rwa [sp_tx]
  rw [material,← unframed_doubled (g := h) m,unframed,sky_eq,DiskChart.pull_pull,co,
    ← diskCo_shift (tx 0 _) b,← tx_add,zero_add,add_zero]

/-- True cuts to compare with the K graphs; time relative to O. -/
structure Trial where
  h : Rep
  s : Sense
  O : ℝ
  t : ℝ
  a : V 3

namespace Trial

variable (T : Trial) {x : V 3}

abbrev q := sky T.a
abbrev y (x : V 3) := sky (shiftBy T.a x)
abbrev G := doubled T.h
abbrev source := T.O + T.t

def beta (x : V 3) := arrival T.G T.s T.source T.q (T.y x) - T.O
def target (x : V 3) := dTarget T.G T.s T.source T.q (T.y x)
def η (x : V 3) := back T.a x (T.target x)

structure Checks (ε : ℝ) : Prop where
  good : Ray.Good T.G
  tiny : T.a ⬝ᵥ T.a ≤ 1/16
  cut {x : V 3} : x ∈ ADS.disk → Cut T.G T.s T.source T.q (T.y x) ε
  arc {x : V 3} : x ∈ ADS.disk → arc T.q (T.y x) < π

theorem cont_shift (a : V 3) : Continuous (shiftBy a) :=
  continuous_iff_continuousAt.mpr fun _ => (tan_shift _ _ 0).diff.continuousAt

namespace Checks
variable {T} {ε : ℝ} (c : T.Checks ε)
include c

theorem shift (d : x ∈ ADS.disk) : shiftBy T.a x ∈ ADS.disk :=
  sub_nonneg.mp (shiftBy_disk c.tiny (sub_nonneg.mpr d))

theorem cont (d : x ∈ ADS.disk) : ContinuousAt T.beta x :=
  ((c.cut d).continuousAt.comp (cont_sky.comp (cont_shift T.a)).continuousAt).sub
    continuousAt_const

theorem short (d : x ∈ ADS.disk) : |T.beta x - T.t| ≤ 2.6 := by
  rw [beta,sub_sub]
  exact (c.cut d).short.abs.le.trans (c.cut d).short.2

theorem zero : T.beta 0 = T.t := by
  have d : (0:V 3) ∈ ADS.disk := by simp [ADS.disk]
  rw [beta, (c.cut d).self (by simp [q,y,shiftBy,gap]),source,add_sub_cancel_left]

theorem apart (d : x ∈ ADS.disk) (ne : x ≠ 0) : T.q ≠ T.y x := by
  intro h
  have r := rad_pos_iff.mpr ne
  have s : rad x ≤ 1 := le_of_sq_le_sq (by rw [rad_sq,one_pow]; exact d) zero_le_one
  have v : rad T.a ≤ 1/4 :=
    le_of_sq_le_sq (by rw [rad_sq]; exact c.tiny.trans (by norm_num)) (by norm_num)
  have m (z : V 3) : z ∈ (sph.stereo true).target := by simp [sph.stereo_target]
  have e : x + gap x ^ 2 • T.a = T.a :=
    (sph.stereo true).symm.injOn (m _) (m _) h.symm
  have b := congrArg rad (eq_sub_of_add_eq e)
  rw [show T.a - gap x ^ 2 • T.a = (1 - gap x ^ 2) • T.a by rw [sub_smul,one_smul],rad_smul] at b
  have k : |1 - gap x ^ 2| ≤ 2 * rad x := by
    rw [gap,← rad_sq]
    have u : 0 ≤ 1 - rad x ^ 2 := sub_nonneg.mpr (pow_le_one₀ r.le s)
    rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_one₀ u (sub_le_self _ (sq_nonneg _))))]
    linear_combination 2 * rad x * s + sq_nonneg (rad x ^ 2)
  have l := b.le.trans (mul_le_mul k v (rad_nonneg _) (by positivity))
  linarith only [l,r]

theorem null (d : x ∈ ADS.disk) (ne : x ≠ 0) :
    let v := tx (-1) (T.η x)
    v ⬝ᵥ ((material T.h T.a (T.O + T.beta x) x)⁻¹ *ᵥ v) = 0 := by
  dsimp only [η,beta]
  rw [material_eq _ (c.shift d),tx_back,add_sub_cancel]
  apply null_pull
  rw [← Ray.vecT_eq_tx]
  exact (c.cut d).residual (c.apart d ne) c.good

theorem tangent (d : x ∈ ADS.disk) (ne : x ≠ 0) (w : V 3) :
    HasTan x w T.beta (T.η x ⬝ᵥ w) := by
  have g := c.cut d
  have h := c.apart d ne
  let v := fderiv ℝ path (shiftBy T.a x) (fderiv ℝ (shiftBy T.a) x w)
  have ty : HasTan x w (fun z => (T.y z).1) v :=
    (show HasTan x w (shiftBy T.a) _ from ⟨(tan_shift _ _ w).diff,rfl⟩).comp (g := path)
      ⟨diff_path _,rfl⟩
  have t := (HasTan.const _ _ T.source).prod ((HasTan.const _ _ T.q.1).prod ty)
  have a := g.canonical h c.good
  have b := g.d h a.1 0 0 v
  rw [a.2,one_mul,mul_zero,coframe_zero,dotProduct_zero,sub_zero,zero_add] at b
  have f := (t.comp (g := liftArrival T.G T.s) ⟨g.diff h,b⟩).sub (HasTan.const _ _ T.O)
  rw [sub_zero] at f
  rw [η,back_dot,show T.beta = fun y => liftArrival T.G T.s (T.source,T.q.1,(T.y y).1) - T.O
    from funext fun y => by rw [liftArrival_incl]; rfl]
  exact f

theorem target_bound (d : x ∈ ADS.disk) (ne : x ≠ 0) :
    ‖T.target x‖ ≤ ε + 1 := by
  have h := c.apart d ne
  rw [← sub_add_cancel (T.target x) (T.s.val • heading T.q (T.y x))]
  apply (norm_add_le ..).trans (add_le_add ((c.cut d).target_err h) _)
  rw [norm_smul,Real.norm_eq_abs,Sense.abs_val,one_mul]
  exact (norm_le_rad _).trans
    (rad_heading h (c.arc d)).le

end Checks
end Trial

theorem mem_disk (x : V 3) : x ∈ ADS.disk ↔ rad x ≤ 1 := by
  rw [ADS.disk,mem_ofPred,← rad_sq,sq_le_one_iff_abs_le_one,abs_of_nonneg (rad_nonneg _)]

theorem compact_disk : IsCompact ADS.disk := by
  rw [show ADS.disk = {x | rad x ≤ 1} by ext; exact mem_disk _]
  exact isCompact_rad_le _

theorem cont_co : Continuous (fun z : V 3 × V 3 => co z.1 z.2) := by
  have h : Continuous (fun z : V 3 × V 3 => gap z.2) :=
    continuous_const.sub (continuous_snd.dotProduct continuous_snd)
  have s : Continuous (fun z : V 3 × V 3 => shiftBy z.1 z.2) :=
    continuous_snd.add ((h.pow 2).smul continuous_fst)
  refine ((cd_diskCo (k := 0)).continuous.comp
    (continuous_const.tx s)).mul ?_
  exact continuous_const.add ((continuous_const.tx continuous_fst).matrix_vecMulVec
    (continuous_const.tx ((continuous_const.mul h).smul continuous_snd)))

theorem cont_back : Continuous (fun z : (V 3 × V 3) × V 3 => back z.1.1 z.1.2 z.2) :=
  continuous_sp.comp ((continuous_const.tx continuous_snd).matrix_vecMul
    (cont_co.comp continuous_fst))

theorem bound_η : ∃ C : ℝ, ∀ (T : Trial) {ε}, T.Checks ε → ε ≤ 1 →
    ∀ {x}, x ∈ ADS.disk → x ≠ 0 → ‖T.η x‖ ≤ C := by
  obtain ⟨C,h⟩ := ((compact_disk.prod compact_disk).prod
    (isCompact_closedBall 0 2)).exists_bound_of_continuousOn cont_back.continuousOn
  refine ⟨C,fun T _ c le x d ne => h ((T.a,x),T.target x) ⟨⟨?_,d⟩,?_⟩⟩
  · exact c.tiny.trans (by norm_num)
  · rw [Metric.mem_closedBall,dist_zero_right]
    exact (c.target_bound d ne).trans (by linarith only [le])

theorem sky_val (x : V 3) :
    (sky x).1 = packQ (sph.factor x • x) (sph.factor x - 1) := by
  change sph.param true x = _
  rw [sph.param,sph.sign,ite_eq_left rfl,one_mul]
  funext i
  fin_cases i <;> rfl

theorem z_sky (x : V 3) : S3.z (sky x) = sph.factor x - 1 := by
  rw [S3.z,sky_val,reQ_packQ]

theorem xyz_sky (x : V 3) : S3.xyz (sky x) = sph.factor x • x := by
  rw [S3.xyz,sky_val,imQ_packQ]

theorem sky_zero : sky 0 = 1 := S3.ext_xyz_z
  (by rw [xyz_sky,smul_zero,S3.xyz_one])
  (by rw [z_sky,S3.z_one,sph.factor,dotProduct_zero]; norm_num)

theorem arc_near : ∀ᶠ a in 𝓝 (0:V 3), ∀ x ∈ ADS.disk,
    arc (sky a) (sky x) < min π 2.3 := by
  have f := continuous_arc.comp ((cont_sky.comp continuous_fst).prodMk
    (cont_sky.comp continuous_snd))
  obtain ⟨u,_,o,_,hu,hv,e⟩ := generalized_tube_lemma
    (s := {(0:V 3)}) isCompact_singleton compact_disk
    (isOpen_lt f (continuous_const (y := min π 2.3))) (by
    rintro ⟨a,x⟩ ⟨(ha : a = 0),hx⟩
    change arc (sky a) (sky x) < _
    rw [ha,sky_zero,arc_one,S3.chi,z_sky]
    apply lt_of_le_of_lt (Real.arccos_le_pi_div_two.mpr _)
    · exact lt_min (half_lt_self Real.pi_pos) (by linarith only [Real.pi_le_four])
    · rw [sph.factor,sub_nonneg,le_div_iff₀ (sph.one_add_dot_pos _),one_mul]
      exact (add_le_add le_rfl hx).trans (by norm_num))
  exact eventually_mem_set.mpr (o.mem_nhds (hu rfl)) |>.mono
      fun a ha x hx => e (a := (a,x)) ⟨ha,hv hx⟩

theorem checks {ρ C : ℝ} (r : CutRadius ρ C) (T : Trial) {ε : ℝ}
    (m : Mild T.G ε) (l : ε ≤ ρ)
    (t : T.a ⬝ᵥ T.a ≤ 1/16)
    (a : ∀ x ∈ ADS.disk, arc (sky T.a) (sky x) < min π 2.3) :
    T.Checks (C * ε) := by
  have e {x} (d : x ∈ ADS.disk) : arc T.q (T.y x) < min π 2.3 :=
    a _ (sub_nonneg.mp (shiftBy_disk t (sub_nonneg.mpr d)))
  exact ⟨m.good,t,fun d => r.precise m l _ _ (lt_min_iff.mp (e d)).2.le,
    fun d => (lt_min_iff.mp (e d)).1⟩

section Wall
variable {n : V 3} (hn : n ⬝ᵥ n = 1)
include hn

theorem wall_factor : sph.factor n = 1 := by rw [sph.factor,hn]; norm_num

theorem wall_shift (a : V 3) : shiftBy a n = n := by simp [shiftBy,gap,hn]

theorem wall_path : fderiv ℝ path n n = -oneQ := by
  have i := HasTan.id n n
  have f : HasTan n n sph.factor (-1) := by
    have e := (HasTan.const _ _ (2:ℝ)).div ((HasTan.const _ _ (1:ℝ)).add (i.dot i))
      (sph.one_add_dot_pos n).ne'
    rw [hn] at e
    norm_num at e
    exact e
  have a := f.smul i
  rw [wall_factor hn,neg_one_smul,one_smul,neg_add_cancel] at a
  have b := f.sub (HasTan.const _ _ (1:ℝ))
  rw [sub_zero] at b
  change _ = -packQ 0 1
  rw [← packQ_neg,neg_zero,show path = _ from funext sky_val]
  apply HasTan.eq
  exact HasTan.pi (f := fun j x => packQ (sph.factor x • x) (sph.factor x - 1) j) (by
    intro j
    fin_cases j
    · exact a.eval 0
    · exact a.eval 1
    · exact a.eval 2
    · exact b)

theorem wall_back (a f : V 3) : back a n f ⬝ᵥ n = f ⬝ᵥ n := by
  have i : imQ (sky n).1 = n := show S3.xyz _ = _ from by
    rw [xyz_sky,wall_factor hn,one_smul]
  rw [back_dot,wall_shift hn,(tan_shift ..).eq,gap,hn,sub_self,mul_zero,zero_mul,
    zero_smul,add_zero,wall_path hn,coframe,(sky n).2,inv_one,one_smul,neg_mulQ,
    one_mulQ,imQ_neg,conjQ,imQ_packQ,neg_neg,i]

theorem Trial.Checks.wall_err {T : Trial} {ε : ℝ} (c : T.Checks ε) :
    ‖T.target n - T.s.val • n‖ ≤ ε + 4 * ‖path T.a - path 0‖ := by
  have h : S3.z (T.y n) = 0 := by
    rw [Trial.y,wall_shift hn,z_sky,wall_factor hn,sub_self]
  have v : S3.xyz (T.y n) = n := by
    rw [Trial.y,wall_shift hn,xyz_sky,wall_factor hn,one_smul]
  have d : n ∈ ADS.disk := hn.le
  have ne : n ≠ 0 := by rintro rfl; simp at hn
  refine (norm_sub_le_norm_sub_add_norm_sub _ (T.s.val • heading T.q (T.y n)) _).trans
    (add_le_add ((c.cut d).target_err (c.apart d ne)) ?_)
  have e := heading_wall T.q h
  rw [v] at e
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,Sense.abs_val,one_mul,path,path,sky_zero]
  exact e

end Wall

theorem Trial.Checks.center {T : Trial} {ε : ℝ} (c : T.Checks ε) {x : V 3}
    (d : x ∈ ADS.disk) (n : x ≠ 0) :
    ∃ y ∈ ADS.disk, y ≠ 0 ∧ T.beta x - T.t = T.η y ⬝ᵥ x := by
  have m {s : ℝ} (h : s ∈ Icc 0 1) : s • x ∈ ADS.disk := by
    rw [mem_disk,rad_smul,abs_of_nonneg h.1]
    exact (mul_le_of_le_one_left (rad_nonneg _) h.2).trans ((mem_disk _).mp d)
  let f (s : ℝ) := T.beta (s • x)
  have a : ContinuousOn f (Icc 0 1) := fun _ h =>
    ((c.cont (m h)).comp (f := fun s : ℝ => s • x) (continuousAt_id.smul continuousAt_const)).continuousWithinAt
  have b (s : ℝ) (h : s ∈ Ioo 0 1) : HasDerivAt f (T.η (s • x) ⬝ᵥ x) s := by
    have t := c.tangent (m (Ioo_subset_Icc_self h)) (smul_ne_zero h.1.ne' n) x
    rw [← t.eq]
    exact t.diff.hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => s • x) s (by
      simpa only [one_smul] using (hasDerivAt_id' s).smul_const x)
  obtain ⟨s,h,k⟩ := exists_hasDerivAt_eq_slope f _ zero_lt_one a b
  simp only [f,one_smul,zero_smul,sub_zero,div_one] at k
  rw [c.zero] at k
  exact ⟨_,m (Ioo_subset_Icc_self h),smul_ne_zero h.1.ne' n,k.symm⟩

/-! ## Maximum test -/

def R (s : ℝ) := Real.sin s / (1 + Real.cos s)
def site (u : Param) := R u.1 • u.2
def test : Set Param := Icc 0 (π/2) ×ˢ {x | rad x = 1}
def field (T : Trial) (u : Param) := T.beta (site u)

variable {u : Param}

theorem cos_nn (e : u ∈ test) : 0 ≤ Real.cos u.1 :=
  Real.cos_nonneg_of_mem_Icc ⟨by linarith only [Real.pi_pos,e.1.1], e.1.2⟩

theorem test_unit (e : u ∈ test) : u.2 ⬝ᵥ u.2 = 1 := by
  rw [← rad_sq, show rad u.2 = 1 from e.2, one_pow]

theorem test_ne (e : u ∈ test) : u.2 ≠ 0 :=
  rad_pos_iff.mp ((show rad u.2 = 1 from e.2).symm ▸ one_pos)

theorem test_site (e : u ∈ test) : site u ∈ ADS.disk := by
  have p := cos_nn e
  rw [mem_disk,site,rad_smul,show rad u.2 = 1 from e.2,mul_one,R,abs_div,
    abs_of_pos (add_pos_of_pos_of_nonneg one_pos p),
    div_le_iff₀ (add_pos_of_pos_of_nonneg one_pos p),one_mul]
  exact (Real.abs_sin_le_one _).trans (le_add_of_nonneg_right p)

theorem site_ne (e : u ∈ test) (h : 0 < u.1) : site u ≠ 0 :=
  smul_ne_zero (div_ne_zero (Real.sin_pos_of_pos_of_lt_pi h
    (e.1.2.trans_lt (half_lt_self Real.pi_pos))).ne'
    (add_pos_of_pos_of_nonneg one_pos (cos_nn e)).ne') (test_ne e)

def disp (u v : Param) :=
  (v.1 / (1 + Real.cos u.1)) • u.2 + R u.1 • v.2

theorem tan_site (e : u ∈ test) (v : Param) : HasTan u v site (disp u v) := by
  have t := HasTan.id u v
  have h := (add_pos_of_pos_of_nonneg one_pos (cos_nn e)).ne'
  have k := t.fst.sin.div ((HasTan.const _ _ (1:ℝ)).add t.fst.cos) h
  suffices l : HasTan u v (fun x => R x.1) (v.1 / (1 + Real.cos u.1)) from l.smul t.snd
  refine ⟨k.diff,k.eq.trans ?_⟩
  field_simp
  linear_combination v.1 * Real.sin_sq_add_cos_sq u.1

variable {T : Trial} {ε : ℝ}

theorem field_cont (c : T.Checks ε) : ContinuousOn (field T) test := fun _ e =>
  ((c.cont (test_site e)).comp (tan_site e 0).diff.continuousAt).continuousWithinAt

theorem tan_field (c : T.Checks ε) (e : u ∈ test) (h : 0 < u.1) (v : Param) :
    HasTan u v (field T) (T.η (site u) ⬝ᵥ disp u v) :=
  (tan_site e v).comp (c.tangent (test_site e) (site_ne e h) _)

structure Peak (f : Param → ℝ) (b : ℝ) (u : Param) : Prop where
  pos : 0 < b
  small : b ≤ 1
  mem : u ∈ test
  best : ∀ w ∈ test,
    |f w| ≤ |f u| / (1 + b * u.1) * (1 + b * w.1)

variable {f : Param → ℝ} {b : ℝ}

theorem denom_pos (p : 0 < b) (e : u ∈ test) : 0 < 1 + b * u.1 :=
  add_pos_of_pos_of_nonneg one_pos (mul_nonneg p.le e.1.1)

theorem has_peak (p : 0 < b) (s : b ≤ 1) (h : ContinuousOn f test) :
    ∃ u, Peak f b u := by
  have k : IsCompact test := isCompact_Icc.prod (isCompact_rad_eq _)
  have t : test.Nonempty := by
    let x : V 3 := Pi.single 0 1
    exact ⟨(0,x), left_mem_Icc.mpr (by positivity),
      show rad x = 1 from by simp [rad,x]⟩
  obtain ⟨u,e,a⟩ := k.exists_isMaxOn t
    (h.abs.div (continuous_const.add (continuous_const.mul continuous_fst)).continuousOn
      fun _ d => (denom_pos p d).ne')
  exact ⟨u,p,s,e,fun _ d => (div_le_iff₀ (denom_pos p d)).mp (a d)⟩

def project (u v : Param) : Param :=
  (v.1, v.2 - (u.2 ⬝ᵥ v.2) • u.2)

def jump (f : Param → ℝ) (u : Param) := fderiv ℝ f u (1,0)

theorem cone (e : u ∈ test) (v : Param) (i : v.1 ≤ 0 ∨ u.1 < π/2) :
    v ∈ posTangentConeAt {x : Param | x.1 ≤ π/2} u := by
  apply mem_posTangentConeAt_of_frequently_mem
  apply Eventually.frequently
  rcases i with h|h
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
      (show 0 < s from hs).le h)).trans e.1.2
  · have l : ContinuousAt (fun s : ℝ => u.1 + s * v.1) 0 :=
      continuousAt_const.add (continuousAt_id.mul continuousAt_const)
    exact (l.continuousWithinAt.eventually (gt_mem_nhds
      (show u.1 + 0 * v.1 < π/2 by simpa))).mono fun _ p => p.le

namespace Peak

def height (f : Param → ℝ) (b : ℝ) (u : Param) := |f u| / (1 + b * u.1)

variable (p : Peak f b u)
include p

theorem height_bounds : height f b u ∈ Icc 0 |f u| := by
  have h := denom_pos p.pos p.mem
  exact ⟨div_nonneg (abs_nonneg _) h.le,
    div_le_self (abs_nonneg _) (le_add_of_nonneg_right (mul_nonneg p.pos.le p.mem.1.1))⟩

theorem bound (w : Param) (e : w ∈ test) : |f w| ≤ height f b u * 3 :=
  (p.best w e).trans (mul_le_mul_of_nonneg_left
    (by linarith only [mul_le_of_le_one_left e.1.1 p.small,e.1.2,Real.pi_le_four])
    p.height_bounds.1)

variable (l : 0 < u.1) (d : DifferentiableAt ℝ f u)
include l d

theorem multiplier : ∃ s : ℝ, |s| = 1 ∧ ∀ v : Param, (v.1 ≤ 0 ∨ u.1 < π/2) →
    s * fderiv ℝ f u (project u v) ≤ height f b u * (b * v.1) := by
  obtain ⟨s,one,at_u⟩ : ∃ s : ℝ, |s| = 1 ∧ s * f u = |f u| := by
    rcases le_total 0 (f u) with h|h
    · exact ⟨1,abs_one,by rw [one_mul,abs_of_nonneg h]⟩
    · exact ⟨-1,by simp,by rw [neg_one_mul,abs_of_nonpos h]⟩
  let q (w : Param) : Param := (w.1,dir w.2)
  let g w := s * f (q w) - height f b u * (1 + b * w.1)
  have r : rad u.2 = 1 := p.mem.2
  have eq : dir u.2 = u.2 := by rw [dir,r,inv_one,one_smul]
  have qu : q u = u := Prod.ext rfl eq
  have a : IsLocalMaxOn g {w : Param | w.1 ≤ π/2} u := by
    have e : g u = 0 := by
      unfold g
      rw [qu,at_u,height,
        div_mul_cancel₀ _ (denom_pos p.pos p.mem).ne',sub_self]
    apply (eventually_nhdsWithin_iff.mpr _)
    filter_upwards [continuousAt_fst.eventually (lt_mem_nhds l),
      continuousAt_snd.eventually (eventually_ne_nhds (test_ne p.mem))] with w hw n h
    rw [e]
    apply sub_nonpos.mpr
    apply (le_abs_self _).trans
    rw [abs_mul,one,one_mul]
    exact p.best (q w) ⟨⟨hw.le,h⟩,rad_dir n⟩
  refine ⟨s,one,fun v h => ?_⟩
  have i := HasTan.id u v
  have tq : HasTan u v q (project u v) :=
    i.fst.prod (i.snd.comp (g := dir) ⟨differentiableAt_dir (test_ne p.mem), by
      rw [fderiv_dir (test_ne p.mem),r,eq,inv_one,one_smul]⟩)
  have tf : HasTan (q u) (project u v) f (fderiv ℝ f u (project u v)) := by
    rw [qu]
    exact ⟨d,rfl⟩
  have t := ((HasTan.const _ _ s).mul (tq.comp tf)).sub
    ((HasTan.const _ _ (height f b u)).mul
      ((HasTan.const _ _ 1).add ((HasTan.const _ _ b).mul i.fst)))
  simp only [zero_mul,zero_add] at t
  exact sub_nonpos.mp (t.eq.symm.le.trans (a.hasFDerivWithinAt_nonpos
    t.diff.hasFDerivAt.hasFDerivWithinAt (cone p.mem v h)))

theorem angular (v : Param) :
    fderiv ℝ f u (project u v) = jump f u * v.1 := by
  obtain ⟨s,one,h⟩ := p.multiplier l d
  let y : Param := (0,v.2)
  have a := h y (.inl le_rfl)
  have k := h (-y) (.inl (by simp [y]))
  have eq : project u (-y) = -project u y := by
    simp [project,sub_eq_add_neg,add_comm]
  have z : y.1 = 0 := rfl
  rw [z,mul_zero,mul_zero] at a
  rw [eq,map_neg,mul_neg,Prod.fst_neg,z,neg_zero,mul_zero,mul_zero,neg_nonpos] at k
  have n : s ≠ 0 := abs_pos.mp (one.symm ▸ one_pos)
  rw [show project u v = project u y + v.1 • (1,0) by simp [project,y],
    map_add,map_smul,(mul_eq_zero.mp (a.antisymm k)).resolve_left n,zero_add,smul_eq_mul,
    jump,mul_comm]

theorem radial :
    b * height f b u ≤ |jump f u| ∧
    (u.1 < π/2 → |jump f u| = b * height f b u) := by
  obtain ⟨s,one,h⟩ := p.multiplier l d
  have e := h (-1,0) (.inl (neg_nonpos.mpr zero_le_one))
  rw [p.angular l d] at e
  simp only [mul_neg,mul_one,neg_le_neg_iff] at e
  have k : 0 ≤ height f b u * b := mul_nonneg p.height_bounds.1 p.pos.le
  rw [show |jump f u| = s * jump f u by
        simpa only [abs_mul,one,one_mul] using abs_of_nonneg (k.trans e),
      mul_comm b]
  refine ⟨e,fun i => le_antisymm ?_ e⟩
  simpa only [p.angular l d, mul_one] using h (1,0) (.inr i)

end Peak

end RealData

end View

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Optic
