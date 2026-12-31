module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab.Weigh.WBaseDetuneRigid
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab.WBaseDetuneTripleAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Taylor

/-!
# Secular triple from amplitude variations

## Leaf: Amplitude coefficients in the lab

In extracting the resonant obstruction, we work up through cubic
order in the amplitude (ADS qecho). This part: periodic coefficient
fields (exact widths), gauge and parity, wall drive (vanishing to
second order), and the angular corner of the linear wave via the Legendre
prescription. We also define the third-order drift field
(in `unroll`), and show the formula for its corner increment.
The field equations, including why this drift, are treated later.

## Secular: Vacuum secular triple

Cubic Taylor expansion and field equations for the amplitude variation
(ADS, leading resonance). See `FreeArc` for hypotheses; `Leaf` for the definition (`unroll`) and boundary calculation.
Here we expand the **stamped** family and then change the frame at the
level of Taylor coefficients. The shift from the quadratic background is a
Lie derivative, and removing it with the corresponding change of the cubic
term gives precisely the secular solution, in radial gauge near the wall.

Completes `FreeArcTheory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab.Weigh

set_option autoImplicit false

-- Internal lemmas under common assembly hypotheses.

set_option linter.unusedSectionVars false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped ZPatch

/-! ## Part: Leaf -/

section

open Filter ZoomCalc Ext
open scoped Matrix ZFast

variable [Environment]
variable [Request] [Design] [Block] [Loom]

open Matrix Brush Ward
variable [LinearTheory] [OptNorm]

namespace Leaf

variable {p : ℝ} {σ : Speed} {w : Phase → Pack.WallOsc} {g : K → LabTen}
  {a : K} {θ : Phase} {x : KV 4}

def pitch : K := 2 * K.real qOpt / K.pi

theorem pitch_small : Price 0 pitch := by
  simpa [pitch,K.pi,map_ofNat] using Price.real (2 * qOpt / Real.pi)

theorem dial_eq (σ a) : dial σ a = (a^2 * pitch) • σ := by
  rw [dial,pitch,←mul_div_assoc]

section
omit [OptNorm]

theorem low_zero (l : 0 ≤ p) : ShellWidth p 0 1 :=
  ⟨l,le_rfl,zero_le_one,by rw [sub_zero]; exact ExactPrice.one.low.mono l,Or.inl rfl⟩

theorem tube : kTube = shell 0 1 := by
  ext x
  change (space x ⬝ᵥ space x ≤ 1) ↔ (_ ∧ _)
  rw [←krad_sq]
  have z := krad_nonneg (space x)
  constructor
  · exact fun _ => ⟨z,by nlinarith⟩
  rintro ⟨_,_⟩
  nlinarith

theorem tx {v} (h : v ∈ kDisk) (t) : ktx t v ∈ shell 0 1 := by simpa [←tube,kTube] using h

theorem rich (h : a ∈ disc p 0) : High p a := by simpa [disc] using h

theorem near_rich : ∀ᶠ a in nhdsZ (0:K), High p a :=
  ⟨p,fun _ e => rich e⟩

theorem space_price (hx : x ∈ shell 0 1) : Price 0 (space x) :=
  price_krad_iff.mp (Price.one.of_le hx.1 hx.2)

theorem bg_regular (hp : 0 ≤ p) : RegularZ p kBg (shell 0 1) := by
  let r : KV 4 → K := fun x => 1 + space x ⬝ᵥ space x
  have c (i : Fin 3) : RegularZ p (fun x => space x i) (shell 0 1) :=
    RegularZ.id'.apply i.succ
  have m : RegularZ p r (shell 0 1) :=
    (.add (.const _) (.sum (fun i _ => (c i).mul (c i))))
  have s := m.inv_of_ball (by
    intro x hx
    refine ⟨0,fun y hy => ?_⟩
    have b : Price 0 (y-x) := (show High p (y-x) from hy).price.mono hp
    have v : Price 0 (space y) := by
      apply price_pi_iff.mpr
      intro i
      simpa [space] using (b.apply i.succ).add ((space_price hx).apply i)
    refine ⟨Price.one.add ?_,fun ⟨q,h,e⟩ => (ExactPrice.one (A:=K)).low
      ⟨q,h,e.of_le zero_le_one ?_⟩⟩
    · rw [←krad_sq]
      simpa using v.krad.pow 2
    · exact le_add_of_nonneg_right (by rw [←krad_sq]; positivity))
  apply RegularZ.matrix
  intro i j
  simp only [kBg,diagonal_apply,KSph.factor,div_eq_mul_inv]
  split_ifs
  · exact .const _
  · exact ((RegularZ.const _).mul s).pow 2
  · exact .const _

end

/-! ## Background offset -/

def axialV (σ : Speed) (x : KV 4) : KV 4 := ktx (-σ.d0) (cross3 σ.Ω (space x))

def piston (σ : Speed) (x : KV 4) : KMat 4 4 :=
  of fun i j => if j=0 then axialV σ x i else 0

def seat (σ : Speed) (x : KV 4) (H : KMat 4 4) :=
  (piston σ x)ᵀ * H + H * piston σ x

def offset (σ : Speed) : KV 4 → KMat 4 4 :=
  fun x => (-pitch) • seat σ x (kBg x)

theorem tilt_eq (σ a x) :
    co (dial σ a) x = 1 - (a^2 * pitch) • piston σ x := by
  unfold co Collar.tilt
  rw [dial_eq,Speed.d0_smul,Speed.Ω_smul]
  change Collar.block _ _ (-cross3 _ _) _ = _
  rw [smul_kcross3]
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;>
    refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [Collar.block,Collar.put,piston,axialV,ktx,one_apply]
  exact Ne.symm j.succ_ne_zero

def quartic (σ : Speed) (x : KV 4) :=
  pitch^2 • ((piston σ x)ᵀ * kBg x * piston σ x)

theorem offset_change (σ a θ x) :
    bgT (dial σ a) θ x = kBg x + (a^2 • offset σ x + a^4 • quartic σ x) := by
  change (co _ x)ᵀ * kBg x * co _ x = _
  rw [tilt_eq,transpose_sub,transpose_one,transpose_smul]
  simp only [mul_sub,sub_mul,one_mul,mul_one,mul_smul_comm,smul_mul_assoc,offset,quartic,seat]
  module

omit [OptNorm] in
theorem piston_regular {S : Set (KV 4)} : RegularZ p (piston σ) S := by
  let L : KV 4 →ₗ[K] KV 3 :=
    { toFun := fun x => cross3 σ.Ω (space x)
      map_add' := fun _ _ => kcross3_add .., map_smul' := fun _ _ => kcross3_smul .. }
  refine .matrix (fun i j => ?_)
  simp only [piston,of_apply]
  split_ifs
  · exact Fin.cases (RegularZ.const _) (fun i => (RegularZ.id'.linear L).apply i) i
  · exact .const _

theorem offset_regular (hp : 0 ≤ p) : RegularZ p (offset σ) (shell 0 1) :=
  (.smul (.const _) (.add (.mul (.matrix (fun i j => piston_regular.entry j i))
    (bg_regular hp)) ((bg_regular hp).mul piston_regular)))

/-! ## Coefficient fields, through the exact width -/

def ripple (σ : Speed) (g : K → LabTen) (a : K) : LabTen :=
  g a - bgT (dial σ a)

def raw (g : K → LabTen) (n : ℕ) : LabTen :=
  fun θ x => Cal.coeffM n (fun a => g a θ x) 0

/-- Leaf number `n`, for the Taylor coefficient of degree `n+1`. -/
def leaf (σ : Speed) (g : K → LabTen) (n : ℕ) : LabTen :=
  if n=1 then second σ g else raw g (n+1)

section

variable {d : ℕ} {f b : K → KMat d d}

theorem on_rich (p : ℝ) (h : Cal.niceAtM f 0) (e : ∀ a : K, High p a → f a = b a)
    (n) : Cal.coeffM n f 0 = Cal.coeffM n b 0 :=
  Cal.coeffM_congr h (by rw [Cal.hoodAt_zoom]; exact near_rich.mono e) _

variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

theorem in_ker (p : ℝ) (h : Cal.niceAtM f 0) (L : KMat d d →ₗ[K] B)
    (e : ∀ a, High p a → L (f a) = 0) (n : ℕ) :
    L (Cal.coeffM n f 0) = 0 := by
  have k := Cal.niceAtM_zoom.mp h
  rw [Cal.coeffM_zoom k,←k.coeffZ_linear,coeffZ_congr (g := fun _ => 0)
    (near_rich.mono e)]
  simp

theorem in_sym (p : ℝ) (h : Cal.niceAtM f 0)
    (e : ∀ a, High p a → (f a).IsSymm) (n) :
    (Cal.coeffM n f 0).IsSymm := by
  rw [Matrix.IsSymm, ←Cal.coeffM_transpose]
  exact (on_rich p h (fun a ha => (e a ha).symm) _).symm

def pushes (v : KV d) : KMat d d →ₗ[K] KV d where
  toFun x := x *ᵥ v
  map_add' _ _ := add_mulVec ..
  map_smul' _ _ := smul_mulVec ..

end

variable (P : FreeArc p σ w g)
include P

theorem offset_price (hx : x ∈ shell 0 1) : Price (-(3*p)) (offset σ x) := by
  obtain ⟨d,o,_⟩ := Speed.price_iff.mp P.speed_price
  have h := o.kcross3 (space_price hx)
  rw [add_zero] at h
  have A : Price (-p) (piston σ x) := by
    refine price_matrix_iff.mpr fun i j => ?_
    simp only [piston,of_apply]
    split_ifs
    · exact Fin.cases d.neg h.apply i
    · exact .zero
  have B : Price (-p) (piston σ x)ᵀ :=
    price_matrix_iff.mpr (fun i j => price_matrix_iff.mp A j i)
  have G := P.price 0 .zero 0 x hx
  rw [P.zero _ _ hx] at G
  exact (pitch_small.neg.smul ((B.matMul G).add (G.matMul A))).mono (by linarith [P.pos])

theorem reel : Reel 0 1 p p (-p) g :=
  ⟨low_zero P.pos.le,le_rfl,fun h => P.regular _ (rich h),
    fun h => P.price _ (rich h),P.hol,fun h =>
      let b := P.fit _ (rich h)
      make_page (low_zero P.pos.le) (P.regular _ (rich h)) b.toPerT b.symm⟩

theorem hol_at (θ) (hx : x ∈ aisle p 0 1) : HolAt (fun a => g a θ x) 0 :=
  ((reel P).thicker_hol θ hx).at_disc mem_kBall

theorem zero_at (θ) (hx : x ∈ aisle p 0 1) : g 0 θ x = kBg x :=
  (reel P).width.eqOn (holT_right (P.regular _ .zero) θ) (bg_regular P.pos.le).hol
    (fun _ h => P.zero _ _ h) hx

theorem raw_regular (n) : RegularZ p (Function.uncurry (raw g n)) (plate 0 1) := by
  have i (n : ℕ) :
      RegularZ p (fun y => iterZ n (fun a => g a y.1.1 y.1.2) y.2 (fun _ => 1))
        (plate 0 1 ×ˢ disc p 0) := by
    induction n with
    | zero =>
      exact (reel P).joint.pre (TightZ.id.snd.pair TightZ.id.fst)
        P.pos.le (fun _ h => ⟨h.2,h.1⟩)
    | succ n ih =>
      exact ih.difZ_snd (.const 1)
  refine ((RegularZ.const ((n.factorial : K)⁻¹)).smul
    ((i n).left (b := 0) (fun _ h => ⟨h,mem_kBall⟩))).congr ?_
  rw [thick_plate]
  exact fun _ h => (Cal.coeffM_zoom (hol_at P _ h.2) _).symm

theorem raw_price (θ) (hx : x ∈ shell 0 1) {n} (hn : n ≤ 2) :
    Price (-(3*p)) (raw g n θ x) := by
  rw [raw,Cal.coeffM_zoom (hol_at P θ (page_mem hx))]
  exact ((P.hol θ x hx).price_coeffZ_disc
    (fun _ h => P.price _ (rich h) _ _ hx) n).mono (by
      have e : (n : ℝ) ≤ 2 := by exact_mod_cast hn
      nlinarith [P.pos])

theorem ripple_calc (θ) (hx : x ∈ aisle p 0 1) :
    Cal.niceAtM (fun a => ripple σ g a θ x) 0 ∧
    ∀ n ≤ 2, raw (ripple σ g) (n+1) θ x =
      raw g (n+1) θ x - (if n=1 then offset σ x else 0) := by
  have m := Cal.niceAtM_zoom.mpr (hol_at P θ hx)
  have b := Cal.niceAtM.const (t := (0:K)) (kBg x)
  have o := (Cal.niceAtM.const (offset σ x)).smul ((Cal.niceAt.id (t:=(0:K))).pow 2)
  have q := (Cal.niceAtM.const (quartic σ x)).smul ((Cal.niceAt.id (t:=(0:K))).pow 4)
  simp only [raw,ripple,Pi.sub_apply,offset_change]
  refine ⟨m.sub (b.add (o.add q)),fun n hn => ?_⟩
  rw [Cal.coeffM_sub m (b.add (o.add q)), Cal.coeffM_add b (o.add q),
    Cal.coeffM_succ_const,zero_add,Cal.coeffM_add o q]
  rw [Cal.coeffM_pow_smul (.const _),Cal.coeffM_pow_smul (.const _)]
  interval_cases n <;> simp [Cal.coeffM_zero,Cal.coeffM_succ_const]

theorem second_eq (θ) (hx : x ∈ aisle p 0 1) :
    second σ g θ x = raw g 2 θ x - offset σ x :=
  (ripple_calc P θ hx).2 1 (by decide)

theorem regular (n) :
    RegularZ p (Function.uncurry (leaf σ g n)) (plate 0 1) := by
  unfold leaf
  split_ifs
  · refine ((raw_regular P 2).sub
      ((offset_regular P.pos.le (σ := σ)).pre TightZ.id.snd P.pos.le
        (fun _ h => h.2))).congr ?_
    rw [thick_plate]
    exact fun _ h => (second_eq P _ h.2).symm
  · exact raw_regular P _

theorem price (θ) (hx : x ∈ shell 0 1) {n} (hn : n ≤ 1) :
    Price (-(3*p)) (leaf σ g n θ x) := by
  unfold leaf
  split_ifs
  · rw [second_eq P _ (page_mem hx)]
    exact (raw_price P θ hx le_rfl).sub (offset_price P hx)
  · exact raw_price P θ hx (by omega)

/-! ## Symmetry, parity and gauge -/

theorem fits (ha : High p a) : FitH (dial σ a) 0 (ripple σ g a) :=
  let b := P.fit a ha
  b.sub (bg_fit b.pos le_rfl zero_lt_one)

theorem nice (θ) (hx : x ∈ shell 0 1) : Cal.niceAtM (fun a => ripple σ g a θ x) 0 :=
  (ripple_calc P θ (page_mem hx)).1

section

variable {n : ℕ} (hn : n ≤ 2)
include hn

theorem via (θ) (hx : x ∈ shell 0 1) :
    leaf σ g n θ x = Cal.coeffM (n+1) (fun a => ripple σ g a θ x) 0 := by
  unfold leaf
  split_ifs with e
  · subst n; rfl
  · simpa only [e,↓reduceIte,sub_zero,raw] using (ripple_calc P θ (page_mem hx)).2 n hn |>.symm

theorem per : PerT (leaf σ g n) (shell 0 1) := by
  refine perT_of_step fun _ s l θ x hx => ?_
  rw [via P hn θ hx,via P hn _ (shell_move s hx)]
  symm
  exact on_rich p (nice P θ hx)
    (fun _ ha => ((fits P ha).step l θ x hx).symm) _

theorem smooth : SmoothT (leaf σ g n) (shell 0 1) :=
  ⟨per P hn,⟨p,regular P n⟩⟩

theorem deck : DeckT (leaf σ g n) (shell 0 1) := by
  intro θ t x hx
  rw [via P hn θ hx,via P hn _ (by simpa [shell] using hx)]
  exact (on_rich p (nice P θ hx)
    (fun _ ha => ((fits P ha).deck θ t x hx).symm) _).symm

theorem invt : InvtT (leaf σ g n) (shell 0 1) := by
  intro θ t x hx
  have hy : ktx t (-x) ∈ shell 0 1 := by simpa [shell] using hx
  rw [via P hn θ hx, via P hn θ hy]
  have e := setFrame_coeff mirDisk (nice P θ hx) (n+1)
  simp only [setFrame,mirror_t] at e
  rw [←e]
  exact on_rich p (nice P θ hy)
    (fun _ ha => (fits P ha).invt θ t x hx) _

theorem sym (θ) (hx : x ∈ shell 0 1) : (leaf σ g n θ x).IsSymm := by
  rw [via P hn _ hx]
  exact in_sym p (nice P θ hx) (fun _ ha => (fits P ha).symm θ x hx) _

theorem layer : Layer 0 1 (leaf σ g n) :=
  make_layer le_rfl zero_lt_one (smooth P hn) (fun _ _ => sym P hn _)

omit hn in
theorem margin : 1 - mon p ∈ Set.Ioo (0:K) 1 :=
  ⟨sub_pos.mpr (by simpa using mon_strictAnti P.pos),sub_lt_self _ (mon_pos _)⟩

theorem radial : radialVar (leaf σ g n) (1 - mon p) := by
  intro θ x hx
  have m : x ∈ shell 0 1 := ⟨(margin P).1.le.trans hx.1,hx.2⟩
  rw [FG.RadialVar,via P hn θ m]
  refine in_ker p (nice P θ m) (pushes _) (fun a ha => ?_) _
  have A := P.radial a ha θ x hx
  have B := bg_radial (dial σ a) (margin P).1 θ x hx
  rw [FG.Radial,FG.RadialVar,Pi.sub_apply,sub_mulVec,sub_eq_zero] at A B
  change (g a θ x - bgT (dial σ a) θ x) *ᵥ _ = _
  rw [sub_mulVec,A,B,sub_self]

omit hn in
theorem near_wall (hx : x ∈ shell 0 1) (hz : kZ x ≤ mon (2*p)) :
    x ∈ shell (1-mon p) 1 := by
  obtain ⟨l,r⟩ := hx
  have h : 1 - krad (space x) ≤ kZ x := by
    rw [kZ,KSph.factor,←krad_sq,le_sub_iff_add_le,le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg l (sq_nonneg (1-krad (space x)))]
  have b := h.trans (hz.trans (mon_strictAnti (by linarith [P.pos] : p < 2*p)).le)
  exact ⟨by linarith, r⟩

theorem flip (θ) (t v) (hx : ktx t v ∈ shell 0 1) :
    leaf σ g n θ (ktx (t+K.pi) v) = (-1:K)^(n+1) • leaf σ g n θ (ktx t v) := by
  have hy : ktx (t+K.pi) v ∈ shell 0 1 := by simpa [shell] using hx
  rw [via P hn θ hx,via P hn θ hy]
  let f := fun a => ripple σ g a θ (ktx t v)
  have e a (ha : High p a) : ripple σ g a θ (ktx (t+K.pi) v) = f (-a) := by
    have d := P.flip (-a) ha.neg θ t v hx
    rw [neg_neg] at d
    simp only [ripple,f,Pi.sub_apply,d,dial,neg_sq]
    rfl
  rw [on_rich p (nice P θ hy) e]
  ext i j
  have h : Cal.niceAtM f (-0) := by rw [neg_zero]; exact nice P θ hx
  simpa only [neg_zero] using! Cal.coeff_flip (h i j) (n+1)

end

theorem flip_one (θ t v) (hx : ktx t v ∈ shell 0 1) :
    first g θ (ktx (t+K.pi) v) = - first g θ (ktx t v) := by
  simpa using! flip P (n := 0) (by decide) θ t v hx

theorem flip_two (θ t v) (hx : ktx t v ∈ shell 0 1) :
    second σ g θ (ktx (t+K.pi) v) = second σ g θ (ktx t v) := by
  simpa using! flip P (n := 1) (by decide) θ t v hx

/-! ## Reading the wall drive -/

omit P

theorem last_frame {c f : K → KMat 3 3} (h : Cal.niceAtM c 0)
    (one : c 0 = 1) (q : Cal.niceAtM f 0)
    (n) (z : ∀ i < n, Cal.coeffM i f 0 = 0) :
    Cal.coeffM n (fun a => setFrame (c a) (f a)) 0 = Cal.coeffM n f 0 := by
  have e i (l : i ≤ n) : Cal.coeffM i (fun a => (c a)ᵀ * f a) 0 = Cal.coeffM i f 0 := by
    rw [Cal.coeffM_mul h.transpose q,Finset.sum_eq_single_of_mem (0,i) (by simp)]
    · simp [Cal.coeffM_zero,one]
    · rintro ⟨a,b⟩ m d
      simp at m d
      simp [z b (by omega)]
  simp only [setFrame]
  rw [Cal.coeffM_mul (h.transpose.mul q) h,Finset.sum_eq_single_of_mem (n,0) (by simp)]
  · simp [Cal.coeffM_zero,one,e n le_rfl]
  · rintro ⟨a,b⟩ m d
    simp at m d
    simp [e a (by omega), z a (by omega)]

theorem dial_zero (σ) : dial σ 0 = 0 := by simp [dial]
theorem co_zero (σ v) : wCo (dial σ 0) v = 1 := by rw [dial_zero,wCo_zero]

theorem nice_co (σ v) : Cal.niceAtM (fun a => wCo (dial σ a) v) 0 := by
  apply Cal.niceAtM_zoom.mpr
  apply PatchZ.holAt (s := Set.univ) _ trivial
  simp only [wCo,dial_eq,Speed.d0_smul,Speed.Ω_smul]
  zpatch

def viewWall (v : KS2) : KMat 4 4 →ₗ[K] KMat 3 3 where
  toFun H := FG.wall (fun _ => H) 0 v.1
  map_add' _ _ := by simp [FG.wall,FG.gamma,FG.pack,mul_add,add_mul]; rfl
  map_smul' _ _ := by simp [FG.wall,FG.gamma,FG.pack]; rw [smul_comm]; rfl

theorem wall_eq (h) (t) (v : KS2) :
    FG.wall h t v.1 = viewWall v (h (ktx t v.1)) := by
  change _ = FG.wall (fun _ => _) 0 v.1
  simp [FG.wall,FG.gamma,FG.pack,FG.pt_zero]
  rfl

theorem tx_wall (t) (v : KS2) : ktx t v.1 ∈ shell 0 1 :=
  tx v.2.le t

include P

theorem see (ha : High p a) (θ t v) :
    drive (dial σ a) (g a) θ (t,v) =
      setFrame (wCo (dial σ a) v)⁻¹ (viewWall v (ripple σ g a θ (ktx t v.1))) := by
  have e := drive_sub (dial σ a) (g a) (bgT (dial σ a))
  rw [bg_drive (P.fit a ha).pos,sub_zero] at e
  rw [e,dDrive,inert,coef,FG.coef_zero,wall_eq]
  rfl

theorem nice_drive (θ z) :
    Cal.niceAtM (fun a => drive (dial σ a) (g a) θ z) 0 := by
  obtain ⟨t,v⟩ := z
  have d := (nice_co σ v).inv (by rw [co_zero]; simp)
  have h := Cal.niceAtM_zoom.mpr
    ((Cal.niceAtM_zoom.mp (nice P θ (tx_wall t v))).linear (viewWall v))
  apply ((d.transpose.mul h).mul d).congr
  rw [Cal.hoodAt_zoom]
  exact near_rich.mono fun _ ha => (see P ha θ t v).symm

theorem leading_wall {n} (hn : n ≤ 2)
    (z : ∀ i ≤ n, driveCoef i σ g = 0) (θ t) (v : KS2) :
    FG.wall (leaf σ g n θ) t v.1 = driveCoef (n+1) σ g θ (t,v) := by
  have l := Cal.niceAtM_zoom.mp (nice P θ (tx_wall t v))
  have e := on_rich p (Cal.niceAtM_zoom.mpr (l.linear (viewWall v)))
    (b := fun a => setFrame (wCo (dial σ a) v) (drive (dial σ a) (g a) θ (t,v)))
    (fun a ha => by rw [see P ha,setFrame_cancel' _ (unit_wCo (P.fit a ha).pos v)]) (n+1)
  rw [wall_eq, via P hn θ (tx_wall t v), Cal.coeffM_zoom l, ← l.coeffZ_linear,
    ← Cal.coeffM_zoom (l.linear (viewWall v)), e]
  exact last_frame (nice_co σ v) (co_zero σ v) (nice_drive P θ _) _
    (fun i h => congrFun (congrFun (z i (by omega)) θ) (t,v))

theorem odd (n) : OddW (driveCoef n σ g) := by
  intro θ t v
  rw [driveCoef,driveCoef,←Cal.coeffM_neg (nice_drive P θ _)]
  exact on_rich p (nice_drive P θ _) (fun a ha => (P.fit a ha).odd θ t v) _

theorem angular (n) : ATFW (driveCoef n σ g) :=
  fun θ z =>
  let q := nice_drive P θ z
  ⟨in_sym p q (fun a ha => ((P.fit a ha).atf θ z).1) n,
   in_ker p q (pushes _) (fun a ha => ((P.fit a ha).atf θ z).2.1) n,
   in_ker p q (traceLinearMap _ K K) (fun a ha => ((P.fit a ha).atf θ z).2.2) n⟩

theorem drive_zero : driveCoef 0 σ g = 0 := by
  funext θ z
  obtain ⟨t,v⟩ := z
  rw [driveCoef,Cal.coeffM_zero,see P .zero]
  simp only [ripple,Pi.sub_apply,P.zero _ _ (tx_wall t v),offset_change]
  simp [setFrame]

theorem two : driveCoef 2 σ g = 0 := by
  have e := leading_wall P (by decide : 1 ≤ 2) (by
    intro i hi; interval_cases i
    · exact drive_zero P
    · exact P.drive_one)
  funext θ z
  obtain ⟨t,v⟩ := z
  have d := odd P 2 θ t v
  change driveCoef (1+1) σ g θ _ = _ at d
  rw [←e, wall_eq] at d
  change viewWall v (second σ g θ _) = _ at d
  rw [flip_two P _ _ _ (tx_wall t v),← wall_eq] at d
  ext i j
  exact self_eq_neg.mp (congrArg (fun M => M i j) ((e θ t v).symm.trans d))

theorem lower (i) (l : i ≤ 2) : driveCoef i σ g = 0 := by
  interval_cases i
  · exact drive_zero P
  · exact P.drive_one
  · exact two P

theorem lower_wall {n} (l : n ≤ 1) (θ t) (v : KS2) :
    FG.wall (leaf σ g n θ) t v.1 = 0 := by
  rw [leading_wall P (by omega) (fun i e => lower P i (by omega)),lower P _ (by omega)]
  rfl

theorem signal : SignalW (driveCoef 3 σ g) := by
  have e : coef 0 (leaf σ g 2) = driveCoef 3 σ g := by
    funext θ z
    rw [coef,FG.coef_zero,leading_wall P le_rfl (lower P)]
  have l := lens_coef le_rfl zero_lt_one (smooth P le_rfl) (deck P le_rfl)
    (invt P le_rfl) 0
  rw [e] at l
  exact l.signal (angular P 3) (odd P 3)

/-! ## Legendre prescription at first order -/

omit P

section

theorem surface_id (v : KS2) (b) :
    atf v.1 (wallDensity (Collar.tang 0 v.1) b) = atf v.1 b := by
  let H := ATF.tang v.1
  have p : H*H = H := ATF.tang_mul_tang v.2
  let T := Collar.tang 0 v.1
  have t : T = H+H-1 := by
    simp [FG.co_zero,T,Collar.tang,Collar.proj,Collar.nn,H,ATF.tang]
    abel
  have l : H*T = H := by rw [t,mul_sub,mul_add,p,mul_one]; abel
  have r : T*H = H := by rw [t,sub_mul,add_mul,p,one_mul]; abel
  have u : T*T = 1 := by
    nth_rw 1 [t]
    rw [sub_mul,add_mul,l,one_mul,t]
    abel
  have tr : Tᵀ = T := by rw [t]; simp [H,ATF.transpose_tang]
  have d : Cal.rt T.det = 1 := by
    have e : T.det ^ 2 = (1:K)^2 := by rw [sq,←det_mul,u]; simp
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with e|e
    · rw [e,Cal.rt_one]
    · rw [e,Cal.rt_neg,Cal.rt_one]
  change atf _ (wallDensity T _) = _
  have map : algebraMap K K ∘ v.1 = v.1 := rfl
  have z : atf v.1 T = 0 := by
    rw [atf_eq_of_symm _ tr,map]
    dsimp only
    rw [l,p,show H.trace = 2 from ATF.trace_tang v.2]
    simp [H]
  unfold wallDensity
  simp only [inv_eq_left_inv u,d,one_smul,sub_eq_add_neg,←neg_smul,
    ADS.atf_add,ADS.atf_smul,z,smul_zero,add_zero,EE.raise]
  have e : H * ((2:K)⁻¹ • (T*b*T+(T*b*T)ᵀ)) * H =
      H * ((2:K)⁻¹ • (b+bᵀ)) * H := by
    simp only [transpose_mul,tr,mul_smul_comm,smul_mul_assoc,mul_add,add_mul]
    rw [←mul_assoc H,←mul_assoc H,l,←mul_assoc H T,l,mul_assoc _ T H,r,
      ←mul_assoc H, mul_assoc _ T H,r]
  simp only [atf,map]
  rw [e]

end

def peek (h : LabTen) : WallTen :=
  fun θ z => cornerK (h θ) z

def Sharp (h : LabTen) := ∀ θ x, x ∈ shell 0 1 → Cal.niceM (h θ) x

namespace Sharp

variable {h j : LabTen}

theorem layer (p : Layer 0 1 h) : Sharp h := fun _ _ => p.smooth.nice _

theorem plus (p : Sharp h) (q : Sharp j) : Sharp (h+j) :=
  fun _ _ hx => (p _ _ hx).add (q _ _ hx)

theorem scale (p : Sharp h) (c : K) : Sharp (c • h) :=
  fun _ _ hx => (p _ _ hx).smul (Cal.nice_const c)

theorem add (p : Sharp h) (q : Sharp j) : peek (h+j) = peek h + peek j := by
  funext θ z
  simp only [peek,cornerK,Pi.add_apply]
  rw [FG.coef_add (p _ _ (tx_wall _ _)) (q _ _ (tx_wall _ _)),ADS.atf_add]

theorem smul (p : Sharp h) (c : K) : peek (c • h) = c • peek h := by
  funext θ z
  simp only [peek,cornerK,Pi.smul_apply]
  rw [FG.coef_smul (p _ _ (tx_wall _ _)),ADS.atf_smul]

theorem shift (p : Sharp h) (q : Sharp j) (d : K)
    (e : ∀ θ t x, ktx t x ∈ shell 0 1 → h θ (ktx (t+d) x) = j θ (ktx t x))
    (θ t v) : peek h θ (t+d,v) = peek j θ (t,v) := by
  let S := fun x : KV 4 => x + ktx d 0
  have n : Cal.niceV S (ktx t v.1) := fun _ => (Cal.nice_proj _).add (Cal.nice_const _)
  have m : Cal.niceM (fun y => h θ (S y)) (Collar.put t v.1) :=
    (p θ (S _) (shell_move _ (tx_wall t v))).comp n
  simp only [peek,cornerK]
  rw [←FG.coef_side v.2 m (q θ _ (tx_wall t v)) _ 3]
  · have pt y : S (Collar.pt y t v.1) = Collar.pt y (t+d) v.1 := ktx_add_time ..
    simp only [FG.coef,FG.gamma,FG.pack,pt]
  · refine (side_mem (show kZ (Collar.put t v.1) = 0 from FG.z_put v.2)
      zero_lt_one).mono fun x hx => ?_
    obtain ⟨s,v,rfl⟩ := Rigid.split x
    dsimp only
    rw [show S (ktx s v) = _ from ktx_add_time ..]
    exact e _ _ _ hx

end Sharp

include P

theorem hatch : Layer 0 1 (first g) := layer P (n:=0) (by decide)

theorem peek_odd : OddW (peek (first g)) := by
  have h := Sharp.layer (hatch P)
  intro θ t v
  rw [h.shift (h.scale (-1)) K.pi, h.smul]
  · simp
  · intro θ t x hx
    rw [flip_one P _ _ _ hx]
    simp

theorem stroke : Stroke 0 1 g 0 (first g) := by
  constructor
  filter_upwards [(reel P).tangent_stroke.pages,eventually_ge_atTop p] with b c l
  refine ⟨c.1,fun θ x hx => ?_,c.2.2⟩
  rw [first,Cal.coeffM_one]
  exact rateM (Cal.niceAtM_zoom.mpr (hol_at P θ (kThick_anti l hx)))

theorem initial_cubic (θ z) : coef 3 (g 0) θ z = 0 := by
  obtain ⟨t,v⟩ := z
  have h := (P.fit 0 .zero).toSmoothT.nice θ (tx_wall t v)
  have b := (bg_fit speed_zero_pos le_rfl zero_lt_one).toSmoothT.nice θ (tx_wall t v)
  rw [coef,FG.coef_side v.2 h b _ 3]
  · exact Collar.coef_three_shift _ _ _ v.2
  · rw [bgT_zero]
    exact (side_mem (show kZ (ktx t v.1) = 0 from FG.z_put v.2) zero_lt_one).mono
      fun _ hx => P.zero θ _ hx

theorem cubic_rate (θ z) :
    HasDifZ (fun a => inert (dial σ a) (coef 3 (g a)) θ z) 0 1 (coef 3 (first g) θ z) := by
  have d := (stroke P).coef_rate zero_le_one 3 θ z
  have i := rateM ((nice_co σ z.2).inv (by rw [co_zero]; simp))
  simpa [co_zero,initial_cubic P] using! (i.transposeZ.matMulZ d).matMulZ i

def labSlot (σ : Speed) (g : LabTen) (θ : Phase) (z : KCyl) :=
  atf z.2.1 (panel σ g θ z)

theorem lab_rate (θ z) :
    HasDifZ (fun a => labSlot (dial σ a) (g a) θ z) 0 1 (peek (first g) θ z) := by
  have pg := P.fit 0 .zero
  let T := Collar.tang 0 z.2.1
  let f := fun a => dDrive (dial σ a) (g a) θ z
  have nf : Cal.niceAtM f 0 := by
    simpa only [drive,T,sub_add_cancel] using! (nice_drive P θ z).add (.const T)
  have d := rate_density (rateM nf) (cubic_rate P θ z) nf (face_det pg θ z) (face_sym pg θ z)
  have v : f 0 = T := by
    have e := congrFun (congrFun (drive_zero P) θ) z
    rw [driveCoef,Cal.coeffM_zero] at e
    exact sub_eq_zero.mp e
  have c : inert (dial σ 0) (coef 3 (g 0)) θ z = 0 := by simp [inert,initial_cubic P]
  have r (t a b) : dWallDensity t 0 a b = wallDensity t b := by
    simp [dWallDensity,EE.pair,EE.raise]
  rw [v,c,r] at d
  have e := rate_atf d z.2.1
  rw [surface_id z.2] at e
  exact e

theorem legendre (θ) : peek (first g) θ = Grav.kWallReal (w θ) := by
  funext z
  obtain ⟨t,v⟩ := z
  have d : HasDifZ (fun a => mom (dial σ a) (g a) θ (t,v)) 0 1 (peek (first g) θ (t,v)) := by
    have e := ((lab_rate P θ (t,v)).sub (lab_rate P θ (t+K.pi,v))).const_smul (2:K)⁻¹
    rw [peek_odd P θ t v, sub_neg_eq_add,←two_smul K,inv_smul_smul₀ two_ne_zero] at e
    exact e
  let r := Grav.kWallReal (w θ) (t,v)
  have b : HasDifZ (fun a : K => a • r) 0 1 r := by
    simpa using! (HasDifZ.id (x := (0:K)) (v := 1)).smul (.const r)
  exact d.uniq (b.congr (near_rich.mono fun a ha => by dsimp only; rw [P.mom a ha]; rfl))

/-! ## Cubic drift field and the secular term -/

variable [WAction.Theory]
omit P

open Wind
variable {h j : LabTen}

/-- Time translation generator. -/
def tickAxis (_ : KV 4) : KV 4 := ktx 1 0

def tick (h : LabTen) : LabTen := fun θ => EE.Spot.lieCov tickAxis (h θ)

theorem axis_tick : (Wind.clock 0).axis = tickAxis := by
  funext x
  apply ((Wind.clock 0).dBase x).uniq
  simp only [Rigid.base,Wind.clock,Rigid.id,one_mulVec,tickAxis]
  refine hasDifZ_pi_iff.mpr (Fin.cases ?_ (fun _ => .const _))
  simpa using! (HasDifZ.const (x 0)).add (HasDifZ.id (x := (0:K)) (v := 1))

theorem tick_test (l : Layer 0 1 h) : (Wind.clock 0).Test 0 1 h (tick h) := by
  apply test_of _ l
  filter_upwards [l.pages] with _ q θ x hx
  have n : Cal.niceM (h θ) x :=
    Cal.niceM_zoom.mpr ((q.patch.right (fun _ h => ⟨trivial,h⟩)).holAt hx)
  have d := (Wind.clock 0).lie_tug n
  rw [axis_tick] at d
  simpa only [Rigid.tug,act,Rigid.bulk,Wind.clock,smul_zero,add_zero] using! d

def turn (σ : Speed) (h : LabTen) :=
  (-σ.d0) • tick h + axial σ.Ω h + dPhase σ.ν h

def unroll (σ : Speed) (g : K → LabTen) : LabTen := fun θ x =>
  raw g 3 θ x + pitch • (x 0 • turn σ (first g) θ x + seat σ x (first g θ x))

theorem turn_layer (l : Layer 0 1 h) : Layer 0 1 (turn σ h) :=
  (((tick_test l).velocity.scale _).plus (spin_test _ l).velocity).plus (l.d_phase _)

theorem peek_drift (r : Wind) (l : Layer 0 1 h) (t : r.Test 0 1 h j) :
    peek j = r.drift (peek h) := by
  have C a : peek (r.act h a) = r.wall (peek h) a := by
    change Weigh.angular (coef 3 ((r.path a).bulk h)) =
      (r.path a).surf (Weigh.angular (coef 3 h))
    rw [Rigid.coefficient _ l.smooth zero_le_one]
    exact funext fun _ => funext fun _ => ((r.path a).o.atf ..).symm
  funext θ z
  simp only [drift, ←C]
  exact (rate_atf (t.coef_rate zero_le_one 3 θ z) z.2.1).difZ.symm

theorem clock_wall {f} (s : SmoothW f) :
    (Wind.clock 0).drift f = wTime f := by
  have z : dPhase 0 f = 0 := by
    funext θ x
    have d := difPhase (s.patchZ.left (a:=x) (fun _ _ => trivial)) θ 0
    simp only [smul_zero,add_zero] at d
    exact d.uniq (.const _)
  rw [clock_drift 0 s,z,add_zero]

theorem turn_peek (l : Layer 0 1 h) (s : SmoothW (peek h)) :
    peek (turn σ h) = turnWall σ (peek h) := by
  have a := tick_test l
  have b := spin_test σ.Ω l
  have c := phase_test σ.ν l
  have x := Sharp.layer a.velocity
  have y := Sharp.layer b.velocity
  rw [turn, ((x.scale _).plus y).add (Sharp.layer c.velocity), (x.scale _).add y,x.smul,
    peek_drift _ l a,peek_drift _ l b,peek_drift _ l c,
    clock_wall s,spin_drift σ.Ω s,phase_drift]
  rfl

section

variable {u : K}

theorem test_rad (r : Wind) (l : 0 ≤ u) (z : radialVar h u) (t : r.Test 0 1 h j) :
    radialVar j u := by
  intro θ x hx
  have d := (Stroke.speed t θ (show x ∈ shell 0 1 from ⟨l.trans hx.1,hx.2⟩)).mulVecZ
    (.const (Rigid.spoke x))
  rw [mulVec_zero,add_zero] at d
  apply d.uniq
  refine (HasDifZ.const 0).congr (.of_forall fun a => ?_)
  have e : h (θ+(r.path a).d) ((r.path a).base x) *ᵥ Rigid.spoke ((r.path a).base x) = 0 :=
    z _ _ ((r.path a).mem hx)
  dsimp only
  rw [act,Rigid.bulk,frame_mv,Rigid.spoke_eq,e,mulVec_zero]

theorem turn_rad (p : Layer 0 1 h) (l : 0 ≤ u) (z : radialVar h u) :
    radialVar (turn σ h) u := by
  intro θ x hx
  have a := test_rad _ l z (tick_test p) θ x hx
  have b := test_rad _ l z (spin_test σ.Ω p) θ x hx
  have c := test_rad _ l z (phase_test σ.ν p) θ x hx
  unfold FG.RadialVar at *
  simp only [turn,Pi.add_apply,Pi.smul_apply,smul_zero,add_zero,add_mulVec,smul_mulVec,a,b,c]

def Blank (h : LabTen) := ∀ θ t (v : KS2), h θ (ktx t v.1) = 0

theorem blank_test (r : Wind) (z : Blank h) (t : r.Test 0 1 h j) : Blank j := by
  intro θ s v
  refine (Stroke.speed t θ (tx_wall s v)).uniq
    ((HasDifZ.const 0).congr (.of_forall fun a => ?_))
  dsimp only
  simp only [act,Rigid.bulk,Rigid.base]
  convert! (setFrame_zero _).symm using 2
  exact z _ _ ((r.path a).sphere v)

theorem turn_blank (p : Layer 0 1 h) (z : Blank h) : Blank (turn σ h) := by
  intro θ s v
  simp only [turn,Pi.add_apply,Pi.smul_apply,blank_test _ z (tick_test p) θ s v,
    blank_test _ z (spin_test σ.Ω p) θ s v,blank_test _ z (phase_test σ.ν p) θ s v,
    smul_zero,add_zero]

end

include P

theorem third_layer : Layer 0 1 (raw g 3) := layer P le_rfl

theorem first_rad : radialVar (first g) (1 - mon p) := radial P (n:=0) (by decide)

theorem wall_unroll (z : Blank (first g)) (θ t) (v : KS2) :
    FG.wall (unroll σ g θ) t v.1 = driveCoef 3 σ g θ (t,v) := by
  have e : FG.wall (raw g 3 θ) t v.1 = _ := leading_wall P le_rfl (lower P) θ t v
  rw [wall_eq,unroll,turn_blank (hatch P) z θ t v,z θ t v]
  simpa [seat,wall_eq] using! e

theorem rad_unroll : radialVar (unroll σ g) (1 - mon p) := by
  intro θ x hx
  let v := Rigid.spoke x
  have b : turn σ (first g) θ x *ᵥ v = 0 :=
    turn_rad (hatch P) (margin P).1.le (first_rad P) θ x hx
  have a : first g θ x *ᵥ v = 0 := first_rad P _ _ hx
  have c : raw g 3 θ x *ᵥ v = 0 := radial P le_rfl θ x hx
  have d : piston σ x *ᵥ v = 0 := by
    ext i
    simp [mulVec,dotProduct,piston,v,Rigid.spoke]
  change unroll σ g θ x *ᵥ v = 0
  simp [unroll,seat,add_mulVec,smul_mulVec,←mulVec_mulVec,a,b,c,d]

theorem sym_unroll (θ) (hx : x ∈ shell 0 1) : (unroll σ g θ x).IsSymm := by
  have s := ((hatch P).unstamped_sym θ hx).isSymm
  refine ((third_layer P).unstamped_sym θ hx).isSymm.add
    (.smul (.add (((turn_layer (hatch P)).unstamped_sym θ hx).isSymm.smul _) ?_) _)
  rw [Matrix.IsSymm,seat,transpose_add,transpose_mul,transpose_mul,s,transpose_transpose,add_comm]

omit P in
theorem spread (q : Layer 0 1 h) (θ) : SmoothZ (h θ) (shell 0 1) :=
  q.smooth.smooth.right (fun _ hx => ⟨trivial,hx⟩)

theorem smooth_unroll (θ) : SmoothZ (unroll σ g θ) (shell 0 1) :=
  let a := spread (hatch P) θ
  let b : SmoothZ (piston σ) (shell 0 1) := ⟨0,piston_regular⟩
  let s : SmoothZ (fun x => seat σ x (first g θ x)) (shell 0 1) :=
    .add (.mul (.matrix (fun i j => b.entry j i)) a) (a.mul b)
  .add (spread (third_layer P) θ) (.smul (.const _) (.add (.smul (SmoothZ.id'.apply 0)
    (spread (turn_layer (hatch P)) θ)) s))

theorem sharp_unroll : Sharp (unroll σ g) :=
  fun θ _ hx => Cal.niceM_zoom.mpr ((smooth_unroll P θ).patchZ.holAt hx)

theorem peek_smooth : SmoothW (peek (first g)) :=
  (lens_coef le_rfl zero_lt_one (hatch P).smooth (deck P (n:=0) (by decide))
    (invt P (n:=0) (by decide)) 3).angle.smooth

theorem increment (θ t v) :
    peek (unroll σ g) θ (t+2*K.pi,v) - peek (unroll σ g) θ (t,v) =
      (4 * K.real qOpt) • turnWall σ (fun φ => Grav.kWallReal (w φ)) θ (t,v) := by
  let a := sharp_unroll P
  let b := turn_layer (σ := σ) (hatch P)
  let c := Sharp.layer b
  have k : 4 * K.real qOpt = pitch * (2 * K.pi) := by
    rw [pitch]
    have n := K.pi_pos.ne'
    field_simp
    ring
  rw [← funext (legendre P), ← turn_peek (hatch P) (peek_smooth P),
    a.shift (a.plus (c.scale (4*K.real qOpt))) (2*K.pi) _, a.add (c.scale _), c.smul]
  · simp
  · intro θ t x hx
    have r {h} (l : Layer 0 1 h) : h θ (ktx (t+2*K.pi) x) = h θ (ktx t x) := by
      simpa using l.smooth.time θ t x hx 1 IntK.one
    rw [Pi.add_apply,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,
      unroll,unroll,r (third_layer P),r b,r (hatch P),k]
    have e : seat σ (ktx (t+2*K.pi) x) = seat σ (ktx t x) := rfl
    rw [e]
    simp
    module

end Leaf
end

/-! ## Part: Secular -/

section

open Filter ZoomCalc Ext
open scoped Matrix ZFast

variable [Environment]
variable [Request] [Design] [Block] [Loom]

open Matrix Brush Ward
variable [LinearTheory] [OptNorm]

namespace Leaf

variable {p : ℝ} {σ : Speed} {w : Phase → Pack.WallOsc} {g : K → LabTen}
  {a : K} {θ : Phase} {x : KV 4}

variable [WAction.Theory]
open WAction
open Cal hiding stamp

/-! ## Mixed coefficient calculation -/

theorem mixed {F : K × K → KMat 4 4} {H : K → KMat 4 4} {D}
    (p : ∀ b, HolAt F (0,b)) (z : ∀ b, F (0,b) = F (0,0))
    (d : ∀ b, HasDifZ (fun a => F (a,b)) 0 1 (H b))
    (e : HasDifZ H 0 1 D)
    {n} (l : n ≤ 3) :
    coeffM n (fun a => F (a,a^2)) 0 = coeffM n (fun a => F (a,0)) 0 +
      (if n=3 then D else 0) := by
  let G := fun x : K × K => slopeZ F (0,x.2) (1,0) x.1
  let R := fun x : K × K => slopeZ G (x.1,0) (0,1) x.2
  have g : HolAt G (0,0) := ((p 0).holAt_slopeZ (1,0)).comp
    (f := fun x : K × K => ((0,x.2),(1,0),x.1)) (x := (0,0))
    (.pair (.pair (.const _) HolAt.id.snd) (.pair (.const _) HolAt.id.fst))
  have r : HolAt R (0,0) := (g.holAt_slopeZ (0,1)).comp
    (f := fun x : K × K => ((x.1,0),(0,1),x.2)) (x := (0,0))
    (.pair (.pair HolAt.id.fst (.const _)) (.pair (.const _) HolAt.id.snd))
  have g0 b : G (0,b) = H b := by
    dsimp only [G]
    rw [slopeZ_zero, ←difZ_line]
    simpa using! (d b).difZ
  have r0 : R (0,0) = D := by
    dsimp only [R]
    rw [slopeZ_zero, ←difZ_line]
    simpa [g0] using! e.difZ
  have eq a : F (a,a^2) = F (a,0) + a^3 • R (a,a^2) := by
    have q b : a • G (a,b) = F (a,b) - F (0,0) := by
      unfold G
      simp [smul_slopeZ,z]
    have s : a^2 • R (a,a^2) = G (a,a^2) - G (a,0) := by
      simp [R,smul_slopeZ]
    rw [pow_succ' a 2,mul_smul,s,smul_sub,q,q]
    abel
  have A : niceAtM (fun a => F (a,0)) 0 :=
    niceAtM_zoom.mpr ((p 0).comp (f := fun a => (a,0)) (HolAt.id.pair (.const 0)))
  have B : niceAtM (fun a => R (a,a^2)) 0 := by
    refine niceAtM_zoom.mpr (HolAt.comp (g := R) ?_ (HolAt.id.pair (HolAt.id.pow 2)))
    simpa
  rw [funext eq,coeffM_add A (B.smul (niceAt.id.pow 3)),coeffM_pow_smul B]
  rcases l.eq_or_lt with rfl|l
  · simp [coeffM_zero,r0]
  · rw [ite_eq_right (by omega),ite_eq_right (by omega)]

def stampPath (σ : Speed) (g : K → LabTen) (θ : Phase) (a : K) :=
  stamp (dial σ a).ν (g a) θ

variable (P : FreeArc p σ w g)
include P

theorem path_nice (θ) (hx : x ∈ shell 0 1) :
    niceJointM (stampPath σ g θ) 0 x := by
  have pg := (stroke P).patch
  rw [niceJointM_zoom]
  refine PatchZ.holAt (s := {0} ×ˢ shell 0 1) ?_ ⟨rfl,hx⟩
  change PatchZ (fun y : K × KV 4 => stampPath σ g θ y.1 y.2) _
  simp only [stampPath,stamp,dial_eq,Speed.ν_smul]
  zpatch [pg]
  exact fun _ h => ⟨h.1,trivial,h.2⟩

theorem path_zero (θ) (hx : x ∈ shell 0 1) : stampPath σ g θ 0 x = kBg x :=
  P.zero _ _ hx

theorem path_coeff (θ) (hx : x ∈ shell 0 1) {n} (l : n ≤ 3) :
    cf n (stampPath σ g θ) 0 x =
      raw g n θ x +
        (if n=3 then pitch • x 0 • dPhase σ.ν (first g) θ x else 0) := by
  let v := pitch • x 0 • σ.ν
  let F := fun y : K × K => g y.1 (θ + y.2 • v) x
  have f (b) : HolAt F (0,b) := by
    apply PatchZ.holAt (s := {0} ×ˢ Set.univ) _ ⟨rfl,trivial⟩
    zpatch [(stroke P).patch] unfolding [F]
    exact fun _ h => ⟨h.1,trivial,hx⟩
  have z (b) : F (0,b) = F (0,0) := (P.zero _ _ hx).trans (P.zero _ _ hx).symm
  have h := difPhase ((hatch P).patch.left (a := x) (fun _ _ => ⟨trivial,hx⟩)) θ σ.ν
  have r := hasDifZ_line_iff.mpr ((((hasDifZ_line_iff (f := fun t => first g t x) (x := θ) (v := σ.ν)).mp
      h).dir_smul (x 0)).dir_smul pitch)
  have s a : F (a,a^2) = stampPath σ g θ a x := by
    dsimp [F,v,stampPath]
    rw [stamp,dial_eq,Speed.ν_smul,smul_comm (x 0),mul_smul]
  have m := mixed (H := fun b => first g (θ+b • v) x) f z (fun b => (stroke P).speed (θ+b • v) hx) r l
  simp only [s] at m
  simpa only [cf,raw,F,zero_smul,add_zero] using m

omit P

omit [OptNorm] in
theorem calm_vacuum {R} {h} (c : Calm σ R h) (θ) (hx : x ∈ shell R 1) :
    WAction.N kZ (stamp σ.ν h θ) x = 0 := by
  let G := stamp σ.ν h θ
  have m : EE.Spot.IsMetricAt G x := c.toFitG.anchor.stamp_metric _ _ hx
  have u : IsUnit (EE.Spot.vol G x) := (rt_ne m.det_ne).isUnit
  change WAction.N kZ G x = 0
  apply (sound_data kZ (EE.Spot.vol G) m.isMetric).injective_convertOut (Fintype.card_fin _)
    (o := .den) (fun _ => u)
  rw [Raw.convertOut_zero,← convert_T _ _ _ (Fintype.card_fin _) m.isMetric]
  have d := hood_self (c.through_S θ hx)
  exact d

/-! ## Vacuum to third order -/

abbrev Disk := FG.Disk K K

abbrev L (h : Disk) := WAction.dN kZ kBg h
abbrev D2 (h j : Disk) := d2N kZ kBg h j
abbrev cube (h : Disk) := d3N kZ kBg h h h

abbrev Near (h : Disk) := ∀ x, x ∈ shell 0 1 → niceM h x

variable {h j u : Disk}

theorem mb : EE.Spot.IsMetricAt kBg x := FG.metric_base
theorem nz : Cal.nice kZ x := Collar.nice_z x

omit [OptNorm] in
theorem same (hx : x ∈ shell 0 1) (p : niceM h x) (q : niceM j x)
    (e : ∀ y, y ∈ shell 0 1 → h y = j y) :
    h =ᶠ[hood x] j := by
  obtain ⟨a,ha⟩ := niceM_zoom.mp p
  obtain ⟨b,hb⟩ := niceM_zoom.mp q
  obtain ⟨c,w,m,l⟩ := ((eventually_shellWidth le_rfl zero_lt_one).and
    ((eventually_ge_atTop a).and (eventually_ge_atTop b))).exists
  obtain ⟨_,t⟩ := w.through
  rw [hood_zoom]
  exact ⟨c,fun _ hy => (t.through x hx).unique (ha.mono (kBall_anti m))
    (hb.mono (kBall_anti l)) (fun _ h => e _ h.2) hy⟩

theorem expand {f : K → Disk} (p : ∀ x, x ∈ shell 0 1 → niceJointM f 0 x)
    (m : ∀ x, x ∈ shell 0 1 → (fun a => WAction.N kZ (f a) x) =ᶠ[hoodAt 0] 0)
    (zero : ∀ x, x ∈ shell 0 1 → f 0 x = kBg x)
    (one : ∀ x, x ∈ shell 0 1 → cf 1 f 0 x = h x) (a : Near h)
    (two : ∀ x, x ∈ shell 0 1 → cf 2 f 0 x = j x) (b : Near j)
    (three : ∀ x, x ∈ shell 0 1 → cf 3 f 0 x = u x) (c : Near u) :
    Vac3 h j u := by
  suffices ∀ x, x ∈ shell 0 1 →
      L h x = 0 ∧
      L j x + (1/2:K) • D2 h h x = 0 ∧
      L u x + D2 h j x + (1/6:K) • cube h x = 0 by
    rw [←tube] at this
    exact ⟨fun _ e => (this _ e).1,fun _ e => (this _ e).2.1,fun _ e => (this _ e).2.2⟩
  intro x hx
  have k := p x hx
  have moves := eventually_moves_zero k (by rw [zero _ hx]; exact mb.det_ne)
  have v (n) : coeffM (n+1) (fun s => T .ric kZ ((0 : K → KV 4 → K) s) (f s) x) 0 = 0 :=
    (coeffM_congr (.const 0) (m _ hx).symm (n+1)).symm.trans (coeffM_succ_const ..)
  have d0 : data kZ 0 (f 0) x = data kZ 0 kBg x :=
    data_congr nz k.space .rfl (same hx k.space mb.nice zero) rfl
  have nn (n) : niceM (cf n f 0) x := (k.taylor n).space
  have d1 := wjet_congr nz (nn 1) .rfl (same hx (nn 1) (a x hx) one)
  have d2 := wjet_congr nz (nn 2) .rfl (same hx (nn 2) (b x hx) two)
  have d3 := wjet_congr nz (nn 3) .rfl (same hx (nn 3) (c x hx) three)
  have m0 := hoodAt_self moves
  have e1 := (coeffM_one_T .ric m0).symm.trans (v 0)
  have e2 := (coeffM_two_T .ric nz (μ:=0) (niceJoint.const _) moves).symm.trans (v 1)
  have e3 := (coeffM_three_T .ric nz (μ:=0) (niceJoint.const _) moves).symm.trans (v 2)
  simp only [Pi.zero_apply,dT,d2T,d3T,d0,d1,d2,d3] at e1 e2 e3
  refine ⟨e1,?_,?_⟩
  · rw [one_div,add_comm]
    exact e2
  · rw [one_div,add_comm,add_comm (L u x),←add_assoc]
    exact e3

/-! ## Removing the tilt at the coefficient level -/

theorem lean_left (p : Near h)
    (e : ∀ x, x ∈ shell 0 1 → kZ x ≠ 0 → h x = 0) (hx : x ∈ shell 0 1) : h x = 0 := by
  by_cases z : kZ x = 0
  · refine FG.side_eqM (p _ hx) (.const _) z.ge ?_
    filter_upwards [side_mem z zero_lt_one,FG.side_pos] with _ hy a using e _ hy a.ne'
  · exact e x hx z

def gauge (X : KV 4 → KV 4) (h : Disk) := wLie .ric X 0 h

structure Tangent (X : KV 4 → KV 4) : Prop where
  good (x : KV 4) : niceV X x
  spatial (x : KV 4) : X x ⬝ᵥ dz K kZ x = 0

variable {X : KV 4 → KV 4}

theorem gauge_nil (X) (e : h =ᶠ[hood x] 0) : gauge X h x = 0 := by
  have v : h x = 0 := hood_self (p := fun y => h y = 0) e
  have d := EE.Spot.dm_congr (.const _) e.symm
  simp only [gauge,wLie,EE.Spot.lieCov,v,←d]
  ext
  simp [EE.lieCov,EE.Spot.dm,D_const]

theorem Lnear (k : niceM h x) : niceM (L h) x := nice_dN nz mb.nice mb.det_ne k

namespace Tangent
variable (t : Tangent X)
include t

theorem acts (z : kZ x ≠ 0) :
    MotionLaws kZ (EE.Spot.vol kBg) kBg x X 0 :=
  (Theory.interior (Fintype.card_fin _) nz mb z).motion mb.isVolumeAt (t.good x)
    (nice_const 0) (.of_forall fun x => (t.spatial x).trans (smul_zero _).symm)

theorem sends (k : niceM h x) : niceM (gauge X h) x :=
  nice_wLie .ric (t.good x) (nice_const 0) k

theorem linear (hx : x ∈ shell 0 1) : L (gauge X kBg) x = 0 := by
  refine lean_left (fun _ _ => Lnear (t.sends mb.nice)) (fun y _ z => ?_) hx
  have e := (t.acts z).lie_T .ric
  rw [T_ric,dT_ric] at e
  exact e.symm.trans (gauge_nil X (.of_forall fun y => Collar.N_g y))

theorem cross (hh : ∀ x, x ∈ shell 0 1 → SymAt h x)
    (k : ∀ x, x ∈ shell 0 1 → L h x = 0) (hx : x ∈ shell 0 1) :
    D2 h (gauge X kBg) x + L (gauge X h) x = 0 := by
  have q : Near (fun x => D2 h (gauge X kBg) x + L (gauge X h) x) :=
    fun y hy =>
      (nice_d2N nz mb.nice mb.det_ne (hh y hy).nice (t.sends mb.nice)).add
        (Lnear (t.sends (hh y hy).nice))
  refine lean_left q (fun y hy z => ?_) hx
  have e := (t.acts z).lie_dT .ric (hh y hy)
  rw [d2T_comm,d2T_ric,dT_ric] at e
  exact e.symm.trans (gauge_nil X (same hy (Lnear (hh y hy).nice) (.const _) k))

/-- Infinitesimal covariance: adding an order-two coordinate change to a
vacuum triple. No need for an actual diffeomorphism on the full time line. -/
theorem modify (hh : ∀ x, x ∈ shell 0 1 → SymAt h x) (hj : Near j) (hu : Near u)
    (v : Vac3 h (j - gauge X kBg) (u - gauge X h)) : Vac3 h j u := by
  refine ⟨v.one,fun x hx => ?_,fun x hx => ?_⟩
  · have a := v.two x hx
    rw [tube] at hx
    have l : WAction.dN kZ kBg (gauge X kBg) x = 0 := t.linear hx
    rwa [(dN_slot kZ kBg x).sub (hj _ hx) (t.sends mb.nice), l, sub_zero] at a
  · have a := v.three x hx
    rw [tube] at hx
    have l : WAction.dN kZ kBg (gauge X h) x + d2N kZ kBg h (gauge X kBg) x = 0 :=
      (add_comm ..).trans (t.cross hh (by rw [←tube]; exact v.one) hx)
    rwa [(dN_slot kZ kBg x).sub (hu _ hx) (t.sends (hh _ hx).nice),
      (d2N_slot2 kZ kBg x h).sub (hj _ hx) (t.sends mb.nice), sub_add_sub_comm, l, sub_zero] at a

end Tangent

open Wind

theorem rigid_bg (r : Rigid) (x) : r.tug kBg x = kBg x := by
  let t : KV 4 := ktx 1 0
  have e : r.L *ᵥ t = t := by simp [t,Rigid.L_mv]
  have b (y) : kBg y = (kZ y + 1)^2 • (1 : KMat 4 4) -
      (1+(kZ y + 1)^2) • vecMulVec t t := by
    ext i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
      simp [kBg,kZ,diagonal_apply,one_apply,vecMulVec,t,Ne.symm (Fin.succ_ne_zero _)]
  have q := r.ortho.fvec t t
  rw [e] at q
  rw [Rigid.tug,b,b,r.z,frame_sub,setFrame_smul,setFrame_smul,q,r.ortho.fone]

theorem axis_killing (r : Wind) (x) : EE.Spot.lieCov r.axis kBg x = 0 :=
  (r.lie_tug mb.nice).uniq ((HasDifZ.const (kBg x)).congr (.of_forall fun _ => (rigid_bg ..).symm))

theorem axis_flat (r : Wind) (x) : r.axis x ⬝ᵥ dz K kZ x = 0 := by
  have p := niceAtV_zoom.mpr (r.base_hol x)
  have e (i) : dot (fun s => (r.path s).base x i) 0 = r.axis x i :=
    (rate_scalar (p i)).uniq ((r.dBase x).apply i)
  have d := dot_compV nz p
  simp only [Rigid.z,e,r.base0,dot_const] at d
  exact d.symm

theorem axle_pair (σ) :
    axialV σ = fun x => (-σ.d0) • (Wind.clock 0).axis x + (spin σ.Ω).axis x := by
  rw [spin_axis,axis_tick]
  ext x i
  refine Fin.cases ?_ (fun _ => ?_) i <;> simp [axialV,tickAxis]

theorem axle_nice (σ x) : niceV (axialV σ) x := by
  rw [axle_pair]
  exact ((Wind.nice_axis _ _).smul (nice_const _)).add (Wind.nice_axis _ _)

def changer (σ : Speed) (x : KV 4) : KV 4 := (pitch * x 0) • axialV σ x

theorem changer_tangent (σ) : Tangent (changer σ) where
  good x := (axle_nice σ x).smul ((nice_const _).mul (nice_proj 0))
  spatial x := by rw [changer,axle_pair,smul_dotProduct,add_dotProduct,
    smul_dotProduct,axis_flat,axis_flat,smul_zero,add_zero,smul_zero]

open Ext.EE.Spot (lieCov dv)

theorem axle_lie (σ h x) : lieCov (axialV σ) h x =
    (-σ.d0) • lieCov (Wind.clock 0).axis h x + lieCov (spin σ.Ω).axis h x := by
  rw [axle_pair]
  generalize Wind.clock 0 = r, spin σ.Ω = s
  have e (i j) : dv (fun y => (-σ.d0) • r.axis y + s.axis y) x i j =
      (-σ.d0) * dv r.axis x i j + dv s.axis x i j :=
    (D_add ((nice_const _).mul (r.nice_axis x j)) (s.nice_axis x j) i).trans
      (congrArg (· + _) (D_const_mul _ (r.nice_axis x j) i))
  ext i j
  simp only [lieCov,EE.lieCov,of_apply,Pi.add_apply,Pi.smul_apply,
    Matrix.add_apply,Matrix.smul_apply,e,smul_eq_mul,Finset.mul_sum,←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem changer_d (σ x i j) : dv (changer σ) x i j =
    (pitch * x 0) * dv (axialV σ) x i j + pitch * piston σ x j i := by
  rw [add_comm]
  refine (D_mul ((nice_const pitch).mul (nice_proj 0)) (axle_nice σ x j) i).trans ?_
  rw [D_const_mul _ (nice_proj 0),D_proj,mul_assoc,piston,of_apply]
  simp only [ite_mul,one_mul,zero_mul]
  rfl

theorem changer_gauge (σ h x) :
    gauge (changer σ) h x =
      pitch • (x 0 • lieCov (axialV σ) h x + seat σ x (h x)) := by
  simp only [gauge,wLie,Pi.zero_apply,mul_zero,zero_smul,sub_zero]
  ext i j
  simp only [lieCov,EE.lieCov,of_apply,changer_d,seat,Matrix.add_apply,Matrix.smul_apply,
    smul_eq_mul,mul_apply,transpose_apply,Finset.mul_sum,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ => ?_
  simp only [changer,Pi.smul_apply,smul_eq_mul]
  ring

theorem changer_bg (σ x) : gauge (changer σ) kBg x = -offset σ x := by
  rw [changer_gauge,axle_lie,axis_killing,axis_killing]
  simp [offset]

theorem changer_unroll (σ g θ x) :
    unroll σ g θ x - gauge (changer σ) (first g θ) x =
      raw g 3 θ x + pitch • x 0 • dPhase σ.ν (first g) θ x := by
  rw [unroll,changer_gauge,axle_lie,axis_tick,spin_axis]
  simp only [turn,tick,axial,Pi.add_apply,Pi.smul_apply,smul_add]
  abel

include P

theorem triple (θ) : Vac3 (first g θ) (second σ g θ) (unroll σ g θ) := by
  have h {x} := (hatch P).unstamped_sym (x:=x) θ
  have j : Near (second σ g θ) := Sharp.layer (layer P (n:=1) (by decide)) θ
  have u := sharp_unroll P θ
  have t := changer_tangent σ
  refine t.modify (fun _ hx => h hx) j u
    (expand (fun _ => path_nice P θ) ?_ (fun _ => path_zero P θ) ?_ (fun _ hx => (h hx).nice)
      ?_ (fun _ hx => (j _ hx).sub (t.sends mb.nice)) ?_
      (fun _ hx => (u _ hx).sub (t.sends (h hx).nice)))
  · intro x hx
    rw [hoodAt_zoom]
    exact near_rich.mono fun a ha =>
      calm_vacuum (calm (P.fit a ha) (P.res a ha)) θ hx
  · intro x hx
    rw [path_coeff P θ hx (by decide),ite_eq_right (by decide),add_zero]
    rfl
  · intro x hx
    rw [path_coeff P θ hx (by decide),ite_eq_right (by decide),add_zero,Pi.sub_apply,
      changer_bg,sub_neg_eq_add,second_eq P θ (page_mem hx),sub_add_cancel]
  · intro x hx
    rw [path_coeff P θ hx le_rfl,ite_eq_left rfl,Pi.sub_apply,changer_unroll]

/-! ## Quiet first and second orders -/

theorem silence {n} (l : n ≤ 1) (θ t) (v : KS2)
    (ord : FG.OrderM 4 (L (leaf σ g n θ)) (ktx t v.1)) :
    FG.Quiet (leaf σ g n θ) t v.1 := by
  have m : n ≤ 2 := by omega
  let h := leaf σ g n θ
  have r : FG.Here t v.1 (FG.RadialVar3 h) :=
    wall_here fun _ w => FG.radialVar3_side w.2
      ((layer P m).unstamped_sym θ (tx_wall _ w)).nice
      ((side_mem (z_wall _ w) (margin P).2).mono fun _ hx => radial P m θ _ hx)
  have s : FG.SymSide h (ktx t v.1) :=
    .of_sym ((layer P m).unstamped_sym θ (tx_wall t v))
  have b : FG.MetricSide kBg (ktx t v.1) := FG.side_base
  have c := ((FG.order_dN v.2 b (wall_here fun _ w => FG.radial3_base w.2)
    (wall_here fun _ w => FG.clean_base w.2) s r).mp ord).self v.2
  exact ((FG.cleanVar_quiet v.2 mb.nice (b.wall_ne v.2 (FG.radial3_base v.2)) s
    (r.self v.2) (wall_here (lower_wall P l θ))).mp c).1

theorem first_quiet (θ t) (v : KS2) : FG.Quiet (first g θ) t v.1 := by
  apply silence P (n:=0) (by decide)
  have e := same (tx_wall t v)
    (Lnear ((hatch P).unstamped_sym θ (tx_wall t v)).nice) (.const 0)
    (by rw [←tube]; exact (triple P θ).one)
  exact ((show FG.OrderM 4 (fun _ => (0 : KMat 4 4)) (ktx t v.1) from
    fun _ _ => FG.Order.zero ..).congr e.symm)

theorem first_order (θ t) (v : KS2) :
    FG.OrderM 3 (first g θ) (ktx t v.1) :=
  FG.Here.order_quiet (wall_here (first_quiet P θ)) ((hatch P).unstamped_sym θ (tx_wall t v)).nice

theorem second_quiet (θ t) (v : KS2) : FG.Quiet (second σ g θ) t v.1 := by
  apply silence P le_rfl
  have a := first_order P θ t v
  have b : FG.OrderM (3+3) (D2 (first g θ) (first g θ)) (ktx t v.1) :=
    FG.graded_d2T .ric mb.nice mb.det_ne (μ := 0) (nice_const _) a a
  have m := (b.smul (FG.Order.of_nice (nice_const (-(1/2))))).mono (by decide : 4 ≤ _)
  apply m.congr (same (tx_wall t v) m.nice
    (Lnear ((layer P (n:=1) (by decide)).unstamped_sym θ (tx_wall t v)).nice) _)
  rw [←tube]
  intro x hx
  rw [neg_smul]
  exact (eq_neg_of_add_eq_zero_left ((triple P θ).two x hx)).symm

theorem blank : Blank (first g) :=
  fun θ t v => (first_order P θ t v).eq_zero (z_wall t v) (by decide)

theorem leading {n} (l : n ≤ 1)
    (q : ∀ θ t (v : KS2), FG.Quiet (leaf σ g n θ) t v.1) :
    LeadingField p (leaf σ g n) := by
  have m : n ≤ 2 := by omega
  have r : ∀ θ x, x ∈ kTube → kZ x ≤ mon (2*p) → FG.RadialVar (leaf σ g n θ) x :=
    fun _ _ hx hz => radial P m _ _ (near_wall P (tube ▸ hx) hz)
  exact
    { toPerT := by rw [tube]; exact per P m
      regular := by rw [tube]; exact regular P n
      deck := by rw [tube]; exact deck P m
      price := fun _ _ hx => price P _ (tube ▸ hx) l
      radial := r
      inv := fun _ _ _ hx => invt P m _ _ _ (tx hx _)
      normal := fun θ =>
        ⟨by rw [tube]; exact spread (layer P m) θ, fun _ hx => sym P m _ (tube ▸ hx),
         fun _ _ hx => (per P m).time _ _ _ (tx hx _), q θ, mon (2*p), mon_pos _, r θ⟩ }

theorem solution :
    FreeTriple p σ w (first g) (second σ g) (unroll σ g) (driveCoef 3 σ g) := by
  have a : LeadingField p (first g) := leading P (n:=0) (by decide) (first_quiet P)
  have b : LeadingField p (second σ g) := leading P le_rfl (second_quiet P)
  exact
    { first := a, second := b
      odd := fun θ t x hx => by
        rw [a.inv θ _ x hx,flip_one P θ t x (tx hx t),mul_neg,neg_mul]
      even := fun θ t x hx => by rw [b.inv θ _ x hx,flip_two P θ t x (tx hx t)]
      corner := legendre P
      vacuum := triple P
      smooth := by rw [tube]; exact smooth_unroll P
      symm := fun _ _ hx => sym_unroll P _ (tube ▸ hx)
      radial := fun _ _ hx hz => rad_unroll P _ _ (near_wall P (tube ▸ hx) hz)
      signal := signal P
      wall := wall_unroll P (blank P)
      increment := increment P }

end Leaf

theorem freeArc [WAction.Theory] : FreeArcTheory where
  drive_two := Leaf.two
  triple P := ⟨_,Leaf.solution P⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Lab.Weigh.freeArc

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab.Weigh
