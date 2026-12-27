module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum.Edge.Bounds
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum

namespace Edge
open Press Ops Filter Space Layer MvPolynomial
open scoped Topology Classical
universe v

/-!
# Resolution criterion
Unitalize (already unital here), quotient by negligible and localize.
-/

variable {d : Type} [Fintype d] {P : Shifts d}

/-- The denominator-cleared evaluation of a test-algebra term. -/
def run {n} {A : Type*} [CommRing A] [Algebra ℚ A] (D : A)
    (letter : P.Letter → A) (input : Fin n → A) (k : ℕ) : Term P n →ₗ[ℚ] A :=
  num D (Sum.elim letter (fun i => D * input i)) k

structure Resolution (p : Test P) (E : Finset P.EqIdx) (J q : ℕ) (r : ℝ) where
  Op : Type v
  [ring : Ring Op]
  [alg : Algebra ℚ Op]
  M : Arena Op
  market : Market Op d
  space : Space M market
  Y : Layer space
  c : ℝ
  w : Window d
  frame : Frame d
  τ : ℝ
  τ_pos : 0 < τ
  β : ℝ
  β_pos : 0 < β
  D : space.A
  letter : P.Letter → space.A
  input : Fin p.n → space.A
  den_v : Y.V c D 0
  den_conf (i : w.Face) : space.Conf mainPage D ⟨frame.dir i, i.val.f (drift J) + τ⟩
  input_v (s) : Y.V c (input s) 0
  input_conf (s) : space.In mainPage (input s) (target w frame J 0 0 (p.src s).toFoot)
  survival : ∃ s, ∀ k : ℕ, ¬Y.High c (D^k * input s)
  letter_v (l) : Y.V c (letter l) (-β)
  letter_near (l) :
    Y.V c (letter l - space.part mainPage (target w frame J 1 τ (P.shape l).horiz)
      (letter l)) (β/τ)
  rel (e) : e ∈ E → Y.V c (num D letter q (P.rel e)) (β/τ)
  test (j) : Y.V c (space.part mainPage (target w frame J q r (p.dst j).toFoot)
    (run D letter input q (p.term j))) (β/τ)

attribute [instance] Resolution.ring Resolution.alg

namespace Resolution

/-- Quotient and invert denominator. -/
structure Basin {R : Type v} [CommRing R] [Algebra ℚ R] (I : Ideal R) (d : R) where
  A : Type v
  [comm : CommRing A]
  [algB : Algebra ℚ A]
  square {x : A} : x*x = 0 → x = 0
  π : R →ₐ[ℚ] A
  unit : IsUnit (π d)
  ker (x : R) : π x = 0 ↔ ∃ k : ℕ, d^k * x ∈ I

attribute [instance] Basin.comm Basin.algB

lemma basin {R : Type v} [CommRing R] [Algebra ℚ R] (I : Ideal R)
    (h : ∀ x, x^2 ∈ I → x ∈ I) (d : R) : Nonempty (Basin I d) := by
  have : IsReduced (R ⧸ I) := by
    rwa [← Ideal.isRadical_iff_quotient_reduced, Ideal.isRadical_iff_pow_one_lt 2 one_lt_two]
  let f := Ideal.Quotient.mkₐ ℚ I
  let M := Submonoid.powers (f d)
  let A := Localization M
  refine ⟨{
    A := A
    square := ?_
    π := (IsScalarTower.toAlgHom ℚ _ A).comp f
    unit := IsLocalization.map_units A (M := M) ⟨f d, 1, pow_one _⟩
    ker := ?_
  }⟩
  · intro x hx
    exact IsReduced.eq_zero x ⟨2, by rwa [sq]⟩
  intro x
  rw [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', IsLocalization.map_eq_zero_iff M]
  have he (k : ℕ) : (f d)^k * f x = 0 ↔ d^k * x ∈ I := by
    rw [← map_pow, ← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem
  constructor
  · rintro ⟨⟨_,k,rfl⟩,h⟩; exact ⟨k,(he k).mp h⟩
  · rintro ⟨k,h⟩; exact ⟨⟨_,k,rfl⟩,(he k).mpr h⟩

variable {p : Test P} {E : Finset P.EqIdx} {J q : ℕ} {r : ℝ}

structure Net (p : Test P) (E : Finset P.EqIdx) (J q : ℕ) (r : ℝ) where
  F : Filter (Resolution.{v} p E J q r)
  [ne : F.NeBot]
  wide : ∀ u, ∀ᶠ a in F, u ≤ a.w
  sharp : Tendsto τ F (𝓝 0)

attribute [instance] Net.ne

namespace Net

variable (z : Net.{v} p E J q r)

lemma error (L : ℝ) : ∀ᶠ a in z.F, L*a.β ≤ a.β/a.τ := by
  have h : Tendsto (fun a => L*τ a) z.F (𝓝 0) := by simpa using z.sharp.const_mul L
  filter_upwards [h.eventually_le_const one_pos] with a ha
  rw [le_div_iff₀ a.τ_pos, mul_right_comm]
  exact mul_le_of_le_one_left a.β_pos.le ha

def Moderate (x : ∀ a : Resolution.{v} p E J q r, a.space.A) :=
  ∃ L : ℝ, ∀ᶠ a in z.F, a.Y.V a.c (x a) (L*a.β)

/-- Order ≥ −O(β). -/
def moderateAlgebra : Subalgebra ℚ (∀ a : Resolution.{v} p E J q r, a.space.A) where
  carrier := z.Moderate
  mul_mem' := by
    rintro x y ⟨L,h⟩ ⟨L',h'⟩
    refine ⟨L+L',?_⟩
    filter_upwards [h,h'] with a hx hy
    rw [add_mul]; exact hx.mul hy
  add_mem' := by
    rintro x y ⟨L,h⟩ ⟨L',h'⟩
    refine ⟨min L L', ?_⟩
    filter_upwards [h,h'] with a hx hy
    exact (hx.mono (mul_le_mul_of_nonneg_right (min_le_left ..) a.β_pos.le)).add
      (hy.mono (mul_le_mul_of_nonneg_right (min_le_right ..) a.β_pos.le))
  algebraMap_mem' t := ⟨0, Eventually.of_forall fun a => by rw [zero_mul]; exact v_const t⟩

def seq := ↥z.moderateAlgebra

instance : CommRing z.seq := inferInstanceAs (CommRing ↥z.moderateAlgebra)
instance : Algebra ℚ z.seq := inferInstanceAs (Algebra ℚ ↥z.moderateAlgebra)

def Negligible (x : z.seq) := ∀ L : ℝ, ∀ᶠ a in z.F, a.Y.V a.c (x.val a) (L*a.β)

/-- Negligible sequences. -/
def ideal : Ideal z.seq where
  carrier := z.Negligible
  add_mem' h g L := ((h L).and (g L)).mono fun _ ⟨hx,hy⟩ => hx.add hy
  zero_mem' _ := Eventually.of_forall fun _ => v_zero
  smul_mem' x y h L := by
    obtain ⟨K,k⟩ := x.prop
    filter_upwards [k, h (L-K)] with a hx hy
    exact (hx.mul hy).mono (by linarith)

lemma rad (x : z.seq) (h : x^2 ∈ z.ideal) : x ∈ z.ideal := by
  intro L
  filter_upwards [h (2*L)] with a hx
  exact v_root (by decide : 0 < 2) (hx.mono (by push_cast; exact le_of_eq (by ring)))

def den : z.seq :=
  ⟨D, 0, Eventually.of_forall fun a => by rw [zero_mul]; exact a.den_v⟩

variable {s t : Body d} {k l : ℕ}

/-- Exact confinement on representatives, with vanishing slack. -/
def Boxed (x : z.seq) (k : ℕ) (s : Body d) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ a in z.F, a.space.In mainPage (x.val a)
    (target a.w a.frame J k δ s)

variable {z} {x y : z.seq}

lemma boxed_zero : z.Boxed 0 k s := fun _ _ =>
  Eventually.of_forall fun _ _ _ => conf_zero

lemma Boxed.add (h : z.Boxed x k s) (g : z.Boxed y k s) :
    z.Boxed (x+y) k s := fun δ hd =>
  ((h δ hd).and (g δ hd)).mono fun _ ⟨hx,hy⟩ C hc => (hx C hc).add (hy C hc)

lemma Boxed.smul (h : z.Boxed x k s) (c : ℚ) :
    z.Boxed (c • x) k s := fun δ hd =>
  (h δ hd).mono fun _ hx C hc => (hx C hc).smul _

lemma Boxed.raise (h : z.Boxed x k s) (m : ℕ) :
    z.Boxed (z.den^m * x) (m+k) s := by
  intro δ hd
  have ht := (z.sharp.const_mul (m : ℝ))
  rw [mul_zero] at ht
  filter_upwards [h _ (half_pos hd), ht.eventually_le_const (half_pos hd)] with a hx ha
  refine in_cage.mpr fun i => ((a.den_conf i).pow m |>.mul (in_cage.mp hx i)).mono ?_
  push_cast
  linarith

lemma Boxed.empty (h : z.Boxed x k s) (hs : ¬s.pts.Nonempty) :
    ∀ᶠ a in z.F, x.val a = 0 :=
  (h _ (half_pos one_pos)).mono fun _ => empty_target hs (by norm_num)

lemma Boxed.mono (h : z.Boxed x k s) (hst : s ≤ t) :
    z.Boxed x k t := by
  intro δ hd
  by_cases hs : s.pts.Nonempty
  · filter_upwards [h δ hd] with a hx
    exact in_cage.mpr fun i => (in_cage.mp hx i).mono
      (by gcongr; exact edge_mono hs hst _)
  · filter_upwards [h.empty hs] with a he C _; rw [he]; exact conf_zero

lemma Boxed.mul (h : z.Boxed x k s) (g : z.Boxed y l t) :
    z.Boxed (x*y) (k+l) (s+t) := by
  intro δ hd
  by_cases hs : ¬s.pts.Nonempty
  · filter_upwards [h.empty hs] with a he C _
    change a.space.Conf _ (x.val a * y.val a) _
    rw [he, zero_mul]
    exact conf_zero
  by_cases ht : ¬t.pts.Nonempty
  · filter_upwards [g.empty ht] with a he C _
    change a.space.Conf _ (x.val a * y.val a) _
    rw [he, mul_zero]
    exact conf_zero
  filter_upwards [h _ (half_pos hd), g _ (half_pos hd)] with a hx hy
  refine in_cage.mpr fun i => ((in_cage.mp hx i).mul (in_cage.mp hy i)).mono ?_
  push_cast
  linarith [edge_sum (not_not.mp hs) (not_not.mp ht) i.val]

def crop (x : z.seq) (R : Resolution.{v} p E J q r → Cell d) : z.seq :=
  ⟨fun a => a.space.part mainPage (R a) (x.val a), by
    obtain ⟨L,h⟩ := x.prop
    exact ⟨L,h.mono fun _ hx => hx.part _ _⟩⟩

private lemma slack_aux (G : ℝ → Prop) {τ : ℝ} (hτ : 0 < τ) :
    ∃ d, ∀ r : ℝ, 0 < r → G r → d ≤ r+τ ∧ G d := by
  let s := {r | 0 < r ∧ G r}
  by_cases hs : s.Nonempty
  · obtain ⟨d,hd,h⟩ := exists_lt_of_csInf_lt hs (lt_add_of_pos_right _ hτ)
    refine ⟨d,fun r hr g => ⟨h.le.trans (add_le_add_left ?_ _),hd.2⟩⟩
    exact csInf_le ⟨0,fun _ h => h.1.le⟩ ⟨hr,g⟩
  · exact ⟨0,fun r hr g => False.elim (hs ⟨r,hr,g⟩)⟩

lemma Boxed.meet (h : z.Boxed x k s) (g : z.Boxed y k t) (e : y-x ∈ z.ideal) :
    ∃ w : z.seq, w-x ∈ z.ideal ∧ z.Boxed w k (s ⊓ t) := by
  -- Project second to first's cage (choose vanishing slack).
  choose d hd using fun a : Resolution.{v} p E J q r =>
    slack_aux (fun b => a.space.In mainPage (x.val a)
      (target a.w a.frame J k b s)) a.τ_pos
  refine ⟨crop y (fun a => target a.w a.frame J k (d a) s), ?_, ?_⟩
  · intro L
    filter_upwards [e L,h 1 one_pos] with a he hx
    set R := target a.w a.frame J k (d a) s
    have gx := he.part mainPage R
    change a.Y.V a.c (a.space.part mainPage R (y.val a - x.val a)) _ at gx
    rw [map_sub, (hd a 1 one_pos hx).2.fix] at gx
    exact gx
  intro ε hε
  obtain ⟨w,δ,hδ,hw⟩ := Window.capture_meet hε s t
  filter_upwards [z.wide w, z.sharp.eventually_le_const (half_pos hδ),
    h _ (half_pos hδ), g δ hδ] with a ha ht hx hy
  refine meet_target (hw _ ha) (slack_target in_part ?_) (fun C hc => (hy C hc).part _)
  exact (hd a _ (half_pos hδ) hx).1.trans (by linarith)

lemma Boxed.erase {m} (h : z.Boxed y (m+k) s) (e : z.den^m*x - y ∈ z.ideal)
    {δ} (hd : 0 < δ)
    (hv : ∀ a : Resolution.{v} p E J q r, a.Y.V a.c
      (a.space.part mainPage (target a.w a.frame J k δ s) (x.val a)) (a.β/a.τ)) :
    y ∈ z.ideal := by
  intro L
  have ht := z.sharp.const_mul (m : ℝ)
  rw [mul_zero] at ht
  filter_upwards [h _ (half_pos hd), e L, z.error L,
    ht.eventually (gt_mem_nhds (half_pos hd))] with a hy he hβ ha
  let R := target a.w a.frame J (m+k) (δ/2) s
  let S := target a.w a.frame J k δ s
  change m*a.τ < δ/2 at ha
  change a.Y.V a.c (a.D^m*x.val a - y.val a) _ at he
  have ee : a.space.part mainPage R (a.D^m*x.val a) =
      a.space.part mainPage R (a.D^m * a.space.part mainPage S (x.val a)) := by
    refine erase_cage fun i => ?_
    have hb := (a.den_conf i.flip).pow m
    simp only [Frame.dir_flip, Window.Face.flip_val, Axis.neg_f,
      neg_apply] at hb
    refine ⟨_,hb,?_⟩
    push_cast
    linarith
  have b := (((a.den_v.pow m).mul (hv a)).part mainPage R).mono
    (show L*a.β ≤ _ by simpa)
  have b' := he.part mainPage R
  rw [map_sub, ee, hy.fix] at b'
  simpa [S] using b.sub b'

variable (B : Basin z.ideal z.den)

/-- x/D^k. -/
def fraction (k : ℕ) (x : z.seq) : B.A :=
  (↑(B.unit.unit⁻¹) : B.A)^k * B.π x

@[simp] lemma fraction_zero (k) : fraction B k 0 = 0 := by simp [fraction]

lemma through (m k) (x) :
    fraction B k x = fraction B (m+k) (z.den^m*x) := by
  let d : B.A := ↑(B.unit.unit⁻¹)
  have he : d * B.π z.den = 1 := B.unit.unit.inv_val
  unfold fraction
  rw [add_comm, pow_add, map_mul, map_pow, mul_assoc, ← mul_assoc _ _ (B.π x),
    ← mul_pow, he, one_pow, one_mul]

lemma common (he : fraction B k x = fraction B l y) :
    ∃ m n : ℕ, m+k = n+l ∧ z.den^m*x - z.den^n*y ∈ z.ideal := by
  rw [through B l k, through B k l, add_comm l k, fraction, fraction] at he
  have : B.π (z.den^l*x - z.den^k*y) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact ((Units.isUnit _).pow _).mul_left_cancel he
  obtain ⟨i,h⟩ := (B.ker _).mp this
  rw [mul_sub] at h
  refine ⟨i+l,i+k,by omega,?_⟩
  simpa only [pow_add, mul_assoc] using h

lemma pi_zero (h : x ∈ z.ideal) : B.π x = 0 :=
  (B.ker x).mpr ⟨0, by simpa⟩

lemma frac_zero (k) (h : x ∈ z.ideal) : fraction B k x = 0 := by
  simp [fraction, pi_zero B h]

lemma compatible (k) (h : x-y ∈ z.ideal) : fraction B k x = fraction B k y := by
  have := pi_zero B h
  rw [map_sub, sub_eq_zero] at this
  rw [fraction, fraction, this]

/-- Localized packet membership. -/
def Local (s : Body d) (a : B.A) : Prop :=
  ∃ k x, z.Boxed x k s ∧ fraction B k x = a

variable {B} {a b : B.A}

lemma Local.add (h : Local B s a) (g : Local B s b) : Local B s (a+b) := by
  obtain ⟨k,x,hx,rfl⟩ := h
  obtain ⟨l,y,hy,rfl⟩ := g
  rw [through B l k, through B k l, add_comm l k]
  exact ⟨_,_, ((show z.Boxed _ (k+l) s by rw [add_comm]; exact hx.raise l).add (hy.raise k)),
    by simp [fraction, mul_add]⟩

lemma Local.mul (h : Local B s a) (g : Local B t b) : Local B (s+t) (a*b) := by
  obtain ⟨k,x,hx,rfl⟩ := h
  obtain ⟨l,y,hy,rfl⟩ := g
  exact ⟨_,_,hx.mul hy, by simp only [fraction,pow_add,map_mul]; rw [mul_mul_mul_comm]⟩

lemma Local.meet (h : Local B s a) (g : Local B t a) : Local B (s ⊓ t) a := by
  obtain ⟨k,x,hx,rfl⟩ := h
  obtain ⟨l,y,hy,he⟩ := g
  obtain ⟨m,n,eq',he'⟩ := common B he
  have hy' := hy.raise m
  rw [eq'] at hy'
  obtain ⟨w,ew,hw⟩ := (hx.raise n).meet hy' he'
  rw [through B n k]
  exact ⟨_,w,hw,compatible B _ ew⟩

lemma Local.vanish (h : Local B s (fraction B k x)) {δ} (hd : 0 < δ)
    (hv : ∀ a : Resolution.{v} p E J q r, a.Y.V a.c
      (a.space.part mainPage (target a.w a.frame J k δ s) (x.val a)) (a.β/a.τ)) :
    fraction B k x = 0 := by
  obtain ⟨l,y,hy,he⟩ := h
  obtain ⟨m,n,eq',he'⟩ := common B he.symm
  have hy' := hy.raise n
  rw [← eq'] at hy'
  rw [← he, through B n l]
  exact frac_zero B _ (hy'.erase he' hd hv)

variable (B) {ι : Type*}

lemma num_map {R A : Type*} [CommRing R] [Algebra ℚ R] [CommRing A] [Algebra ℚ A]
    (f : R →ₐ[ℚ] A) (D : R) (v : ι → R) (k) (p : MvPolynomial ι ℚ) :
    f (num D v k p) = num (f D) (f ∘ v) k p := by
  simp [num_apply, mpow, Finsupp.prod]

private def spin {A : Type*} [CommRing A] [Algebra ℚ A] (u : Aˣ) : Trail A A where
  has k x a := x = (u : A)^k * a
  zero k := by simp
  add := by rintro _ _ _ _ _ rfl rfl; rw [mul_add]
  smul := by rintro _ _ _ _ rfl; rw [mul_smul_comm]
  unique h g := (u.isUnit.pow _).mul_left_cancel (h.symm.trans g)
  one := by simp
  mul := by rintro _ _ _ _ _ _ rfl rfl; rw [pow_add, mul_mul_mul_comm]

lemma num_eval (φ : MvPolynomial ι ℚ →ₐ[ℚ] B.A) (v : ι → z.seq)
    (hv : ∀ i, φ (X i) = fraction B 1 (v i)) {f : MvPolynomial ι ℚ}
    (hf : f.totalDegree ≤ k) :
    φ f = fraction B k (num z.den v k f) := by
  rw [fraction, num_map]
  nth_rw 1 [← mul_one k]
  refine (spin (B.unit.unit⁻¹)).num_comp _ _ φ hf ?_ (fun i _ => hv i)
  simp only [spin, pow_one]
  exact B.unit.unit.inv_val.symm

def atAlg (z : Net.{v} p E J q r) (a : Resolution.{v} p E J q r) :
    z.seq →ₐ[ℚ] a.space.A where
  toFun x := x.val a
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

lemma num_val (v : ι → z.seq) (k) (f : MvPolynomial ι ℚ)
    (a : Resolution.{v} p E J q r) :
    (num z.den v k f).val a = num a.D (fun i => (v i).val a) k f :=
  num_map (z.atAlg a) z.den v k f

variable (z)

def letSeq (l : P.Letter) : z.seq :=
  ⟨fun a => a.letter l, -1, Eventually.of_forall fun a => by rw [neg_one_mul]; exact a.letter_v l⟩

def inSeq (i : Fin p.n) : z.seq :=
  ⟨fun a => a.input i, 0, Eventually.of_forall fun a => by rw [zero_mul]; exact a.input_v i⟩

lemma in_box (i) : z.Boxed (z.inSeq i) 0 (p.src i).toFoot :=
  fun _ hd => Eventually.of_forall fun a => slack_target (a.input_conf i) hd.le

variable {z}

def letters (l : P.Letter) := fraction B 1 (z.letSeq l)

def values (i : Fin p.n) := fraction B 0 (z.inSeq i)

lemma let_local (l) : Local B (P.shape l).horiz (letters B l) := by
  refine ⟨1,crop (z.letSeq l) (fun a => target a.w a.frame J 1 a.τ (P.shape l).horiz),
    fun δ hd => ?_, (compatible B _ (x := z.letSeq l) ?_).symm⟩
  · filter_upwards [z.sharp.eventually_le_const hd] with a ha
    exact slack_target in_part ha
  intro L
  filter_upwards [z.error L] with a ha
  exact (a.letter_near l).mono ha

lemma survives : values B ≠ 0 := by
  intro e
  have h (i) : ∀ᶠ a in z.F, ∃ k : ℕ, a.Y.High a.c (a.D^k * a.input i) := by
    have : B.π (z.inSeq i) = 0 := by simpa [values, fraction] using congrFun e i
    obtain ⟨k,hk⟩ := (B.ker _).mp this
    filter_upwards [hk 1] with a ha
    exact ⟨k,_,mul_pos one_pos a.β_pos,ha⟩
  obtain ⟨a,ha⟩ := (eventually_all.mpr h).exists
  obtain ⟨i,hi⟩ := a.survival
  obtain ⟨k,hk⟩ := ha i
  exact hi k hk

lemma rel (e) (he : e ∈ E) (hq : (P.rel e).totalDegree ≤ q) :
    aeval (letters B) (P.rel e) = 0 := by
  rw [num_eval B (aeval (letters B)) z.letSeq (fun l => aeval_X ..) hq]
  apply frac_zero
  intro L
  filter_upwards [z.error L] with a ha
  rw [num_val]; exact (a.rel e he).mono ha

lemma test (hr : 0 < r) (j) (hq : (p.term j).totalDegree ≤ q) :
    Local B (p.dst j).toFoot (aeval (Sum.elim (letters B) (values B)) (p.term j)) →
      aeval (Sum.elim (letters B) (values B)) (p.term j) = 0 := by
  let v := Sum.elim z.letSeq (fun i => z.den * z.inSeq i)
  rw [num_eval B _ v _ hq]
  · intro h
    apply h.vanish hr
    intro a
    have ev : (fun i => (v i).val a) = Sum.elim a.letter (fun i => a.D * a.input i) := by
      funext i; cases i <;> rfl
    rw [num_val, ev]
    exact a.test j
  intro i
  rw [aeval_X]
  rcases i with l|i
  · rfl
  · simpa [values, v] using through B 1 0 (z.inSeq i)

def packet (s : Body d) : Submodule ℚ B.A where
  carrier := Local B s
  zero_mem' := ⟨0,_,boxed_zero,fraction_zero ..⟩
  add_mem' := Local.add
  smul_mem' := by
    rintro c _ ⟨k,x,hx,rfl⟩
    exact ⟨_,_,hx.smul c, by simp [fraction]⟩

lemma empty {a : B.A} (h : Local B ⊥ a) : a = 0 := by
  obtain ⟨k,x,hx,rfl⟩ := h
  apply frac_zero
  intro L
  filter_upwards [hx.empty (by simp)] with a ha
  rw [ha]; exact v_zero

variable (z)
include z

lemma solves (hr : 0 < r)
    (he : ∀ e ∈ E, (P.rel e).totalDegree ≤ q)
    (hd : ∀ j, (p.term j).totalDegree ≤ q) :
    ∃ (T : TestAlg.{v+1} P) (x : Fin p.n → T.A),
      (∀ e ∈ E, T.coeff (P.rel e) = 0) ∧ Solves p T x := by
  obtain ⟨B⟩ := basin z.ideal z.rad z.den
  exact ⟨{
      A := B.A
      square := B.square
      letter := letters B
      W := fun b => packet B b.toFoot
      mono := by
        rintro _ _ h _ ⟨k,x,hx,rfl⟩
        exact ⟨_,_,hx.mono h,rfl⟩
      empty := empty B
      meet := Local.meet
      mul := Local.mul
      shift := fun l h => by rw [mul_comm]; exact Local.mul h (let_local B l)
    }, values B, fun e h => rel B e h (he e h), survives B,
    fun i => ⟨_,_,z.in_box i,rfl⟩, fun j => test B hr j (hd j)⟩

end Net

/-- Resolution criterion for a single test. -/
theorem solve (hr : 0 < r)
    (he : ∀ e ∈ E, (P.rel e).totalDegree ≤ q)
    (hd : ∀ j, (p.term j).totalDegree ≤ q)
    (h : ∀ u (δ : ℝ), 0 < δ → ∃ a : Resolution.{v} p E J q r, u ≤ a.w ∧ a.τ < δ) :
    ∃ (T : TestAlg.{v+1} P) (x : Fin p.n → T.A),
      (∀ e ∈ E, T.coeff (P.rel e) = 0) ∧ Solves p T x := by
  let f (a : Resolution.{v} p E J q r) := (a.w,a.τ)
  let F := comap f (atTop ×ˢ 𝓝 0)
  have ht : Tendsto f F (atTop ×ˢ 𝓝 0) := tendsto_comap
  have : F.NeBot := comap_neBot_iff.mpr fun s hs => by
    obtain ⟨⟨u,δ⟩,⟨_,hδ⟩,hs⟩ :=
      (atTop_basis.prod Metric.nhds_basis_ball).mem_iff.mp hs
    obtain ⟨a,hw,ha⟩ := h u δ hδ
    exact ⟨a, hs (a := f a) ⟨hw,by simpa [f, Metric.mem_ball, abs_of_pos a.τ_pos]⟩⟩
  exact Net.solves ⟨F, tendsto_atTop.mp ht.fst, ht.snd⟩ hr he hd

end Resolution
end Edge
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum
