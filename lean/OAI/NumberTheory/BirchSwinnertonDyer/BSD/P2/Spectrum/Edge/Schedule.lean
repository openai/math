module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum.Edge.Resolution
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum.Edge.Secant
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum.Edge.Adjunction.Adjunction

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum

namespace Edge

open Press Gauss MeasureTheory Filter
open scoped Topology Classical

universe u v
variable {d : Type} [Fintype d]

variable {R : Type v} [Ring R] [Algebra ℚ R]
variable {M : Arena R} {D : Market R d}

open Ops Space Layer
variable {X : Space M D} {Y : Layer X}

section

/-!
# Scale schedules
-/

/-- Positive leading constant at a (signed) exponent. -/
def Rate (f : ℕ → ℝ) (e : ℤ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ => f n / (n : ℝ) ^ e) atTop (𝓝 c)

namespace Rate

variable {f g : ℕ → ℝ} {e j : ℤ}

theorem const {c : ℝ} (hc : 0 < c) : Rate (fun _ => c) 0 :=
  ⟨_,hc,by simp⟩

theorem n : Rate (fun n => (n : ℝ)) 1 := by
  refine ⟨_,zero_lt_one, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (by rw [zpow_one, div_self (by positivity)])

theorem mul (hf : Rate f e) (hg : Rate g j) : Rate (fun n => f n * g n) (e+j) := by
  obtain ⟨_,cf,tf⟩ := hf; obtain ⟨_,cg,tg⟩ := hg
  refine ⟨_,mul_pos cf cg,(tf.mul tg).congr' ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [zpow_add₀ (by positivity), div_mul_div_comm]

theorem inv (hf : Rate f e) : Rate (fun n => (f n)⁻¹) (-e) := by
  obtain ⟨_,cf,tf⟩ := hf
  refine ⟨_,inv_pos.mpr cf,(tf.inv₀ cf.ne').congr fun n => ?_⟩
  rw [zpow_neg, inv_div, inv_div_inv]

theorem div (hf : Rate f e) (hg : Rate g j) : Rate (fun n => f n / g n) (e-j) := by
  simpa only [sub_eq_add_neg, div_eq_mul_inv] using hf.mul hg.inv

theorem pow {k : ℕ} (hf : Rate f e) : Rate (fun n => f n ^ k) (e*k) := by
  obtain ⟨_,cf,tf⟩ := hf
  refine ⟨_,pow_pos cf k,(tf.pow k).congr fun n => ?_⟩
  rw [div_pow, zpow_mul, zpow_natCast]

theorem lower (hf : Rate f e) (h : e < j) :
    Tendsto (fun n : ℕ => f n / (n : ℝ) ^ j) atTop (𝓝 0) := by
  obtain ⟨_,_,tf⟩ := hf
  obtain ⟨k,hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ j-e by omega)
  refine (tf.div_atTop ((tendsto_pow_atTop (by omega : k ≠ 0)).comp
    tendsto_natCast_atTop_atTop)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  dsimp
  rw [div_div, show j = e + k by omega, zpow_add₀ (by positivity), zpow_natCast]

theorem tendsto (hf : Rate f e) (he : e < 0) : Tendsto f atTop (𝓝 0) := by
  simpa using hf.lower he

theorem lt (hf : Rate f e) (hg : Rate g j) (h : e < j) :
    ∀ᶠ n in atTop, f n < g n := by
  obtain ⟨_,cg,tg⟩ := hg
  filter_upwards [eventually_gt_atTop 0, (hf.lower h).eventually_lt tg cg] with n hn he
  exact (div_lt_div_iff_of_pos_right (by positivity : 0 < (n : ℝ) ^ j)).mp he

theorem le (hf : Rate f e) (hg : Rate g j) (h : e < j) :
    ∀ᶠ n in atTop, f n ≤ g n := (hf.lt hg h).mono fun _ => le_of_lt

theorem add (hf : Rate f e) (hg : Rate g j) :
    Rate (fun n => f n + g n) (max e j) := by
  rcases lt_trichotomy e j with h|rfl|h
  · rw [max_eq_right h.le]
    obtain ⟨_,cg,tg⟩ := hg
    exact ⟨_,cg,by simpa [add_div] using (hf.lower h).add tg⟩
  · rw [max_self]
    obtain ⟨_,cf,tf⟩ := hf; obtain ⟨_,cg,tg⟩ := hg
    exact ⟨_,add_pos cf cg,by simpa [add_div] using tf.add tg⟩
  · rw [max_eq_left h.le]
    obtain ⟨_,cf,tf⟩ := hf
    exact ⟨_,cf,by simpa [add_div] using tf.add (hg.lower h)⟩

end Rate

scoped macro "by_rate" : tactic => `(tactic|
  (with_reducible first | apply Rate.lt | apply Rate.le | apply Rate.tendsto)
  <;> (with_reducible repeat' first
    | apply Rate.n
    | apply Rate.const
    | apply Rate.mul
    | apply Rate.add
    | apply Rate.div
    | apply Rate.pow
    | apply Rate.inv)
  <;> first | positivity | decide | (norm_num <;> omega))

def tiny (n : ℕ) : ℝ := (n ^ 40 : ℝ)⁻¹

/-- Mesh costs. -/
def fee (n : ℕ) : ℝ := (n : ℝ) / N n
def beta (n : ℕ) : ℝ := n * fee n
def margin (n : ℕ) : ℝ := (n ^ 196 : ℝ)⁻¹
def angle (n : ℕ) : ℝ := (n ^ 150 : ℝ)⁻¹
def rho (n : ℕ) : ℝ := (n ^ 5 : ℝ)⁻¹
def slab (n : ℕ) : ℝ := (n ^ 30 : ℝ)⁻¹
def roof (K n : ℕ) : ℝ := (n : ℝ) ^ (K+300)

/-- Clearances for generators, local relations, letters. -/
def token (n : ℕ) : ℕ := 2*n
def hub (n : ℕ) : ℕ := token n*n + n
def big (J n : ℕ) : ℕ := J*N n

/-- Ambient transverse dimension, real. -/
def dim (d : Type) [Fintype d] : ℝ := Fintype.card d

theorem dim_pos [Nonempty d] : 0 < dim d := Nat.cast_pos.mpr Fintype.card_pos

variable {n J K q : ℕ} {τ η : ℝ}

theorem N_pos (hn : 0 < n) : 0 < N n := pow_pos hn _
theorem N_rpos (hn : 0 < n) : 0 < (N n : ℝ) := by exact_mod_cast N_pos hn
theorem tiny_pos (hn : 0 < n) : 0 < tiny n := by unfold tiny; positivity
theorem margin_pos (hn : 0 < n) : 0 < margin n := by unfold margin; positivity
theorem rho_pos (hn : 0 < n) : 0 < rho n := by unfold rho; positivity
theorem slab_pos (hn : 0 < n) : 0 < slab n := by unfold slab; positivity
theorem angle_pos (hn : 0 < n) : 0 < angle n := by unfold angle; positivity
theorem fee_pos (hn : 0 < n) : 0 < fee n := by unfold fee N; positivity
theorem beta_pos (hn : 0 < n) : 0 < beta n := by unfold beta fee N; positivity
theorem roof_pos (hn : 0 < n) : 0 < roof K n := by unfold roof; positivity

scoped macro "scale_rate" : tactic => `(tactic|
  (try dsimp only [tiny, margin, rho, slab, angle, beta, fee, roof, big, hub, token, N])
  <;> push_cast
  <;> by_rate)

@[mk_iff] structure SepLocal (d : Type) [Fintype d] (q : ℕ) (τ : ℝ) (n : ℕ) : Prop where
  move_hub : dim d * (2 * hub n * (2 / N n)) + n * tiny n < slab n / 2
  keep : (q + 2 : ℝ)*beta n + beta n/τ ≤ margin n
  tiny_rho : tiny n ≤ rho n
  rho_τ : n * rho n ≤ τ/8

theorem sepLocal_eventually [Nonempty d] (hτ : 0 < τ) (hq : 0 < q) :
    ∀ᶠ n in atTop, SepLocal d q τ n := by
  have : 0 < dim d := dim_pos
  simp only [sepLocal_iff, eventually_and]
  refine ⟨?_,?_,?_,?_⟩ <;> scale_rate

@[mk_iff] structure SepTilt (J K : ℕ) (τ : ℝ) (n : ℕ) : Prop where
  tiny_gain : margin n ≤ angle n * (tiny n / 2)
  roof_gain : margin n ≤ angle n * roof K n
  angle_gain : beta n/τ ≤ angle n * (τ/2)
  roof_big : 2 * (n:ℝ)^K * (N n + (2*J+2 : ℝ)) ≤ roof K n
  roof_error : (n:ℝ)^K * beta n ≤ angle n * roof K n
  sieve : 1 / (N n : ℝ) ≤ τ/4
  tiny_roof : tiny n ≤ roof K n

theorem sepTilt_eventually (hτ : 0 < τ) :
    ∀ᶠ n in atTop, SepTilt J K τ n := by
  simp only [sepTilt_iff, eventually_and]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> scale_rate

/-- Single-mesh bounds needed for the algebra. -/
structure Gauge (d : Type) [Fintype d] (J K q : ℕ) (τ η : ℝ) (n : ℕ) : Prop
    extends SepLocal d q τ n, SepTilt J K τ n where
  np : 0 < n
  tp : 0 < τ
  ts : τ ≤ 1
  ep : 0 < η
  es : η ≤ 1
  hub_small : hub n + token n*n ≤ N n
  low_fee : dim d * (2 * token n * (2*(η/N n))) ≤ fee n
  big_loss : dim d * (2 * big J n * (2*(η/N n))) ≤ τ/4
  shift : η + token n*n / (N n : ℝ) + dim d * (2 * big J n * (η/N n)) ≤ τ/8

theorem gauge_eventually [Nonempty d] (tp : 0 < τ) (ts : τ ≤ 1) (hq : 0 < q) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ᶠ n in atTop, Gauge d J K q τ η n := by
  have md : 0 < dim d := dim_pos
  let C : ℝ := 1 + 8*dim d + dim d * (2*J)
  have cm : 0 < C := by unfold C; positivity
  let η := τ/16/C
  have ep : 0 < η := by unfold η; positivity
  have eq : η + 8*dim d*η + dim d * (2*J) * η = τ/16 := by
    rw [show η + 8*dim d*η + dim d * (2*J) * η = η*C by unfold C; ring]
    exact div_mul_cancel₀ _ cm.ne'
  have em : 0 ≤ 8*dim d*η := by positivity
  have ej : 0 ≤ dim d * (2*J)*η := by positivity
  have es : η ≤ 1 := by linarith
  refine ⟨η,ep,es,?_⟩
  have h1 : ∀ᶠ n in atTop, (hub n : ℝ) + token n*n ≤ N n := by scale_rate
  have h2 : ∀ᶠ n in atTop, token n*n/(N n : ℝ) ≤ τ/16 := by scale_rate
  filter_upwards [sepLocal_eventually (d := d) tp hq,
    sepTilt_eventually (J := J) (K := K) tp, eventually_gt_atTop 0,
    h1,h2] with n hloc htilt hn h1' h2'
  have Np := N_rpos hn
  have cancel : 2 * big J n * (η / N n) = 2 * J * η := by
    unfold big
    push_cast
    field_simp
  refine ⟨hloc,htilt,hn,tp,ts,ep,es,by exact_mod_cast h1',?_,?_,?_⟩
  · calc
      _ = (8*dim d*η) * fee n := by unfold token fee; push_cast; ring
      _ ≤ _ := mul_le_of_le_one_left (fee_pos hn).le (by linarith)
  · rw [mul_left_comm (2 * (big J n : ℝ)) 2, cancel]
    linarith
  · rw [cancel]
    linarith

/-- Fixed degree, shift and frequency bounds. -/
structure Bounds {P : Shifts d} (p : Test P)
    (S : Finset P.Letter) (E : Finset P.EqIdx) (B J q : ℕ) : Prop where
  uses : ∀ e ∈ E, P.uses e ⊆ S
  qp : 0 < q
  q_rel : ∀ e ∈ E, (P.rel e).totalDegree ≤ q
  q_test : ∀ j, (p.term j).totalDegree ≤ q
  J_big : B + 3 ≤ J
  J_shift : ∀ l ∈ S, ∀ y ∈ (P.shape l).pts, ‖y‖ + 3 ≤ J

theorem bounds {P : Shifts d} (p : Test P)
    {S : Finset P.Letter} {E : Finset P.EqIdx}
    (hu : ∀ e ∈ E, P.uses e ⊆ S) (B) :
    ∃ J q, Bounds p S E B J q := by
  obtain ⟨h,hb⟩ := ((isCompact_iUnion fun i : S => (P.shape i).compact).image
    (continuous_norm.add (continuous_const (y := (3:ℝ))))).bddAbove
  obtain ⟨J,hJ⟩ := exists_nat_gt (max h (B + (3 : ℝ)))
  let rel e := (P.rel e).totalDegree
  let test j := (p.term j).totalDegree
  refine ⟨J,E.sup rel + Finset.univ.sup test + 1,
    hu, by omega, ?_, ?_, ?_, ?_⟩
  · exact fun e he => (Finset.le_sup (f := rel) he).trans (by omega)
  · exact fun j => (Finset.le_sup (f := test) (Finset.mem_univ j)).trans (by omega)
  · exact_mod_cast (le_max_right ..).trans hJ.le
  · intro l hl y hy
    exact (hb ⟨y,Set.mem_iUnion.mpr ⟨⟨l,hl⟩,hy⟩,rfl⟩).trans ((le_max_left ..).trans hJ.le)

/-! ## Platform and procurement

Interface between geometry (contact geometry of rows, price
estimates) and algebra (transfer and clearing). -/

variable {P : Shifts d} {p : Test P} {S : Finset P.Letter}

/-- Tiled inputs and transfer variables. -/
structure Platform (X : Space M D) (p : Test P) (η : ℝ) (n : ℕ) where
  w : Window d
  frame : Frame d
  t : Option d → X.A
  input : Fin p.n → X.A
  t_aug (j) : X.aug (t j) = 0
  t_frame (j) (i : w.Face) : X.Conf mainPage (t j)
    ⟨frame.dir i, i.val.f (tick j) / N n + η/N n⟩
  input_conf (s) (i : w.Face) :
    X.Conf mainPage (input s) ⟨frame.dir i, edge (p.src s).toFoot i.val⟩

def Platform.den (F : Platform X p η n) (J : ℕ) : X.A :=
  tv F.t (big J n) 0

structure Position (F : Platform X p η n) (Y : Layer X) (c : ℝ) : Prop where
  slope : 1 ≤ c
  t_v (j) : Y.V c (F.t j) 0
  input_v (s) : Y.V c (F.input s) 0

/-- Procurement request. -/
structure Petition (X : Space M D) (p : Test P) (S : Finset P.Letter) (q n : ℕ) where
  G : Type
  [finite : Finite G]
  basic : Set G
  card : Nat.card G ≤ n * N n ^ 2
  card_basic : Nat.card basic ≤ n * N n
  gen : G → X.A
  letter : P.Letter → X.A
  test : Fin p.m → X.A
  gen_aug (g) : X.aug (gen g) = 0
  gen_v (g) : X.start.V 0 (gen g) (-fee n)
  letter_aug (l) : l ∈ S → X.aug (letter l) = 0
  letter_v (l) : l ∈ S → X.start.V 0 (letter l) (-1)
  test_aug (j) : X.aug (test j) = 0
  test_v (j) : X.start.V 2 (test j) (-(q*beta n))

attribute [instance] Petition.finite

structure Paid (Y : Layer X) (c : ℝ) (K n : ℕ) (u : Dir d) (x : X.A) (h : ℝ) : Prop where
  tail : Y.V c (X.proj mainPage ⟨-u,-roof K n⟩ x) (5*angle n*roof K n)
  shells (γ) : γ = angle n ∨ γ = 2*angle n → ∀ r ≤ roof K n,
    Y.V c (X.proj mainPage ⟨-u,-r⟩ x) (γ*(r-h))

def strip (X : Space M D) (n : ℕ) (u : Dir d) (x : X.A) : X.A :=
  X.proj mainPage ⟨u, rho n + slab n⟩ x - X.proj mainPage ⟨u, rho n⟩ x

def Pierced (Y : Layer X) (c : ℝ) (K n : ℕ) (u : Dir d) (x : X.A) : Prop :=
  Y.Strips c mainPage u x (-roof K n) (roof K n) (1/N n) (5*angle n*roof K n)

structure Funded (H : Petition X p S q n) (K : ℕ) (Y : Layer X) (c : ℝ)
    (u : Dir d) : Prop where
  strips (g) : Y.V c (strip X n u (H.gen g)) (margin n)
  basics (g) : g ∈ H.basic → Paid Y c K n u (H.gen g) (tiny n / 2)
  letters (l) : l ∈ S → Paid Y c K n u (H.letter l) (N n)
  pierced (l) : l ∈ S → Pierced Y c K n u (H.letter l)

structure Granted (F : Platform X p η n) (J K : ℕ) (r τ : ℝ)
    (H : Petition X p S q n) (Y : Layer X) (c : ℝ) : Prop extends Position F Y c where
  survival : ∃ s, ∀ k : ℕ, ¬Y.High c (F.den J ^ k * F.input s)
  test (j) : Y.V c
    (X.part mainPage (target F.w F.frame J q r (p.dst j).toFoot) (H.test j)) (beta n/τ)
  funded (i : F.w.Face) : Funded H K Y c (F.frame.dir i)

structure Contract (F : Platform X p η n) (S : Finset P.Letter)
    (J K q : ℕ) (r τ : ℝ) : Prop where
  start : Position F X.start 2
  procure (H : Petition X p S q n) : ∃ Y c, Granted F J K r τ H Y c

open Adjunction in
def Available (p : Test P) (S : Finset P.Letter)
    (J K q : ℕ) (w : Window d) (r τ η : ℝ) (n : ℕ) : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∀ (Op : Type v) [Ring Op] [Algebra ℚ Op] [Nontrivial Op]
    (D : Market Op d), D.a = a → ∀ Z, Listable Z →
    ∃ (M : Arena Op) (X : Space M D) (F : Platform X p η n),
      w ≤ F.w ∧ Contract F S J K q r τ ∧ Nonempty (Kit Z F.t)

/-- Goal for geometric part. -/
def Supply (p : Test P) (S : Finset P.Letter) (J K q : ℕ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ (w) (τ η : ℝ), 0 < τ → τ ≤ 1 → 0 < η → η ≤ 1 →
    ∀ᶠ n in atTop, Available.{v} p S J K q w r τ η n

end

variable {P : Shifts d} {p : Test P}
  {S : Finset P.Letter} {E : Finset P.EqIdx}
  {B J K q n : ℕ} {r τ η : ℝ} {F : Platform X p η n}
  {u : Window d}

/-!
# Getting a cleared mesh inside a platform

Jointly clear a commuting family of Laurent polynomials by
homogeneous polynomials in transfer variables, evaluate in
contact space using adjunction. We also get a procurement
contract (input `Available` coming from geometry).
-/

namespace Factory

open Adjunction AddMonoidAlgebra

variable {I : Type*}

/-- A pack of signals passed in for clearing. -/
structure Cargo (R : Type v) [Ring R] (d : Type) (I : Type*) where
  pol : I → Laurent d R
  k : I → ℕ
  pos (i) : 0 < k i
  supp (i) : (pol i).SupportLE (k i)
  comm (i j) : Commute (pol i) (pol j)

variable (R d) in
def raw : MonoTrail R (d → ℤ) (Ink R (Option d)) where
  ok := Fits
  zero := fits_zero _
  add := Fits.add
  val k a := lsingle (up k a)
  one := by simp [one_def]
  mul h g := by simp [up_add h g, single_mul_single]

namespace Cargo

variable (C : Cargo R d I)

def op (i : I) := (raw d R).eval (C.k i) (C.pol i)

lemma has (i) : (raw d R).trail.has (C.k i) (C.pol i) (C.op i) := ⟨C.supp i,rfl⟩

lemma degree (i) : ∀ m ∈ (C.op i).coeff.support,
    Finsupp.degree m = Fintype.card d * (2*C.k i) := by
  intro m hm
  by_contra h
  refine Finsupp.mem_support_iff.mp hm ?_
  rw [op, MonoTrail.eval_apply]
  simp only [coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero (fun a ha => ?_)
  have ne : up (C.k i) a ≠ m := fun e => h (e ▸ degree_up (C.supp i a ha))
  simp [raw,ne]

variable [Nonempty d]

lemma positive (i) : ct (C.op i) = 0 := by
  by_contra h
  have := C.degree i 0 (Finsupp.mem_support_iff.mpr h)
  simp [Fintype.card_ne_zero, (C.pos i).ne'] at this

theorem listable : Listable (Set.range C.op) where
  positive := by rintro _ ⟨i,rfl⟩; exact C.positive i
  coherent := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    exact (raw d R).trail.commute (C.has _) (C.has _) (C.comm _ _)

end Cargo

/-- Cleared cargo in X. -/
structure Delivered (F : Platform X p η n) (C : Cargo R d I) where
  T : Trail (Laurent d R) X.A
  z (k a) : Fits k a → T.has k (.z a) (tv F.t k a)
  value : I → X.A
  has (i) : T.has (C.k i) (C.pol i) (value i)
  aug (i) : X.aug (value i) = 0
  base (i) : X.start.V 0 (value i) (-(dim d * (2 * C.k i * (2 * (η/N n)))))

lemma t_base (hst : Position F X.start 2) (j) :
    X.start.V 0 (F.t j) (-(2*(η/N n))) := by
  have hb := F.t_frame j F.w.radial
  simp at hb
  refine (hst.t_v j).compare_pos (F.t_aug j) (in_singleton.mpr hb)
    (fun z hz => ?_)
  have hh := ((region_singleton ..).mp hz).2
  simp at hh ⊢
  linarith

variable [Nonempty d]

lemma deliver (C : Cargo R d I) (K : Kit (Set.range C.op) F.t)
    (hst : Position F X.start 2) :
    Nonempty (Delivered F C) := by
  let U := (raw d R).trail.restr K.B.val Subtype.val_injective
  let f (i) : K.B := ⟨_,K.got _ ⟨i,rfl⟩⟩
  refine ⟨⟨U.push K.send, ?_, fun i => K.send (f i),
    fun i => ⟨f i,C.has i,rfl⟩, fun i => K.positive _ (C.positive i), ?_⟩⟩
  · intro k a ha
    exact ⟨⟨_,K.mon (up k a)⟩,
      (raw d R).has_single (k := k) (x := a) ha 1,K.variable_rule _⟩
  · intro i
    refine (K.homogeneous (t_base hst) (f i) (C.positive i) (C.degree i)).mono ?_
    unfold dim
    push_cast
    exact le_of_eq (by ring)

end Factory

/-- Data now available. -/
structure Bench (F : Platform X p η n) (m : Mesh P S E B K η n n Set.univ R)
    (J q : ℕ) (r τ : ℝ) where
  b : Bounds p S E B J q
  g : Gauge d J K q τ η n
  contract : Contract F S J K q r τ
  T : Trail (Laurent d R) X.A
  z (k a) : Fits k a → T.has k (.z a) (tv F.t k a)
  gen : m.G → X.A
  op : P.Letter → X.A
  gen_has (i) : T.has (token n) (m.eval (.X i)) (gen i)
  op_has (l) : l ∈ S → T.has (big J n) (m.val (MvPolynomial.X l)) (op l)
  gen_aug (i) : X.aug (gen i) = 0
  op_aug (l) : l ∈ S → X.aug (op l) = 0
  gen_base (i) : X.start.V 0 (gen i) (-fee n)
  op_base (l) : l ∈ S → X.start.V 0 (op l) (-(τ/4))

theorem bench [Nonempty d] [Nontrivial R]
    (m : Mesh P S E B K η n n Set.univ R)
    (basis : Basis d) (ready : Ready d R)
    (hav : Available.{v} p S J K q u r τ η n)
    (b : Bounds p S E B J q) (g : Gauge d J K q τ η n) :
    ∃ (M : Arena R) (D : Market R d) (X : Space M D) (F : Platform X p η n),
      u ≤ F.w ∧ Nonempty (Bench F m J q r τ) := by
  let pol := Sum.elim (fun i => m.eval (.X i)) (fun l : S => m.val (MvPolynomial.X l.val))
  let k := Sum.elim (fun _ : m.G => token n) (fun _ : S => big J n)
  let C : Factory.Cargo R d (m.G ⊕ S) := {
    pol := pol
    k := k
    pos := by
      rintro (i|l)
      · exact mul_pos (by decide : 0 < 2) g.np
      · exact mul_pos (by have := b.J_big; omega : 0 < J) (N_pos g.np)
    supp := by
      rintro (i|l) a ha j
      · exact (m.eval_supp i a ha j).trans (show n ≤ token n by unfold token; omega)
      · exact (m.val_supp l l.property a ha j).trans (Nat.mul_le_mul_right _
          (by have := b.J_big; omega : B ≤ J))
    comm := by
      rintro (i|l) (i'|l')
      · exact (Commute.all ..).map m.eval
      · exact m.commute i l' l'.property
      · exact (m.commute i' l l.property).symm
      · exact (Commute.all ..).map m.val
  }
  obtain ⟨a,ha,h⟩ := hav
  let D : Market R d := ⟨basis,a,ha,ready⟩
  obtain ⟨M,X,F,hu,hF,⟨kit⟩⟩ := h R D rfl _ C.listable
  obtain ⟨W⟩ := Factory.deliver C kit hF.start
  exact ⟨M,D,X,F,hu,⟨{
    b := b
    g := g
    contract := hF
    T := W.T
    z := W.z
    gen i := W.value (.inl i)
    op l := if h : l ∈ S then W.value (.inr ⟨l,h⟩) else 0
    gen_has i := W.has (.inl i)
    op_has l h := by rw [_root_.dite_eq_left h]; exact W.has (.inr ⟨l,h⟩)
    gen_aug i := W.aug _
    op_aug l h := by rw [_root_.dite_eq_left h]; exact W.aug _
    gen_base i := (W.base (.inl i)).mono (neg_le_neg g.low_fee)
    op_base l h := by rw [_root_.dite_eq_left h]; exact (W.base (.inr ⟨l,h⟩)).mono (neg_le_neg g.big_loss)
  }⟩⟩

end Edge
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum
