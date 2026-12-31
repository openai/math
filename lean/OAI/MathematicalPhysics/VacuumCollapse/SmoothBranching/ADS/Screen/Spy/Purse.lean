module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Spy.Nook

/-!
# Local analytic function for kinematic payments

Here we view the kinematic density and gap as a function
of values, first derivatives, adjustments and angular position.
The inputs belong to ordinary finite-dimensional spaces over
the zoom field. We give price, holomorphy and lifting properties
before composition, allowing in particular to vary time, angles,
or parameters in estimates or in linearization.

This map `purse` agrees with the quantities in `Kin` for unit
angular positions. We extend to a small neighbourhood there too
to allow using ordinary derivatives.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Spy

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc hiding wide
open AxK Ext SS Kiosk
open scoped Matrix FastAdd

open Ext.EE.Spot Cal WAction

variable [Zoom]

/-! ### Face normal -/

def spoke (n : KV 3) : KV 4 := ktx 0 n

def normalD (n : KV 3) : KMat 4 4 :=
  (3:K)⁻¹ • (Matrix.vecMulVec (spoke n) (spoke n) + Matrix.vecMulVec dt dt - 1)

section

variable [AxK.Theory]

theorem face_sdir (T : K) (n : KS2) : sdir (Kin.face T n) = n.1 := by
  rw [sdir, face_srad]
  exact inv_smul_smul₀ (by norm_num : (3:K) ≠ 0) n.1

theorem face_dr (T : K) (n : KS2) : dr (Kin.face T n) = spoke n.1 :=
  congrArg spoke (face_sdir ..)

theorem spoke_unit (n : KS2) : spoke n.1 ⬝ᵥ spoke n.1 = 1 := by
  rw [← face_dr 0]
  exact dr_dot_self (by rw [face_srad]; norm_num)

theorem price_spoke (n : KS2) : Price 0 (spoke n.1) := by
  rw [← face_dr 0]; exact price_dr _

theorem price_ang (n : KS2) : Price 0 n.1 :=
  fun i => (price_spoke n).apply i.succ

theorem face_normalD [ZoomTheory] (T : K) (n : KS2) (i j : Fin 4) :
    dv Kin.conormal (Kin.face T n) i j = normalD n.1 i j := by
  simp only [normalD, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
    Matrix.vecMulVec_apply, Matrix.one_apply, smul_eq_mul, dt_eq, Pi.single_apply]
  cases j using Fin.cases with
  | zero =>
    change Cal.D i (fun _ => -0) _ = _ * (_ * 0 + _ - _)
    simp [D_const]
  | succ j =>
    have hs : nice srad (Kin.face T n) := nice_zoom.mpr
      ⟨0, hol_srad (by rw [face_srad]; zprice [])⟩
    have hp : 0 < srad (Kin.face T n) := by rw [face_srad]; norm_num
    change Cal.D i (fun x => -((srad x)⁻¹ * x j.succ)) _ = _
    have hm := (hs.inv hp.ne').mul (nice_proj j.succ)
    rw [D_neg hm, D_mul (hs.inv hp.ne') (nice_proj _), D_inv hs hp.ne',
      D_srad hp, face_dr, face_srad, D_proj]
    rw [show Kin.face T n j.succ = 3 * spoke n.1 j.succ from rfl]
    rw [ite_eq_right j.succ_ne_zero]
    ring

theorem schwarz_face (T : K) (n : KS2) : schwarz 1 (Kin.face T n) =
    keta 4 + (2/3:K) • KerrK.square dt + (2:K) • KerrK.square (spoke n.1) := by
  rw [schwarz, schwarzFar, face_srad, face_sdir]
  rw [show (2:K)*1*3⁻¹ = 2/3 by ring, show (2/3:K)/(1-2/3) = 2 by norm_num]
  rfl

theorem schwarz_spoke (T : K) (n : KS2) :
    schwarz 1 (Kin.face T n) *ᵥ spoke n.1 = (3:K) • spoke n.1 := by
  have he : keta 4 *ᵥ spoke n.1 = spoke n.1 := by
    funext i
    rw [keta, Matrix.mulVec_diagonal]
    cases i using Fin.cases with
    | zero => exact mul_zero _
    | succ i => simp
  rw [schwarz_face, Matrix.add_mulVec, Matrix.add_mulVec, he]
  simp only [Matrix.smul_mulVec, KerrK.square, Matrix.vecMulVec_mulVec, spoke_unit,
    dt_dotProduct, show spoke n.1 0 = 0 from rfl, MulOpposite.op_zero, MulOpposite.op_one,
    one_smul, zero_smul, smul_zero, add_zero]
  rw [show (3:K) = 1 + 2 by ring, add_smul, one_smul]

variable [AFTheory] [ToolsTheory]

theorem crisp_schwarz_face (T : K) (n : KS2) : Crisp (schwarz 1 (Kin.face T n)) :=
  Sound.pilot_crisp (schwarz_okay le_rfl) (Or.inl (face_srad ..).ge)

theorem inv_schwarz_spoke (T : K) (n : KS2) :
    (schwarz 1 (Kin.face T n))⁻¹ *ᵥ spoke n.1 = (3:K)⁻¹ • spoke n.1 := by
  apply (eq_inv_smul_iff₀ (by norm_num : (3:K) ≠ 0)).mpr
  rw [← Matrix.mulVec_smul, ← schwarz_spoke T, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (crisp_schwarz_face T n).det.ne_zero.isUnit, Matrix.one_mulVec]

end

def normSq (n : KV 3) (G : KMat 4 4) : K := (-spoke n) ⬝ᵥ G⁻¹ *ᵥ (-spoke n)

theorem normSq_face [AxK.Theory] (g : Inn) (T : K) (n : KS2) :
    Skin.lsq g Kin.conormal (Kin.face T n) = normSq n.1 (g (Kin.face T n)) := by
  rw [Skin.lsq, Skin.w, Kin.conormal, face_dr]
  rfl

structure Tender (n : KV 3) (G : KMat 4 4) : Prop where
  price : Price 0 n
  crisp : Crisp G
  pos : 0 < normSq n G
  unit : ExactPrice 0 (normSq n G)

theorem Tender.schwarz [AxK.Theory] [AFTheory] [ToolsTheory] (T : K) (n : KS2) :
    Tender n.1 (Screen.schwarz 1 (Kin.face T n)) := by
  have h : normSq n.1 (Screen.schwarz 1 (Kin.face T n)) = (3:K)⁻¹ := by
    rw [normSq, Matrix.mulVec_neg, inv_schwarz_spoke, neg_dotProduct_neg, dotProduct_smul,
      spoke_unit, smul_eq_mul, mul_one]
  exact ⟨price_ang n, crisp_schwarz_face T n, by rw [h]; norm_num, by rw [h]; zprice []⟩

theorem spoke_price {n} {p : ℝ} (h : Price p n) : Price p (spoke n) :=
  fun i => Fin.cases Price.zero (fun i => h.apply i) i

theorem Tender.near [ArcTheory] {n n' : KV 3} {G G' : KMat 4 4} (h : Tender n G)
    (hn : High 0 (n'-n)) (hg : High 0 (G'-G)) : Tender n' G' := by
  have hc := h.crisp.of_high hg
  have hp : Price 0 n' := by simpa using hn.price.add h.price
  have hs : High 0 (spoke n' - spoke n) := by
    obtain ⟨p, hp, hq⟩ := hn
    rw [show spoke n' - spoke n = spoke (n'-n) by
      funext i; cases i using Fin.cases with | zero => exact sub_self _ | succ => rfl]
    exact ⟨p, hp, spoke_price hq⟩
  have he : High 0 (normSq n' G' - normSq n G) := by
    unfold normSq
    rw [Matrix.mulVec_neg, Matrix.mulVec_neg, neg_dotProduct_neg, neg_dotProduct_neg]
    rw [← sub_add_sub_cancel _ (spoke n ⬝ᵥ G'⁻¹ *ᵥ spoke n'), ← sub_dotProduct, ← dotProduct_sub,
      ← sub_add_sub_cancel (G'⁻¹ *ᵥ spoke n') (G'⁻¹ *ᵥ spoke n),
      ← Matrix.mulVec_sub, ← Matrix.sub_mulVec]
    zprice [spoke_price hp, spoke_price h.price, hs, high_minv h.crisp hg,
      h.crisp.price_inv, hc.price_inv]
  exact ⟨hp, hc, pos_near h.pos h.unit.low he, by zprice [he, h.unit]⟩

/-! ### The map -/

abbrev Pt := K × K × K
abbrev Jet := KMat 4 4 × (Fin 4 → KMat 4 4)
abbrev Wallet := KV 3 × (Jet × Jet) × Pt × Pt

def jet (g : Inn) (x : KV 4) : Jet := (g x, dm g x)

namespace Wallet

def tang (n : KV 3) := 1 - Matrix.vecMulVec (spoke n) (spoke n)

def dframe (n : KV 3) (b : Pt) :=
  Matrix.vecMulVec (b.2.1 • dt + b.2.2 • axis (ktx 0 ((3:K) • n))) dt

def frame (n : KV 3) (a : Pt) := tang n + dframe n (a - (0, 1, 0))

def gap (n : KV 3) (P G : KMat 4 4) (a : Pt) :=
  tang n * G * tang n - (1+a.1) • ((frame n a)ᵀ * P * frame n a)

def dpin (n : KV 3) (P : KMat 4 4) (a b : Pt) :=
  b.1 • ((frame n a)ᵀ * P * frame n a) +
    (1 + a.1) • ((dframe n b)ᵀ * P * frame n a + (frame n a)ᵀ * P * dframe n b)

def tangent (n : KV 3) (G : KMat 4 4) :=
  let v := G⁻¹ *ᵥ (-spoke n)
  G⁻¹ - (normSq n G)⁻¹ • Matrix.vecMulVec v v

def second (n : KV 3) (g : Jet) :=
  Matrix.of (EE.nablaCov (EE.christ g.1⁻¹ g.2) (-spoke n) (normalD n))

def meanNum (n : KV 3) (g : Jet) :=
  EE.pair (tangent n g.1) (second n g)

def plastic (n : KV 3) (p g : Jet) :=
  let H := meanNum n p / rt (normSq n p.1)
  let μ := rt g.1.det
  let A := μ * rt (normSq n g.1)
  let P := tangent n g.1
  (2 * μ) • (P * second n g * P - meanNum n g • P) + (4/3 * H * A) • P

def field (n : KV 3) (p g : Jet) (a b : Pt) :=
  9 * EE.pair (plastic n p g) (dpin n p.1 a b)

end Wallet

/-- Kinematic gap and work density from
`(angle, (pilot jet, actual jet), adjustment, probe)`.
"Adjustment"/"probe" here means the three entries at the given angle. -/
def purse (u : Wallet) : KMat 4 4 × K :=
  (Wallet.gap u.1 u.2.1.1.1 u.2.1.2.1 u.2.2.1,
   Wallet.field u.1 u.2.1.1 u.2.1.2 u.2.2.1 u.2.2.2)

/-- Domain suitable for differentiation. -/
def vault : Set Wallet :=
  {u | Tender u.1 u.2.1.1.1 ∧ Tender u.1 u.2.1.2.1}

def live (n : KV 3) (G : KMat 4 4) : Prop := G.det ≠ 0 ∧ normSq n G ≠ 0

theorem Tender.live {n G} (h : Tender n G) : live n G :=
  ⟨h.crisp.det.ne_zero, h.pos.ne'⟩

/-- Larger domain for differentiation, requiring only nondegeneracy. -/
def openVault : Set Wallet :=
  {u | live u.1 u.2.1.1.1 ∧ live u.1 u.2.1.2.1}

theorem vault_subset : vault ⊆ openVault := fun _ hu => ⟨hu.1.live, hu.2.live⟩

theorem vault_near [ArcTheory] {u v} (hu : u ∈ vault) (h : High 0 (v-u)) : v ∈ vault :=
  ⟨hu.1.near h.fst h.snd.fst.fst.fst, hu.2.near h.fst h.snd.fst.snd.fst⟩

theorem purse_face [AxK.Theory] [ZoomTheory]
    (p : Pilot) (g : Inn) (a b : Knob) (T : K) (n : KS2) :
    purse (n.1, (jet p.g (Kin.face 0 n), jet g (Kin.face T n)), a.point n, b.point n) =
      (Kin.gap p g a T n, Kin.field p g a b T n) := by
  have e (T : K) : dv Kin.conormal (Kin.face T n) = normalD n.1 :=
    funext fun _ => funext fun _ => face_normalD ..
  simp only [Kin.field, Kin.plastic, Skin.mean, Skin.mom, Skin.area,
    Skin.unitLen, Skin.meanNum, Skin.tangent, normSq_face, Skin.w, Skin.second, nablaCov,
    e]
  simp only [Kin.conormal, face_dr]
  rfl

/-! ### Analytic bounds -/

namespace Wallet

structure Ok (u : Wallet) (w : ℝ) : Prop where
  mem : u ∈ vault
  nonneg : 0 ≤ w
  pair : Price (-w) u.2.1
  knob : Price 0 u.2.2

/-- Scalar constituents at cost `n`. -/
structure Coin (n : ℕ) (f : Wallet → K) : Prop where
  lift : LiftsOn f openVault
  smooth {u} : u ∈ openVault → HolAt f u
  hol : Hol f vault
  price {u w} : Ok u w → Price (-n*w) (f u)

namespace Coin

variable {m n : ℕ} {f g : Wallet → K}

theorem basic (hl : LiftsOn f openVault) (hh : Hol f Set.univ)
    (hp : ∀ {u w}, Ok u w → Price (-n*w) (f u)) : Coin n f :=
  ⟨hl, fun _ => hh.atZ_of_univ, hh.mono (Set.subset_univ _), hp⟩

theorem const {c : K} (hc : Price 0 c) : Coin 0 (fun _ => c) :=
  basic (.const _) (.const _) (fun _ => by simpa using hc)

theorem raise (hf : Coin m f) (hm : m ≤ n) : Coin n f :=
  ⟨hf.lift, hf.smooth, hf.hol, fun h => (hf.price h).mono <|
    mul_le_mul_of_nonneg_right (neg_le_neg (by exact_mod_cast hm)) h.nonneg⟩

theorem neg (hf : Coin n f) : Coin n (fun u => -f u) :=
  ⟨hf.lift.neg, fun hu => (hf.smooth hu).neg, hf.hol.neg, fun h => (hf.price h).neg⟩

theorem add (hf : Coin n f) (hg : Coin n g) : Coin n (fun u => f u + g u) :=
  ⟨hf.lift.add hg.lift, fun hu => (hf.smooth hu).add (hg.smooth hu),
    hf.hol.add hg.hol, fun h => (hf.price h).add (hg.price h)⟩

theorem sub (hf : Coin n f) (hg : Coin n g) : Coin n (fun u => f u - g u) :=
  ⟨hf.lift.sub hg.lift, fun hu => (hf.smooth hu).sub (hg.smooth hu),
    hf.hol.sub hg.hol, fun h => (hf.price h).sub (hg.price h)⟩

theorem mul (hf : Coin m f) (hg : Coin n g) : Coin (m+n) (fun u => f u * g u) :=
  ⟨hf.lift.mul hg.lift, fun hu => (hf.smooth hu).mul (hg.smooth hu), hf.hol.mul hg.hol,
    fun h =>
    ((hf.price h).mul (hg.price h)).mono (by push_cast; linarith)⟩

theorem sum {ι : Type} [Fintype ι] {f : Wallet → ι → K}
    (hf : ∀ i, Coin n (fun u => f u i)) :
    Coin n (fun u => ∑ i, f u i) :=
  ⟨LiftsOn.sum (fun i _ => (hf i).lift), fun hu => HolAt.sum (fun i _ => (hf i).smooth hu),
    Hol.sum (fun i _ => (hf i).hol),
    fun h => Price.sum (fun i _ => (hf i).price h)⟩

theorem prod {ι : Type} [Fintype ι] {f : Wallet → ι → K}
    (hf : ∀ i, Coin 0 (fun u => f u i)) : Coin 0 (fun u => ∏ i, f u i) := by
  classical
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact const Price.one
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i).mul ih

structure UnitPrice (f : Wallet → K) : Prop where
  ne {u} : u ∈ openVault → f u ≠ 0
  exact {u} : u ∈ vault → ExactPrice 0 (f u)

theorem inv [ArcTheory] (hf : Coin 0 f) (he : UnitPrice f) :
    Coin 0 (fun u => (f u)⁻¹) :=
  ⟨hf.lift.inv (fun _ hu => he.ne hu), fun hu => (hf.smooth hu).inv (he.ne hu),
    fun _ ha hm => (hf.hol ha hm).inv (fun _ ht => (he.exact (hm ht)).price)
      (he.exact (hm zero_mem_delta)).low,
    fun h => by simpa using (he.exact h.mem).inv.price⟩

theorem sqrt [ArcTheory] [ElemTheory] (hf : Coin 0 f) (he : UnitPrice f) :
    Coin 0 (fun u => K.sqrt (f u)) := by
  refine ⟨hf.lift.sqrt, fun hu => ?_, fun _ ha hm => ?_,
    fun h => by simpa using (he.exact h.mem).price.sqrt⟩
  · obtain ⟨p, h⟩ := exists_low (he.ne hu)
    exact HolAt.comp ⟨p, hol_sqrt h⟩ (hf.smooth hu)
  · have h0 := he.exact (hm zero_mem_delta)
    exact (hf.hol ha hm).sqrt h0.low (fun _ ht => (he.exact (hm ht)).price.sub h0.price)

theorem root [ArcTheory] [ElemTheory] (hf : Coin 0 f) (he : UnitPrice f) :
    Coin 0 (fun u => rt (f u)) := by
  have h (a : K) : rt a = a.sqrt + (-a).sqrt := by
    change K.sqrt |a| = _
    rcases le_total 0 a with h|h
    · rw [abs_of_nonneg h, K.sqrt_nonpos (neg_nonpos.mpr h), add_zero]
    · rw [abs_of_nonpos h, K.sqrt_nonpos h, zero_add]
  simp only [h]
  exact (hf.sqrt he).add (hf.neg.sqrt
    ⟨fun hu => neg_ne_zero.mpr (he.ne hu), fun hu => (he.exact hu).neg⟩)

theorem unit_root (he : UnitPrice f) : UnitPrice (fun u => rt (f u)) :=
  ⟨fun hu => (K.sqrt_pos.mpr (abs_pos.mpr (he.ne hu))).ne',
    fun hu => by simpa using! (he.exact hu).abs.sqrt (abs_nonneg _)⟩

def Mat (n : ℕ) (M : Wallet → KMat 4 4) :=
  ∀ i j, Coin n (fun u => M u i j)

def Vec (n : ℕ) (v : Wallet → KV 4) :=
  ∀ i, Coin n (fun u => v u i)

variable {M N : Wallet → KMat 4 4} {v w : Wallet → KV 4}

theorem Mat.sub (h : Mat n M) (h' : Mat n N) : Mat n (fun u => M u - N u) :=
  fun i j => (h i j).sub (h' i j)

theorem Mat.add (h : Mat n M) (h' : Mat n N) : Mat n (fun u => M u + N u) :=
  fun i j => (h i j).add (h' i j)

theorem Mat.mul (h : Mat m M) (h' : Mat n N) : Mat (m+n) (fun u => M u * N u) :=
  fun i j => sum (fun l => (h i l).mul (h' l j))

theorem Mat.tr (h : Mat n M) : Mat n (fun u => (M u)ᵀ) := fun i j => h j i

theorem smul (hf : Coin m f) (h : Mat n M) : Mat (m+n) (fun u => f u • M u) :=
  fun i j => hf.mul (h i j)

theorem Mat.pair (h : Mat m M) (h' : Mat n N) : Coin (m+n) (fun u => EE.pair (M u) (N u)) :=
  sum fun i => sum fun j => (h i j).mul (h' i j)

theorem Mat.one : Mat 0 (fun _ => 1) := fun i j => const (Price.one.entry i j)

theorem Mat.mv (h : Mat m M) (hv : Vec n v) : Vec (m+n) (fun u => M u *ᵥ v u) :=
  fun i => sum (fun j => (h i j).mul (hv j))

theorem Vec.outer (hv : Vec m v) (hw : Vec n w) :
    Mat (m+n) (fun u => Matrix.vecMulVec (v u) (w u)) :=
  fun i j => (hv i).mul (hw j)

theorem Mat.det (h : Mat 0 M) : Coin 0 (fun u => (M u).det) := by
  simp only [Matrix.det_apply']
  exact sum fun _ => (const (Price.intCast _)).mul (prod fun _ => h _ _)

theorem Mat.inv [ArcTheory] (h : Mat 0 M) (he : UnitPrice (fun u => (M u).det)) :
    Mat 0 (fun u => (M u)⁻¹) := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  refine (h.det.inv he).smul (n := 0) (fun i j => ?_)
  simp only [Matrix.adjugate_apply]
  refine Mat.det (fun k l => ?_)
  simp only [Matrix.updateRow_apply]
  by_cases hk : k = j
  · simp only [hk, ite_true]
    exact const ((price_basis i).apply l)
  simp only [hk, ite_false]
  exact h k l

/-! Inputs -/

theorem spoke_vec : Vec 0 (fun u => spoke u.1) := by
  intro i
  cases i using Fin.cases with
  | zero => exact const Price.zero
  | succ i =>
    refine basic (LiftsOn.id.fst.apply i) (fun _ ha _ => ha.fst.apply i) (fun h => ?_)
    simpa using! h.mem.1.price.apply i

structure GoodJet (g : Wallet → Jet) : Prop where
  mat : Mat 0 (fun u => (g u).1)
  dm : ∀ i, Mat 1 (fun u => (g u).2 i)
  tender {u} : u ∈ vault → Tender u.1 (g u).1
  ok {u} : u ∈ openVault → live u.1 (g u).1

structure GoodPt (a : Wallet → Pt) : Prop where
  funPart : Coin 0 (fun u => (a u).1)
  lapse : Coin 0 (fun u => (a u).2.1)
  spin : Coin 0 (fun u => (a u).2.2)

theorem goodJet {G : Wallet → Jet} (hl : LiftsOn G openVault) (hh : Hol G Set.univ)
    (ho : ∀ {u}, u ∈ openVault → live u.1 (G u).1)
    (he : ∀ {u}, u ∈ vault → Tender u.1 (G u).1)
    (hp : ∀ {u w}, Ok u w → Price (-w) (G u)) :
    GoodJet G where
  tender := he
  ok := ho
  mat i j := basic (hl.fst.entry i j) (fun _ ha hm => (hh ha hm).fst.entry i j)
    (fun h => by simpa using (he h.mem).crisp.price.entry i j)
  dm k i j := basic ((hl.snd.apply k).entry i j)
    (fun _ ha hm => ((hh ha hm).snd.apply k).entry i j)
    (fun h => by simpa using ((hp h).snd.apply k).entry i j)

theorem goodPt {a : Wallet → Pt} (hl : LiftsOn a openVault) (hh : Hol a Set.univ)
    (hp : ∀ {u w}, Ok u w → Price 0 (a u)) : GoodPt a where
  funPart := basic hl.fst hh.fst (fun h => by simpa using (hp h).fst)
  lapse := basic hl.snd.fst hh.snd.fst (fun h => by simpa using (hp h).snd.fst)
  spin := basic hl.snd.snd hh.snd.snd (fun h => by simpa using (hp h).snd.snd)

theorem tang_mat : Mat 0 (fun u => tang u.1) := Mat.one.sub (spoke_vec.outer spoke_vec)

variable [AxK.Theory]

theorem dt_vec : Vec 0 (fun _ => dt) := fun i => const (price_dt.apply i)

theorem normal_mat : Mat 0 (fun u => normalD u.1) :=
  (const (by zprice [])).smul
    (((spoke_vec.outer spoke_vec).add (dt_vec.outer dt_vec)).sub Mat.one)

variable {a b : Wallet → Pt} {P G : Wallet → Jet}

omit [AxK.Theory] in
theorem axis_vec : Vec 0 (fun u => axis (ktx 0 ((3:K) • u.1))) := by
  intro i
  fin_cases i
  · exact const Price.zero
  · exact ((const (Price.ofNat 3)).mul (spoke_vec 2)).neg
  · exact (const (Price.ofNat 3)).mul (spoke_vec 1)
  · exact const Price.zero

theorem GoodPt.dframe (h : GoodPt a) : Mat 0 (fun u => Wallet.dframe u.1 (a u)) :=
  Vec.outer (m := 0) (fun i => (h.lapse.mul (dt_vec i)).add (h.spin.mul (axis_vec i))) dt_vec

theorem GoodPt.frame (h : GoodPt a) : Mat 0 (fun u => Wallet.frame u.1 (a u)) :=
  let h' : GoodPt (fun u => a u - (0, 1, 0)) :=
    ⟨h.funPart.sub (const Price.zero), h.lapse.sub (const Price.one), h.spin.sub (const Price.zero)⟩
  tang_mat.add h'.dframe

theorem dpin_mat (h : GoodJet P) (ha : GoodPt a) (hb : GoodPt b) :
    Mat 0 (fun u => dpin u.1 (P u).1 (a u) (b u)) :=
  let t := ha.frame.tr.mul h.mat
  (hb.funPart.smul (t.mul ha.frame)).add (((const Price.one).add ha.funPart).smul <|
    ((hb.dframe.tr.mul h.mat).mul ha.frame).add (t.mul hb.dframe))

theorem gap_mat (h : GoodJet P) (hg : GoodJet G) (ha : GoodPt a) :
    Mat 0 (fun u => gap u.1 (P u).1 (G u).1 (a u)) :=
  ((tang_mat.mul hg.mat).mul tang_mat).sub <|
    ((const Price.one).add ha.funPart).smul ((ha.frame.tr.mul h.mat).mul ha.frame)

namespace GoodJet

section
omit [AxK.Theory]

theorem unit_det (h : GoodJet G) : UnitPrice (fun u => (G u).1.det) :=
  ⟨fun hu => (h.ok hu).1, fun hu => (h.tender hu).crisp.det⟩

theorem unit_norm (h : GoodJet G) : UnitPrice (fun u => normSq u.1 (G u).1) :=
  ⟨fun hu => (h.ok hu).2, fun hu => (h.tender hu).unit⟩

variable [ArcTheory]

theorem inv (h : GoodJet G) : Mat 0 (fun u => (G u).1⁻¹) :=
  h.mat.inv h.unit_det

theorem norm (h : GoodJet G) : Coin 0 (fun u => normSq u.1 (G u).1) :=
  sum fun i => (spoke_vec i).neg.mul (h.inv.mv (n := 0) (fun i => (spoke_vec i).neg) i)

theorem tangent_ok (h : GoodJet G) : Mat 0 (fun u => tangent u.1 (G u).1) :=
  let v : Vec 0 (fun u => (G u).1⁻¹ *ᵥ (-spoke u.1)) :=
    h.inv.mv (n := 0) (fun i => (spoke_vec i).neg)
  h.inv.sub ((h.norm.inv h.unit_norm).smul (v.outer v))

theorem connection (h : GoodJet G) (i j k : Fin 4) :
    Coin 1 (fun u => EE.christ (G u).1⁻¹ (G u).2 i j k) :=
  let hh : Price 0 (EE.half : K) := by rw [EE.half, map_inv₀, map_ofNat]; zprice []
  (const hh).mul (sum fun l =>
    (h.inv i l).mul (((h.dm j k l).add (h.dm k j l)).sub (h.dm l j k)))

end

variable [ArcTheory]

theorem second_ok (h : GoodJet G) : Mat 1 (fun u => second u.1 (G u)) :=
  fun i j => ((normal_mat i j).raise (by decide)).sub
    (sum fun k => (h.connection k i j).mul (spoke_vec k).neg)

theorem mean_ok (h : GoodJet G) : Coin 1 (fun u => meanNum u.1 (G u)) :=
  h.tangent_ok.pair h.second_ok

variable [ElemTheory]

theorem plastic_ok (hp : GoodJet P) (h : GoodJet G) :
    Mat 1 (fun u => plastic u.1 (P u) (G u)) := by
  have μ := h.mat.det.root h.unit_det
  have A := μ.mul (h.norm.root h.unit_norm)
  have H := hp.mean_ok.mul
    ((hp.norm.root hp.unit_norm).inv (unit_root hp.unit_norm))
  have c := ((const (show Price 0 (4 * 3⁻¹:K) by zprice [])).mul H).mul A
  have t := h.tangent_ok
  unfold plastic
  simp only [div_eq_mul_inv]
  exact (((const (Price.ofNat 2)).mul μ).smul
    (((t.mul h.second_ok).mul t).sub (h.mean_ok.smul t))).add (c.smul t)

end GoodJet

variable [ArcTheory] [ElemTheory]

theorem field_ok (hp : GoodJet P) (hg : GoodJet G) (ha : GoodPt a) (hb : GoodPt b) :
    Coin 1 (fun u => field u.1 (P u) (G u) (a u) (b u)) :=
  (const (Price.ofNat 9)).mul ((hp.plastic_ok hg).pair (dpin_mat hp ha hb))

theorem purse_ok :
    Mat 0 (fun u => (purse u).1) ∧ Coin 1 (fun u => (purse u).2) :=
  let hp : GoodJet (fun u => u.2.1.1) :=
    goodJet LiftsOn.id.snd.fst.fst Hol.id.snd.fst.fst (fun h => h.1) (fun h => h.1)
      (fun h => h.pair.fst)
  let hg : GoodJet (fun u => u.2.1.2) :=
    goodJet LiftsOn.id.snd.fst.snd Hol.id.snd.fst.snd (fun h => h.2) (fun h => h.2)
      (fun h => h.pair.snd)
  let ha := goodPt LiftsOn.id.snd.snd.fst Hol.id.snd.snd.fst (fun h => h.knob.fst)
  let hb := goodPt LiftsOn.id.snd.snd.snd Hol.id.snd.snd.snd (fun h => h.knob.snd)
  ⟨gap_mat hp hg ha, field_ok hp hg ha hb⟩

end Coin

end Wallet

section
variable [ArcTheory] [ElemTheory] [AxK.Theory]

theorem purse_lifts_open : LiftsOn purse openVault :=
  .pair (.matrix fun i j => (Wallet.Coin.purse_ok.1 i j).lift) Wallet.Coin.purse_ok.2.lift

theorem purse_at_open {u} (hu : u ∈ openVault) : HolAt purse u :=
  .pair (show HolAt (fun v => (purse v).1) u from holAt_pi_iff.mpr fun i =>
    holAt_pi_iff.mpr fun j => (Wallet.Coin.purse_ok.1 i j).smooth hu) (Wallet.Coin.purse_ok.2.smooth hu)

theorem purse_lifts : LiftsOn purse vault := purse_lifts_open.mono vault_subset

theorem purse_hol : Hol purse vault :=
  fun _ ha hm => ⟨fun i j => (Wallet.Coin.purse_ok.1 i j).hol ha hm,
    Wallet.Coin.purse_ok.2.hol ha hm⟩

theorem purse_price {u : Wallet} {w : ℝ} (hu : u ∈ vault) (hw : 0 ≤ w)
    (hd : Price (-w) u.2.1) (hk : Price 0 u.2.2) :
    Price (-w) (purse u) :=
  let h : Wallet.Ok u w := ⟨hu, hw, hd, hk⟩
  ⟨fun i j => ((Wallet.Coin.purse_ok.1 i j).price h).mono (by simpa),
    by simpa using Wallet.Coin.purse_ok.2.price h⟩

theorem purse_at {u} (hu : u ∈ vault) : HolAt purse u :=
  ⟨0, purse_hol.mono (fun _ => vault_near hu)⟩

end

/-! ### Linearization in metric and adjustment -/

def put (p : Pilot) (g : Inn) (a c : Knob) (T : K) (n : KS2) : Wallet :=
  (n.1, (jet p.g (Kin.face 0 n), jet g (Kin.face T n)), a.point n, c.point n)

def dput (h : Inn) (b : Knob) (T : K) (n : KS2) : Wallet :=
  (0, (0, jet h (Kin.face T n)), b.point n, 0)

lemma jet_line [ZoomTheory] {g h : Inn} {x} (hg : niceM g x) (hh : niceM h x) (t : K) :
    jet g x + t • jet h x = jet (g + t • h) x :=
  Prod.ext rfl <| by
    erw [jet, jet, jet, dm_add hg (hh.smul (nice_const t)), dm_const_smul t hh]
    rfl

lemma put_line [ZoomTheory] (p : Pilot) {g h : Inn} (a b c : Knob) (T : K) (n : KS2)
    (hg : niceM g (Kin.face T n)) (hh : niceM h (Kin.face T n)) (t : K) :
    put p g a c T n + t • dput h b T n = put p (g + t • h) (a + t • b) c T n := by
  simp only [put, dput, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, jet_line hg hh]
  rfl

lemma frame_line (a b : Knob) (t : K) (n : KS2) :
    Kin.frame (a+t • b) n = Kin.frame a n + t • Kin.dframe b n := by
  ext i j
  simp only [Kin.frame, Kin.dframe, Matrix.add_apply, Matrix.vecMulVec_apply, Prod.snd_sub,
    Prod.fst_sub, Prod.snd_add, Prod.fst_add, Prod.smul_fst, Prod.smul_snd,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply]
  ring

lemma at_line {E : Type} [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Cart E] (x y : E) :
    HolAt (fun t : K => x + t • y) 0 :=
  .add (.const _) (.smul .id (.const _))

lemma dif_line {E : Type} [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Cart E] (x y : E) :
    difZ (fun t : K => x + t • y) 0 1 = y :=
  Eq.trans (difZ_congr_line (by simp)) (difZ_id x y)

variable [ArcTheory]

lemma dif_gap (p : Pilot) (g h : Inn) (a b : Knob) (T : K) (n : KS2) :
    difZ (fun t : K => Kin.gap p (g+t • h) (a+t • b) T n) 0 1 =
      Kin.cut n (h (Kin.face T n)) - Kin.dpin p a b n := by
  have he (t : K) : Kin.cut n ((g+t • h) (Kin.face T n)) =
      Kin.cut n (g (Kin.face T n)) + t • Kin.cut n (h (Kin.face T n)) := by
    simp only [Kin.cut, Pi.add_apply, Pi.smul_apply, mul_add, add_mul, mul_smul_comm,
      smul_mul_assoc]
  simp only [Kin.gap, he]
  simp only [Kin.pin, frame_line, Prod.fst_add, Prod.smul_fst, Pi.add_apply,
    Pi.smul_apply, Matrix.transpose_add, Matrix.transpose_smul, ← add_assoc]
  have A := at_line (Kin.frame a n) (Kin.dframe b n)
  have B := at_line (Kin.frame a n)ᵀ (Kin.dframe b n)ᵀ
  have C := B.mul (.const (p.g (Kin.face 0 n)))
  have D := at_line (1+a.1 n) (b.1 n)
  rw [(at_line ..).difZ_sub (D.smul (C.mul A)), D.difZ_smul (C.mul A), C.difZ_mul A,
    B.difZ_mul (.const _)]
  simp only [dif_line, zero_smul, add_zero, difZ_const, mul_zero]
  rfl

theorem purse_linear [ZoomTheory] [AxK.Theory] [ElemTheory]
    (p : Pilot) (g h : Inn) (a b c : Knob) (T : K) (n : KS2)
    (hg : niceM g (Kin.face T n)) (hh : niceM h (Kin.face T n))
    (hu : put p g a c T n ∈ openVault) :
    difZ purse (put p g a c T n) (dput h b T n) =
      (Kin.cut n (h (Kin.face T n)) - Kin.dpin p a b n,
       Kin.dfield p g h a b c T n) := by
  have he (t : K) : purse (put p g a c T n + t • dput h b T n) = _ :=
    (congrArg purse (put_line p a b c T n hg hh t)).trans (purse_face ..)
  apply Prod.ext
  · rw [← (purse_at_open hu).difZ_fst]
    exact (difZ_congr_line (by simp [he])).trans (dif_gap p g ..)
  rw [← (purse_at_open hu).difZ_snd]
  apply difZ_congr_line
  simp [he]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Spy
