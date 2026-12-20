module
public import OAI.NumberTheory.BSD.C09.Quaternion.Basic
public import OAI.NumberTheory.BSD.C11.E.Harvest.Lex
public import OAI.NumberTheory.BSD.C11.B.Biform
public import OAI.NumberTheory.BSD.C11.B.QDegree
public import OAI.NumberTheory.BSD.C11.QReal

/-!
# Arithmetic budgets

Testing quaternions along a plane, including the effect of rescaling.
The bLaw itself is not required to behave well under rescaling; instead
we maintain homogeneous upper bounds for variance.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C11.E

open Walk HeckeWeil.AR
open Filter Topology
open scoped Matrix
open scoped Quaternion

variable {L M P : Type*} [RankLat L] [RankLat M] [RankLat P]
  {ι κ : Type}

abbrev HPlane (ι : Type) := Matrix ι (Fin 2) ℍ

def ray (m : HPlane ι) (x : Vec) : QCol ι := m * QCol.ofReal x

lemma ray_fromRows (m : HPlane ι) (n : HPlane κ) (x : Vec) :
    ray (Matrix.fromRows m n) x = Matrix.fromRows (ray m x) (ray n x) := by
  simp [ray]

lemma ray_smul (c : ℝ) (m : HPlane ι) (x : Vec) : ray m (c • x) = c • ray m x := by
  simp [ray]

lemma ray_smul_plane (c : ℝ) (m : HPlane ι) (x : Vec) : ray (c • m) x = ray m (c • x) := by
  simp [ray]

variable [Fintype ι] [Fintype κ]

structure HChart (ι : Type) [Fintype ι] (L : Type*) [RankLat L] where
  D : QDegree ι L
  e : Biform ι
  bLaw : QCol ι → L → L → Law

namespace HChart

def toll (A : HChart ι L) (x y : QCol ι) : ℝ :=
  A.e (QHerm.rankOne x) (QHerm.rankOne y)

lemma toll_smul (A : HChart ι L) (x y : QCol ι) (c : ℝ) :
    A.toll (c • x) (c • y) = c ^ 4 * A.toll x y := by
  simp only [toll, QHerm.rankOne_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

def cellLaw (A : HChart ι L) (g : Grading L) (x : QCol ι) (i : g.I) : Law :=
  A.bLaw x (g.lo i) (g.hi i)

/-- Assumptions in products. The lattice slice of interest here evaluates
in the v-system (with object the product). -/
structure Pair (A : HChart ι L) (R : Rect L M P) (B : HChart κ M)
    (V : HChart (ι ⊕ κ) P) : Prop where
  grid (x y) : R.Grid (A.D.probe x) (B.D.probe y) (V.D.probe (Matrix.fromRows x y))
  toll_add (x y z w) :
    V.toll (Matrix.fromRows x y) (Matrix.fromRows z w) = A.toll x z + B.toll y w
  diamond (x u v) :
    (V.D.probe x).Diamond u v → V.bLaw x (u ⊓ v) u = V.bLaw x v (u ⊔ v)
  cell (x y) {a b c d} (hab : a ≤ b) (hcd : c ≤ d)
      (ha : A.D.reg a) (hb : A.D.reg b) (hc : B.D.reg c) (hd : B.D.reg d) :
    V.bLaw (Matrix.fromRows x y) (R.corner a b c d) (R.box b d) =
      A.bLaw x a b * B.bLaw y c d

variable {A : HChart ι L} {R : Rect L M P} {B : HChart κ M} {V : HChart (ι ⊕ κ) P}

theorem Pair.lex (h : A.Pair R B V) (x y) {a b c d} (hab : a ≤ b) (hcd : c ≤ d)
    (ha : A.D.reg a) (hb : A.D.reg b) (hc : B.D.reg c) (hd : B.D.reg d) :
    V.bLaw (Matrix.fromRows x y) (R.corner a b c ⊤) (R.corner a b d ⊤) =
      A.bLaw x a b * B.bLaw y c d :=
  ((h.grid x y).lex_move hab hcd ha hb hc hd (h.diamond _)).trans
    (h.cell x y hab hcd ha hb hc hd)

theorem Pair.left (h : A.Pair R B V) (x y) {a b} (hab : a ≤ b)
    (ha : A.D.reg a) (hb : A.D.reg b) :
    V.bLaw (Matrix.fromRows x y) (R.left a) (R.left b) =
      A.bLaw x a b * B.bLaw y ⊥ ⊤ := by
  simpa using h.cell x y hab bot_le ha hb B.D.reg_bot B.D.reg_top

end HChart

structure SoundH (s : Furrow L) (A : HChart ι L) (m : HPlane ι) : Prop where
  lo (i) : A.D.reg (s.lo i)
  hi (i) : A.D.reg (s.hi i)
  e (x y) : s.e x y = A.toll (ray m x) (ray m y)
  sq (x i) : (A.cellLaw s.toGrading x i).Sq
  pays (x) : s.Pays (A.cellLaw s.toGrading (ray m x)) (gSide (quad x))
  var_le (c : ℝ) (k) :
    ∑ i, (A.cellLaw s.toGrading (ray m (c • unit k)) i).variance ≤ c^4 * s.h k

namespace SoundH

lemma quad_scale (t : Mat) (c : ℝ) (x : Vec) :
    t.quad (c • x) = c^2 * t.quad x := by
  rw [Herm.quad_eq, Herm.quad_eq, star_trivial, star_trivial, Matrix.mulVec_smul,
    smul_dotProduct, dotProduct_smul]
  simp only [smul_eq_mul, pow_two, mul_assoc]

variable {A : HChart ι L} {m : HPlane ι} {s : Furrow L}

theorem step (h : SoundH s A m) (δ c : ℝ) (r : Dir) :
    SoundH (s.step δ c r) A (c • m) where
  lo := h.lo
  hi := h.hi
  e x y := by
    change c^4 * s.e x y = _
    rw [h.e, ray_smul_plane, ray_smul_plane, ray_smul, ray_smul, HChart.toll_smul]
  sq := h.sq
  pays x := by
    rw [ray_smul_plane]
    exact (h.pays (c • x)).step (by
      intro z
      change quad x (c^2 • z.1) = z.1.quad (c • x)
      rw [map_smul, quad_scale]
      rfl)
  var_le d k := by
    rw [ray_smul_plane, smul_smul]
    exact (h.var_le (c*d) k).trans_eq (by change _ = _ * (c^4 * s.h k); ring)

theorem append (h : SoundH s A m)
    {R : Rect L M P} {B : HChart κ M} {V : HChart (ι ⊕ κ) P} {n : HPlane κ} {t : s.I → Furrow M}
    (k : ∀ i, SoundH (t i) B n)
    (pair : A.Pair R B V) :
    SoundH (s.append R t) V (Matrix.fromRows m n) := by
  have g := pair.grid 0 0
  have conv x y i j :
      V.cellLaw (s.append R t).toGrading (Matrix.fromRows x y) ⟨i,j⟩ =
      A.cellLaw s.toGrading x i * B.cellLaw (t i).toGrading y j :=
    pair.lex _ _ (s.le i) ((t i).le j) (h.lo i) (h.hi i) ((k i).lo j) ((k i).hi j)
  constructor
  · rintro ⟨i,j⟩
    exact g.reg_corner (h.lo i) (h.hi i) ((k i).lo j) B.D.reg_top
  · rintro ⟨i,j⟩
    exact g.reg_corner (h.lo i) (h.hi i) ((k i).hi j) B.D.reg_top
  · intro x y
    rw [ray_fromRows, ray_fromRows, pair.toll_add, ← h.e]
    exact s.e_append _ _ x y _ (fun i => (k i).e x y)
  · rintro x ⟨i,j⟩
    rw [← Matrix.fromRows_toRows x, conv]
    exact (h.sq _ i).mul ((k i).sq _ j)
  · intro x
    rw [ray_fromRows]
    exact (h.pays x).append (fun i => (k i).pays x) (conv _ _)
  · intro c p
    rw [ray_fromRows]
    exact (h.pays _).budget (fun i => (k i).pays _) (conv _ _)
      (h.var_le c p) (fun i => (k i).var_le c p)

end SoundH

/-- Single-slot properties for extracting a pick. -/
structure HChart.Basic (A : HChart ι L) : Prop where
  total : total L = 1
  top : A.D.d ⊤ = 0
  mass (x) {a b} : a ≤ b → A.D.reg a → A.D.reg b →
    (A.bLaw x a b).mass = len b - len a
  mean (x) {a b} : a ≤ b → A.D.reg a → A.D.reg b →
    (A.bLaw x a b).mean = (A.D.probe x).d b - (A.D.probe x).d a
  all_sq (x) : (A.bLaw x ⊥ ⊤).Sq
  zero : A.bLaw 0 ⊥ ⊤ = 1

variable {A : HChart ι L} {m : HPlane ι} {s : Furrow L}

lemma SoundH.centered (h : SoundH s A m) (b : A.Basic) (x : Vec) :
    s.pack.av (fun z => z.1.quad x) = 0 := by
  refine (h.pays x).av_eq.trans ?_
  simp_rw [HChart.cellLaw, b.mean _ (s.le _) (h.lo _) (h.hi _)]
  rw [s.tele, Degree.d_bot, sub_zero, QDegree.d_probe, b.top, QHerm.eval_zero]

namespace HChart

def read (A : HChart ι L) (m : HPlane ι) (a b : L) : Mat :=
  QHerm.re (((len b - len a)⁻¹ • (A.D.d b - A.D.d a)).cong mᴴ)

lemma read_quad (A : HChart ι L) (m : HPlane ι) (a b : L) (x : Vec) :
    (A.read m a b).quad x =
      (len b - len a)⁻¹ * ((A.D.probe (ray m x)).d b - (A.D.probe (ray m x)).d a) := by
  rw [read, QHerm.quad_re, QHerm.eval_cong, Matrix.conjTranspose_conjTranspose,
    QHerm.eval_smul, QHerm.eval_sub, QDegree.d_probe, QDegree.d_probe]
  rfl

end HChart

lemma SoundH.read (h : SoundH s A m) (b : A.Basic) (i : s.I) (hi : s.p i ≠ 0) :
    A.read m (s.lo i) (s.hi i) = (s.z i).1 := by
  apply mat_ext
  intro x
  rw [A.read_quad, ← b.mean _ (s.le i) (h.lo i) (h.hi i)]
  change (s.p i)⁻¹ * (A.cellLaw _ (ray m x) i).mean = _
  rw [(h.pays x).mean, inv_mul_cancel_left₀ hi]
  rfl

namespace HChart.Pair

variable {R : Rect L M P} {B : HChart κ M} {V : HChart (ι ⊕ κ) P}
  (h : A.Pair R B V)

include h

lemma reg_left {a : L} (ha : A.D.reg a) : V.D.reg (R.left a) :=
  (h.grid 0 0).reg_left ha

omit h [Fintype ι] in
lemma ray_zero (x : Vec) : ray (0 : HPlane ι) x = 0 := by simp [ray]

lemma toll_left (x y : Vec) :
    V.toll (ray (Matrix.fromRows m 0) x) (ray (Matrix.fromRows m 0) y) =
      A.toll (ray m x) (ray m y) := by
  rw [ray_fromRows, ray_fromRows, h.toll_add, ray_zero, ray_zero]
  simp [toll]

variable (k : B.Basic)
include k

lemma sq_left {a b : L} (hab : a ≤ b) (ha : A.D.reg a) (hb : A.D.reg b)
    (sq : ∀ x, (A.bLaw x a b).Sq) (x) :
    (V.bLaw x (R.left a) (R.left b)).Sq := by
  rw [← Matrix.fromRows_toRows x, h.left _ _ hab ha hb]
  exact (sq _).mul (k.all_sq _)

lemma ray_left {a b : L} (hab : a ≤ b) (ha : A.D.reg a) (hb : A.D.reg b) (x : Vec) :
    V.bLaw (ray (Matrix.fromRows m 0) x) (R.left a) (R.left b) = A.bLaw (ray m x) a b := by
  rw [ray_fromRows, h.left _ _ hab ha hb, ray_zero, k.zero, mul_one]

lemma read_left {a b : L} (ha : A.D.reg a) (hb : A.D.reg b) (n : HPlane κ) :
    V.read (Matrix.fromRows m n) (R.left a) (R.left b) = A.read m a b := by
  apply mat_ext
  intro x
  have g := h.grid (ray m x) (ray n x)
  have et : (B.D.probe (ray n x)).d ⊤ = 0 := by rw [QDegree.d_probe, k.top, QHerm.eval_zero]
  rw [read_quad, read_quad, ray_fromRows, g.d_left hb, g.d_left ha, et, R.len_left, R.len_left,
    show len (⊤ : M) = total M from rfl, k.total]
  simp

end HChart.Pair

lemma SoundH.eVar_le (h : SoundH s A m) (k) :
    ∑ i, (A.cellLaw s.toGrading (ray m (unit k)) i).eVar ≤ ENNReal.ofReal (s.h k) := by
  have v := h.var_le 1 k
  rw [one_smul, one_pow, one_mul] at v
  rw [show ∀ f : s.I → Law, (∀ i, (f i).Sq) →
    ∑ i, (f i).eVar = ENNReal.ofReal (∑ i, (f i).variance) from fun f hf => by
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => (f i).variance_nonneg)]
      simp_rw [Law.ofReal_variance (hf _)]]
  · exact ENNReal.ofReal_le_ofReal v
  · exact h.sq _

lemma Walk.Pack.cov_scale (Q : Pack) (x) (c : ℝ) :
    Q.cov (c • x) (c • x) = c^4 * Q.cov x x := by
  rw [cov, cov, ← Q.av_mul]
  exact congrArg Q.av (funext fun z => by rw [SoundH.quad_scale]; ring)

/-- Use a common graded-energy upper bound for a witness. -/
theorem SoundH.of_backed (b : A.Basic) {β : ℝ} (hb : 0 < β)
    (lo : ∀ i, A.D.reg (s.lo i))
    (hi : ∀ i, A.D.reg (s.hi i))
    (e : ∀ x y, s.e x y = A.toll (ray m x) (ray m y))
    (score : ∀ x i, (A.D.probe (ray m x)).d (s.hi i) -
      (A.D.probe (ray m x)).d (s.lo i) = s.p i * (s.z i).1.quad x)
    (sq : ∀ x i, (A.cellLaw s.toGrading x i).Sq)
    {capital : Fin 2 → ℝ}
    (backed : s.pack.Backed β capital)
    (cost : ∀ (c : ℝ) i,
      let x := ray m (c • unit i)
      A.toll x x + β * ∑ j, (A.cellLaw s.toGrading x j).second ≤ c ^ 4 * capital i) :
    SoundH s A m := by
  have pays x : s.Pays (A.cellLaw s.toGrading (ray m x)) (gSide (quad x)) :=
    ⟨fun i => b.mass _ (s.le i) (lo i) (hi i),
     fun i => (b.mean _ (s.le i) (lo i) (hi i)).trans (score x i), sq _⟩
  refine ⟨lo, hi, e, sq, pays, ?_⟩
  intro c i
  have bud := cost c i
  dsimp only at bud
  rw [(pays _).second] at bud
  rw [show s.h i = _ from backed i]

  rw [mul_sub, ← mul_div_assoc, mul_sub,
    show s.pack.e _ _ = _ from e _ _, ← HChart.toll_smul, ← ray_smul,
    ← Pack.cov_scale, Pack.cov_diag]
  rw [le_sub_iff_add_le, le_div_iff₀' hb, le_sub_iff_add_le']
  exact bud

end OAI.NumberTheory.BSD.C11.E
