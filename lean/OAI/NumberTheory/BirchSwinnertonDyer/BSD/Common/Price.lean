module
public import Mathlib.Analysis.Normed.Field.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineEval
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineDual

/-!
# Prices on a line bundle

A price consists of norms in all fibers over normed fields.
Operations are pointwise, for strict compatibility with base change and
pullback. No compatibility, regularity etc. required; for a package
built from more structured metrics see `Ribbon`.

Notation: `m : M.Price` yields `m x : (M.fiber x).Price`; write `m x v`
for the cost of a vector, `m.pay x s` for the cost of the value at x of a
section. `Matches` for an isometric isomorphism.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

namespace LineMod

variable {F : Type} [NormedField F]
variable {L M N P : LineMod F}

/-- A norm on a one-dimensional vector space. -/
structure Price (M : LineMod F) where
  val : M → ℝ
  homogeneity (a : F) (x : M) : val (a • x) = ‖a‖ * val x
  positive {x : M} : x ≠ 0 → 0 < val x

namespace Price

instance : CoeFun M.Price (fun _ => M → ℝ) := ⟨val⟩

variable (m : M.Price)

@[simp] lemma smul (a : F) (x : M) : m (a • x) = ‖a‖ * m x := m.homogeneity ..

@[simp] lemma zero : m 0 = 0 := by simpa using m.smul 0 0

@[simp] lemma neg (x : M) : m (-x) = m x := by simpa using m.smul (-1) x

lemma nonneg (x : M) : 0 ≤ m x := by
  by_cases h : x = 0
  · simp [h]
  · exact (m.positive h).le

@[simp] lemma eq_zero (x : M) : m x = 0 ↔ x = 0 :=
  ⟨fun h => by_contra fun hx => (m.positive hx).ne' h, by rintro rfl; exact m.zero⟩

lemma pos (x : M) : 0 < m x ↔ x ≠ 0 := by rw [lt_iff_le_and_ne, ne_comm]; simp [m.nonneg]

lemma via (e : M.Frame) (x : M) : m x = ‖e.coord x‖ * m e.val := by
  rw [← m.smul, e.coord_smul_val]

lemma frame_pos (e : M.Frame) : 0 < m e.val :=
  m.positive (by intro h; simpa [h] using e.coord_val)

lemma add_le (x y : M) : m (x+y) ≤ m x + m y := by
  let e : M.Frame := Classical.ofNonempty
  rw [m.via e, map_add, m.via e x, m.via e y, ← add_mul]
  exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (m.nonneg _)

lemma sum_le {ι : Type*} (s : Finset ι) (x : ι → M) : m (∑ i ∈ s, x i) ≤ ∑ i ∈ s, m (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s h ih =>
    rw [Finset.sum_insert h, Finset.sum_insert h]
    exact (m.add_le ..).trans (by gcongr)

def basedOn (e : M.Frame) (c : ℝ) (hc : 0 < c) : M.Price where
  val x := ‖e.coord x‖ * c
  homogeneity := by simp [mul_assoc]
  positive hx := mul_pos (norm_pos_iff.mpr (by simpa using hx)) hc

/-- Induce by prescribing the cost of (if not homogeneous: just one of) the frames. -/
def ofFrame (p : M.Frame → ℝ) (h : ∀ e, 0 < p e) : M.Price :=
  let e := Classical.ofNonempty
  basedOn e (p e) (h e)

lemma ofFrame_val {p : M.Frame → ℝ} {h : ∀ e, 0 < p e}
    (hp : ∀ (e : M.Frame) (a : Fˣ), p (a • e) = ‖(a : F)‖ * p e)
    (x : M.Frame) : ofFrame p h x.val = p x := by
  let e : M.Frame := Classical.ofNonempty
  change ‖(x.ratio e : F)‖ * p e = _
  simpa using (hp e (x.ratio e)).symm

def one : (1 : LineMod F).Price where
  val x := ‖(x : F)‖
  homogeneity := norm_mul
  positive := norm_pos_iff.mpr

@[simp] lemma one_unit : one (unit (S := F)) = 1 := norm_one

def mul (n : N.Price) : (M*N).Price :=
  let e : M.Frame := Classical.ofNonempty
  let d : N.Frame := Classical.ofNonempty
  basedOn (e.mul d) (m e.val * n d.val) (mul_pos (m.frame_pos _) (n.frame_pos _))

@[simp] lemma mul_tmul (n : N.Price) (x : M) (y : N) : m.mul n (tmul x y) = m x * n y := by
  let e : M.Frame := Classical.ofNonempty
  let d : N.Frame := Classical.ofNonempty
  change ‖(e.mul d).coord _‖ * _ = _
  rw [Frame.coord_mul, norm_mul, m.via e x, n.via d y]
  exact mul_mul_mul_comm ..

def pow (k : ℕ) : (M^k).Price :=
  Nat.rec (motive := fun k => (M^k).Price) one (fun _ s => s.mul m) k

@[simp] lemma pow_tpow (k : ℕ) (x : M) : m.pow k (tpow x k) = m x ^ k := by
  induction k with
  | zero => rw [pow_zero]; exact one_unit
  | succ k ih => rw [pow_succ, ← ih]; exact mul_tmul ..

/-- A price-preserving isomorphism of lines. -/
def Matches (n : N.Price) (f : M.LEq N) : Prop := ∀ x, n (f x) = m x

lemma matches_frame_iff (n : N.Price) (f : M.LEq N) (e : M.Frame) :
    m.Matches n f ↔ n (e.map f).val = m e.val := by
  refine ⟨fun h => h _, fun h x => ?_⟩
  rw [n.via (e.map f), h, Frame.coord_map, ← m.via e]

lemma matches_mul {l : L.Price} {m : M.Price} {n : N.Price} {p : P.Price}
    {f : L.LEq N} {g : M.LEq P} (hf : l.Matches n f) (hg : m.Matches p g) :
    (l.mul m).Matches (n.mul p) (tcongr f g) := by
  let e : L.Frame := Classical.ofNonempty
  let d : M.Frame := Classical.ofNonempty
  simp [matches_frame_iff _ _ _ (e.mul d), hf _, hg _]

lemma matches_pow {m : M.Price} {n : N.Price} {f : M.LEq N} (hf : m.Matches n f) (k : ℕ) :
    (m.pow k).Matches (n.pow k) (powCongr f k) := by
  let e : M.Frame := Classical.ofNonempty
  rw [matches_frame_iff _ _ _ (e.pow k), Frame.map_powCongr]
  simp [hf _]

lemma matches_powAdd (a b : ℕ) :
    ((m.pow a).mul (m.pow b)).Matches (m.pow (a+b)) (powAdd M a b) := by
  let e : M.Frame := Classical.ofNonempty
  rw [matches_frame_iff _ _ _ ((e.pow a).mul (e.pow b)), Frame.map_powAdd]
  simp [pow_add]

lemma matches_powMul (a b : ℕ) :
    ((m.pow a).pow b).Matches (m.pow (a*b)) (powMul M a b) := by
  let e : M.Frame := Classical.ofNonempty
  rw [matches_frame_iff _ _ _ ((e.pow a).pow b), Frame.map_powMul]
  simp [pow_mul]

lemma matches_assoc (l : L.Price) (m : M.Price) (n : N.Price) :
    ((l.mul m).mul n).Matches (l.mul (m.mul n)) (assoc _ _ _) := by
  let e : L.Frame := Classical.ofNonempty
  let d : M.Frame := Classical.ofNonempty
  let f : N.Frame := Classical.ofNonempty
  rw [matches_frame_iff _ _ _ ((e.mul d).mul f), Frame.map_assoc]
  simp [mul_assoc]

lemma matches_comm (n : N.Price) :
    (m.mul n).Matches (n.mul m) (LineMod.comm _ _) := by
  let e : M.Frame := Classical.ofNonempty
  let d : N.Frame := Classical.ofNonempty
  rw [matches_frame_iff _ _ _ (e.mul d), Frame.map_comm]
  simp [mul_comm]

lemma matches_lid : (one.mul m).Matches m (lid M) := by
  let e : M.Frame := Classical.ofNonempty
  rw [matches_frame_iff _ _ _ (Frame.o.mul e), Frame.map_lid,
    Frame.val_mul, mul_tmul, show one Frame.o.val = 1 from one_unit, one_mul]

def dual : (M⁻¹).Price :=
  let e : M.Frame := Classical.ofNonempty
  basedOn e.dual (m e.val)⁻¹ (inv_pos.mpr (m.frame_pos e))

lemma matches_dual : (m.dual.mul m).Matches one M.invMul := by
  let e : M.Frame := Classical.ofNonempty
  rw [matches_frame_iff _ _ _ (e.dual.mul e), Frame.map_invMul,
    Frame.val_mul, mul_tmul, show one Frame.o.val = 1 from one_unit]
  change 1 = ‖e.dual.coord _‖ * (m e.val)⁻¹ * _
  rw [Frame.coord_val, norm_one, one_mul, inv_mul_cancel₀ (m.frame_pos _).ne']

end Price
end LineMod

namespace LineBundle
open CategoryTheory

variable {R S : Type} [CommRing R] [CommRing S] {X Y : Sch R}
variable {L M N P : LineBundle X}
variable {F : Type} [NormedField F] {f : R →+* F}

/-- A collection of metrics on a line bundle: one norm on each fiber at
each point in a normed field; no compatibility or continuity required. -/
structure Price (L : LineBundle X) where
  atPoint {F : Type} [NormedField F] {f : R →+* F} (x : X.pt f) : (L.fiber x).Price

namespace Price

instance : CoeFun L.Price (fun _ => ∀ {F : Type} [NormedField F] {f : R →+* F} (x : X.pt f),
    (L.fiber x).Price) := ⟨atPoint⟩

variable (m : M.Price)

/-- Norm of a section at a specified point. -/
def pay (x : X.pt f) (s : M.Section) : ℝ := m x (s.app x)

variable (x : X.pt f)

lemma pay_nonneg (s : M.Section) : 0 ≤ m.pay x s := (m x).nonneg _

lemma pay_eq_zero (s : M.Section) : m.pay x s = 0 ↔ s.app x = 0 := (m x).eq_zero _

lemma pay_pos (s : M.Section) : 0 < m.pay x s ↔ s.app x ≠ 0 := (m x).pos _

@[simp] lemma pay_zero : m.pay x 0 = 0 := (m x).zero

@[simp] lemma pay_smul (a : R) (s : M.Section) : m.pay x (a • s) = ‖f a‖ * m.pay x s :=
  (m x).smul (f a) _

lemma pay_add_le (s t : M.Section) : m.pay x (s+t) ≤ m.pay x s + m.pay x t :=
  (m x).add_le ..

@[simp] lemma pay_neg (s : M.Section) : m.pay x (-s) = m.pay x s := (m x).neg _

lemma pay_sum_le {ι : Type*} (I : Finset ι) (s : ι → M.Section) :
    m.pay x (∑ i ∈ I, s i) ≤ ∑ i ∈ I, m.pay x (s i) := by
  change m x (M.evalSection x _) ≤ _
  rw [map_sum]
  exact (m x).sum_le ..

lemma pay_frame (s : M.Section) (e : (M.fiber x).Frame) :
    m.pay x s = ‖e.coord (s.app x)‖ * m x e.val := (m x).via ..

def pull (u : Y ⟶ X) : (M.pull u).Price where
  atPoint y := m (u.app _ y)

def bc (i : R →+* S) : (M.bc i).Price where
  atPoint {_} _ {g} x := m (f := g.comp i) x

lemma pay_pull (u : Y ⟶ X) (y : Y.pt f) (s : M.Section) :
    (m.pull u).pay y (s.pull u) = m.pay (u.app _ y) s := rfl

lemma pay_bc (i : R →+* S) {j : S →+* F} (x : (X.bc i).pt j) (s : M.Section) :
    (m.bc i).pay x (s.bc i) = m.pay (f := j.comp i) x s := rfl

def mul (n : N.Price) : (M*N).Price where
  atPoint x := (m x).mul (n x)

def pow (a : ℕ) : (M^a).Price where
  atPoint x := (m x).pow a

def one : (1 : LineBundle X).Price where
  atPoint _ := .one

def dual : (M⁻¹).Price where
  atPoint x := (m x).dual

@[simp] lemma pay_one : one.pay x .one = 1 := LineMod.Price.one_unit

@[simp] lemma pay_mul (n : N.Price) (s : M.Section) (t : N.Section) :
    (m.mul n).pay x (s.mul t) = m.pay x s * n.pay x t :=
  (m x).mul_tmul (n x) _ _

@[simp] lemma pay_pow (a : ℕ) (s : M.Section) :
    (m.pow a).pay x (s.pow a) = m.pay x s ^ a := (m x).pow_tpow ..

lemma pay_via (a : ℕ) (s : (M^a).Section) (e : (M.fiber x).Frame) :
    (m.pow a).pay x s = ‖(e.pow a).coord (s.app x)‖ * m x e.val ^ a := by
  rw [(m.pow a).pay_frame _ _ (e.pow a), LineMod.Frame.val_pow, ← (m x).pow_tpow]
  rfl

lemma pay_read (a : ℕ) (e : M.Total f) (s : (M^a).Section) :
    (m.pow a).pay e.point s = ‖e.read s‖ * m e.point e.frame.val ^ a :=
  m.pay_via _ a s e.frame

/-- An isometry of priced lines. -/
def Matches (n : N.Price) (e : M.Iso N) : Prop :=
  ∀ ⦃F : Type⦄ [NormedField F] {f : R →+* F} (x : X.pt f),
    (m x).Matches (n x) (e.app x)

lemma matches_refl : m.Matches m (.refl _) :=
  fun _ _ _ _ _ => rfl

variable {x} {m} {n : N.Price} {p : P.Price}

namespace Matches

variable {e : M.Iso N} {g : N.Iso P} (h : m.Matches n e)
include h

lemma pay (x : X.pt f) (s : M.Section) :
    n.pay x (e.sections s) = m.pay x s := h x (s.app x)

lemma symm : n.Matches m e.symm := by
  intro F _ f x y
  rw [← h x _, Iso.symm_app, LinearEquiv.apply_symm_apply]

lemma trans (k : n.Matches p g) : m.Matches p (e.trans g) :=
  fun _ _ _ x y => (k x _).trans (h x y)

lemma bc (i : R →+* S) : (m.bc i).Matches (n.bc i) (e.bc i) :=
  fun _ _ f x => h (f := f.comp i) x

lemma pull (u : Y ⟶ X) : (m.pull u).Matches (n.pull u) (e.pull u) :=
  fun _ _ _ x => h (u.app _ x)

lemma mul {l : L.Price} {d : L.Iso P} (k : l.Matches p d) :
    (m.mul l).Matches (n.mul p) (e.tensor d) :=
  fun _ _ _ x => LineMod.Price.matches_mul (h x) (k x)

lemma pow (a : ℕ) : (m.pow a).Matches (n.pow a) (e.pow a) :=
  fun _ _ _ x => LineMod.Price.matches_pow (h x) a

end Matches

variable (m x)

lemma matches_powAdd (a b : ℕ) :
    ((m.pow a).mul (m.pow b)).Matches (m.pow (a+b)) (Iso.powAdd M a b) :=
  fun _ _ _ x => (m x).matches_powAdd a b

lemma matches_powMul (a b : ℕ) :
    ((m.pow a).pow b).Matches (m.pow (a*b)) (Iso.powMul M a b) :=
  fun _ _ _ x => (m x).matches_powMul a b

variable {a b : ℕ}

lemma matches_regrade (h : a=b) :
    (m.pow a).Matches (m.pow b) (Iso.regrade M h) := by subst b; exact matches_refl _

@[simp] lemma pay_gmul (s : (M^a).Section) (t : (M^b).Section) :
    (m.pow (a+b)).pay x (s.gmul t) = (m.pow a).pay x s * (m.pow b).pay x t :=
  ((m.matches_powAdd a b).pay ..).trans (pay_mul ..)

@[simp] lemma pay_regrade (s : (M^a).Section) (h : a=b) :
    (m.pow b).pay x (s.regrade h) = (m.pow a).pay x s := by subst b; rfl

@[simp] lemma pay_gmul' (s : (M^a).Section) (t : (M^b).Section) {d : ℕ} (h : a+b = d) :
    (m.pow d).pay x (s.gmul' t h) = (m.pow a).pay x s * (m.pow b).pay x t :=
  (m.pay_regrade ..).trans (m.pay_gmul ..)

@[simp] lemma pay_gpow (s : (M^a).Section) (b : ℕ) :
    (m.pow (a*b)).pay x (s.gpow b) = (m.pow a).pay x s ^ b :=
  ((m.matches_powMul a b).pay ..).trans (pay_pow ..)

end Price
end LineBundle
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
