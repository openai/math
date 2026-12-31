module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Matrix
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Machine
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box
public import OAI.NumberTheory.Langlands.RectangularProfile
public import OAI.NumberTheory.Langlands.GField.Restrict
public import OAI.NumberTheory.Langlands.FinPlace.Relative
import OAI.NumberTheory.Langlands.Score.Bounds
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Axis.Rates

/-!
# First cone cuts

Work at a slot of one color `c`. Apple convention: wrt this color. Thus the
actual matrix involves sites twisted by `c`. At the branch the twist cancels.

The coordinate rectangle, or any jet rectangle, is an image (`span`) by
a single matrix. The lower sets, such as positive supports of the
simplex scores, are joins of such tiles.

Here we use cones (simplex scores **without** dividing by intercept).
A pit is their support. Band and slope vector stay fixed; strict levels are
pits for smaller intercepts.

See `toric:rows`, `toric:score`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck
open Axis First _root_.NumberField
open scoped Ac

abbrev Band := FBand 0.54
abbrev Press (g : ℕ) (τ : PlaceTower) := Machine (frame g) τ
abbrev Width (g : ℕ) := (frame g).Width

variable {g : ℕ} {τ : PlaceTower} {F : GField}

abbrev Page (W : Width g) (a : Vec g) (F : GField) :=
  tape F (axes a) W

abbrev Cut (M : Press g τ) (W : Width g) (a : Vec g) (F : GField) :=
  M.Slab F (axes a) W

abbrev Coeff (F : GField) (b a : Vec g) := Mat F (axes b) (axes a)

def Fits (W : Width g) (F : GField) (I : Band) (h : ℝ) : Prop :=
  h * I.len ≤ W.w * F.d

def profile (c : F.G) (I : Band) (h : ℝ) : Profile F.G :=
  .colored I.lo I.hi {c} h

def twist (c : F.G) : Apple → Apple :=
  Apple.galois (F.surjective_proj c).choose

abbrev actual (c : F.G) (P : Mark g) : Mark g :=
  twist c ∘ P

def Depth (a y : Vec g) : Prop :=
  Pos y ∧ y ≤ a

section

variable (M : Press g τ) (W : Width g) (a : Vec g)

def slot (f : Profile F.G) : Cut M W a F :=
  M.slot F (axes a) W f

def rect (c : F.G) (I : Band) (h : ℝ) : Cut M W a F :=
  slot M W a (profile c I h)

variable {a} {b : Vec g}

/-- Row span (at any sufficiently wide source width). -/
def span (f : Profile F.G) (A : Coeff F b a) : Cut M W a F :=
  ⨆ V : Width g, ⨆ _ : W.w ≤ V.w ∧ Bound A (V.w - W.w),
    (M.gen.map (row V W A)).push (slot M V b f)

variable (a) (c : F.G) (I : Band) (P : Mark g)

open Classical in
/-- Jet tile in color c. Intended when y ≤ a. -/
def tile (h : ℝ) (y : Vec g) : Cut M W a F :=
  if Pos y then
    span M W (profile c I h) (rows F (actual c P) a y)
  else ⊥

/-- Cut of a lower set. Strict age inequality; this also agrees with ≤,
by continuity. -/
def low (f : Vec g → ℝ) : Cut M W a F :=
  ⨆ y, ⨆ _ : Depth a y, ⨆ u, ⨆ _ : 0 < u ∧ u < f y, tile M W a c I P u y

def pit (k : Vec g) (h : ℝ) : Cut M W a F :=
  low M W a c I P (fun y => h - k ⬝ᵥ y)

/-- Cone with apex h. -/
def cone (k : Vec g) (h : ℝ) : Score (Cut M W a F) :=
  Score.ofPositive (fun t => pit M W a c I P k (h-t))

end

variable {M : Press g τ} {W : Width g} {a : Vec g} {c : F.G} {I : Band} {h : ℝ} {P : Mark g}
variable {f f' : Vec g → ℝ} {y k : Vec g} {u t : ℝ}
  {X : Cut M W a F}

lemma Depth.pos (d : Depth a y) : Pos y := d.1

lemma Depth.le (d : Depth a y) : y ≤ a := d.2

lemma depth_self (ha : Pos a) : Depth a a := ⟨ha, le_rfl⟩

lemma fits_zero : Fits W F I 0 := by
  rw [Fits, zero_mul]
  exact mul_nonneg W.nonneg (Nat.cast_nonneg _)

lemma Fits.mono (hh : Fits W F I h) (le : t ≤ h) : Fits W F I t :=
  (mul_le_mul_of_nonneg_right le I.len_pos.le).trans hh

lemma Fits.max (hh : Fits W F I h) (ht : Fits W F I t) : Fits W F I (max h t) := by
  rcases le_total h t with e|e
  · rwa [max_eq_right e]
  · rwa [max_eq_left e]

lemma Fits.wider (hh : Fits W F I h) {V : Width g} (le : W.w ≤ V.w) :
    Fits V F I h :=
  hh.trans (by gcongr)

lemma low_le :
    low M W a c I P f ≤ X ↔
      ∀ y, Depth a y → ∀ u, 0 < u → u < f y → tile M W a c I P u y ≤ X := by
  simp only [low, iSup_le_iff, and_imp]

lemma tile_le_low (d : Depth a y) (hu : 0 < u) (e : u < f y) :
    tile M W a c I P u y ≤ low M W a c I P f :=
  low_le.mp le_rfl _ d _ hu e

lemma low_mono' (e : ∀ y, Depth a y → 0 < f y → f y ≤ f' y) :
    low M W a c I P f ≤ low M W a c I P f' :=
  low_le.mpr fun _ d _ hu e' => tile_le_low d hu (e'.trans_le (e _ d (hu.trans e')))

lemma low_mono (e : ∀ y, Depth a y → f y ≤ f' y) :
    low M W a c I P f ≤ low M W a c I P f' :=
  low_mono' fun _ d _ => e _ d

lemma low_bot (e : ∀ y, Depth a y → f y ≤ 0) : low M W a c I P f = ⊥ :=
  bot_unique <| low_le.mpr fun _ d _ hu e' => (hu.not_ge (e'.le.trans (e _ d))).elim

lemma low_sup : low M W a c I P (f ⊔ f') = low M W a c I P f ⊔ low M W a c I P f' := by
  apply le_antisymm (low_le.mpr fun _ d _ hu e => ?_)
    (sup_le (low_mono fun _ _ => le_max_left ..) (low_mono fun _ _ => le_max_right ..))
  rcases lt_max_iff.mp e with e|e
  · exact (tile_le_low d hu e).trans le_sup_left
  · exact (tile_le_low d hu e).trans le_sup_right

lemma pit_le : pit M W a c I P k h ≤ X ↔
    ∀ y, Depth a y → ∀ u, 0 < u → u < h - k ⬝ᵥ y → tile M W a c I P u y ≤ X :=
  low_le

lemma tile_le_pit (d : Depth a y) (hu : 0 < u) (e : u < h - k ⬝ᵥ y) :
    tile M W a c I P u y ≤ pit M W a c I P k h :=
  pit_le.mp le_rfl _ d _ hu e

lemma pit_mono (e : h ≤ t) :
    pit M W a c I P k h ≤ pit M W a c I P k t :=
  low_mono fun _ _ => sub_le_sub e le_rfl

lemma Depth.dot (d : Depth a y) (hk : 0 ≤ k) : 0 ≤ k ⬝ᵥ y :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hk i) (d.pos i).le

lemma pit_bot (hk : 0 ≤ k) (e : h ≤ 0) :
    pit M W a c I P k h = ⊥ :=
  low_bot fun _ d => sub_nonpos.mpr (e.trans (d.dot hk))

lemma cone_nonneg : 0 ≤ cone M W a c I P k h :=
  Score.ofPositive_nonneg

lemma cone_gt (hk : 0 ≤ k) (ht : 0 ≤ t) :
    (cone M W a c I P k h).gt t = pit M W a c I P k (h-t) := by
  rw [cone, Score.gt_ofPositive _ ht]
  · refine le_antisymm (iSup₂_le fun z e => pit_mono (by linarith))
      (pit_le.mpr fun y d u hu e => ?_)
    obtain ⟨z, hz, e'⟩ := exists_between (show t < h - k ⬝ᵥ y - u by linarith)
    exact le_iSup₂_of_le z hz (tile_le_pit d hu (by linarith))
  · exact (Filter.eventually_ge_atTop h).mono fun _ hz => pit_bot hk (sub_nonpos.mpr hz)

lemma cone_gt_zero (hk : 0 ≤ k) :
    (cone M W a c I P k h).gt 0 = pit M W a c I P k h := by
  rw [cone_gt hk le_rfl, sub_zero]

lemma cone_range (hk : 0 ≤ k) (ht : 0 ≤ t) (e : h ≤ t) :
    (cone M W a c I P k h).InRange 0 t :=
  ⟨cone_nonneg, (Score.gt_eq_bot ..).mp <|
    (cone_gt hk ht).trans (pit_bot hk <| sub_nonpos.mpr e)⟩

lemma cone_zero (hk : 0 ≤ k) (e : h ≤ 0) :
    cone M W a c I P k h = 0 :=
  le_antisymm (cone_range hk le_rfl e).2 cone_nonneg

/-! ## Specialization -/

/-- A window test, over a place v on some floor covering F. -/
structure Port (τ : PlaceTower) (F : GField) where
  n : ℕ
  inc : F ≤ τ.K n
  v : FinPlace (τ.K n)

namespace Port

variable (r : Port τ F)

def place : FinPlace F :=
  r.v.restrict (GField.incl r.inc)

structure Good : Prop where
  big : 5 ≤ r.place.p.val
  unram : r.place.ramIdx ℚ = 1

end Port

structure Glass (τ : PlaceTower) (F : GField) extends Port τ F where
  l : ℝ
  u : ℝ
  le : l ≤ u

def Port.look (r : Port τ F) {l u : ℝ} (h : l ≤ u) : Glass τ F :=
  ⟨r, l, u, h⟩

namespace Glass

variable (r : Glass τ F)

abbrev dur : ℝ := r.u - r.l

lemma dur_nonneg : 0 ≤ r.dur := sub_nonneg.mpr r.le

abbrev sp {Z : (frame g).plan.rows} (x : Sb (M.gen Z)) :=
  M.sp r.n r.v x r.l r.u

abbrev seg (M : Press g τ) {Y Z : (frame g).plan.rows} (f : Mor Y Z) :=
  ((M.win r.n r.v).map f).seg r.l r.u

end Glass

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck

/-!
## Bounded coefficients for row operations
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck
open Axis First _root_.NumberField
open scoped Ac

open Filter

variable {g : ℕ} {F : GField} {a b d : Vec g}

/-! ## Coefficients -/

scoped instance (a : Vec g) (n) : DecidableEq ((axes a).ι n) :=
  inferInstanceAs (DecidableEq (Slot a n))

abbrev padIn (F : GField) (a b l : Vec g) : Coeff F b a :=
  ins (𝓞 F) a b l

abbrev Rmat (F : GField) (P : Mark g) (a b : Vec g) : Coeff F b a :=
  rows F P a b

abbrev Tmat (F : GField) (P : Mark g) (a : Vec g) : Coeff F a a :=
  T F P a

abbrev Dmat (F : GField) (P : Mark g) (a : Vec g) : Coeff F a a :=
  D F P a

def cmul (A : Coeff F a b) (B : Coeff F b d) : Coeff F a d :=
  fun n => A n * B n

scoped infixl:70 " *ₜ " => cmul

@[simp] lemma cmul_apply (A : Coeff F a b) (B : Coeff F b d) (n) :
    (A *ₜ B) n = A n * B n := rfl

@[simp] lemma one_cmul (A : Coeff F a b) :
    (1 : Coeff F a a) *ₜ A = A := by
  funext n
  simp


@[simp] lemma cmul_one (A : Coeff F a b) :
    A *ₜ (1 : Coeff F b b) = A := by funext n; simp

lemma cmul_assoc {e : Vec g} (A : Coeff F a b) (B : Coeff F b d) (C : Coeff F d e) :
    A *ₜ B *ₜ C = A *ₜ (B *ₜ C) := by funext n; simp [Matrix.mul_assoc]

open scoped Matrix

def tr (A : Coeff F a b) : Coeff F b a := fun n => (A n)ᵀ

@[simp] lemma tr_apply (A : Coeff F a b) (n) : tr A n = (A n)ᵀ := rfl

variable {A A' : Coeff F a b} {r s : ℝ} {B : Coeff F b d}

lemma bound_tr (h : Bound A r) : Bound (tr A) r :=
  let ⟨q, h⟩ := h
  ⟨q, h.mono fun _ e _ _ => e ..⟩

lemma bound_cmul (h : Bound A r) (h' : Bound B s) :
    Bound (A *ₜ B) (r+s) :=
  Bound.mul h h'

lemma bound_congr (h : Bound A r) (e : ∀ᶠ n in U.f, A n = A' n) : Bound A' r :=
  let ⟨q, h⟩ := h
  ⟨q, (h.and e).mono fun _ ⟨h₀, e₀⟩ => e₀ ▸ h₀⟩

lemma bound_rate (h : Rate r A) : Bound A r := by
  obtain ⟨q, hq, h⟩ := h
  refine ⟨⟨(fun n => Real.exp (q n)), (fun _ => Real.exp_pos _), ?_⟩, ?_⟩
  · simpa [Real.log_exp, frame]
  refine h.mono fun n h' x y => (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr fun i => ?_
  exact h' (i.comp (algebraMap (𝓞 F) F)) x y

lemma bound_one : Bound (1 : Coeff F a a) 0 :=
  bound_rate <| Rate.one fun n x y => by
    rw [Pi.one_apply, Matrix.one_apply]; split <;> simp

lemma bound_zero : Bound (0 : Coeff F a b) 0 :=
  bound_rate <| Rate.one fun _ _ _ => .inl rfl

lemma bound_pad (l : Vec g) : Bound (padIn F a b l) 0 :=
  bound_rate (ins_rate ..)

lemma bound_T {P} (hp : Over F P) (ha : Pos a) : Bound (Tmat F P a) (overhead P a) :=
  bound_rate (T_rate hp ha)

lemma bound_D {P} (hp : Over F P) (ha : Pos a) : Bound (Dmat F P a) (overhead P a) :=
  bound_rate (D_rate hp ha)

lemma bound_R {P} (hp : Over F P) (hb : Depth a b) :
    Bound (Rmat F P a b) (total flux P a b) :=
  bound_rate (rows_rate hp hb.pos hb.le)

def Safe (A : Coeff F a b) : Prop := ∃ r, Bound A r

def Tall (V W : Width g) (A : Coeff F a b) : Prop :=
  W.w ≤ V.w ∧ Bound A (V.w - W.w)

variable {W V Z : Width g}

lemma Safe.mul (ha : Safe A) (hb : Safe B) : Safe (A *ₜ B) :=
  let ⟨_, e⟩ := ha
  let ⟨_, f⟩ := hb
  ⟨_, bound_cmul e f⟩

lemma Safe.tr (ha : Safe A) : Safe (Deck.tr A) :=
  let ⟨_, e⟩ := ha
  ⟨_, bound_tr e⟩

lemma Safe.congr (ha : Safe A) (h : ∀ᶠ n in U.f, A n = A' n) : Safe A' :=
  let ⟨_, e⟩ := ha
  ⟨_, bound_congr e h⟩

lemma safe_pad (l : Vec g) : Safe (padIn F a b l) := ⟨_, bound_pad l⟩

lemma safe_T {P} (hp : Over F P) (ha : Pos a) : Safe (Tmat F P a) := ⟨_, bound_T hp ha⟩

lemma safe_D {P} (hp : Over F P) (ha : Pos a) : Safe (Dmat F P a) := ⟨_, bound_D hp ha⟩

lemma safe_R {P} (hp : Over F P) (hb : Depth a b) : Safe (Rmat F P a b) := ⟨_, bound_R hp hb⟩

lemma Tall.safe (h : Tall V W A) : Safe A := ⟨_, h.2⟩

lemma Tall.mul (h : Tall Z V A) (h' : Tall V W B) : Tall Z W (A *ₜ B) :=
  ⟨h'.1.trans h.1, (bound_cmul h.2 h'.2).mono (by linarith)⟩

lemma Tall.add (h : Tall V W A) (h' : Tall V W A') : Tall V W (A + A') :=
  ⟨h.1, h.2.add h'.2⟩

lemma Tall.congr (h : Tall V W A) (e : ∀ᶠ n in U.f, A n = A' n) : Tall V W A' :=
  ⟨h.1, bound_congr h.2 e⟩

lemma tall_free (h : Bound A 0) (e : W.w ≤ V.w) : Tall V W A :=
  ⟨e, h.mono (sub_nonneg.mpr e)⟩

lemma tall_same (h : Bound A 0) : Tall W W A :=
  tall_free h le_rfl

lemma tall_one (e : W.w ≤ V.w) : Tall V W (1 : Coeff F a a) :=
  tall_free bound_one e

/-! ## Widening -/

lemma widen (W : Width g) (hr : 0 ≤ r) : ∃ V : Width g, V.w = W.w + r :=
  ⟨_, OrdFrame.width_w (add_nonneg W.nonneg hr)⟩

lemma tall_widen (W : Width g) (hr : 0 ≤ r) (h : Bound A r) :
    ∃ V, Tall V W A ∧ V.w = W.w + r := by
  obtain ⟨V, e⟩ := widen W hr
  exact ⟨V, ⟨by linarith, h.mono (by linarith)⟩, e⟩

def broad (g) : Filter (Width g) := map ((frame g).width) atTop

instance : (broad g).NeBot := by unfold broad; infer_instance

lemma broad_ge (r : ℝ) : ∀ᶠ W in broad g, r ≤ W.w := by
  refine eventually_map.mpr (((eventually_ge_atTop 0).and (eventually_ge_atTop r)).mono ?_)
  rintro w ⟨hw, hw'⟩
  rwa [OrdFrame.width_w hw]

lemma Safe.tall (h : Safe A) (W : Width g) :
    ∀ᶠ V in broad g, Tall V W A :=
  let ⟨r, e⟩ := h
  ((broad_ge W.w).and (broad_ge (W.w+r))).mono fun _ ⟨e₁,e₂⟩ =>
    ⟨e₁,e.mono (by linarith)⟩

lemma Safe.add (h : Safe A) (h' : Safe A') : Safe (A+A') :=
  let ⟨_, e, f⟩ := ((h.tall ((frame g).width 0)).and (h'.tall _)).exists
  (e.add f).safe

lemma safe_zero : Safe (0 : Coeff F a b) := ⟨_, bound_zero⟩

/-! ## Scalars -/

open Mixed

def scalar (F : GField) (a : Vec g) (j : Ix) : Coeff F a a :=
  fun n => OrdFrame.factor j n • (1 : Matrix _ _ _)

lemma rad_eq (j : Ix) :
    rad F (axes a) V W j = row V W (scalar F a j) := by
  unfold rad First.row
  rw [AddMonoidHom.comp_apply]
  congr 1
  funext n
  refine AddMonoidHom.ext fun x => ?_
  rw [matrix_apply, scaleOp_apply]
  rw [scalar, Matrix.smul_mulVec, Matrix.one_mulVec]

lemma scalar_comm (A : Coeff F a b) (j : Ix) :
    scalar F a j *ₜ A = A *ₜ scalar F b j := by
  funext n
  rw [cmul_apply, cmul_apply, scalar, scalar, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]

lemma bound_scalar {j : Ix} (hj : 0 ≤ j) :
    Bound (scalar F a j) j.degree := by
  refine ⟨OrdFrame.Gauge.ofWidth ((frame g).widthOf j hj), .of_forall fun n i k => ?_⟩
  change house _ ≤ OrdFrame.factor j n
  by_cases e : i = k <;> simp [scalar, e, house]

lemma hop_le {v w : ℝ} {j : Ix} (h : Hop v w j) : w ≤ v := by
  linarith [h.sub_degree, Ix.degree_nonneg h.nn]

lemma tall_scalar {j : Ix} (hj : Hop V.w W.w j) : Tall V W (scalar F a j) :=
  ⟨hop_le hj, (bound_scalar hj.nn).mono (by linarith [hj.sub_degree])⟩

lemma row_cmul (Z : Width g) (A : Coeff F a b) (h : Tall V W B) :
    row Z V A ≫ₐ row V W B = row Z W (A *ₜ B) :=
  row_mul _ _ _ _ _ h.2 (by linarith)


lemma rad_row {Z' : Width g} {j : Ix} (hj : Hop V.w W.w j) (ha : Tall Z W A) :
    rad F (axes a) Z' Z j ≫ₐ row Z W A =
      row Z' V A ≫ₐ rad F (axes b) V W j := by
  rw [rad_eq, rad_eq, row_cmul _ _ ha, row_cmul _ _ (tall_scalar hj), scalar_comm]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck
