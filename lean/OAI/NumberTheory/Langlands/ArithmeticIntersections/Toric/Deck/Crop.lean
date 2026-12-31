module
import OAI.NumberTheory.Langlands.PlacesBasic
import OAI.NumberTheory.Langlands.PlacesRational
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck.Spread
import Mathlib.LinearAlgebra.Matrix.Block

/-! # Slicing on any axes

Restriction dual to a monomial shift. Triangularity in every marker basis.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck
open Axis First _root_.NumberField
open scoped Ac

open scoped Matrix
open Filter

@[simp] lemma ends_ne : Apple.infinity ≠ .origin :=
  by intro h; cases h

open Classical in
/-- Orders of the monomial shift: lower removed length at zero, upper
at infinity, and both invisible elsewhere. -/
def tollAt {R : Type} [Zero R] (l u : R) (p : Apple) : R :=
  if p = .origin then l else if p = .infinity then u else 0

namespace One
open LinearAlgebra.Langlands.BinaryJet Polynomial
variable {F : LField} {p : Apple} {v : FinPlace F}

def Bright (v : FinPlace F) (p : Apple) : Prop :=
  (p ≠ .origin → Apple.dist v p .origin = 1) ∧
  (p ≠ .infinity → Apple.dist v p .infinity = 1)

private lemma poly (hv : Bright v p) (d e l : ℕ) :
    ∃ Q : (𝓞 F)[X], slicePoly (p.basis F) d e l = Q * X ^ tollAt l (d-(l+e)) p ∧
      v.toPlace.abv (Q.coeff 0) = 1 := by
  by_cases h₁ : p = .origin
  · subst p
    have h := basis_origin F
    exact ⟨1,by simp [slicePoly,h,lin,tollAt],by simp⟩
  by_cases h₂ : p = .infinity
  · subst p
    have h := basis_infinity F
    refine ⟨(-1)^(d-(l+e)),?_,?_⟩
    · simp [slicePoly,h,lin,tollAt,← mul_pow]
    · rw [show (-1 : (𝓞 F)[X]) = C (-1) by simp, ← map_pow,coeff_C_zero]; simp
  · refine ⟨slicePoly (p.basis F) d e l, by simp [tollAt,h₁,h₂],?_⟩
    have h := hv.1 h₁
    have k := hv.2 h₂
    rw [coeff_zero_slicePoly]
    simp [Apple.dist,Apple.det',Apple.num',Apple.den',basis_origin,basis_infinity] at h k ⊢
    simp [h,k]

variable {d e l s : ℕ}

abbrev pullMat (F : LField) (p : Apple) (d e l : ℕ) :=
  mat F p d * (pad (𝓞 F) e d l)ᵀ * back F p e

lemma triangular (hv : Bright v p) (hp : p.Over F) (hl : l+e ≤ d)
    (hs : tollAt l (d-(l+e)) p = s) (x : I d) (y : I e) :
    let z := pullMat F p d e l x y
    (z ≠ 0 → s + y.val ≤ x.val) ∧
      (s + y.val = x.val → v.toPlace.abv z = 1) := by
  have t : mat F p d * (pad (𝓞 F) e d l)ᵀ =
      toe (slicePoly (p.basis F) d e l) d e * mat F p e := by
    ext i j : 1; rw [mul_pad hl, mat, sym_shift]; rfl
  obtain ⟨Q,eq,val⟩ := poly hv d e l
  rw [pullMat,t,Matrix.mul_assoc,mat_back hp,Matrix.mul_one,
    toe,Matrix.of_apply,eq,hs,mul_assoc,← pow_add, coeff_mul_X_pow']
  constructor
  · contrapose!; intro lt; rw [ite_eq_right (not_le.mpr lt)]
  · intro h
    rwa [h,ite_eq_left le_rfl,Nat.sub_self]

lemma rich (hv : Bright v p) (hp : p.Over F) (hl : l+e ≤ d)
    (hs : tollAt l (d-(l+e)) p = s) {k : ℕ} (hk : k ≤ e) (fit : s+k ≤ d) :
    Rich v 1 (pad (𝓞 F) k d s * mat F p d * (pad (𝓞 F) e d l)ᵀ) := by
  let A := pad (𝓞 F) k d s * pullMat F p d e l * (pad (𝓞 F) k e 0)ᵀ
  have tri (i j) : (A i j ≠ 0 → j.val ≤ i.val) ∧
      (i = j → v.toPlace.abv (A i j) = 1) := by
    unfold A
    have f : 0+k ≤ e := by simpa
    rw [mul_pad f,pad_mul fit]
    have t := triangular hv hp hl hs (shift fit i) (shift f j)
    exact ⟨fun h => by simpa [shift] using t.1 h, fun h => t.2 (by simp [h,shift])⟩
  have eq : A.det = ∏ i, A i i := by
    apply Matrix.det_of_isLowerTriangular
    intro i j h
    exact not_ne_iff.mp (fun n => (show i.val < j.val from h).not_ge ((tri i j).1 n))
  refine ⟨A.det, back F p e * ((pad (𝓞 F) k e 0)ᵀ * A.adjugate), ?_,?_⟩
  · simpa only [A,pullMat,Matrix.mul_assoc] using Matrix.mul_adjugate A
  · rw [eq]; push_cast
    rw [map_prod,Finset.prod_eq_one fun i _ => (tri i i).2 rfl]

end One

variable {g : ℕ} {τ : PlaceTower} {F : GField}
variable {M : Press g τ} {W : Width g} {a : Vec g} {c : F.G} {I : Band} {h : ℝ} {P : Mark g}
variable {b : Vec g}

structure Crop (a b : Vec g) where
  l : Vec g
  nn : 0 ≤ l
  le : l + b ≤ a
  pos : Pos b

namespace Crop

open ArithmeticGeometry.Langlands

variable (J : Crop a b)

def loss (P : Mark g) : Vec g := fun i =>
  tollAt (J.l i) (a i - (J.l i + b i)) (P i)

lemma loss_actual : J.loss (actual c P) = J.loss P := by
  ext i; simp [loss,tollAt,actual]; split_ifs <;> simp_all

lemma loss_bounds (P : Mark g) : 0 ≤ J.loss P ∧ J.loss P + b ≤ a := by
  have f (i) : 0 ≤ J.loss P i ∧ J.loss P i + b i ≤ a i := by
    have n : 0 ≤ J.l i := J.nn i
    have t : J.l i + b i ≤ a i := J.le i
    unfold loss tollAt; split_ifs <;> constructor <;> linarith
  exact ⟨fun i => (f i).1,fun i => (f i).2⟩

include J in lemma bigger : Pos a :=
  fun i => (J.pos i).trans_le ((le_add_of_nonneg_left (J.nn i)).trans (J.le i))

private lemma precision (p : Mark g) (i : Fin g) :
    ∀ᶠ n in U.f,
      (tick n (J.l i) + deg n (b i) ≤ deg n (a i)) ∧
      tollAt (tick n (J.l i)) (deg n (a i)-(tick n (J.l i)+deg n (b i))) (p i) =
        tick n (J.loss p i) := by
  have nn : 0 ≤ J.l i := J.nn i
  have tu := tick_add (sub_nonneg.mpr (show J.l i + b i ≤ _ from J.le i))
    (add_nonneg nn (J.pos i).le)
  filter_upwards [tu, tick_add nn (J.pos i).le, deg_eq (J.pos i), deg_eq (J.bigger i)]
    with n f g h e
  rw [sub_add_cancel] at f
  refine ⟨by omega, ?_⟩
  unfold loss
  simp only [tollAt]; split_ifs <;> try omega
  simp

abbrev take (F : GField) := tr (padIn F a b J.l)
abbrev wire (F : GField) (W : Width g) := row W W (J.take F)

lemma tall : Tall W W (J.take F) :=
  tall_same (bound_tr (bound_pad ..))

omit J in
lemma bright_port (τ : PlaceTower) (hp : Over F P) :
    ∃ r : Port τ F, ∀ i, One.Bright (r.tinted c) (actual c P i) := by
  obtain ⟨n,inc⟩ := τ.cofinal F
  let s := (GField.incl inc).comp (c⁻¹).toRingEquiv.toRingHom
  have e {p q : Apple} (h : p.Over F) (g : q.Over F) :
      ∀ᶠ v : FinPlace (τ.K n) in cofinite,
        p ≠ q → Apple.dist ((⟨n,inc,v⟩ : Port τ F).tinted c) p q = 1 := by
    rw [eventually_all]
    intro ne
    have nz := mt ((h.det'_eq_zero g)).mp ne
    have nx : s (Apple.det' F p q) ≠ 0 := by simpa using nz
    filter_upwards [Place.eventually_iff_finite.mp (Place.eventually_abv_eq_one nx)] with v hv
    rw [Apple.dist,Port.tinted,FinPlace.abv_restrict,Port.place,FinPlace.abv_restrict]
    exact hv
  have a := actual_over hp c
  obtain ⟨v,hv⟩ := (eventually_all.mpr fun i =>
    (e (a i) Apple.over_origin).and (e (a i) Apple.over_infinity)).exists
  exact ⟨_,hv⟩

def trim (P : Mark g) (y : Vec g) := b ⊓ (y - J.loss P)

lemma trim_le {y} : J.trim P y ≤ b := inf_le_left

variable {y z : Vec g}

private lemma count (hy : Pos y) (P : Mark g) (i : Fin g) :
    ∀ᶠ n in U.f, ∀ w, w ≤ deg n (b i) →
      tick n (J.loss P i) + w ≤ deg n (y i) →
        0 < J.trim P y i ∧ w ≤ deg n (J.trim P y i) := by
  rcases le_or_gt (y i) (J.loss P i) with le|lt
  · filter_upwards [tick_le (hy i).le le, deg_eq (hy i)] with n e d w h e' using by omega
  filter_upwards [tick_add ((sub_pos.mpr lt).le) ((J.loss_bounds P).1 i),
    deg_eq (sub_pos.mpr lt), deg_eq (hy i)] with n e a b' w h t
  rw [sub_add_cancel] at e
  change 0 < min (b i) (y i - J.loss P i) ∧ w ≤ deg n (min (b i) (y i - J.loss P i))
  rcases min_choice (b i) (y i - J.loss P i) with m|m <;> rw [m]
  · exact ⟨J.pos i,h⟩
  · exact ⟨sub_pos.mpr lt,by omega⟩

open LinearAlgebra.Langlands.BinaryJet

private lemma support (τ : PlaceTower) (hp : Over F P) (hy : Pos y) :
    ∀ᶠ n in U.f, ∀ u w,
      ((Rmat F (actual c P) a y *ₜ J.take F *ₜ Dmat F (actual c P) b) n) u w ≠ 0 →
        Pos (J.trim P y) ∧ Low w (J.trim P y) := by
  obtain ⟨r,hv⟩ := bright_port (c:=c) τ hp
  filter_upwards [eventually_all.mpr (J.precision (actual c P)), eventually_all.mpr
    (J.count hy P)] with n hn gn u w nz
  rw [cmul_apply,cmul_apply,Rmat,rows,Matrix.mul_assoc (ins _ _ _ _ _),
      Matrix.mul_assoc (ins _ _ _ _ _)] at nz
  obtain ⟨x,hx,eq⟩ := pad_nonzero nz
  rw [eq,T,take,tr_apply,padIn,ins,Dmat,D, ← kron_transpose, ← kron_mul, ← kron_mul] at nz
  have e (i) := (One.triangular (hv i) (actual_over hp c i) (hn i).1 (hn i).2
    (x i) (w i)).1 (kron_nonzero nz i)
  rw [J.loss_actual] at e
  have g i := gn i _ (Nat.lt_succ_iff.mp (w i).isLt)
    ((e i).trans (in_zero_iff.mp hx i))
  exact ⟨fun i => (g i).1,fun i => (g i).2⟩

variable [Powered M]

lemma tile_le (hp : Over F P) (hy : Depth a y) (e : Fits W F I h) :
    (M.gen.map (J.wire F W)).push (tile M W a c I P h y) ≤
      tile M W b c I P h (J.trim P y) := by
  have ov := actual_over hp c
  have sr := safe_R ov hy
  rw [tile_eq hy.pos,wire,push_span e.loaded sr J.tall]
  have supp := J.support (c:=c) τ hp hy.pos
  by_cases pos : Pos (J.trim P y)
  · refine span_le_tile hp ⟨pos,J.trim_le⟩ e
      (sr.mul (J.tall (W:=W)).safe) (supp.mono fun n rule i j nz => ?_)
    exact (rule i j nz).2
  rw [span_congr (A':=0) ?_,span_zero]
  · exact bot_le
  refine supp.mono fun n rule => ?_
  have zz : (Rmat F (actual c P) a y *ₜ J.take F *ₜ Dmat F (actual c P) b) n = 0 := by
    apply Matrix.ext
    intro i j; exact not_ne_iff.mp (fun ne => pos (rule i j ne).1)
  rw [cmul_apply] at zz
  rw [← Matrix.mul_one ((Rmat _ _ _ _ *ₜ _) n), ← DT ov, ← Matrix.mul_assoc,zz,
      Matrix.zero_mul]; rfl

omit [Powered M] in
lemma raised (P : Mark g) (hy : Depth b y) :
    Depth a (J.loss P + y) :=
  ⟨(fun i => add_pos_of_nonneg_of_pos ((J.loss_bounds P).1 i) (hy.pos i)),
    (add_le_add le_rfl hy.le).trans (J.loss_bounds P).2⟩

variable [BoxBranchAPI]

lemma tile_eq_raised (hp : Over F P) (hy : Depth b y) (e : Fits W F I h) :
    (M.gen.map (J.wire F W)).push (tile M W a c I P h (J.loss P + y)) =
      tile M W b c I P h y := by
  have big := J.raised P hy
  have le := J.tile_le (c:=c) (M:=M) hp big e
  rw [trim,add_sub_cancel_left,inf_eq_right.mpr hy.le] at le
  rcases le_total h 0 with hh|hh
  · rw [tile_bot hh,tile_bot hh,Mor.push_bot]
  apply eq_rank le
  have ov := actual_over hp c
  let A := padIn F a y (J.loss P) *ₜ Tmat F (actual c P) a
  have safe : Safe A := (safe_pad _).mul (safe_T ov J.bigger)
  have small : span M W (profile c I h) A ≤ tile M W a c I P h (J.loss P + y) := by
    apply span_le_tile hp big e safe
    filter_upwards [fit (J.loss_bounds P).1 hy.pos (le_refl _)] with n hn x z nz
    unfold A at nz
    rw [cmul_apply,Matrix.mul_assoc, TD ov, Matrix.mul_one] at nz
    exact fun i => ((ins_in nz i).2.trans (hn i))
  apply le_trans _ (rk_mono (Mor.push_mono _ small))
  rw [wire,push_span e.loaded safe J.tall]
  obtain ⟨V,ht⟩ := ((safe.mul (J.tall (F:=F) (W:=W)).safe).tall W).exists
  obtain ⟨v,hv⟩ := bright_port (c:=c) τ hp
  let r := v.look zero_le_one
  rw [tile_rank hp hy.le e, rank_span e.loaded ht]
  · rw [profile_mass,mul_assoc,mul_div_cancel₀ _ (by exact_mod_cast F.d_pos.ne')]
  refine r.sharp (local_sharp r e.loaded ht (v.plenty_unit hh ?_))
    (show 0 < (1:ℝ)-0 by norm_num)
  filter_upwards [eventually_all.mpr (J.precision (actual c P)),
    eventually_all.mpr (fun i => deg_le (hy.pos i).le (hy.le i)),
    fit (J.loss_bounds P).1 hy.pos big.le] with n hn en gn
  unfold A
  rw [cmul_apply,cmul_apply,take,tr_apply,Tmat,padIn,padIn,ins,ins,T,
      ← kron_transpose, ← kron_mul, ← kron_mul]
  rw [J.loss_actual] at hn
  simpa using rich_kron (r:=fun _ => 1) (fun _ => zero_le_one)
    (fun i => One.rich (hv i) (ov i) (hn i).1 (hn i).2 (en i) (gn i))

lemma project_tile (hp : Over F P) (hy : Depth a y) (e : Fits W F I h) :
    (M.gen.map (J.wire F W)).push (tile M W a c I P h y) =
      tile M W b c I P h (J.trim P y) := by
  apply le_antisymm (J.tile_le hp hy e)
  by_cases pos : Pos (J.trim P y)
  · rw [← J.tile_eq_raised hp ⟨pos,J.trim_le⟩ e]
    exact Mor.push_mono _ (tile_mono hp e ((le_sub_iff_add_le').mp inf_le_right) hy.le)
  rw [tile_empty pos]
  exact bot_le

lemma project_low (hp : Over F P) (e : Fits W F I h) {f : Vec g → ℝ} (p : Drop a h f) :
    (M.gen.map (J.wire F W)).push (low M W a c I P f) =
      low M W b c I P (fun y => f (J.loss P + y)) := by
  apply le_antisymm
  · refine Mor.push_le_iff.mpr (low_le.mpr (fun y dy t ht lt => Mor.push_le_iff.mp ?_))
    rw [J.project_tile hp dy (e.mono (lt.le.trans (p.cap dy)))]
    by_cases pos : Pos (J.trim P y)
    · have d : Depth b (J.trim P y) := ⟨pos,J.trim_le⟩
      exact tile_le_low d ht (lt.trans_le (p.anti (J.raised P d) dy
        (le_sub_iff_add_le'.mp inf_le_right)))
    · rw [tile_empty pos]; exact bot_le
  refine low_le.mpr (fun y dy t ht lt => ?_)
  have big := J.raised P dy
  rw [← J.tile_eq_raised hp dy (e.mono (lt.le.trans (p.cap big)))]
  exact Mor.push_mono _ (tile_le_low big ht lt)

lemma project_pit (hp : Over F P) (e : Fits W F I h) {k : Vec g} (hk : 0 ≤ k) :
    (M.gen.map (J.wire F W)).push (pit M W a c I P k h) =
      pit M W b c I P k (h - k ⬝ᵥ J.loss P) := by
  simpa [pit,coneFn,dotProduct_add,sub_sub] using!
    J.project_low (M:=M) (c:=c) hp e (drop_cone hk)

end Crop

namespace Crop

variable {d : Vec g}
variable (J : Crop a b) (K : Crop b d)

lemma wire_id (L : Crop a a) (z : L.l = 0) : L.wire F W = aid _ := by
  rw [wire, ← row_one]
  congr 1
  funext n
  rw [take,tr_apply,padIn,z,ins_self,Matrix.transpose_one]
  rfl

lemma wire_comp (L : Crop a d) (eq : L.l = J.l + K.l) :
    J.wire F W ≫ₐ K.wire F W = L.wire F W := by
  rw [wire,wire,row_cmul _ _ K.tall]
  refine row_congr _ _ ?_
  filter_upwards [ins_comp (R:=𝓞 F) J.nn K.nn K.pos K.le a] with n hn
  rw [cmul_apply,take,take,take,tr_apply,tr_apply,tr_apply,
    ← Matrix.transpose_mul,padIn,padIn,hn,padIn,eq]

lemma wire_epi : (M.gen.map (J.wire F W)).Epic := by
  let t := row W W (padIn F a b J.l)
  have eq : t ≫ₐ J.wire F W = aid _ := by
    unfold t
    rw [wire,row_cmul _ _ J.tall, ← row_one]
    apply row_congr
    filter_upwards [fit J.nn J.pos J.le] with n hn
    exact ins_rows hn
  apply Mor.Epic.of_seq (f:=M.gen.map t)
  rw [← M.gen.map_seq, eq,M.gen.map_aid]
  exact (Mor.IsIso.aid _).epic

end Crop
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck
