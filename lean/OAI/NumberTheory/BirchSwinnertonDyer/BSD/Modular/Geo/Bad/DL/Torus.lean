module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad.Rows
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Singer
import Mathlib.FieldTheory.Finite.Basic

/-!
# Torus element and orbit tests for the inner components

Algebraic calculations on a putative residue function field of
characteristic q. We will use a frame separating residue embeddings,
and the tests below to match embeddings by these coordinates.

For the resulting tame inertia relations on full-level Kummer classes,
see [`Bad.singer_geoF`](../../Results.lean).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad

namespace DL

variable {q : Nat.Primes} {K : Type} [Field K]

def e (q : Nat.Primes) := q.val ^ 2 - 1
def d (q : Nat.Primes) := q.val ^ 2 - q.val

structure Root (q : Nat.Primes) (K : Type) [Field K] where
  ζ : K
  prim : IsPrimitiveRoot ζ (e q)

lemma nat_of_frob [CharP K q] {x : K} (hx : x ^ q.val = x) : ∃ n : ℕ, (n : K) = x := by
  have h := (Subfield.mem_bot_iff_pow_eq_self _ q.val).mpr hx
  rw [← ZMod.fieldRange_castHom_eq_bot q] at h
  obtain ⟨u,rfl⟩ := RingHom.mem_fieldRange.mp h
  exact ⟨u.val, ((map_natCast _ _).symm.trans (congrArg _ (ZMod.natCast_zmod_val _)))⟩

lemma e_gt (q : Nat.Primes) : q.val < e q := by
  have := q.2.two_le
  unfold e
  exact Nat.lt_sub_of_add_lt (by nlinarith)

lemma e_pos (q : Nat.Primes) : 0 < e q := q.2.pos.trans (e_gt q)

lemma e_eq (q : Nat.Primes) : e q = (q.val - 1) * (q.val + 1) := by
  rw [mul_comm]
  simpa [e] using Nat.sq_sub_sq q.val 1

lemma sq_eq (q : Nat.Primes) : q.val ^ 2 = e q + 1 :=
  (Nat.sub_add_cancel (one_le_pow₀ q.2.one_lt.le)).symm

lemma d_eq (q : Nat.Primes) : d q = (q.val - 1) * q.val := by
  rw [Nat.sub_mul, one_mul, d, sq]

lemma d_add (q : Nat.Primes) : d q + (q.val - 1) = e q := by
  rw [d_eq,e_eq,mul_add,mul_one]

lemma d_pos (q : Nat.Primes) : 0 < d q := by
  rw [d_eq]; exact Nat.mul_pos (Nat.sub_pos_of_lt q.2.one_lt) q.2.pos

lemma d_mul (q : Nat.Primes) : d q * (q.val + 1) = e q * q.val := by
  rw [d_eq, e_eq]
  ring

lemma d_sq (q : Nat.Primes) : d q + q.val = q.val ^ 2 := by
  rw [sq_eq, ← d_add, add_assoc,Nat.sub_add_cancel q.2.one_lt.le]

open Polynomial in
lemma from_constant {k : Type} [Field k] [IsAlgClosed k]
    (i : k →+* K) {x : K} {n : ℕ} (hn : 0 < n) {a : k} (ha : x ^ n = i a) : x ∈ i.range :=
  (IsAlgClosed.splits _).mem_range_of_isRoot (X_pow_sub_C_ne_zero hn a)
    (by simp [IsRoot.def,ha])

namespace Root

variable (r : Root q K)

lemma ne : r.ζ ≠ 0 := r.prim.ne_zero (e_pos q).ne'

lemma sq : r.ζ ^ (q.val ^ 2) = r.ζ := by
  rw [sq_eq,pow_succ,r.prim.pow_eq_one,one_mul]

lemma twice : (r.ζ ^ q.val) ^ q.val = r.ζ :=
  by rw [← pow_mul, ← pow_two]; exact r.sq

lemma sep : r.ζ ≠ r.ζ ^ q.val :=
  fun h => q.2.one_lt.ne (r.prim.pow_inj (q.2.one_lt.trans (e_gt q))
    (e_gt q) ((pow_one _).trans h))

lemma step : IsPrimitiveRoot (r.ζ ^ (q.val-1)) (q.val+1) := r.prim.pow (e_pos q) (e_eq q)

lemma ratio : IsPrimitiveRoot (r.ζ / r.ζ ^ q.val) (q.val+1) := by
  rw [← inv_div, show r.ζ ^ q.val / r.ζ = r.ζ ^ (q.val-1) by rw
    [div_eq_iff r.ne, ← pow_succ, Nat.sub_add_cancel q.2.one_lt.le]]
  exact r.step.inv

def map {W : Type} [Field W] (i : K →+* W) : Root q W :=
  ⟨i r.ζ, r.prim.map_of_injective i.injective⟩

/-- N has companion form for the specified root. -/
def Companion (N : HQ q) : Prop :=
  ∃ b c : ℕ, (b : K) = r.ζ + r.ζ ^ q.val ∧ (c : K) = r.ζ ^ (q.val+1) ∧
    N 0 0 = 0 ∧ N 0 1 = -(c : ZMod q) ∧ N 1 0 = 1 ∧ N 1 1 = b

lemma companion [CharP K q] : ∃ N : HQ q, r.Companion N := by
  obtain ⟨b,hb⟩ := nat_of_frob (q := q) (x := r.ζ + r.ζ ^ q.val)
    (by rw [add_pow_char,r.twice,add_comm])
  obtain ⟨c,hc⟩ := nat_of_frob (q := q) (x := r.ζ ^ (q.val+1))
    (by rw [pow_succ,mul_pow,r.twice,mul_comm])
  have : (c : ZMod q) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff _ q.val,← CharP.cast_eq_zero_iff K,hc]
    exact pow_ne_zero _ r.ne
  exact ⟨Auto.GL2.of 0 (-c) 1 b (by simpa),b,c,hb,hc,rfl,rfl,rfl,rfl⟩

variable {r} {N : HQ q}

lemma Companion.map (h : r.Companion N) {W : Type} [Field W] (i : K →+* W) :
    (r.map i).Companion N := by
  obtain ⟨b,c,hb,hc,h⟩ := h
  exact ⟨b,c,by simpa [Root.map] using congrArg i hb,
    by simpa [Root.map] using congrArg i hc,h⟩

lemma Companion.singer [CharP K q] [IsAlgClosed K] (h : r.Companion N) : Singer N := by
  obtain ⟨b,c,hb,hc,h00,h01,h10,h11⟩ := h
  let := (ZMod.castHom (m := q) (dvd_refl q.val) K).toAlgebra
  let i := (IsAlgClosed.lift (R := ZMod q) (S := AlgebraicClosure (ZMod q)) (M := K)).toRingHom
  obtain ⟨x,hx⟩ := from_constant i (e_pos q) (r.prim.pow_eq_one.trans (map_one i).symm)
  refine ⟨x, IsPrimitiveRoot.of_map_of_injective (show IsPrimitiveRoot (i x) _ from
    hx.symm ▸ r.prim) i.injective, i.injective ?_, i.injective ?_⟩ <;>
    simp [Matrix.trace_fin_two,Matrix.det_fin_two,hx,h00,h01,h10,h11,hb,hc]

end Root

def first : Row q := ![1,0]

lemma pair {f g : Row q →+ K} (hx : f first = g first) (hy : f lastRow = g lastRow) : f = g := by
  apply DFunLike.ext
  intro t
  obtain ⟨a,b,rfl⟩ := row_span (s := first) last_ne_zero
    (fun a ha => by simpa [first,lastRow] using congrFun ha 0) t
  simp only [map_add,map_nsmul,hx,hy]

def p (a : K) (f : Row q →+ K) := f first + a * f lastRow

namespace Root

variable (r : Root q K)

lemma pair_p {f g : Row q →+ K}
    (hx : p r.ζ f = p r.ζ g)
    (hy : p (r.ζ ^ q.val) f = p (r.ζ ^ q.val) g) : f = g := by
  unfold p at *
  have he : f lastRow = g lastRow :=
    mul_left_cancel₀ (sub_ne_zero.mpr r.sep) (by linear_combination hx - hy)
  rw [he] at hx
  exact pair (add_right_cancel hx) he

/-- n inertia steps with deck action. -/
def turn (n : ℕ) (h : HQ q) (f : Row q →+ K) : Row q →+ K where
  toFun t := r.ζ ^ n * f (back h t)
  map_zero' := by rw [back_zero,map_zero,mul_zero]
  map_add' _ _ := by rw [back_add,map_add,mul_add]

lemma turn_apply (n) (h) (f : Row q →+ K) (t) :
    r.turn n h f t = r.ζ ^ n * f (back h t) := rfl

lemma turn_id (f : Row q →+ K) : r.turn 0 1 f = f := by
  apply DFunLike.ext
  simp [turn_apply,back_one]

lemma compose (n m : ℕ) (h g : HQ q) (f : Row q →+ K) :
    r.turn (n+m) (h*g) f = r.turn m g (r.turn n h f) := by
  apply DFunLike.ext
  intro t
  rw [turn_apply,turn_apply,turn_apply,back_mul,pow_add,mul_comm _ (r.ζ ^ m),mul_assoc]

variable {r} {N : HQ q}

private lemma step_pair (h : r.Companion N) (f : Row q →+ K) :
    p r.ζ (r.turn 1 N f) = p r.ζ f ∧
    p (r.ζ ^ q.val) (r.turn 1 N f) = (r.ζ / r.ζ ^ q.val) * p (r.ζ ^ q.val) f := by
  let g := r.turn 1 N f
  have he (t) : r.ζ * f t = g (back N⁻¹ t) := by
    simp [g,turn_apply, ← back_mul,back_one]
  obtain ⟨b,c,hb,hc,h00,h01,h10,h11⟩ := h
  have ex := he first
  have ey := he lastRow
  rw [show back N⁻¹ first = -(c • lastRow) from ?_,map_neg,map_nsmul,nsmul_eq_mul,hc,
      pow_succ] at ex
  rw [show back N⁻¹ lastRow = first + b • lastRow from ?_,map_add,map_nsmul,nsmul_eq_mul,hb] at ey
  · constructor
    · apply mul_left_cancel₀ r.ne
      unfold p
      linear_combination -ex - r.ζ * ey
    · rw [div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ r.ne)]
      unfold p
      linear_combination -ex - r.ζ ^ q.val * ey
  all_goals
    funext i
    fin_cases i <;>
      simp [back,first,lastRow,Matrix.vecMul,dotProduct,Fin.sum_univ_two,h00,h01,h10,h11]

lemma Companion.eigen (h : r.Companion N) (f : Row q →+ K) (i : ℕ) :
    p r.ζ (r.turn i (N^i) f) = p r.ζ f ∧
    p (r.ζ ^ q.val) (r.turn i (N^i) f) =
      (r.ζ / r.ζ ^ q.val)^i * p (r.ζ ^ q.val) f := by
  induction i with
  | zero => simp [turn_id]
  | succ i ih =>
    rw [pow_succ, compose,(step_pair h _).1,(step_pair h _).2,ih.1,ih.2,pow_succ',mul_assoc]
    exact ⟨rfl,rfl⟩

lemma Companion.period (h : r.Companion N) (f : Row q →+ K) :
    r.turn (e q) (N^(e q)) f = f := by
  apply r.pair_p (h.eigen f _).1
  rw [(h.eigen f _).2,e_eq,mul_comm (q.val-1),pow_mul,r.ratio.pow_eq_one,one_pow,one_mul]

end Root

lemma adjust {x y ζ : K} {n : ℕ} (hn : n ≠ 0) (h : x ^ n = y ^ n)
    (hp : IsPrimitiveRoot ζ n) : ∃ i : ℕ, x = ζ ^ i * y := by
  rcases eq_or_ne y 0 with rfl | hy
  · exact ⟨0, by simpa [hn] using h⟩
  have : NeZero n := ⟨hn⟩
  obtain ⟨i,_,hi⟩ := hp.eq_pow_of_pow_eq_one (ξ := x/y)
    (by rw [div_pow,h,div_self (pow_ne_zero _ hy)])
  exact ⟨i,by rw [hi,div_mul_cancel₀ _ hy]⟩

def moore (f : Row q →+ K) : K :=
  f first * (f lastRow)^q.val - f lastRow * (f first)^q.val

namespace Root

variable [CharP K q]

lemma fermat (r : Root q K) (f : Row q →+ K) :
    p r.ζ f ^ (q.val+1) - p (r.ζ ^ q.val) f ^ (q.val+1) =
      (r.ζ ^ q.val - r.ζ) * moore f := by
  simp only [p,pow_succ,add_pow_char,mul_pow,r.twice,moore]
  ring

lemma Companion.orbit {r : Root q K} {N : HQ q} (h : r.Companion N)
    {f g : Row q →+ K} (he : moore f = moore g)
    (hx : p r.ζ f = p r.ζ g) : ∃ i, r.turn i (N^i) f = g := by
  have hy := r.fermat f
  rw [he, ← r.fermat,hx,sub_right_inj] at hy
  obtain ⟨i,hi⟩ := adjust (Nat.succ_ne_zero _) hy.symm r.ratio
  exact ⟨i,r.pair_p ((h.eigen f i).1.trans hx) ((h.eigen f i).2.trans hi.symm)⟩

end Root

lemma parallel [CharP K q] {x y : K} (hy : y ≠ 0) (h : x*y^q.val = y*x^q.val) :
    ∃ n : ℕ, x = n • y := by
  have he : (x/y)^q.val = x/y := by
    rw [div_pow,div_eq_div_iff (pow_ne_zero _ hy) hy,h,mul_comm _ y]
  obtain ⟨n,hn⟩ := nat_of_frob he
  exact ⟨n,by rw [nsmul_eq_mul,hn,div_mul_cancel₀ _ hy]⟩

lemma last {f : Row q →+ K} (hf : Function.Injective f) : f lastRow ≠ 0 :=
  (map_ne_zero_iff _ hf).mpr last_ne_zero

lemma moore_ne [CharP K q] {f : Row q →+ K} (hf : Function.Injective f) : moore f ≠ 0 := by
  intro h
  obtain ⟨n,hn⟩ := parallel (last hf) (sub_eq_zero.mp h)
  rw [← map_nsmul] at hn
  simpa [first,lastRow] using congrFun (hf hn) 0

namespace Root

open Auto.GL2 (upper)

variable (r : Root q K)

lemma period_scalar (f : Row q →+ K) :
    r.turn ((q.val-1)*(q.val+1)) 1 f = f := by
  apply DFunLike.ext
  simp [turn_apply,back_one, ← e_eq,r.prim.pow_eq_one]

lemma period_unipotent (f : Row q →+ K) :
    r.turn 0 (upper 1 ^ q.val) f = f := by
  rw [← Auto.GL2.upper_nsmul,nsmul_eq_mul,mul_one,CharP.cast_eq_zero,
      Auto.GL2.upper_zero,turn_id]

variable [CharP K q] {f g : Row q →+ K}

lemma orbit_unipotent (hf : Function.Injective f) (he : moore f = moore g)
    (hx : f lastRow = g lastRow) : ∃ i : ℕ, r.turn 0 (upper 1 ^ i) f = g := by
  obtain ⟨i,hi⟩ := parallel (x := f first - g first) (last hf) (by
    unfold moore at he
    rw [← hx] at he
    rw [sub_pow_char]
    linear_combination he)
  refine ⟨i,?_⟩
  rw [← Auto.GL2.upper_nsmul,nsmul_eq_mul,mul_one]
  apply pair <;> rw [turn_apply,pow_zero,one_mul]
  · rw [show back (upper (i : ZMod q)) first = first - i • lastRow by
          funext j
          fin_cases j <;>
            simp [back,first,lastRow,Matrix.vecMul,dotProduct,Fin.sum_univ_two],
        map_sub,map_nsmul, ← hi,sub_sub_cancel]
  · rw [show back (upper (i : ZMod q)) lastRow = lastRow by
          funext j
          fin_cases j <;> simp [back,lastRow,Matrix.vecMul,dotProduct,Fin.sum_univ_two],hx]

lemma orbit_scalar (hf : Function.Injective f) (hg : Function.Injective g)
    (he : moore f = moore g)
    (hx : f first / f lastRow = g first / g lastRow) :
    ∃ i, r.turn ((q.val-1)*i) 1 f = g := by
  let a := g lastRow / f lastRow
  have hy : a * f lastRow = g lastRow := div_mul_cancel₀ _ (last hf)
  have hx' : a * f first = g first := by
    apply mul_right_cancel₀ (last hf)
    rw [mul_comm a,mul_assoc,hy]
    exact (div_eq_div_iff (last hf) (last hg)).mp hx
  have hp : a ^ (q.val+1) = 1 := by
    apply mul_right_cancel₀ (moore_ne hf)
    rw [one_mul]
    nth_rw 2 [he]
    rw [moore,moore, ← hx', ← hy,mul_pow,mul_pow,pow_succ]
    ring
  obtain ⟨i,_,hi⟩ := r.step.eq_pow_of_pow_eq_one hp
  exact ⟨i,pair (by rw [turn_apply,pow_mul,hi,back_one,hx'])
    (by rw [turn_apply,pow_mul,hi,back_one,hy])⟩

end Root
end DL

namespace DL

/-- Affine q-linearized equation for the residue labeling.

We think of V as the (scaled) deformation parameter. -/
structure Profile (q : Nat.Primes) (k : Type) [Field k] {E : Type} [Field E] [Algebra k E]
    (V : E) where
  z : Row q →+ E
  injective : Function.Injective z
  a : k
  b : k
  hb : b ≠ 0
  equation : ∀ t, z t ^ (q.val^2) + V * algebraMap k E b * z t ^ q.val +
    algebraMap k E a * z t = 0

namespace Profile

variable {q : Nat.Primes} {k E W : Type} [Field k] [Field E] [Field W]
    [Algebra k E] [Algebra k W]

variable {V : E} (D : Profile q k V) (r : Root q k)

/-- Matching condition between embeddings. -/
def Match (n : ℕ) (h : HQ q) (i j : E →ₐ[k] W) : Prop :=
  ∀ t, algebraMap k W r.ζ ^ n * i (D.z (back h t)) = j (D.z t)

def coord (i : E →ₐ[k] W) : Row q →+ W :=
  i.toLinearMap.toAddMonoidHom.comp D.z

lemma mem_eq (i : E →ₐ[k] W) (t : Row q) :
    (D.coord i t) ^ (q.val^2) + i V * algebraMap k W D.b * (D.coord i t) ^ q.val +
      algebraMap k W D.a * (D.coord i t) = 0 := by
  simpa only [map_add,map_pow,map_mul,map_zero,AlgHom.commutes] using! congrArg i (D.equation t)

lemma inj (i : E →ₐ[k] W) : Function.Injective (D.coord i) :=
  i.injective.comp D.injective

lemma match_turn (n h) (i j : E →ₐ[k] W) :
    D.Match r n h i j ↔
    (r.map (algebraMap k W)).turn n h (D.coord i) = D.coord j :=
  ⟨fun h => DFunLike.ext _ _ h,fun h => DFunLike.congr_fun h⟩

variable {D r} in
lemma Match.coordinate {n h} {i j : E →ₐ[k] W} (hm : D.Match r n h i j) :
    (algebraMap k W r.ζ ^ n) ^ d q * i V = j V := by
  let A := algebraMap k W r.ζ ^ n
  let t := back h lastRow
  have ha : A ^ (q.val ^ 2) = A := by
    dsimp only [A]
    rw [pow_right_comm, ← map_pow, r.sq]
  have hz : D.coord j lastRow = A * D.coord i t := (hm lastRow).symm
  apply mul_right_cancel₀ (mul_ne_zero ((map_ne_zero (algebraMap k W)).mpr D.hb)
    (pow_ne_zero q.val (last (D.inj j))))
  have he := D.mem_eq j lastRow
  rw [hz,mul_pow,mul_pow,ha] at he
  have he' : A ^ d q * A ^ q.val = A := by rw [← pow_add,d_sq,ha]
  rw [hz,mul_pow]
  change A ^ d q * _ * _ = _
  linear_combination A * (D.mem_eq i t) - he +
    i V * algebraMap k W D.b * (D.coord i t)^q.val * he'

lemma moore_constant [CharP k q] [IsAlgClosed k] : moore D.z ∈ (algebraMap k E).range := by
  have : CharP E q := CharP.of_ringHom_of_ne_zero (algebraMap k E) q q.2.ne_zero
  apply from_constant _ (Nat.sub_pos_of_lt q.2.one_lt) (a := D.a)
  apply mul_right_cancel₀ (moore_ne D.injective)
  rw [← pow_succ,Nat.sub_add_cancel q.2.one_lt.le,moore,sub_pow_char,mul_pow,mul_pow,
    ← pow_mul, ← pow_mul, ← sq]
  linear_combination D.z first ^ q.val * D.equation lastRow -
    D.z lastRow ^ q.val * D.equation first

lemma moore_coord (i : E →ₐ[k] W) : moore (D.coord i) = i (moore D.z) := by
  rw [moore,moore,map_sub,map_mul,map_mul,map_pow,map_pow]
  rfl

lemma moore_eq [CharP k q] [IsAlgClosed k] (i j : E →ₐ[k] W) :
    moore (D.coord i) = moore (D.coord j) := by
  obtain ⟨c,hc⟩ := D.moore_constant
  rw [moore_coord,moore_coord, ← hc,AlgHom.commutes,AlgHom.commutes]

/-- The two matching conditions used for a sum up to period c. -/
structure Test (c n : ℕ) (h : HQ q) : Prop where
  pos : 0 < c
  cycle : ∀ {W : Type} [Field W] [Algebra k W] (i : E →ₐ[k] W),
    D.Match r (n*c) (h^c) i i
  parameter : ∃ p : E, ∀ {W : Type} [Field W] [Algebra k W]
    (i j : E →ₐ[k] W), i p = j p → ∃ m, D.Match r (n*m) (h^m) i j

variable [CharP k q] [IsAlgClosed k]

lemma unipotent : D.Test r q.val 0 (Auto.GL2.upper 1) where
  pos := q.2.pos
  cycle {W} _ _ i := by rw [zero_mul, match_turn]; exact Root.period_unipotent _ _
  parameter := by
    refine ⟨D.z lastRow, fun {W} _ _ i j he => ?_⟩
    have : CharP W q := CharP.of_ringHom_of_ne_zero (algebraMap k W) q q.2.ne_zero
    simp only [match_turn,zero_mul]
    exact Root.orbit_unipotent _ (D.inj i) (D.moore_eq i j) he

lemma scalar : D.Test r (q.val+1) (q.val-1) 1 where
  pos := Nat.succ_pos _
  cycle {W} _ _ i := by rw [one_pow, match_turn]; exact Root.period_scalar _ _
  parameter := by
    refine ⟨D.z first / D.z lastRow, fun {W} _ _ i j he => ?_⟩
    have : CharP W q := CharP.of_ringHom_of_ne_zero (algebraMap k W) q q.2.ne_zero
    simp only [match_turn,one_pow]
    rw [map_div₀,map_div₀] at he
    exact Root.orbit_scalar _ (D.inj i) (D.inj j) (D.moore_eq i j) he

lemma torus {N : HQ q} (h : r.Companion N) : D.Test r (e q) 1 N where
  pos := e_pos q
  cycle {W} _ _ i := by rw [one_mul,match_turn]; exact (h.map _).period _
  parameter := by
    refine ⟨p (algebraMap k E r.ζ) D.z, fun {W} _ _ i j he => ?_⟩
    have : CharP W q := CharP.of_ringHom_of_ne_zero (algebraMap k W) q q.2.ne_zero
    simp only [match_turn,one_mul]
    simp only [p,map_add,map_mul,AlgHom.commutes] at he
    exact (h.map _).orbit (D.moore_eq i j) he

end Profile
end DL
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad
