module

public import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Almanac
import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Sand
import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Lists
import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Ice

/-!
# Geometry after extraction

The aggregate price of the contact wires forces each tip pair distance
to be exact. Propagate using doubling and convexity (invariance
along two parallel geodesics).
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.TPM

open WithLp
open OAI.NumberTheory.EllipticRank.Star (Tripod Hub)
open OAI.NumberTheory.EllipticRank.Star
open OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.Transcendence.Tensor

variable {S K X : Type} [Field K] [Finite X] [MetricSpace S] [Zero S] [SMul ℝ S]

namespace Sand

variable (q : Sand S K)

def dot (i : Ray) (x : S) (a : ℝ) : Pages S := (i,toLp _ (x,a))

lemma horiz (i : Ray) (x y : S) (a : ℝ) :
    q.ice.dist (dot i x a) (dot i y a) = dist x y := by
  rw [dot,dot,q.flat, ← sq_eq_sq₀ dist_nonneg dist_nonneg, Duet.dist_sq]
  simp

lemma vert (i : Ray) (x : S) (a b : ℝ) :
    q.ice.dist (dot i x a) (dot i x b) = |a-b| := by
  rw [dot,dot,q.flat, ← Real.dist_eq, ← sq_eq_sq₀ dist_nonneg dist_nonneg, Duet.dist_sq]
  simp

lemma via (w x y z : Pages S) :
    q.ice.dist w z ≤ q.ice.dist w x + q.ice.dist x y + q.ice.dist y z :=
  (q.ice.dist_triangle w y z).trans (add_le_add (q.ice.dist_triangle w x y) le_rfl)

lemma across (i j : Ray) (x : S) (a b : ℝ) :
    q.ice.dist (dot i x a) (dot j x b) ≤ |a| + |b| := by
  have e : q.ice.dist (dot i x 0) (dot j x 0) = 0 := q.stitch ..
  simpa [vert,e] using q.via (dot i x a) (dot i x 0) (dot j x 0) (dot j x b)

lemma contact {i j : Ray} (ne : i ≠ j) :
    q.ice.dist (tip i) (tip j) = 2 := by
  have le : ∀ e ∈ (Finset.univ : Finset Edge),
      q.ice.dist (tip e.1.1) (tip e.1.2) ≤ 2 :=
    fun _ _ => (q.across ..).trans (by norm_num)
  refine (Finset.sum_eq_sum_iff_of_le le).mp
    (le_antisymm (Finset.sum_le_sum le) ?_) ⟨(i,j),ne⟩ (Finset.mem_univ _)
  simpa [Nat.card_eq_fintype_card] using q.tips

lemma dbl_dist (x y : Pages S) :
    q.ice.dist (dilate 2 x) (dilate 2 y) = 2 * q.ice.dist x y := by
  rw [← q.ice.pull_dist, QPrice.dist, QPrice.dist, QPrice.width, QPrice.width,
    QPrice.pull_real, q.dbl, mul_div_assoc]

variable (h : Charts S)
include h

lemma tips_pow {i j : Ray} (ne : i ≠ j) (x : S) (n : ℕ) :
    q.ice.dist (dot i x (2^n)) (dot j x (2^n)) = 2 * 2^n := by
  obtain ⟨_,_,_,_,f,hf,hz,_,⟨v,rfl⟩,-⟩ := h x x
  refine (q.ice.parallel_dist
    (fun v => dot i (f v) (2^n)) (fun v => dot j (f v) (2^n)) 1
    (fun _ _ => by rw [q.horiz,hf.dist_eq,mul_one])
    (fun _ _ => by rw [q.horiz,hf.dist_eq,mul_one]) _
    (fun _ => q.across ..) v 0).trans ?_
  rw [hz]
  induction n with
  | zero =>
    rw [pow_zero,mul_one]
    exact q.contact ne
  | succ n ih =>
    have e (k : Ray) : dot k (0:S) (2*2^n) = dilate 2 (dot k 0 (2^n)) :=
      Prod.ext rfl (ofLp_injective _ (Prod.ext (h.smul_zero zero_le_two).symm rfl))
    rw [pow_succ',e,e,q.dbl_dist,ih]

lemma opposite {i j : Ray} (ne : i ≠ j) (x : S) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    q.ice.dist (dot i x a) (dot j x b) = a + b := by
  refine le_antisymm ((q.across ..).trans (by rw [abs_of_nonneg ha, abs_of_nonneg hb])) ?_
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (max a b) one_lt_two
  obtain ⟨u,w⟩ := max_le_iff.mp hn.le
  have g := q.via (dot i x (2^n)) (dot i x a) (dot j x b) (dot j x (2^n))
  rw [q.tips_pow h ne, q.vert, q.vert, abs_of_nonneg (sub_nonneg.mpr u),
    abs_of_nonpos (sub_nonpos.mpr w)] at g
  linarith only [g]

def place (x : S) (r : Tripod) : Pages S := dot r.dir x r.radius

lemma fiber (x : S) (r s : Tripod) :
    q.ice.dist (place x r) (place x s) = dist r s := by
  rw [place, place, Hub.dist_eq]
  split
  · rename_i e; rw [e,q.vert]
  · rename_i ne; exact q.opposite h ne x r.radius_nonneg s.radius_nonneg

omit h in
lemma square_of_eq (x y : S) {r s : Tripod} (e : r.dir = s.dir) :
    q.ice.dist (place x r) (place y s) ^ 2 = dist x y ^ 2 + dist r s ^ 2 := by
  rw [place,place,e,dot,dot,q.flat,Duet.dist_sq,Hub.dist_eq,ite_eq_left e]
  rfl

lemma square (x y : S) (r s : Tripod) :
    q.ice.dist (place x r) (place y s) ^ 2 = dist x y ^ 2 + dist r s ^ 2 := by
  obtain ⟨i,j,ne,⟨a,rfl⟩,b,rfl⟩ := Hub.pair_line r s
  have d := (Hub.isometry_line ne).dist_eq
  let f (x : S) (a t : ℝ) := place x (Hub.line i j (a+t))
  have df (x a) (u v) : q.ice.dist (f x a u) (f x a v) = dist u v * 1 := by
    unfold f; rw [q.fiber h,d,dist_add_left,mul_one]
  have le (t) : q.ice.dist (f x a t) (f y b t) ≤ dist a b + dist x y := by
    refine (q.ice.dist_triangle _ (f x b t) _).trans ?_
    unfold f; rw [q.fiber h,d,dist_add_right,place,place,q.horiz]
  obtain ⟨t,ha,hb⟩ : ∃ t, 0 < a+t ∧ 0 < b+t := by
    obtain ⟨t,ht⟩ := exists_gt (max (-a) (-b))
    exact ⟨t,by simpa [neg_lt_iff_pos_add'] using ht⟩
  have eq := q.ice.parallel_dist _ _ 1 (df x a) (df y b) _ le 0 t
  simp only [f, add_zero] at eq
  rw [eq,q.square_of_eq,d,d,dist_add_right]
  rw [Hub.line_nonneg i j ha.le, Hub.line_nonneg i j hb.le,
    Hub.dir_ray i ha, Hub.dir_ray i hb]

def placard (z : Duet S Tripod) := place z.fst z.snd

def sheet : Ice (Duet S Tripod) K := q.ice.pull placard

lemma geom (x y : Duet S Tripod) : q.sheet.dist x y = dist x y := by
  rw [← sq_eq_sq₀ (q.sheet.dist_nonneg ..) dist_nonneg,
    sheet, QPrice.pull_dist, Duet.dist_sq]
  exact q.square h ..

omit h in
lemma roster : Lists (dist 0) q.sheet := by
  refine Lists.pull q.lists (fun _ => dist_nonneg) placard fun x => le_of_eq ?_
  rw [rad,dist_comm,dist_comm 0,
    ← sq_eq_sq₀ dist_nonneg dist_nonneg, Duet.dist_sq, Duet.dist_sq x]
  change dist x.fst 0 ^ 2 + dist x.snd.radius 0 ^ 2 =
    dist x.fst 0 ^ 2 + dist x.snd 0 ^ 2
  simp [Hub.dist_zero]

omit h [MetricSpace S] [Zero S] in
lemma placard_dbl :
    (@placard S) ∘ ((2:ℝ) • ·) = dilate 2 ∘ placard := by
  funext x
  let y := Hub.ray x.snd.dir (2*x.snd.radius)
  refine Prod.ext (show y.dir = x.snd.dir from ?_)
    (ofLp_injective _ (Prod.ext rfl (Hub.radius_ray _ (mul_nonneg zero_le_two x.snd.radius_nonneg))))
  rcases x.snd.radius_nonneg.eq_or_lt with e|e
  · simp [y, Hub.radius_eq_zero.mp e.symm]
  · exact Hub.dir_ray _ (mul_pos zero_lt_two e)

lemma twos (L : Layout (Duet S Tripod) X) (T) (n : ℕ) :
    q.sheet.real (L.map (((2:ℝ)^n) • ·)) T = 2^n * q.sheet.real L T := by
  have hh := h.prod Charts.tripod
  induction n with
  | zero =>
    rw [pow_zero, one_mul, show ((1:ℝ) • ·) = id from funext hh.one, Layout.map_id]
  | succ n ih =>
    rw [pow_succ', show (((2:ℝ)*2^n) • ·) = ((2:ℝ) • ·) ∘ (((2:ℝ)^n) • ·) from
      funext (hh.mul zero_le_two (by positivity)), Layout.map_comp, mul_assoc, ← ih]
    generalize L.map (((2:ℝ)^n) • ·) = M
    rw [sheet,QPrice.pull_real,QPrice.pull_real,
      ← Layout.map_comp,placard_dbl,Layout.map_comp,q.dbl]

lemma hom (L : Layout (Duet S Tripod) X) (T) {r : ℝ} (hr : 0 < r) :
    q.sheet.real (L.map (r • ·)) T = r * q.sheet.real L T := by
  have hh := h.prod Charts.tripod
  refine q.sheet.hom_of_nat (q.geom h) hh T ?_ L hr
  intro n hn M
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (n : ℝ) one_lt_two
  have hnp : 0 < (n:ℝ) := by exact_mod_cast hn
  exact (div_le_iff₀' hnp).mp
    ((q.sheet.radial_mono (q.geom h) hh M T hnp (hnp.trans hk) hk.le).trans
      ((div_le_iff₀' (hnp.trans hk)).mpr (q.twos h M T k).le))

end Sand

public theorem grow (build : AlmanacThm) : Grow := by
  intro K _ _ _ S _ _ _ h ready
  obtain ⟨a⟩ := build K S h ready
  obtain ⟨q⟩ := a.sand
  exact ⟨⟨q.sheet,q.geom h,q.hom h⟩,q.roster⟩

end OAI.NumberTheory.BSD.RADCOM.TPM
