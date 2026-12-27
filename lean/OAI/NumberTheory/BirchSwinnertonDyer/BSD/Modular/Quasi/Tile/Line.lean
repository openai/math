module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.Tile.Paint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.Tile.Piece
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.Vectors

/-!
Local variation of paint on a matrix-entry progression.

Pick a prime p in S to single out. With step size L divisible
enough (depending only on K,S,U), a line of weights reduces to
sampling the symbol on an affine rank-one line at p; all other
primes disappear thanks to level invariance and matching columns.
The line carries a translation implemented by the right action of
one shallow element.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi

namespace Tile

open Matrix

open Auto

variable {s : Spec} {q r : Nat.Primes} {A : Type*} [AddCommGroup A]
variable {X : Raw A} {k k' : Khat} {M N B : Mat} {x y : Vec}

/-- A one-parameter line through the identity whose affine
shift of parameter acts by a fixed right translation. -/
structure Spray (K : Level) (p : Nat.Primes) where
  b : ℤ_[p]
  deep : (p.val:ℤ_[p])^2 ∣ b-1
  fn : ℤ_[p] → GL2 ℤ_[p]
  shift (t) : fn (b*t+1) = fn t * fn 1
  mem (t) : fn t ∈ (K p).sub
  cont (i j : Fin 2) : Continuous (fun t => fn t i j)

variable {K : Level}

open Filter Topology


theorem Spray.eventually_eq (z : Spray K q) (X : Raw A) (t : ℤ_[q]) :
    ∀ᶠ u in 𝓝 t, hereK q (z.fn u) • X = hereK q (z.fn t) • X := by
  obtain ⟨K₁,h⟩ := X.smooth
  obtain ⟨n,hn⟩ := (K₁ q).exists_ball_le
  have hq : 0 < (q.val:ℝ) := by exact_mod_cast q.property.pos
  have e (i j) : ∀ᶠ u in 𝓝 t, dist (z.fn u i j) (z.fn t i j) < (q.val:ℝ)⁻¹ ^ n :=
    (z.cont i j).continuousAt.eventually (Metric.ball_mem_nhds _ (by positivity))
  filter_upwards [eventually_all.mpr (fun i => eventually_all.mpr (e i))] with u hu
  have hr : reduceKn q n (z.fn u) = reduceKn q n (z.fn t) := by
    rw [reduceKn_eq_norm]
    intro i j
    have v := (hu i j).le
    rwa [dist_eq_norm] at v
  have hv := (h.here q).mono hn ((z.fn t)⁻¹ * z.fn u) (by rw [LocalLevel.mem_ball,map_mul,
    map_inv,hr,inv_mul_cancel])
  rw [map_mul,map_inv,mul_smul, inv_smul_eq_iff] at hv
  exact hv

def depth (K : Level) (q : Nat.Primes) : ℕ := (K q).exists_ball_le.choose + 2

private theorem deep_ball (K : Level) (q) : LocalLevel.ball q (depth K q) ≤ K q := by
  apply le_trans _ (K q).exists_ball_le.choose_spec
  apply LocalLevel.ball_anti
  exact Nat.le_add_right ..

def stride (s : Spec) (K : Level) : ℕ :=
  2 * ∏ q ∈ s.S ∪ s.U, q.val ^ depth K q

theorem two_stride : 2 ∣ stride s K := dvd_mul_right ..

instance : NeZero (stride s K) :=
  ⟨mul_ne_zero (by decide) (Finset.prod_ne_zero_iff.mpr (fun q _ => pow_ne_zero _ q.property.ne_zero))⟩

private theorem stride_dvd (K) (h : q ∈ s.S ∪ s.U) :
    2*q.val^depth K q ∣ stride s K :=
  mul_dvd_mul_left _ (Finset.dvd_prod_of_mem _ h)

private theorem q_stride (h : q ∈ s.U) : q.val ∣ stride s K := by
  apply dvd_trans _ (stride_dvd K (Finset.mem_union_right _ h))
  exact dvd_mul_of_dvd_right (dvd_pow_self _ (by unfold depth; omega)) _

private theorem det_dvd {H : Sq ℤ_[q]} (h : ‖(2:ℚ_[q])‖ ≤ ‖(H.det:ℚ_[q])‖) :
    H.det ∣ 2 := by
  have hp : 0 < ‖(H.det:ℚ_[q])‖ := lt_of_lt_of_le (norm_pos_iff.mpr (by norm_num)) h
  refine ⟨⟨2/(H.det:ℚ_[q]), by rw [norm_div]; exact (div_le_one hp).mpr h⟩, ?_⟩
  apply PadicInt.ext
  push_cast
  rw [mul_div_cancel₀ _ (norm_pos_iff.mp hp)]
  exact map_ofNat PadicInt.Coe.ringHom _

private theorem rank_one (D : Sq ℤ_[q]) (h : D.det = 0) :
    D*D = D.trace • D := by
  rw [det_fin_two] at h
  ext i j; rw [mul_apply, Fin.sum_univ_two,trace,Fin.sum_univ_two,Matrix.smul_apply,
    smul_eq_mul,diag_apply,diag_apply]
  have f (i : Fin 2) : i=0 ∨ i=1 := by omega
  rcases f i with rfl|rfl <;> rcases f j with rfl|rfl
  · linear_combination -h
  · ring
  · ring
  · linear_combination -h

private def bump (K : Level) (q : Nat.Primes) : ℤ_[q] :=
  (q.val:ℤ_[q]) ^ depth K q

private theorem spray (D : Sq ℤ_[q]) (h : D.det = 0) :
    ∃ z : Spray K q, ∀ t, (z.fn t).mat = 1 + (t*bump K q) • D := by
  let b := bump K q
  let T (t) := 1 + (t*b) • D
  have unit (t) : IsUnit (T t).det := by
    apply (mod_nonzero_iff_unit _).mp
    have zero : PadicInt.toZMod b = 0 :=
      (mod_eq_zero _).mpr (dvd_pow_self _ (by unfold depth; omega))
    have : red q (T t) = 1 := by
      dsimp only [T]
      rw [map_add,map_one]
      apply add_eq_left.mpr
      ext i j; change PadicInt.toZMod ((t*b)*D i j) = 0
      simp [zero]
    rw [PadicInt.toZMod.map_det, ← red, this, det_one]; simp
  refine ⟨⟨1+b*D.trace, ?_, fun t => GL2.mk _ (unit t), ?_, ?_, ?_⟩, fun _ => rfl⟩
  · rw [add_sub_cancel_left]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (Nat.le_add_left ..)) _
  · intro t
    apply GL2.mat_injective
    rw [GL2.mat_mul]
    change T _ = T _ * T _
    unfold T
    rw [one_mul b,add_mul (1:Sq ℤ_[q]),one_mul,mul_add ((t*b) • D),mul_one,smul_mul_assoc,Matrix.mul_smul,
      rank_one D h, smul_smul,smul_smul, ← add_smul,add_assoc (1:Sq ℤ_[q]), ← add_smul]
    congr 2
    ring
  · intro t
    apply LocalLevel.le_def.mp (deep_ball _ _)
    rw [LocalLevel.mem_ball]
    apply GL2.mat_injective
    let f := PadicInt.toZModPow (p:=q.val) (depth K q)
    have zero : f b = 0 := (mod_pow_eq_zero ..).mpr dvd_rfl
    change f.mapMatrix (T t) = 1
    rw [show T t = 1 + (t*b) • D by rfl,map_add,map_one]
    apply add_eq_left.mpr
    ext i j; change f ((t*b)*D i j) = 0
    simp [zero]
  · intro i j
    change Continuous (fun t => (1:Sq ℤ_[q]) i j + (t*b)*D i j)
    fun_prop

private def unitEntry (R : Type*) [CommRing R] (i : Ix) : Sq R :=
  single i.1 i.2 1

private theorem det_unitEntry (R : Type*) [CommRing R] (i) : (unitEntry R i).det = 0 := by
  obtain ⟨i,j⟩ := i
  rw [det_fin_two]
  fin_cases i <;> fin_cases j <;> simp [unitEntry,single]

private theorem line_cast (R : Type*) [CommRing R] (L M i n) :
    castM R (Piece.line L M i n) = castM R M + ((L:R)*n) • unitEntry R i := by
  rw [Piece.line,map_add]
  congr 1
  ext a b
  by_cases h : i.1=a ∧ i.2=b <;> simp [unitEntry,single,h]

variable {g : Auto.G}

private theorem frame_line (K : Level) (hg : Candidate s k M g) (i) (h : q ∈ s.S) :
    ∃ z : Spray K q, ∀ n : ℤ, frame q k M * (z.fn n).mat =
      frame q k (Piece.line (stride s K) M i n) := by
  let H := frame q k M
  have size : ‖(2:ℚ_[q])‖ ≤ ‖(H.det:ℚ_[q])‖ := by
    rw [← inc_det, inc_frame, ← hg.exactAt q h, GL2.det_mat]
    exact hg.bound q h
  obtain ⟨a,ha⟩ := det_dvd size
  obtain ⟨l,hl⟩ := stride_dvd K (Finset.mem_union_left _ h)
  let D := (a*l) • (H.adjugate * (unitEntry _ i * (k q).mat))
  have det : D.det = 0 := by simp [D,det_mul,det_unitEntry]
  obtain ⟨z,hz⟩ := spray (K:=K) D det
  refine ⟨z,fun n => ?_⟩
  change H * _ = _
  rw [hz,mul_add,mul_one,frame,line_cast,add_mul]
  congr 1
  dsimp only [D]
  rw [smul_mul_assoc, Matrix.mul_smul, Matrix.mul_smul, ← mul_assoc H,
    mul_adjugate, smul_mul_assoc, one_mul, smul_smul, smul_smul,hl]
  congr 1
  unfold bump
  push_cast
  rw [ha]
  ring

private theorem candidate_line (hg : Candidate s k M g) (i n) (t : Khat)
    (hs : ∀ q ∈ s.S, frame q k M * (t q).mat = frame q k (Piece.line (stride s K) M i n))
    (ha : ∀ q ∉ s.S, t q = 1) :
    Candidate s k (Piece.line (stride s K) M i n) (g * includeG t) := by
  constructor
  · intro q h
    rw [Auto.G.mul_apply, ← GL2.det_mat, GL2.mat_mul, det_mul, includeG_apply, norm_mul,
      det_unit,mul_one,GL2.det_mat]
    exact hg.bound q h
  · intro q h
    rw [← inc_frame, ← hs q h, map_mul, inc_frame, Auto.G.mul_apply, GL2.mat_mul, hg.exactAt q h]
    rfl
  · intro q h
    have eq : (stride s K : ZMod q) = 0 :=
      (ZMod.natCast_eq_zero_iff ..).mpr (q_stride h)
    rw [Auto.G.mul_apply,includeG_apply,ha q (not_S h),map_one,mul_one,shadow,line_cast,
      eq,zero_mul,zero_smul,add_zero]
    exact hg.column q h
  · intro q h h'
    rw [Auto.G.mul_apply,includeG_apply,ha q h,map_one,mul_one]
    exact hg.other q h h'

/-- All primes at once. Isolate a distinguished component q. -/
private theorem transport (K) (hg : Candidate s k M g) (i) (h : q ∈ s.S) :
    ∃ z : Spray K q, ∀ n : ℤ, ∃ t : Khat,
      Candidate s k (Piece.line (stride s K) M i n) (g * includeG t) ∧
      t q = z.fn n ∧ (∀ r ∈ s.S, t r ∈ (K r).sub) ∧ (∀ r ∉ s.S, t r = 1) := by
  choose z hz using fun r (hr : r ∈ s.S) => frame_line K hg i hr
  refine ⟨z q h, fun n => ?_⟩
  let t (r) := if hr : r ∈ s.S then (z r hr).fn n else 1
  have away (r) (hr : r ∉ s.S) : t r = 1 := _root_.dite_eq_right hr
  exact ⟨t, candidate_line hg _ _ _ (fun r hr => by simpa [t,hr] using hz r hr n) away,
    _root_.dite_eq_left h, fun r hr => by simpa [t,hr] using (z r hr).mem n, away⟩

private theorem line_back (L M i n) :
    Piece.line L (Piece.line L M i n) i (-n) = M := by
  ext a b
  by_cases h : i.1=a ∧ i.2=b <;> simp [Piece.line,single,h]

theorem paint_line (hX : Tuned s X) (h : q ∈ s.S)
    (fixed : ∀ r ∈ s.S, r ≠ q → FixedAt r (K r) X)
    (k : Khat) (M : Mat) (i : Ix) :
    (∀ n, paint s X k (Piece.line (stride s K) M i n) = 0) ∨
      ∃ (z : Spray K q) (g : Auto.G), ∀ n : ℤ,
        paint s X k (Piece.line (stride s K) M i n) =
          (hereK q (z.fn n) • X) g (1:ℚ) (-1:ℚ) := by
  by_cases hg : ∃ g, Candidate s k M g
  swap
  · left; intro n
    by_contra hn
    obtain ⟨_,h'⟩ := paint_ne _ _ hn
    obtain ⟨_,t⟩ := transport K h' i h
    obtain ⟨_,e,_⟩ := t (-n)
    rw [line_back] at e
    exact hg ⟨_,e⟩
  obtain ⟨g,hg⟩ := hg
  obtain ⟨z,hz⟩ := transport K hg i h
  right
  refine ⟨z,g,fun n => ?_⟩
  obtain ⟨t,ht,e,hs,ha⟩ := hz n
  rw [ht.paint_eq hX, ← Auto.G.here_mul_away (includeG t) q, includeG_apply, ← mul_assoc,
    Raw.translate_apply, ← e]
  refine shift (local_global _ (fun r => ?_)) _ _ _
  rcases eq_or_ne r q with rfl|hne
  · simp
  rw [Auto.G.away_ne _ hne,includeG_apply]
  by_cases hr : r ∈ s.S
  · exact fixed r hr hne _ (hs r hr)
  · simp [ha r hr]

open Polynomial in
/-- Characteristic zero level-fixed special case. -/
theorem paint_piece {F : Type*} [Field F] [CharZero F]
    {Y : Raw F} (hY : Tuned s Y) (hf : Fixed K Y) (k : Khat) :
    paint s Y k ∈ Piece F (stride s K) 0 := by
  obtain ⟨w,hw,e⟩ := Piece.interpolate (L:=stride s K) (d:=0)
    (fun M c => paint s Y k M = c) (fun M => ⟨_,rfl⟩) (by
      intro M i p hp hp' n
      have h := hp' 0 le_rfl
      rw [eq_C_of_natDegree_eq_zero (by omega : p.natDegree = 0), eval_C] at h ⊢
      rcases paint_line hY s.two (fun r _ _ => hf.here r) k M i with g|⟨z,g,e⟩
      · rw [← h,g,g]
      · rw [← h,e,e,hf.here _ _ (z.mem _),hf.here _ _ (z.mem _)])
  rw [funext e]
  exact hw

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.Tile
