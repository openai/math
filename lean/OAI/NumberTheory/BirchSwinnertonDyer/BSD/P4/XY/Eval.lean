module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XY.Packet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Spine

/-!
# Evaluating a packet

Compare both decodes in the real gauge. First get rid of the
integral retraction error by rounding modulo the long dyadic code.
Then compare windows after applying the evaluation row, via the
intermediate t-prefix for Y.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XY
open _root_.CategoryTheory CategoryTheory Filter P2 Log Bead Y P5.Lie

section Slow

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {p : Nat.Primes} {a b c : ℕ → Type}
  [∀ n, Finite (a n)] [∀ n, Finite (b n)] [∀ n, Fintype (c n)]

/-- Pay negligible at sublinear log-radius in k. -/
def Slow (O : Ops p) (k : ℕ → ℕ) (X : ∀ n, Matrix (a n) (b n) O.R) : Prop :=
  ∀ ⦃ε : ℝ⦄, 0 < ε → O.Achieves id X (fun n => ε * k n)

variable {O : Ops p} [O.Laws] {k : ℕ → ℕ}
  {X Y : ∀ n, Matrix (a n) (b n) O.R}
  {S : ∀ n, Matrix (a n) (c n) O.R}
  {T : ∀ n, Matrix (c n) (b n) O.R}

lemma Slow.mul (hs : Slow O k S) (ht : Slow O k T) :
    Slow O k (fun n => S n * T n) :=
  fun _ h => (hs (half_pos h)).mul (ht (half_pos h)) (.of_forall fun _ => by linarith)

lemma Slow.sub (hx : Slow O g X) (hy : Slow O g Y) :
    Slow O g (fun n => X n - Y n) := by
  intro ε he
  simp only [sub_eq_add_neg]
  refine (hx (half_pos he)).add (hy (half_pos he)).neg ?_
  rw [comap_id]
  filter_upwards [(tendsto_natCast_atTop_atTop.comp tendsto_g).eventually
    (eventually_ge_atTop (2/ε))] with n hn
  have : 2 ≤ g n * ε := (div_le_iff₀ he).mp hn
  constructor <;> linarith

lemma Slow.sum {ι : Type} {U : ι → ∀ n, Matrix (a n) (b n) O.R}
    (s : Finset ι) (h : ∀ i, Slow O g (U i)) :
    Slow O g (fun n => ∑ i ∈ s, U i n) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact fun _ _ => .zero
  | @insert i _ hi ih =>
    simp only [Finset.sum_insert hi, ← sub_neg_eq_add]
    exact (h i).sub (fun _ he => (ih he).neg)

lemma save (hk : ∀ n, d n ≤ k n)
    {z : ℕ → ℝ} (hz : Poly (fun n : ℕ => (n : ℝ)) z) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in comap id atTop, z n ≤ ε * k n :=
  (poly_le_mul_d (n := id) hz he).mono fun n hn =>
    hn.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hk n)) he.le)

lemma short (hx : O.Cheap id X) (hk : ∀ n, d n ≤ k n) : Slow O k X := by
  obtain ⟨e,he⟩ := hx
  exact fun _ h => Ops.Achieves.mono he (save hk ((poly_pc.trans poly_log).pow e) h)

lemma long (hx : O.Tame (fun n => (d n : ℝ)) X)
    (hk : ∀ n, t n ≤ k n) : Slow O k X := by
  obtain ⟨r,hr,ha⟩ := hx.negligible id (.refl _) d_poly_pc
  intro ε he
  refine ha _ ((poly_le_mul_t (n := id) hr he).mono fun n hn => ?_)
  rw [zero_add]
  exact hn.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hk n)) he.le)

lemma Slow.absorb (ht : Slow O k T) (hk : ∀ n, d n ≤ k n) (hs : O.Decay pc k S) :
    O.Tiny id (fun n => S n * T n) := by
  obtain ⟨δ,hd,w⟩ := hs
  obtain ⟨z,hz,h⟩ := w.negligible id poly_pc poly_pc
  refine Ops.Tiny.iff.mpr ⟨1,one_pos,Ops.Achieves.mul
    (h _ (.of_forall fun _ => le_rfl)) (ht (half_pos hd)) ?_⟩
  filter_upwards [save hk (hz.add ((Poly.refl _).pow 2)) (half_pos hd)] with n h
  simp only [id_eq]
  linarith

end Slow

section Round

variable {R : Realization}
local notation "O" => R.lie dyad

lemma grid {A B : Raw R.A} (f : A ⟶ B) {m : ℕ}
    (z : (red R (2^m)).map f = 0) (s r : ℝ)
    (h : (Real.exp (1+s) + 1) * Real.exp r < (2:ℝ)^m) :
    (O).cost (am f) (r-s) ≤ (O).cost (am f) r + (O).cost (am f) r := by
  have a := Ops.Laws.rank_round ((R.lie_AI dyad).mpr ⟨f.matrix,rfl⟩)
    m (1+s) r (by simpa [dyad] using h)
  have zz : f.matrix.map (R.reduce (dyad.val^m)) = 0 :=
    congrArg (·.matrix) z
  rw [R.lie_Fm_int, R.lieLen_erk, R.vecRed_afi, zz, map_zero, SharedCat.erk_zero,
    zero_add] at a
  refine (Ops.Laws.cost_shrink ..).trans (add_le_add le_rfl ?_)
  exact a

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Real

lemma Slow.round {A B : ℕ → Raw R.A} {f : ∀ n, A n ⟶ B n}
    (s : Slow (R.lie dyad) g (fun n => am (f n)))
    (z : ∀ᶠ n in atTop, (red R (2 ^ g n)).map (f n) = 0) :
    (O).Tiny id (fun n => am (f n)) := by
  let ε := log 2 / 5
  have he : 0 < ε := div_pos (log_pos (by norm_num)) (by norm_num)
  refine ⟨1,one_pos,(Negligible.add (s he) (s he)).mono ?_⟩
  have hz : ∀ᶠ n in comap id atTop, (red R (2 ^ g n)).map (f n) = 0 := by rwa [comap_id]
  filter_upwards [save d_le_g (((Poly.refl _).pow 2).add (.const _ 1)) he, hz]
    with n hn z
  simp only [id_eq]
  let r := ε * g n
  have hr : 1 ≤ r := (le_add_of_nonneg_left (sq_nonneg _)).trans hn
  refine (Ops.Laws.cost_mono _ ?_).trans (grid (f n) z (2*r) r ?_)
  · dsimp [r]; linarith only [hn]
  · calc
      _ < exp (1+2*r + 1) * exp r := by
        rw [exp_add (1+2*r)]
        apply mul_lt_mul_of_pos_right _ (exp_pos _)
        nlinarith only [hr,add_one_le_exp 1,add_one_le_exp (1+2*r)]
      _ ≤ exp ((g n) * log 2) := by
        rw [← exp_add, exp_le_exp]
        dsimp [r, ε] at *
        linarith only [hr]
      _ = _ := by rw [exp_nat_mul, exp_log (by norm_num)]

end Round

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
variable {C : Context} {B : Bead C} {V : Primary} {h : ℝ}
  {v : B.Evaluation 1 h}
local notation "O" => C.R.lie dyad

section Crop

-- Same construction as Lookout.port; no need for a "high" hypothesis.

@[instance_reducible] def port (v : B.Evaluation 1 h) : Port (C.R.lie dyad) (B.S 1).shape where
  slot j := (B.paneObj h j).shape
  pi j := am (B.paneCrop h (j+1) j)
  E j := (v.E j).matrix

variable (hv : v.Good)
include hv

lemma regular : (port v).Regular where
  tame := (C.R.lie_weight_entries dyad (.const _) (B.msize_pane runs_pc h)).mpr hv.tame
  diff := hv.diff.fades (B.msize_pane runs_pc_succ h) (.const _) dyad

lemma evalCheap {k : ℕ → ℕ} (hk : Moderate pc (fun n => (k n : ℝ))) :
    (O).Cheap id (fun n => (v.E (k n)).matrix) :=
  ((regular hv).tame.reindex k).cheap id hk.ell

lemma crop {k l : ℕ → ℕ}
    (hk : Moderate pc (fun n => (k n : ℝ)))
    (hl : Moderate pc (fun n => (l n : ℝ)))
    (le : ∀ n, k n ≤ l n) :
    (O).Decay pc k (fun n =>
      (v.E (l n)).matrix - (v.E (k n)).matrix * am (B.paneCrop h (l n) (k n))) := by
  obtain ⟨X,_,w,_⟩ := (regular hv).family
    (u := pc) (d := fun i => (B.paneObj h i).shape) (x := fun i j => am (B.hike h i j))
    ((B.nice_hike (h := h) Lookout.runs_first (runs_paced pc)).am dyad)
    (fun i j => (am_comp (B.hike h i (j+1)) (B.paneCrop h (j+1) j)).symm.trans
      (congrArg am (B.hike_crop h i (Nat.le_succ j))))
  have a := (w.reindex (fun n => (l n, k n))).mono (hl.ell.abs.add hk.ell)
  have b := (w.reindex (fun n => (l n, l n))).mono (hl.ell.abs.add hl.ell)
  refine (a.sub (b.depth_mono le)).congr fun n => ?_
  rw [sub_sub_sub_cancel_left, ← B.hike_crop h (l n) (le n), hike_self,
    Category.id_comp, am_id]
  exact congrArg (· - _) (v.E (l n)).right_matrix

end Crop

section Decode

open Proj.Hom

variable {T : Raw C.R.A} {A z}
  (c : Codec V v A z)
  (x : ∀ n, V.obj.ι → (T ⟶ B.paneObj h (g n)))

lemma unpack (n : ℕ) :
    am (decode (c.ℓ n) (x n)) = ∑ i, am (c.ℓ n i) * am (x n i) := by
  let e : (T ⟶ A n) →+ _ := ⟨⟨am, am_zero⟩, am_add⟩
  exact (map_sum e _ _).trans (Finset.sum_congr rfl fun _ _ => am_comp ..)

lemma am_sub {X Y : Raw C.R.A} (u v : X ⟶ Y) :
    am (u - v) = am u - am v :=
  let e : (X ⟶ Y) →+ _ := ⟨⟨am, am_zero⟩, am_add⟩
  map_sub e u v

/-- Full evaluation of decoded column, in Betti coordinates. -/
def vision (n : ℕ) (i : V.obj.ι) : T.real ⟶ (B.S 1).real :=
  (decode (c.ℓ n) (x n)).real ≫ z n ≫ (B.incF V).real ≫ B.psi V i

lemma near (hv : v.Good)
    (hx : ∀ i, Slow (C.R.lie dyad) g (fun n => am (x n i)))
    (hc : ∀ i, Slow (C.R.lie dyad) g (fun n => am (c.ℓ n i)))
    (hcode : ∀ᶠ n in atTop, OnCode (g n) (c.e n) (c.ℓ n) (x n)) (i) :
    (O).Tiny id (fun n =>
      (vision c x n i).matrix - (v.E (g n)).matrix * am (x n i)) := by
  have hd : Slow (C.R.lie dyad) g (fun n => am (decode (c.ℓ n) (x n))) := by
    simp only [unpack]
    exact Slow.sum _ fun j => (hc j).mul (hx j)
  have hp : Slow (C.R.lie dyad) g
      (fun n => am ((decode (c.ℓ n) (x n) ≫ c.e n i) - x n i)) := by
    simp only [am_sub, am_comp]
    exact ((short ((c.tame i).cheap id (.refl _)) d_le_g).mul hd).sub (hx i)
  refine (((evalCheap hv moderate_g).mul_tiny (hp.round ?_)).sub
    (hd.absorb d_le_g (c.eval i))).eqn ?_
  · filter_upwards [hcode] with n hn
    rw [Functor.map_sub, hn i, sub_self]
  · intro n
    rw [am_sub, am_comp, matrix_sub, matrix_comp, Matrix.mul_sub, Matrix.sub_mul,
      ← Matrix.mul_assoc]
    exact sub_sub_sub_cancel_left _ _ _

end Decode

section Windows

variable {r : V.obj.ι → ℂ} {w : V.obj.ι → ℤ} {P : Width}
  (p : Packet B V r w P h (fun n => n)) (hv : v.Good)
  {Ax zx Ay zy}
  (cx : Codec V v Ax zx) (cy : Codec letter v Ay zy)
  (cheap : ∀ i, (C.R.lie dyad).Cheap id (fun n => am (cx.ℓ n i)))
  (small : ∀ i, SubG (C.R.lie dyad) (fun n => am (cy.ℓ n i)))
  (hx : ∀ᶠ n in atTop, OnCode (g n) (cx.e n) (cx.ℓ n) (p.x n))
  (hy : ∀ᶠ n in atTop, OnCode (g n) (cy.e n) (cy.ℓ n) (p.y n))

include hv cheap hx in
lemma xWindow (i) :
    (O).Tiny id (fun n => (vision cx p.x n i).matrix -
      (v.E (d n)).matrix * am (p.x n i ≫ B.paneCrop h (g n) (d n))) := by
  have a := near cx p.x hv (fun j => short (p.cheapX j) d_le_g)
    (fun j => short (cheap j) d_le_g) hx i
  have b := (short (p.cheapX i) (fun _ => le_rfl)).absorb (fun _ => le_rfl)
    (crop hv moderate_d moderate_g d_le_g)
  refine (a.add b).eqn fun n => ?_
  rw [Matrix.sub_mul, am_comp, Matrix.mul_assoc, sub_add_sub_cancel]

lemma crop_hike {i j : ℕ} (e : j ≤ i) : B.paneCrop h i j = B.hike h i j := by
  rw [← B.hike_crop h i e, hike_self, Category.id_comp]

lemma discount : Ops.Cheaply id (fun n => (scale n)⁻¹) :=
  ⟨0,.of_forall fun n => by
    rw [abs_of_pos (inv_pos.mpr (scale_pos _)), Ops.polylog, pow_zero]
    exact (inv_le_one_of_one_le₀ (one_le_scale n)).trans (Real.one_le_exp zero_le_one)⟩

include hv small hy in
lemma yWindow (j) :
    (O).Tiny id (fun n => (scale n)⁻¹ • (vision cy p.y n j).matrix -
      (v.E (d n)).matrix * ((scale n)⁻¹ • am (p.y n j ≫ B.paneCrop h (g n) (d n)))) := by
  have a := near cy p.y hv (fun i => long (p.tameY i) t_le_g) small hy j
  have b := (long (p.tameY j) (fun _ => le_rfl)).absorb d_le_t
    (crop hv moderate_t moderate_g t_le_g)
  have c := (short (p.cheapY j) (fun _ => le_rfl)).absorb (fun _ => le_rfl)
    (crop hv moderate_d moderate_t d_le_t)
  refine (((a.add b).rsmul discount).add c).eqn fun n => ?_
  simp only [Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_assoc]
  rw [sub_add_sub_cancel, ← am_comp, ← am_comp, Category.assoc, ← smul_add,
    sub_add_sub_cancel, crop_hike (t_le_g n), B.hike_crop _ _ (d_le_t n),
    crop_hike (d_le_g n), smul_sub]

open Proj.Hom

include hv cheap small hx hy in
lemma agree (j) :
    (O).Tiny id (fun n =>
      ((∑ i, (Y.period.symm (r i) j) • vision cx p.x n i) -
        (scale n)⁻¹ • vision cy p.y n j).matrix) := by
  have a := Ops.Tiny.sum (s := Finset.univ) (fun i _ =>
    (xWindow p hv cx cheap hx i).rsmul (Ops.Cheaply.const _ (Y.period.symm (r i) j)))
  have b := (evalCheap hv moderate_d).mul_tiny (p.discrepancy j).tiny
  have c := yWindow p hv cy small hy j
  refine ((a.add b).sub c).eqn fun n => ?_
  simp only [matrix_sub, Raw.matrix_sum, matrix_smul, smul_sub, Finset.sum_sub_distrib,
    Matrix.mul_sub, Matrix.mul_sum, Matrix.mul_smul]
  rw [sub_add_sub_cancel, sub_sub_sub_cancel_right]

lemma cheapRegister (j) :
    (O).Cheap id (fun _ => (B.register j).matrix) :=
  ((((C.R.lie_good_iff dyad).mp
    (shows_register C B.toSpec j).good).2.2.fit B.x).tame pc).cheap id (.refl _)

lemma vanishes (n) :
    ∑ j, vision cy p.y n j ≫ B.register j = 0 := by
  simp only [vision, register, Category.assoc, ← Preadditive.comp_sum]
  simp only [← Category.assoc (B.psi ..), ← Preadditive.sum_comp, B.sum_psi_psiInv]
  rw [Category.id_comp, ← real_comp, (B.bipro letter).ip, real_zero,
    Limits.comp_zero, Limits.comp_zero]

end Windows

/-- The decoded x is cheap; the tested row on it is tiny. -/
public lemma Packet.decode_estimates {B : Bead C} {V : Primary} {r : V.obj.ι → ℂ}
    {w : V.obj.ι → ℤ} {P : Width} {h : ℝ} (p : Packet B V r w P h id)
    {v : B.Evaluation 1 h} (hv : v.Good)
    {Ax zx Ay zy}
    (cx : Codec V v Ax zx)
    (cy : Codec letter v Ay zy)
    (cheap : ∀ i, (C.R.lie dyad).Cheap id (fun n => am (cx.ℓ n i)))
    (small : ∀ i, SubG (C.R.lie dyad) (fun n => am (cy.ℓ n i)))
    (hx : ∀ᶠ n in atTop, OnCode (g n) (cx.e n) (cx.ℓ n) (p.x n))
    (hy : ∀ᶠ n in atTop, OnCode (g n) (cy.e n) (cy.ℓ n) (p.y n)) :
    (C.R.lie dyad).Cheap id (fun n => am (decode (cx.ℓ n) (p.x n))) ∧
    (C.R.lie dyad).Tiny id (fun n =>
      ((decode (cx.ℓ n) (p.x n)).real ≫ zx n ≫ B.rowY V r).matrix) := by
  change Packet B V r w P h (fun n => n) at p
  constructor
  · simp only [unpack]
    exact Ops.Cheap.sum (fun i _ => (cheap i).mul (p.cheapX i))
  refine (Ops.Tiny.sum (s := Finset.univ) (fun j _ =>
    (cheapRegister j).mul_tiny (agree p hv cx cy cheap small hx hy j))).eqn fun n => ?_
  simp only [← Proj.Hom.matrix_comp, ← Raw.matrix_sum]
  apply congrArg
  simp only [Preadditive.sub_comp, Finset.sum_sub_distrib, Linear.smul_comp,
    ← Finset.smul_sum, vanishes, smul_zero, sub_zero]
  simp only [rowY, stampY_apply, vision, Preadditive.sum_comp, Preadditive.comp_sum,
    Linear.smul_comp, Linear.comp_smul, Category.assoc]
  exact Finset.sum_comm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XY
