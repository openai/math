module
public import OAI.NumberTheory.BSD.C02.Rot.Extract.Closure
import OAI.NumberTheory.BSD.C02.Rot.Inside.Lines
import OAI.NumberTheory.RankCircuits.PriceGeometry.Assembly
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Exact finite-place distances by power extraction
-/

noncomputable section
namespace OAI.NumberTheory.BSD.C02.Rot.Extract
open Inside Transcendence.Tensor RankCircuits HeckeWeil.T Function
open scoped Classical BigOperators

public abbrev Stronger {F : NF} {X : Type} (r : X → X → Prop) :
    Schedule F X :=
  fun t v x y => r x y ∨ ¬ (v.rate t).arch

/-! ## Finite wire defect -/

-- cf. EllipticRank/Star/Screen/Chart
open ExtendedRiemannHypothesis in
lemma price_quad {X K : Type} [Field K] {W : Finset X → ℝ} {v : AbsoluteValue K ℝ}
    (r : Price W v) : Quad (fun x y => r.d x y ^ 2) := by
  let := Geo.geometry
  intro a b c d
  have ht : (1/2 : ℝ) ∈ Set.Icc 0 1 := by constructor <;> norm_num
  obtain ⟨_,s,hs,hm⟩ := Price.Geometry.insert_many r
    (fun _ : Unit => a) (fun _ => d) (fun _ => 1/2) (fun _ => ht)
  have hb := Price.Geometry.cat s ht (hm ()) (.inl b)
  have hc := Price.Geometry.cat s ht (hm ()) (.inl c)
  simp only [hs.d, r.d_comm d b, r.d_comm d c] at hb hc
  have h := s.d_triangle (.inl b) (.inr ()) (.inl c)
  rw [hs.d, s.d_comm (.inl b)] at h
  linarith only [hb, hc, pow_le_pow_left₀ (r.d_nonneg ..) h 2,
    sq_nonneg (s.d (.inr ()) (.inl b) - s.d (.inr ()) (.inl c))]

variable {F : NF} {X : Type} [PseudoMetricSpace X] [SMul ℝ X] {R : Schedule F X}

section

variable (b : Trial dist R) (t : ℕ+)

def fee (v : Spot F) (x y : X) (i : (b.market t).Ω) : ℝ :=
  (b.quotes t i v).rate {x,y}

lemma fee_upper (v : Spot F) (x y : X) (i) :
    fee b t v x y i ≤ dist x y + (v.rate t).c :=
  ((b.market t).thermal v i).perfect.rate_pair_le ..

lemma fee_nonneg (v : Spot F) (x y : X) (i) :
    0 ≤ fee b t v x y i :=
  ((b.market t).thermal v i).perfect.rate_nonneg (by simp)

lemma fee_bounded (v : Spot F) (x y : X) : Mean.Bounded (fee b t v x y) :=
  .sandwich (.const _) (.const _) (fee_nonneg b t v x y) (fee_upper b t v x y)

lemma fee_sq_bounded (v : Spot F) (x y : X) : Mean.Bounded (fun i => fee b t v x y i ^ 2) := by
  simp only [sq]
  exact (fee_bounded ..).mul (fee_bounded ..)

variable (w : F.Pl)

local notation "v" => (Sum.inl w : Spot F)


lemma fee_cap (x y) (i) : fee b t v x y i ≤ dist x y := by
  have h := fee_upper b t v x y i
  rw [Tariff.c_nonarch _ id, add_zero] at h
  exact h

def meanSq (x y : X) : ℝ :=
  (b.market t).mean.avg (fun i => fee b t v x y i ^ 2)

lemma meanSq_quad : Quad (meanSq b t w) := by
  intro x y z u
  simp only [meanSq, ← Mean.add]
  apply Mean.mono
  · exact .add (fee_sq_bounded ..) (fee_sq_bounded ..)
  · exact .add (.add (fee_sq_bounded ..) (fee_sq_bounded ..))
      (.add (fee_sq_bounded ..) (fee_sq_bounded ..))
  intro i
  exact price_quad (((b.market t).thermal v i).perfect.price id (cpAV w.1 t) (fun _ => rfl)) x y z u

lemma meanSq_self (x : X) : meanSq b t w x x = 0 := by
  have h i : fee b t v x x i = 0 :=
    le_antisymm (by simpa using fee_cap b t w x x i) (fee_nonneg ..)
  simp [meanSq,h]

lemma fee_deficit (x y : X) :
    dist x y - (b.market t).mean.avg (fee b t v x y) ≤ (infinities F).card := by
  let s := insert v (infinities F)
  have hs : Enough s := fun σ => Finset.mem_insert_of_mem (enough_infinities F σ)
  let L := Layout.wire x y Bool
  have ht : wire Bool F ≠ 0 := by
    intro h; simpa [wire] using congrFun h (true,true)
  have m := (b.market t).test hs L ht (by
    intro p; unfold wire; split
    · exact isIntegral_one
    · exact isIntegral_zero)
  have eg (z : Spot F) (i) :
      gap b.h z ((b.market t).price z i) L (wire Bool F) =
      (fee b t z x y i - dist x y) * Real.log (Nat.card Bool) := by
    have e : z.emb ∘ wire Bool F = wire Bool z.K := by
      funext p; simp [wire, apply_ite]
    rw [gap,e,Book.real,Book.real]
    unfold L
    rw [((b.market t).thermal z i).perfect.val_wire, b.hg.perfect.val_wire, b.hg.pair, sub_mul]
    rfl
  simp only [eg, Mean.mul_const, Mean.sub, Mean.const, ← Finset.sum_mul] at m
  have hm := nonneg_of_mul_nonneg_left m (Real.log_pos (by simp))
  rw [Finset.sum_insert (by simp [infinities])] at hm
  have cap (z : Spot F) :
      (b.market t).mean.avg (fee b t z x y) - dist x y ≤ 1 := by
    have ct : (z.rate t).c ≤ 1 := by
      rw [Tariff.c, Spot.lam]
      have h := inv_le_one_of_one_le₀ (by exact_mod_cast t.pos : (1:ℝ) ≤ t)
      split <;> linarith
    exact le_trans (sub_le_iff_le_add'.mpr
      ((b.market t).mean.le_const (fee_bounded ..) (fee_upper b t z x y))) ct
  have h := Finset.sum_le_sum (s := infinities F) (fun z _ => cap z)
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  linarith only [hm,h]

lemma meanSq_deficit (x y : X) :
    dist x y ^ 2 - meanSq b t w x y ≤ 2 * dist x y * (infinities F).card := by
  have h := (b.market t).mean.mono
    ((Mean.Bounded.const (dist x y ^ 2)).sub (fee_sq_bounded b t v x y))
    (((Mean.Bounded.const (dist x y)).sub (fee_bounded b t v x y)).const_mul (2 * dist x y))
    (fun i => by linarith only [sq_nonneg (fee b t v x y i - dist x y)])
  simp only [Mean.sub, Mean.const, Mean.const_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left (fee_deficit b t w x y) (by positivity))

end

def wireDefects (R : Schedule F X) : Defects dist R (F.Pl × X × X) where
  cost
    | (w,x,y), _, p => dist x y ^ 2 - (p (.inl w)).rate {x,y} ^ 2
  nonneg := by
    rintro ⟨w,x,y⟩ b t i
    exact sub_nonneg.mpr (pow_le_pow_left₀ (fee_nonneg ..) (fee_cap b t w x y i) _)
  bounded := by
    rintro ⟨w,x,y⟩ b t
    exact .sub (.const _) (fee_sq_bounded b t (.inl w) x y)
  continuous := by
    rintro ⟨w,x,y⟩ _ _ _ _ _ _ _ _ _ hp _ g
    exact tendsto_const_nhds.sub ((tendsto_rate (hp _) (g (.inl w)) _).pow _)

lemma loss_wire (b : Trial dist R) (t : ℕ+) (w : F.Pl) (x y : X) :
    (wireDefects R).loss b t (w,x,y) = dist x y ^ 2 - meanSq b t w x y := by
  simp [Defects.loss, wireDefects, meanSq, fee]

lemma stronger (o : X) (r : X → X → Prop)
    (hc : (wireDefects (F := F) (fun _ _ => r)).SmallLoss) :
    Nonempty (Trial dist (Stronger (F := F) r)) := by
  obtain ⟨h,hg,hc⟩ := (wireDefects _).close o hc
  refine trial_exists o h hg ?_
  intro t z hz _ _ L T ht hi ε he
  obtain ⟨p,hp,hgap,c⟩ := hc t z hz L T ht hi
  refine ⟨p, fun v => ⟨(hp v).1, ?_⟩, (neg_nonpos.mpr he.le).trans hgap⟩
  have exactFinite (w : F.Pl) (x y : X) :
      (p (.inl w)).rate {x,y} = dist x y := by
    have e := c (w,x,y)
    exact (sq_eq_sq₀ ((hp _).1.perfect.rate_nonneg (by simp)) dist_nonneg).mp
      (sub_eq_zero.mp e).symm
  intro _ x y hxy
  rcases hxy with h | h
  · exact (hp v).2 x y h
  rw [Tariff.c_nonarch _ h, add_zero]
  cases v with
  | inl w =>
    convert exactFinite w x y using 1
    congr 1
    ext; simp
  | inr _ => exact (h trivial).elim

/-! ## Powers and slices -/

abbrev Stack (J X : Type) := PiLp 2 (fun _ : J => X)

variable {J : Type}

def slice [DecidableEq J] (i : J) (z : J → X) (x : X) : Stack J X :=
  WithLp.toLp _ (update z i x)

structure Radial (o : X) : Prop where
  fix (r : ℝ) : r • o = o
  segment (x : X) : ∃ f : ℝ → X, f 0 = o ∧ f 1 = x ∧
    ∀ a b, dist (f a) (f b) = |a-b| * dist o x

variable [Fintype J]

omit [SMul ℝ X] in
lemma stack_sq (x y : Stack J X) :
    dist x y ^ 2 = ∑ j, dist (x j) (y j) ^ 2 := by
  rw [Site.dist_pi₂, Real.sq_sqrt (by positivity)]

section
variable [DecidableEq J]

omit [SMul ℝ X] in
lemma dist_slice (i : J) (z : J → X) (x y : X) :
    dist (slice i z x) (slice i z y) = dist x y := by
  rw [Site.dist_pi₂, Finset.sum_eq_single i]
  · simp [slice,Real.sqrt_sq]
  · intro j _ h; simp [slice,h]
  · simp

lemma slice_global (o : X) (ho : Radial o) (i : J) (z : J → X)
    {h : Book (Stack J X) F} (hg : Global dist h) :
    Global dist (h.map (slice i z)) := by
  suffices h.map (slice i z) = h.map (slice i (fun _ => o)) by
    rw [this]
    refine hg.map (dist_slice _ _) (fun r _ x => PiLp.ext fun j => ?_)
    change update (fun _ => o) i (r • x) j = r • update (fun _ => o) i x j
    by_cases hj : j = i <;> simp [hj,ho.fix]
  choose f h0 h1 len using fun j => ho.segment (z j)
  let k (a : ℝ) (j : J) := f j a
  rw [← show k 1 = z from funext h1, ← show k 0 = fun _ => o from funext h0]
  refine hg.perfect.on_lines id (ExtendedRiemannHypothesis.trivAV F) (by simp [Tariff.cold]) o
    (fun a => slice i (k a)) dist
    (√(∑ j, if j = i then 0 else dist o (z j) ^ 2))
    (fun a => dist_slice _ _) ?_ 1 0
  intro a b x
  rw [hg.pair, Site.dist_pi₂]
  conv => rhs; arg 1; rw [← Real.sqrt_sq (abs_nonneg _)]
  rw [← Real.sqrt_mul (sq_nonneg _), Finset.mul_sum]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun j _ => ?_)
  by_cases hj : j = i <;> simp [slice,k,hj,len,mul_pow]

end

def onStack (J : Type) (R : Schedule F X) : Schedule F (Stack J X) :=
  fun t v x y => ∀ i, R t v (x i) (y i)

variable {o : X} [DecidableEq J]

def sliced (ho : Radial o) (hr : ∀ t v x, R t v x x)
    (b : Trial dist (onStack J R)) (i : J) (z : J → X) :
    Trial dist R :=
  b.map (slice i z) (dist_slice _ _)
    (by
      intro t v x y h j
      by_cases hj : j = i
      · simpa [slice,hj] using h
      · simp [slice,hj,hr])
    (slice_global o ho i z b.hg)

lemma slice_loss (ho : Radial o) (hr : ∀ t v x, R t v x x)
    (b : Trial dist (onStack J R)) (i : J) (z : J → X)
    (t : ℕ+) (w : F.Pl) (x y : X) :
    (wireDefects R).loss (sliced ho hr b i z) t (w,x,y) =
    (wireDefects (onStack J R)).loss b t (w, slice i z x, slice i z y) := by
  rw [loss_wire, loss_wire, dist_slice]
  congr 1
  unfold meanSq
  refine congrArg (b.market t).mean.avg (funext fun k => ?_)
  let p := b.quotes t k (.inl w)
  change (p.map (slice i z)).rate {x,y} ^ 2 = p.rate _ ^ 2
  let : DecidableEq (Stack J X) := Classical.typeDecidableEq _
  exact congrArg (· ^ 2)
    (((b.market t).thermal (.inl w) k).perfect.rate_map_pair (slice i z) x y)

/-! ## Averaging slices -/

variable {A : Type} [Fintype A] [Nonempty A]

lemma sliced_bound [Nonempty J] (ho : Radial o) (hr : ∀ t v x, R t v x x)
    (b : Trial dist (onStack J R))
    (r : A → X) (D : ℝ) (hd : 0 ≤ D) (hD : ∀ x y, dist (r x) (r y) ≤ D)
    (t : ℕ+) (w : F.Pl) (x y : A) :
    Fintype.card J *
      (𝔼 k : J × (J → A),
        (wireDefects R).loss (sliced ho hr b k.1 (r ∘ k.2)) t (w, r x, r y)) ≤
      Fintype.card A ^ 2 * (2 * (√(Fintype.card J) * D) * (infinities F).card : ℝ) := by
  let g (z : J → A) : Stack J X := WithLp.toLp _ (r ∘ z)
  let d z z' := dist (g z) (g z') ^ 2
  let f z z' := meanSq b t w (g z) (g z')
  let loss z z' := d z z' - f z z'
  have gu (z : J → A) i a : g (update z i a) = slice i (r ∘ z) (r a) := by
    apply PiLp.ext; intro j
    by_cases hj : j = i <;> simp [g,slice,hj]
  have off z z' : d z z' = ∑ i, d z (update z i (z' i)) := by
    unfold d
    rw [stack_sq]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := gu z i (z i)
    rw [update_eq_self] at h
    conv => rhs; rw [gu, h, dist_slice]
    rfl
  have nn z z' : 0 ≤ loss z z' := by
    have h := (wireDefects _).loss_nonneg b t (w, g z, g z')
    rw [loss_wire] at h
    exact h
  rw [EllipticRank.Inv.Palette.expect_prod, Fintype.card_mul_expect]
  calc
    _ ≤ ∑ i, (Fintype.card A : ℝ)^2 * part loss i := by
      refine Finset.sum_le_sum fun i _ => le_trans (le_of_eq ?_) (fixed_le loss nn i x y)
      refine Finset.expect_congr rfl fun z _ => ?_
      rw [slice_loss, ← gu, ← gu, loss_wire]
    _ ≤ (Fintype.card A : ℝ)^2 * full loss := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (resample_defect d f off
        (fun _ _ _ _ => meanSq_quad b t w ..) (fun _ => meanSq_self ..)) (sq_nonneg _)
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      refine Finset.expect_le Finset.univ_nonempty fun z _ =>
        Finset.expect_le Finset.univ_nonempty fun z' _ => ?_
      refine (meanSq_deficit b t w (g z) (g z')).trans ?_
      gcongr
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, Real.sq_sqrt (by positivity), stack_sq, ← nsmul_eq_mul, ← Finset.card_univ,
        ← Finset.sum_const]
      exact Finset.sum_le_sum fun j _ =>
        pow_le_pow_left₀ dist_nonneg (hD (z j) (z' j)) _

lemma slice_small (ho : Radial o) (hr : ∀ t v x, R t v x x)
    (build : ∀ n : ℕ, Nonempty (Trial dist (onStack (Fin n) R))) :
    (wireDefects R).SmallLoss := by
  intro s ε he
  let a : Finset X := insert o
    (s.image (fun k => k.2.1) ∪ s.image (fun k => k.2.2))
  let r : a → X := Subtype.val
  have : Nonempty (↥a) := ⟨o,Finset.mem_insert_self ..⟩
  obtain ⟨D,hD⟩ := (Set.finite_range
    (fun k : ↥a × ↥a => dist (r k.1) (r k.2))).bddAbove
  have bound (x y : a) : dist (r x) (r y) ≤ D := hD ⟨(x,y),rfl⟩
  have hd : 0 ≤ D := le_trans dist_nonneg (bound this.some this.some)
  let C := (Fintype.card (↥a) : ℝ)^2 * 2 * D * (infinities F).card
  obtain ⟨n,hn⟩ := exists_nat_gt (C/ε)
  have pn : 0 < (n : ℝ) := lt_of_le_of_lt (by positivity : 0 ≤ C/ε) hn
  let I := Fin (n^2)
  have pn' : 0 < n := by exact_mod_cast pn
  have : Nonempty I := ⟨0,pow_pos pn' _⟩
  let b := (build (n^2)).some
  refine ⟨I × (I → ↥a), inferInstance, inferInstance,
    fun k => sliced ho hr b k.1 (r ∘ k.2), ?_⟩
  rintro ⟨w,x,y⟩ h t
  have hx : x ∈ a := Finset.mem_insert_of_mem (Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨_,h,rfl⟩))
  have hy : y ∈ a := Finset.mem_insert_of_mem (Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨_,h,rfl⟩))
  refine le_of_mul_le_mul_left ?_ (by positivity : 0 < (Fintype.card I : ℝ))
  refine (sliced_bound ho hr b r D hd bound t w ⟨x,hx⟩ ⟨y,hy⟩).trans ?_
  simp only [I,Fintype.card_fin,Nat.cast_pow,Real.sqrt_sq pn.le]
  cash only [mul_lt_mul_of_pos_right ((div_lt_iff₀ he).mp hn) pn] unfold [C]

/-! ## Line geometry -/

open WithLp

omit [DecidableEq J]

lemma radial_stack (ho : Radial o) :
    Radial (toLp _ (fun _ => o) : Stack J X) where
  fix r := PiLp.ext fun _ => ho.fix r
  segment x := by
    choose f h0 h1 len using fun j => ho.segment (x j)
    refine ⟨fun a => toLp _ (fun j => f j a), PiLp.ext h0, PiLp.ext h1, ?_⟩
    intro a b
    rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow, stack_sq, stack_sq, Finset.mul_sum]
    simp only [len,mul_pow]

omit [SMul ℝ X] in
lemma prod_sq {Y : Type} [PseudoMetricSpace Y] (x y : WithLp 2 (X × Y)) :
    dist x y ^ 2 = dist x.fst y.fst ^ 2 + dist x.snd y.snd ^ 2 := by
  rw [Site.dist_prod₂, Real.sq_sqrt (by positivity)]

lemma radial_prod {Y : Type} [PseudoMetricSpace Y] [SMul ℝ Y] {z : Y}
    (ho : Radial o) (hz : Radial z) :
    Radial (toLp 2 (o,z)) where
  fix r := ofLp_injective _ (Prod.ext (ho.fix r) (hz.fix r))
  segment x := by
    obtain ⟨f,f0,f1,fd⟩ := ho.segment x.fst
    obtain ⟨g,g0,g1,gd⟩ := hz.segment x.snd
    refine ⟨fun a => toLp _ (f a,g a),
      ofLp_injective _ (Prod.ext f0 g0), ofLp_injective _ (Prod.ext f1 g1), ?_⟩
    intro a b
    rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow, prod_sq, prod_sq, mul_add]
    simp [fd,gd,mul_pow]

open EllipticRank.Star in
lemma radial_tripod : Radial (0 : Tripod) where
  fix := Hub.smul_zero
  segment x := by
    obtain ⟨r,s,h,⟨t,rfl⟩,-⟩ := Hub.pair_line x x
    refine ⟨fun a => Hub.line r s (a*t), by simp, by simp, ?_⟩
    intro a b
    rw [← Hub.line_zero r s, (Hub.isometry_line h).dist_eq,
      (Hub.isometry_line h).dist_eq, dist_zero_left, Real.dist_eq, ← sub_mul,
      abs_mul, Real.norm_eq_abs]

/-! ## Stack of boards -/

variable {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

lemma radial_base : Radial (0 : E) where
  fix r := smul_zero _
  segment x := ⟨fun a => a • x, zero_smul .., one_smul .., fun a b => by
    rw [dist_zero_left, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]⟩

def flatten (x : Stack J (Board E ι)) : Board (Stack J E) (J × ι) :=
  toLp _ (toLp _ (fun j => (x j).fst), toLp _ (fun (j,i) => (x j).snd i))

omit [InnerProductSpace ℝ E] in
lemma dist_flatten (x y : Stack J (Board E ι)) :
    dist (flatten x) (flatten y) = dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, prod_sq, stack_sq x y]
  simp only [prod_sq, stack_sq, Finset.sum_add_distrib, Fintype.sum_prod_type]
  rfl

variable [BoardPF] [FiniteDimensional ℝ E]

lemma stack_trial :
    Nonempty (Trial dist (onStack J (fun _ (_ : Spot F) =>
      (parallel : Board E ι → _ → _)))) := by
  have ok := BoardPF.boards (Stack J E) (J × ι) F
  obtain ⟨h,hg,hc⟩ := Possible.map
    (S := fun x y : Stack J (Board E ι) => ∀ j, parallel (x j) (y j)) ok
    dist_flatten (by intros; rfl) (by
      intro x y h
      exact PiLp.ext fun (j,i) => congrArg (fun z : Rays ι => z i) (h j))
  let o : Board E ι := toLp _ (0,toLp _ (fun _ => 0))
  exact trial_exists (toLp _ (fun _ => o)) h hg hc

/-- Exact finite rates on all boards. -/
public theorem exact_trial :
    Nonempty (Trial dist (Stronger (F := F) (X := Board E ι) parallel)) := by
  let o : Board E ι := toLp _ (0,toLp _ (fun _ => 0))
  apply stronger o
  exact slice_small (o := o) (radial_prod radial_base (radial_stack radial_tripod))
    (by intros; exact rfl) (fun _ => stack_trial)

end OAI.NumberTheory.BSD.C02.Rot.Extract
