module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Telescope.Model.Model
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Telescope.Hypotheses
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Telescope.Model.Upgrade
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Chain
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Coeff


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Telescope.Model

open CategoryTheory Vol Depth _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Real SharedCat

universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C] [CostCat C] [Linear ℝ C] [CostLinear ℝ C]

section cut

variable {I : Type} {A r ε : ℝ}

private def double (l : Label) : Label :=
  { l with K := 2*l.K, pos := mul_pos (by norm_num) l.pos }

/-- Supported below the cutoff. -/
private def Dusk {X Y : Twin C} (A ε c d : ℝ) (f : X ⟶ Y) : Prop :=
  ∀ y x, c * (|((Y.d y):ℝ)| + exp ((A+ε)*|d|)) < X.d x → f y x = 0

private lemma slope (A : ℝ) (_hr : 0 < r) (he : 0 < ε) (l : Label) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ d x y : ℝ,
      c * (|y| + exp ((A+ε)*|d|)) < x →
      (widen l (A*|d|)).phi x y ≤
        -(2 * r * exp |ε*d|) + (widen (double l) (A*|d|)).phi x y := by
  have lk := l.pos
  let c := max (exp (-l.a)) (4*r*l.K)
  refine ⟨c,by unfold c; positivity,fun d x y h => ?_⟩
  have s : l.s y ≤ c * |y| := by
    have a := mul_le_mul_of_nonneg_left (le_abs_self y) (exp_pos (-l.a)).le
    have b := mul_le_mul_of_nonneg_left (le_abs_self y) (exp_pos (-l.b)).le
    exact max_le
      (a.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (abs_nonneg _)))
      (b.trans (mul_le_mul_of_nonneg_right
        ((exp_le_exp.mpr (neg_le_neg l.ab)).trans (le_max_left ..)) (abs_nonneg _)))
  have lower : 4*r*l.K * exp ((A+ε)*|d|) ≤ max (x - l.s y) 0 :=
    (mul_le_mul_of_nonneg_right (le_max_right (exp (-l.a)) _) (exp_pos _).le).trans
      (le_max_of_le_left (by change c * _ ≤ _; rw [mul_add] at h; linarith))
  rw [abs_mul,abs_of_pos he]
  rw [add_mul,exp_add] at lower
  change -(max (x - l.s y) 0 / (l.K * _)) ≤ _ +
    -(max (x - l.s y) 0 / (2*l.K * _))
  field_simp
  ring_nf at lower ⊢
  linarith

private lemma split_paid {X Y : I → Twin C} {d} {f : ∀ i, X i ⟶ Y i}
    (hr : 0 < r) (he : 0 < ε) (h : Paid A d 0 f) :
    ∃ c : ℝ, 0 ≤ c ∧ ∃ g : ∀ i, X i ⟶ Y i,
      (∀ i, Dusk A ε c (d i) (g i)) ∧ Paid A d 0 g ∧
      Paid A d (flare r (fun i => ε * d i)) (fun i => f i - g i) := by
  obtain ⟨l,sheet,h⟩ := h
  obtain ⟨c,hc,s⟩ := slope A hr he l
  let far i (y : (Y i).ι) (x : (X i).ι) :=
    c * (|(((Y i).d y):ℝ)| + exp ((A+ε)*|d i|)) < (X i).d x
  have : ∀ i y x, Decidable (far i y x) := fun _ _ _ => inferInstanceAs (Decidable (_ < _))
  let G (i) : Mat (X i).seq (Y i).seq :=
    ⟨fun y x => if far i y x then 0 else f i y x⟩
  have k : TWt d (bill A d l) sheet 0 G :=
    h.mask fun i y x => (em (far i y x)).symm.imp (_root_.ite_eq_right ·) (_root_.ite_eq_left ·)
  let g (i) : X i ⟶ Y i := ⟨_,(k.toBound i).isPropagator⟩
  refine ⟨c,hc,g,fun i y x h => _root_.ite_eq_left (show far i y x from h),⟨l,sheet,k⟩,
    double l,sheet,h.source,h.target,regular ..,?_⟩
  refine WSys.Good.glue (fun e => far e.i e.y e.x) ?_ ?_
  · exact ((h.sub k).entries.reindex Subtype.val).of_le fun i =>
      (zero_add _).le.trans (s _ _ _ i.2)
  · refine WSys.Good.zero.congr ?_
    rintro ⟨⟨i,x,y⟩,n⟩
    change 0 = f i y x - if far i y x then _ else _
    rw [_root_.ite_eq_right n, sub_self]

end cut

section rank
variable {X Y Z W : Twin C}

-- Coefficients in either test. Whether or not we have a uniform estimate
-- for this particular scan, each coefficient separately is a propagator
-- (by triangularity).
private def readout (o : Option ℝ) (f : X ⟶ Y) : Mat X.seq Y.seq :=
  ⟨fun y x => scan o (f y x)⟩

private def peek (o : Option ℝ) (f : X ⟶ Y) (n : ℕ) :
    X.seq.base.prop ⟶ Y.seq.base.prop :=
  ⟨(readout o f).coeff n, by
    let c (i : ℕ) := EntCat.coeff ((monoLens C).map f) i
    cases o with
    | some => exact (c n).good
    | none =>
      suffices (readout none f).coeff n =
          (∑ i ∈ Finset.range (n+1), Chart.tilt_coeff 0 n i • c i).mat by
        rw [this]
        exact MatSystem.Hom.good _
      ext y x
      rw [MatSystem.mat_sum,Mat.sum_apply]
      exact twirl_eq 0 (f y x) n⟩

private lemma peek_comp (o : Option ℝ) (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) :
    peek o (f ≫ g) n =
      ∑ p ∈ Finset.antidiagonal n, peek o f p.1 ≫ peek o g p.2 := by
  have h : readout o (f ≫ g) = (readout o f).comp (readout o g) := by
    refine Mat.ext fun z x => ?_
    change scan o (∑' y, f y x ≫ g z y) = _
    rw [ContinuousLinearMap.map_tsum _ (f.pair g z x)]
    simp only [scan_comp]
    rfl
  apply MatSystem.hom_ext
  rw [MatSystem.mat_sum]
  change (readout o (f ≫ g)).coeff n = _
  rw [h]
  exact Mat.coeff_comp (fun i j => (peek o f i).pair (peek o g j)) n

private lemma mul_static (f : X ⟶ Y) (t : Y ⟶ Z)
    (h : ∀ y x n, t y x (n+1) = 0) (o : Option ℝ) (n : ℕ) :
    peek o (f ≫ t) n =
      peek o f n ≫ EntCat.coeff ((monoLens C).map t) 0 := by
  have eq i : peek o t i = EntCat.coeff ((monoLens C).map t) i :=
    MatSystem.hom_ext (Mat.ext fun y x => congrFun (scan_static _ _ (h y x)) i)
  rw [peek_comp,Finset.sum_eq_single_of_mem (n,0) (by simp),eq]
  rintro ⟨a,_|b⟩ m hne
  · simp at m; subst a; contradiction
  · have z : peek o t (b+1) = 0 :=
      (eq _).trans (MatSystem.hom_ext (Mat.ext fun _ _ => h ..))
    simp [z]

variable [ShrinkRank C]
open ShrinkRank
open scoped ENNReal

omit [Linear ℝ C] [CostLinear ℝ C] in
private lemma rank_sum {X Y : C} {I : Type} (s : Finset I) (f : I → (X ⟶ Y)) (H : ℝ)
    (h : ∀ i ∈ s, rk (f i) ≤ ENNReal.ofReal H) :
    rk (∑ i ∈ s, f i) ≤ ENNReal.ofReal (H * s.card) := by
  apply (sum_le _ _).trans ((Finset.sum_le_sum h).trans ?_)
  rw [mul_comm,ENNReal.ofReal_mul (by positivity)]
  simp

private lemma one_path (f : X ⟶ Y) (t : Y ⟶ Z) (g : Z ⟶ W)
    (x : X.ι) (w : W.ι) {L H : ℝ}
    (cut : ∀ z, L < Z.d z → g w z = 0)
    (static : ∀ y x n, t y x (n+1) = 0)
    (rank : Needle t L H) (n : ℕ) (o : Option ℝ) :
    rk (scan o (((f ≫ t) ≫ g) w x) n) ≤ ENNReal.ofReal (H * (n+1)) := by
  change rk ((peek o ((f ≫ t) ≫ g) n).mat.ent w x) ≤ _
  rw [peek_comp, MatSystem.mat_sum, Mat.sum_apply]
  refine (rank_sum _ _ H ?_).trans (by simp)
  intro p _
  rw [mul_static f t static]
  exact rank (fun y => scan o (f y x) p.1) (fun z => scan o (g w z) p.2)
    (fun z hz => by rw [cut z hz,map_zero]; rfl)

end rank

section

variable {A r ε : ℝ} {X Y Z : Twin C} {d : ℕ → ℝ}

private lemma rescale (he : 0 < ε) {w f} (h : Heats d w (Y := Z) (X := X) f) :
    Heats (fun j => ε * d j) w f := by
  obtain ⟨m,l,hl,h⟩ := h
  refine ⟨m,l,hl,h.mono ?_⟩
  exact ((Poly.const _ ε⁻¹).mul (Poly.refl _)).congr fun _ => inv_mul_cancel_left₀ he.ne' _

/-- Protection by precomposition restores constant rate. -/
private def Shield (A : ℝ) (d : ℕ → ℝ) (Z : Twin C) (q : ℕ → (X ⟶ Y)) : Prop :=
  ∀ ⦃w⦄ ⦃f : ℕ → (Y ⟶ Z)⦄, Paid A d w f → Heats d w (fun j => q j ≫ f j)

variable [ShrinkRank C] {K : ℕ → Type} [∀ j, Fintype (K j)] {P Q : Sigma K → Twin C}
    {a : ∀ i, Y ⟶ P i} {t : ∀ i, P i ⟶ Q i} {b : ∀ i, Q i ⟶ Z}
    (few : Meter.Few d K) (h : Pinhole A (d ∘ Sigma.fst) t)
include few h

private lemma dark_list (q : ℕ → (X ⟶ Y))
    (he : 0 < ε) (sl : Slack A ε (d ∘ Sigma.fst) t)
    {c : ℝ} (hc : 0 ≤ c) (cut : ∀ i, Dusk A ε c (d i.1) (b i)) :
    Dark (fun j => ε * d j) (fun j => q j ≫ ∑ k, a ⟨j,k⟩ ≫ t ⟨j,k⟩ ≫ b ⟨j,k⟩) := by
  obtain ⟨F,hF,num⟩ := few
  obtain ⟨B,hB,rank⟩ := sl c hc
  refine ⟨B * (F+1),by positivity, ?_⟩
  intro j z x n o
  dsimp only
  rw [Preadditive.comp_sum,MatSystem.mat_sum,Mat.sum_apply]
  let u := |((Z.d z):ℝ)|
  let H := B * exp (-(1+ε) * |d j|) * (1+u)
  rw [map_sum,Formal.sum_apply]
  refine (rank_sum _ _ (H * (n+1)) ?_).trans (ENNReal.ofReal_le_ofReal ?_)
  · intro k _
    rw [← Category.assoc, ← Category.assoc]
    exact one_path _ _ _ x z (cut _ z) (h.static _) (rank ⟨j,k⟩ u (abs_nonneg _)) n o
  · rw [Finset.card_univ]
    have le := (num j).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) (exp_pos _).le)
    apply (mul_le_mul_of_nonneg_left le (show 0 ≤ H * (n+1) by positivity)).trans
    rw [abs_mul,abs_of_pos he,show -(ε*|d j|) = -(1+ε)*|d j| + |d j| by ring, exp_add]
    unfold H u
    exact le_of_eq (by ring)

private lemma transmit {q : ℕ → (X ⟶ Y)} (hr : 0 < r) (shield : Shield A d Z q)
    (ha : Funded A (d ∘ Sigma.fst) a) (hb : Funded A (d ∘ Sigma.fst) b) :
    Heats 0 (fun j => -(r * |d j|))
      (fun j => q j ≫ ∑ k, a ⟨j,k⟩ ≫ t ⟨j,k⟩ ≫ b ⟨j,k⟩) := by
  obtain ⟨ε,he,sl⟩ := h.rank
  have hp := div_pos hr he
  obtain ⟨c,hc,g,cut,low,high⟩ := split_paid hp he (hb.paid h.paid.target (.const ..))
  have ha := ha.paid (.const ..) h.paid.source
  have push {w} {f : ∀ i, Q i ⟶ Z}
      (hf : Paid A (d ∘ Sigma.fst) (w ∘ Sigma.fst) f) :
      Heats (fun j => ε * d j) w (fun j => q j ≫ ∑ k, a ⟨j,k⟩ ≫ t ⟨j,k⟩ ≫ f ⟨j,k⟩) := by
    apply rescale he
    apply shield
    exact Paid.sum _ (.const ..) (.const ..) few.moderate
      (ha.comp_left (h.paid.comp_left hf))
  rw [show (fun j => -(r * |d j|)) = fun j => -(r / ε * |ε * d j|) from
    funext fun _ => by rw [abs_mul,abs_of_pos he,← mul_assoc,div_mul_cancel₀ _ he.ne']]
  have k := Heats.fade hp (push low) (dark_list few h q he sl hc cut)
  exact (k.add (Heats.cool hp (push high))).congr (fun j => by
    simp only [Preadditive.comp_sub, Finset.sum_sub_distrib, add_sub_cancel])

end

section shield

variable {X Y Z : Twin C} {p : End X} {A a : ℝ}

private lemma power (d : ℕ → ℝ) (hd : Poly d (fun j => j))
    (ha : 0 ≤ a) (hp : TwoDelay a p) (hx : X.toShape.Nonneg)
    (s : Sheet) (hs : bid s < a) :
    ∃ K, ∃ k : 0 < K,
      DWt (twinSys C) d (fun j => .single (j * a) K k) (fun j => j • s) 0
        (fun j => (p ^ j : End X).mat) := by
  obtain ⟨l,hl,h⟩ := hp
  let K := l.K
  let k : 0 < K := l.pos
  have h : DBound (twinSys.{0} C) (.single a K k) s p.mat :=
    (h s hs).weaken_nonneg (fun _ => hx) (.const ..) (fun _ => hl) (fun _ => le_rfl)
  have reg : Regular d (fun j => Label.single (j * a) K k) :=
    ⟨hd.mul (.const ..),hd.mul (.const ..),.const d (log K)⟩
  refine ⟨K,k,?_⟩
  have b (j : ℕ) : Label.ChainBound (fun _ : Fin j => Label.single a K k)
      (.single (j * a) K k) := by
    constructor
    · simp
    · simp
    · intro i
      exact mul_le_of_le_one_left k.le (exp_le_one_iff.mpr
        (neg_nonpos.mpr (Finset.sum_nonneg fun _ _ => ha)))
  have hr := (h.const d).repeat_bound hd reg b
  simp only [mul_zero] at hr
  refine hr.congr ?_
  intro j
  rw [← chain_pow,MatSystem.mat_chain]

private lemma power_shield {d Δ : ℝ}
    (hA : 0 ≤ A) (hd : 0 ≤ d) (hΔ : 0 < Δ)
    (hp : TwoDelay (A * Δ + 1) p) (hx : X.toShape.Nonneg)
    (g : X ⟶ Y) (hz : Z.toShape.Nonneg) :
    Shield A (fun j => d + Δ * j) Z (fun j => (p ^ j : End X) ≫ g) := by
  let u (j : ℕ) := d + Δ * j
  have hu : Poly u (fun j => j) :=
    (((Poly.refl u).sub (.const _ d)).mul (.const _ Δ⁻¹)).congr fun j => by
      unfold u
      field_simp
      ring
  have nn : 0 ≤ A * Δ := by positivity
  obtain ⟨r,hr⟩ := bid_surjective (1/2)
  obtain ⟨K,k,power⟩ := power u hu (by positivity) hp hx r (by linarith)
  intro w f h
  obtain ⟨l,sheet,h⟩ := (Paid.const hA u g).comp_left h
  let K' := max K (l.K * exp (A*d))
  obtain ⟨m,hm⟩ := exists_nat_gt (max (-l.a) (2 - 2 * bid sheet))
  have large (i : Set.Ici m) :
      0 ≤ (i.val : ℝ) * (A*Δ + 1) + l.a ∧ 1 ≤ bid (i.val • r + sheet) - bid 0 := by
    have ⟨ha,hb⟩ := max_le_iff.mp
      (hm.le.trans (Nat.cast_le.mpr (show m ≤ i.val from i.2)))
    rw [map_add,map_nsmul,hr,nsmul_eq_mul,map_zero]
    constructor
    · linarith [mul_nonneg (Nat.cast_nonneg i.val) nn]
    · linarith
  refine ⟨m, Label.single 0 K' (k.trans_le (le_max_left ..)), le_rfl, ?_⟩
  have s := ((power.comp h).of_le (fun j => (zero_add (w j)).le)).reindex
    (fun i : Set.Ici m => i.val)
  have s' := s.drop (s' := fun _ => 0) zero_lt_one (fun i => (large i).2)
  refine (s'.weaken_nonneg (fun _ => hz) (.const ..) (fun i => (large i).1) ?_).congr ?_
  · intro i
    refine max_le (le_max_left ..) (le_max_of_le_right ?_)
    change exp (-((i.val : ℝ) * (A*Δ + 1))) * (l.K * exp (A * |u i|)) ≤ _
    rw [mul_left_comm, ← exp_add, abs_of_nonneg (by unfold u; positivity)]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) l.pos.le
    unfold u
    linarith [(Nat.cast_nonneg i.val : (0:ℝ) ≤ i.val)]
  · intro j
    dsimp only
    rw [Category.assoc]
    rfl

end shield

variable {X Y Z : Theater C} {A : ℝ}

private abbrev baseEnd (p : End X) : End (field X) := ray p

private lemma rays_turn (p : End X) (g : X ⟶ Y) (n : ℕ) :
    (baseEnd p ^ n : End (field X)) ≫ ray g = ray ((p ^ n : End X) ≫ g) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    change 𝟙 _ ≫ _ = ray (𝟙 _ ≫ _)
    simp
  | succ n ih =>
    rw [pow_succ,pow_succ,End.mul_def,End.mul_def,Category.assoc,ih,Category.assoc]
    rfl

variable [ShrinkRank C]

private lemma sparse_ray (hA : 0 ≤ A) {r} (hr : 0 < r)
    {u : ℕ → ℝ} {q : ℕ → (field X ⟶ field Y)}
    (s : Shield A u (field Z) q)
    {f : ℕ → (Y ⟶ Z)} (hf : (meter C hA).Sparse u id f) :
    Heats 0 (fun j => -(r * |u j|)) (fun j => q j ≫ ray (f j)) := by
  induction hf with
  | zero =>
    exact Heats.zero.congr fun j => (Limits.comp_zero ..).symm
  | add ha hb ih₁ ih₂ =>
    exact (ih₁.add ih₂).congr fun j => (Preadditive.comp_add ..).symm
  | narrow a t b few ha ht hb =>
    refine (transmit (a := fun i => ray (a i.1 i.2))
      (t := fun i => ray (t i.1 i.2)) (b := fun i => ray (b i.1 i.2))
      few ht hr s ha hb).congr ?_
    intro j
    rw [ray_sum]
    rfl

private lemma spark (hA : 0 ≤ A) {d Δ : ℝ}
    (hd : 0 ≤ d) (hΔ : 0 < Δ)
    {p : End X} (hp : Del (A * Δ + 1) p) (g : X ⟶ Y)
    {f : ℕ → (Y ⟶ Z)}
    (hf : (meter C hA).Sparse (fun j => d + Δ * j) id f) :
    Heats 0 (fun i => -(i:ℝ)) (fun j => ray ((p ^ j : End X) ≫ g ≫ f j)) := by
  have hp' : TwoDelay (A * Δ + 1) (baseEnd p) := hp
  have s := power_shield hA hd hΔ hp' X.X.nonneg (ray g) Z.X.nonneg
  have h := sparse_ray (X := X) hA (inv_pos.mpr hΔ) s hf
  refine (h.of_le ?_).congr ?_
  · intro j
    dsimp only
    rw [abs_of_nonneg (by positivity),mul_add,inv_mul_cancel_left₀ hΔ.ne']
    exact neg_le_neg (le_add_of_nonneg_left (by positivity))
  · intro j
    rw [rays_turn, ← Category.assoc]
    rfl

/-- Summation criterion for the nonnegative-depth twin propagator
meter. -/
public theorem summation (C : Type*) [Category* C] [Preadditive C]
    [CostCat C] [Linear ℝ C] [CostLinear ℝ C] [ShrinkRank C] (hA : 0 ≤ A) :
    Nonempty (Summation (meter C hA)) :=
  ⟨{ sums f F := Sizzles (fun j => ray (f j)) (ray F)
     unique h k := ray_ext (h.unique k)
     add h k := h.add k
     sub h k := h.sub k
     post g h := h.post (ray g)
     pre g h := h.pre (ray g)
     tail h := h.tail
     cost Δ := A * Δ + 1
     sparse hd hΔ _ _ _ _ hp g _ hf := flash_lift (spark hA hd hΔ hp g hf).paid }⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Telescope.Model
