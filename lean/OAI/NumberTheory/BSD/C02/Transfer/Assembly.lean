module

public import OAI.NumberTheory.BSD.C02.Transfer.Coda
public import OAI.NumberTheory.BSD.C02.Spray.API
public import OAI.NumberTheory.BSD.C02.Mark.Sigma
public import OAI.NumberTheory.BSD.C02.Mark.Voucher
public import OAI.NumberTheory.BSD.C02.Compare.Pattern
public import OAI.NumberTheory.BSD.C02.Transfer.Tree
public import OAI.NumberTheory.BSD.C02.Pair.API
public import OAI.NumberTheory.BSD.C02.Compare.Path
import OAI.NumberTheory.RankCircuits.Cash
import OAI.NumberTheory.BSD.C02.Shear.Sigma
import OAI.NumberTheory.BSD.C02.Compare.Neat

public noncomputable section

namespace OAI.NumberTheory.BSD.C02.Transfer

open Filter Topology

variable {M : Type 1} {I : M → Type 1} {K : Type} [Field K]
variable {D : Catalog Arena2} {A : Slot} {R : Rack D}

/-! ## Two bookkeeping lemmas for assembly along ultrafilters -/

variable {cv : ∀ m, Canvas (I m) K}

lemma prize_sigma (u : Ultrafilter M) (p : ∀ m, Ink (cv m) D)
    (R : Rack D) (H : ℝ)
    {B : Row (Σ m, I m)}
    (x : Stream K 1 B) (y : Stream K R.slot B) :
    (Ink.sigma u p).prize R H x y = Cost.sigmaB u
      (fun m => (p m).prize (A := fun i => B ⟨m,i⟩) R H (fun i => x ⟨m,i⟩) (fun i => y ⟨m,i⟩)) := by
  let w (m : M) := (cv m).U
  have hrow : Row.subtract (Canvas.sigma u cv).U H B =
      Cost.sigma u (fun m => Row.subtract (w m) H (fun i => B ⟨m,i⟩)) :=
    (Cost.sigma_mk u w (fun m i => H * Real.log (Fintype.card (B ⟨m,i⟩)))).symm
  unfold Ink.prize
  rw [Ink.sigma_fee, hrow, Cost.sigmaB_add, Cost.sigmaB_coe]
  congr 1
  apply congrArg
  rw [← map_neg, ← map_sub]
  rfl

private lemma sigreal (u : Ultrafilter M) (w : ∀ m, Ultrafilter (I m))
    {g : M → ℝ} {g₀ : ℝ} (hg : Tendsto g u (𝓝 g₀)) :
    Cost.sigma u (fun m => Cost.real (w m) (g m)) =
      Cost.real (ufSigma u w) g₀ := by
  rw [← Cost.st_eq_iff]
  apply tendsto_nhds_unique (Cost.tendsto_st_sigma u _)
  simp_rw [Cost.st_real]
  exact EReal.tendsto_coe.mpr hg

lemma record_sigma (u : Ultrafilter M) (p : ∀ m, Ink (cv m) D)
    {R : Rack D} (t : Tile (Σ m, I m) K R)
    {g : M → ℝ} {g₀ : ℝ} (hg : Tendsto g u (𝓝 g₀))
    (debit : (Σ m, I m) → ℝ)
    (h : ∀ m, (p m).val (t.pull (Sigma.mk m)) =
      ↑(Cost.mk (cv m).U (fun i => debit ⟨m,i⟩) + (p m).fee R + Cost.real (cv m).U (g m))) :
    (Ink.sigma u p).val t =
      ↑(Cost.mk (Canvas.sigma u cv).U debit + (Ink.sigma u p).fee R + Cost.real (Canvas.sigma u cv).U g₀) := by
  let w (m : M) := (cv m).U
  have e : Cost.mk (Canvas.sigma u cv).U debit =
      Cost.sigma u (fun m => Cost.mk (w m) (fun i => debit ⟨m,i⟩)) :=
    (Cost.sigma_mk u w (fun m i => debit ⟨m,i⟩)).symm
  rw [Ink.sigma_val, Ink.sigma_fee, funext h, Cost.sigmaB_coe, e]
  have e' : Cost.real (Canvas.sigma u cv).U g₀ = _ := (sigreal u w hg).symm
  rw [e', ← map_add, ← map_add]
  rfl

variable {L : Type 1}

@[expose, implicit_reducible]
def columnMist (R : Rack D) (z : Comb ℤ (A * R.slot)) (C : Canvas L K) :
    Mist C.U K R.slot (fun _ => A) :=
  .core _ (fun _ => z.col) (fun _ => z.score)
    (fun _ j r i => ((Int.castRingHom ℚ (z.mat (i,r) j) : ℚ) : K))

abbrev wallPark (R : Rack D) (z : Comb ℤ (A * R.slot)) {H : ℝ}
    (hH : 0 < H) : Park R :=
  ⟨A,H,hH,z⟩

open scoped Classical in
lemma column_match (R : Rack D) (z : Comb ℤ (A * R.slot)) {H : ℝ} (hH : 0 < H)
    (C : Canvas L K) (m : L) :
    let t := Stream.pairTile R H (Mist.origin C.U K 1 (fun _ => A)) (columnMist R z C)
    let t' := (wallPark R z hH).tile L K
    (t.fmt m).Match (t'.fmt m) (t.data m) (t'.data m) := by
  refine Format.Match.of_equiv ((Equiv.prodPUnit A).prodCongr (.refl z.col)) ?_ (fun _ => rfl) ?_
  · intro s x y
    refine and_congr ?_ Iff.rfl
    change (s = wall H → x.1.1 = y.1.1) ↔
      (∀ a, a + wall H = s → a = 0 → x.1 = y.1)
    constructor
    · intro h a he he'
      subst a
      exact Prod.ext (h (by simpa using he.symm)) rfl
    · rintro h rfl
      exact congrArg Prod.fst (h 0 (zero_add _) rfl)
  · rintro ⟨⟨i,⟨⟩⟩,j⟩; funext r
    change (z.mat (i,r) j : K) = ∑ k : A,
      (@ite K ((i,()) = (k,())) (Classical.propDecidable _) 1 0) *
        ((Int.castRingHom ℚ (z.mat (k,r) j) : ℚ) : K)
    simp

variable {reg : Registry D}

/-- Respect for format congruence. We pass this basic law explicitly here. -/
abbrev Matches {C : Canvas L K} (p : Ink C D) :=
  ∀ {R : Rack D} {t t' : Tile L K R},
    (∀ᶠ m in C.U, (t.fmt m).Match (t'.fmt m) (t.data m) (t'.data m)) →
    p.val t = p.val t'

/-- Parked price with both the row and the extra-leg fee subtracted. -/
@[expose] def net (reg : Registry D) (a : ℝ) (R : Rack D)
    (z : Comb ℤ (A * R.slot)) {H : ℝ} (hH : 0 < H) : ℝ :=
  reg.rate a (wallPark R z hH) - reg.fee a R

lemma prize_column {C : Canvas L K} {p : Ink C D} {a : ℝ} (hp : reg.Track a p)
    (hm : Matches p)
    (R : Rack D) (z : Comb ℤ (A * R.slot)) {H : ℝ} (hH : 0 < H) :
    p.prize R H (Mist.origin C.U K 1 _) (columnMist R z C) =
      ↑(Cost.real C.U (net reg a R z hH)) := by
  have hsub : Row.subtract C.U H (fun _ => A) =
      Cost.real C.U (wallPark R z hH).rent := rfl
  rw [Ink.prize, hm (.of_forall (column_match R z hH C)), hp.park, hp.fee, hsub,
    ← WithBot.coe_add, net, map_add, map_sub]
  congr 1
  abel

variable [SprayerAPI]

lemma net_shear {C : Canvas L K} {p : Ink C D} {a : ℝ} (hp : reg.Track a p)
    (hm : Matches p)
    (R : Rack D) (z : Comb ℤ (A * R.slot)) {b} (hb : 0 ≤ b)
    (hy : (columnMist R z C).Compare C.toAtmos b)
    {H J : ℝ} (hH : 0 < H) (hle : H ≤ J) :
    |net reg a R z hH - net reg a R z (hH.trans_le hle)| ≤ 8*b^2/H := by
  have e := SprayerAPI.shear hp.sharp.toSound hH hle hb R hy
  have f := SprayerAPI.anti hp.sharp.toSound hH hle R (Mist.origin C.U K 1 _) (columnMist R z C)
  rw [prize_column hp hm R z hH, prize_column hp hm R z (hH.trans_le hle)] at e f
  rw [← WithBot.coe_add, ← map_add] at e
  rw [WithBot.coe_le_coe, Cost.real_le_real] at e f
  exact (abs_of_nonneg (sub_nonneg.mpr f)).le.trans (sub_le_iff_le_add'.mpr e)

omit [SprayerAPI] in
lemma tendsto_net (u : Ultrafilter M)
    (p : ∀ m, Ink (cv m) D) (a : M → ℝ)
    (hp : ∀ m, reg.Track (a m) (p m))
    (hm : ∀ m, Matches (p m))
    (R : Rack D) (z : Comb ℤ (A * R.slot)) {H : ℝ} (hH : 0 < H) :
    Tendsto (fun m => (net reg (a m) R z hH : EReal)) u
      (𝓝 (Cost.stB ((Ink.sigma u p).prize R H
        (Mist.origin (Canvas.sigma u cv).U K 1 _) (columnMist R z (Canvas.sigma u cv))))) := by
  rw [prize_sigma]
  let f m := (p m).prize R H (Mist.origin (cv m).U K 1 _) (columnMist R z (cv m))
  apply (Cost.tendsto_stB_sigmaB u f).congr
  intro m
  dsimp only [f]
  rw [prize_column (hp m) (hm m) R z hH, Cost.stB_coe, Cost.st_real]

variable [CharZero K]
open HeckeWeil.AR

/-- On the diagonal the common parked price tends (after subtracting
the fee) to the recovered length. -/
lemma tendsto_diagonal (u : Ultrafilter M)
    (p : ∀ m, Ink (cv m) D) (a : M → ℝ) (ha : ∀ m, 0 < a m)
    (hp : ∀ m, reg.Track (a m) (p m))
    (hm : ∀ m, Matches (p m))
    (ht : Tendsto a u atTop)
    [(Canvas.sigma u cv).toAtmos.Air]
    (c : Coda (Canvas.sigma u cv) D) (hc : c.lo = Ink.sigma u p)
    (R : Rack D) (z : Comb ℤ (A * R.slot)) {b} (hb : 0 ≤ b)
    (hy : (columnMist R z (Canvas.sigma u cv)).Compare (Canvas.sigma u cv).toAtmos b)
    (hyi : ∀ m, (columnMist R z (cv m)).Compare (cv m).toAtmos b) :
    Tendsto (fun m => net reg (a m) R z (ha m)) u
      (𝓝 (len (c.point R (columnMist R z (Canvas.sigma u cv))))) := by
  rw [c.len_point (c.gen_compare R hy)]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨H,hH,herr⟩ : ∃ H, 0 < H ∧ 8*b^2/H < ε/2 :=
    ((eventually_gt_atTop (0 : ℝ)).and
      ((tendsto_const_nhds.div_atTop tendsto_id).eventually
        (eventually_lt_nhds (half_pos hε)))).exists
  have t := tendsto_net u p a hp hm R z hH
  erw [← hc, ← c.kit.low_emit hH, c.kit.L.emit_origin 1] at t
  obtain ⟨h₁,h₂⟩ := c.kit.low_compare hH R hb hy
  have lower := lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (sub_lt_self _ (half_pos hε))) h₁
  have upper := h₂.trans_lt (EReal.coe_lt_coe_iff.mpr (add_lt_add_right herr _))
  filter_upwards [ht.eventually (eventually_ge_atTop H), t.eventually (Ioo_mem_nhds lower upper)]
    with m ham he
  rw [Real.dist_eq]
  cash only [herr, EReal.coe_lt_coe_iff.mp he.1, EReal.coe_lt_coe_iff.mp he.2,
    net_shear (hp m) (hm m) R z hb (hyi m) hH ham]

end OAI.NumberTheory.BSD.C02.Transfer

end

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C02.Transfer

open Filter Topology RankCircuits

variable {B : Bench} {R : Run B} {P : Album B} {D : Catalog Arena2}
variable {reg : Registry D} {r : Rack D}

/-! ## The tree of marked prices -/

abbrev Level (R : Run B) (D : Catalog Arena2) (n : ℕ) :=
  Gear → (m : R.All) → Ink (R.canvases (ratioGear n) m) D

abbrev Tracked (reg : Registry D) {n} (x : Level R D n) :=
  ∀ a m, reg.Track a.val (x a m)

/-- Simultaneous choice of price systems, all using one registry. -/
structure Casting (R : Run B) (reg : Registry D) where
  ink {n : ℕ} (p : Node n) : Level R D n
  track {n} (p : Node n) : Tracked reg (ink p)

section choice

private abbrev Weave (R : Run B) (D : Catalog Arena2) :=
  (n j : ℕ) → (a : Gear) → (m : R.All) →
    Registry.Edge D a.val R.allMean (R.canvases (ratioGear n))
      (R.canvases (ratioGear (n+1)) m)

private abbrev Accepts (w : Weave R D)
    (n : ℕ) (x : Level R D n) (j : ℕ) (y : Level R D (n+1)) :=
  ∀ a m {r : Rack D} (v : Voucher _ r) P c,
    (w n j a m).ask v P c →
    v.adjust (y a m) ≤ R.allMean.avg (fun m => (P m).adjust (x a m)) + c

private theorem exists_accepts {P : Backdrop} {seed : Pin.Family D}
    (tune : ∀ l m, (R.canvases l m).Tuned P)
    (life : reg.Life P seed) (w : Weave R D) :
    ∃ k : Casting R reg, ∀ n (p : Node n) j,
      Accepts w n (k.ink p) j (k.ink (p.child j)) := by
  have h0 : ∃ x : Level R D 0, Tracked reg x := by
    choose x hx using fun (a : Gear) m => life.start a.2 (tune (ratioGear 0) m)
    exact ⟨x,hx⟩
  have hs : ∀ n x, Tracked reg x → ∀ j, ∃ y, Tracked reg y ∧ Accepts w n x j y := by
    intro n x hx j
    choose y hy e using fun (a : Gear) m =>
      life.step a.2 (tune _ m) (w n j a m) (x a) (hx a)
    exact ⟨y,hy,e⟩
  obtain ⟨x,hx,e⟩ := exists_tree _ _ h0 hs
  exact ⟨⟨x _,hx _⟩,e⟩

end choice

/-! ## Building recovered spaces from a casting -/

section create

variable {M : Type 1} {I : M → Type 1} {K : Type} [Field K] [CharZero K]
variable {cv : ∀ m, Canvas (I m) K}

private lemma extend_lo [PairAPI] [SprayerAPI] [RecoveryAPI]
    {J : Type 1} {c : Canvas J K} [c.toAtmos.Air]
    {lo : Ink c D} {hi} (cal : Calipers lo hi) :
    ∃ d : Coda c D, d.lo = lo := by
  obtain ⟨s⟩ := SprayerAPI.sprayer cal
  obtain ⟨W, w, t⟩ := RecoveryAPI.exists_recovery s.B.paint
  exact ⟨⟨lo, hi, cal, s, W, t.some, s.B.effects.valid.stbGen⟩, rfl⟩

private lemma extend_sigma [PairAPI] [SprayerAPI] [RecoveryAPI]
    [HeckeWeil.T.WidthRules] [ShortenAPI]
    (u : Ultrafilter M) (p : ∀ m, Ink (cv m) D) (a : M → ℝ)
    [(Canvas.sigma u cv).toAtmos.Air]
    (hp : ∀ m, reg.Track (a m) (p m)) (ht : Tendsto a u atTop) :
    ∃ d : Coda (Canvas.sigma u cv) D, d.lo = Ink.sigma u p := by
  have hf m : (p m).FiniteFee := fun r => ⟨_, (hp m).fee r⟩
  have sh m := (hp m).sharp
  obtain ⟨hi,h⟩ := Ink.sigma_calipers u p a ht (.of_forall sh) (.of_forall hf)
  exact extend_lo h

end create

abbrev branchTrial (ω : Leaf R) (m : PairAt R ω.2.1) :
    Trial R ω.2.1 (ratioGear ω.1) (R.idx ω.2.1) :=
  R.trial ω.2.1 (ratioGear ω.1) m.2

abbrev outer (ω : Leaf R) : Ultrafilter (PairAt R ω.2.1) :=
  ω.2.2.2.val

lemma outer_top (ω : Leaf R) :
    Tendsto (fun m : PairAt R ω.2.1 => m.1.val) (outer ω) atTop := by
  have h := far_tendsto
  rw [← outer_far ω.2.2.2] at h
  exact tendsto_map'_iff.mp h

abbrev leafIdx (ω : Leaf R) := Σ _ : PairAt R ω.2.1, R.idx ω.2.1

/-- Assemble a trial from an outer sample (Fubini limit of run samples). -/
@[implicit_reducible] def leafTrial (ω : Leaf R) : Trial R ω.2.1 (ratioGear ω.1) (leafIdx ω) where
  uf := ufSigma (outer ω) (fun m => (branchTrial ω m).uf)
  atIdx i := i.2
  map_eq := by
    apply Ultrafilter.eq_of_le
    intro s hs
    apply eventually_ufSigma.mpr
    refine .of_forall fun m => ?_
    rw [← (branchTrial ω m).map_eq] at hs
    exact hs

lemma leaf_air (ω : Leaf R) : (Canvas.sigma (outer ω)
    (fun m => (branchTrial ω m).cv)).toAtmos.Air :=
  inferInstanceAs (leafTrial ω).cv.toAtmos.Air

abbrev Stack (R : Run B) (D : Catalog Arena2) :=
  (ω : Leaf R) → Coda (leafTrial ω).cv D

namespace Casting

abbrev branch (k : Casting R reg) (ω : Leaf R) (m : PairAt R ω.2.1) :
    Ink (branchTrial ω m).cv D :=
  k.ink ω.2.2.1 m.1 ⟨ω.2.1,m.2⟩

lemma branch_track (k : Casting R reg) (ω : Leaf R) (m : PairAt R ω.2.1) :
    reg.Track m.1.val (k.branch ω m) := k.track _ _ _

/-- Recovery is taken from the combined price. -/
abbrev Crowned (k : Casting R reg) (s : Stack R D) :=
  ∀ ω, (s ω).lo = Ink.sigma (outer ω) (k.branch ω)

lemma crown [PairAPI] [SprayerAPI] [RecoveryAPI] [HeckeWeil.T.WidthRules] [ShortenAPI]
    (k : Casting R reg) : ∃ s, k.Crowned s := by
  have h (ω : Leaf R) : ∃ c : Coda (leafTrial ω).cv D,
      c.lo = Ink.sigma (outer ω) (k.branch ω) := by
    have := leaf_air ω
    exact extend_sigma (outer ω) (k.branch ω) _ (k.branch_track ω) (outer_top ω)
  exact Classical.skolem.mp h

/-! ## Edge comparison and price formulas -/

/-- Row price to which we can apply the abstract comparison over a tree. -/
def rowPrice (k : Casting R reg) (p : Pattern P r) : RowPrice R where
  raw {n} node J L a m :=
    (p.voucher (R.trial m.1 (ratioGear n) m.2) J L).adjust (k.ink node a m)

lemma finite (k : Casting R reg) (comp : P.Comp R) (p : Pattern P r)
    {n} (node : Node n) {J L} (hJ : 0 < J) (hL : 0 < L) :
    (k.rowPrice p).FiniteAt node J L := by
  obtain ⟨b,hb⟩ := comp.valid p
  intro v
  exact ⟨b + reg.slack r, fun m =>
    (k.track node m.1 ⟨v,m.2⟩).adjust_bd _ (hb _ hJ hL)⟩

lemma outer_price {k : Casting R reg} {s : Stack R D} (hs : k.Crowned s)
    (comp : P.Comp R) (p : Pattern P r) (ω : Leaf R) {J L} (hJ : 0 < J) (hL : 0 < L) :
    let v := p.voucher (leafTrial ω) J L
    (s ω).lo.val v.tile = ↑(v.cost + (s ω).lo.fee r +
      Cost.real (leafTrial ω).cv.U ((k.rowPrice p).outer ω J L)) := by
  rw [hs]
  have ht := RowPrice.tendsto_here (k.finite comp p ω.2.2.1 hJ hL) _ ω.2.2.2
  refine record_sigma (outer ω) (k.branch ω) _ ht _ ?_
  obtain ⟨b,hb⟩ := comp.valid p
  intro m
  exact (k.branch_track ω m).adjust _ (hb _ hJ hL)

def Stepped (k : Casting R reg) (P : Album B) : Prop :=
  ∀ {r : Rack D} (p : Pattern P r), ∃ parent child toll,
    (k.rowPrice p).Step parent child toll p.fee

theorem exists_stepped {b : Backdrop} {seed : Pin.Family D} (life : reg.Life b seed)
    (tune : R.Tuned b) (comp : P.Comp R) :
    ∃ k : Casting R reg, k.Stepped P := by
  choose w hw using fun n j (a : Gear) (m : R.All) =>
    comp.edge (D := D) a.2 (wallJ_ge j) (ratioGear (n+1)) (ratioGear n) m.1 m.2
  obtain ⟨k,hk⟩ := exists_accepts (fun l (m : R.All) => tune m.1 l m.2) life w
  refine ⟨k,?_⟩
  intro r p
  refine ⟨fun j => wallJ j ^ 3 / 128, fun j => wallJ j ^ 5,
    fun n j => (ratioGear n).1 * comp.bill p (wallJ j) / B.W / wallJ j, ?_⟩
  constructor
  · exact ((tendsto_pow_atTop (by norm_num)).comp tendsto_wallJ).atTop_div_const (by norm_num)
  · exact (tendsto_pow_atTop (by norm_num)).comp tendsto_wallJ
  · intro n
    apply ((((comp.bill_lim p).comp tendsto_wallJ).const_mul (ratioGear n).1).div_const B.W).congr
    intro j
    rw [mul_div_cancel₀ _ (wallJ_pos j).ne']
    rfl
  · intro n t j
    exact k.finite comp p _ (wallJ_pos j) (div_pos (pow_pos (wallJ_pos j) _) (by norm_num))
  · intro n t j
    exact k.finite comp p _ (wallJ_pos j) (pow_pos (wallJ_pos j) _)
  · intro n t j a m
    exact hk n t j a m _ _ _ (hw n j a m p)

end Casting
end OAI.NumberTheory.BSD.C02.Transfer

end

/-!
Integral matrix tests in patterns.

* Every pattern target is a comparison tensor (center-convertible with
  the origin), with budget given by the score bound.
* In particular we can test against a product: a neat script times
  a fixed comparison tensor.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.C02.Transfer

open Filter Matrix
open scoped RankCircuits

variable {K : Type} [Field K] {B : Bench} {A : Row Time} {F : Slot}

private theorem scalar {I : Type*} (a : Atmos I K) (i : I) (z : ℤ) :
    (a.tariff i).scalar (Int.castRingHom K z) ≤ 0 := by
  have hn (n : ℕ) : (a.tariff i).scalar n ≤ 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ]
      exact (a.scalar_add_le ..).trans (max_le ih (by simp))
  change (a.tariff i).scalar ↑z ≤ 0
  obtain ⟨n, rfl | rfl⟩ := z.eq_nat_or_neg
  · simpa using hn n
  · simpa only [Int.cast_neg, Int.cast_natCast, a.scalar_neg] using hn n

section Reed

variable {I : Type*} (t : I → Time)

@[expose] public def stream (m : Reed (A * fun _ => F)) (U : Ultrafilter I) (K : Type) [Field K] :
    Mist U K F (A ∘ t) where
  val i := m.spray K (t i)
  near := Tiny.of_centered (.of_forall fun _ => Format.supp_atom ..)

open scoped Classical in
private theorem reed_compare (m : Reed (A * fun _ => F)) (a : Atmos I K)
    {b : ℝ} (hb : ∀ n j, |(m n).score j| ≤ b) :
    (stream t m a.U K).Compare a b := by
  let z (i : I) : Comb K ((A ∘ t) i * F) :=
    (m (t i)).map (Int.castRingHom K)
  refine ⟨.of_forall (fun _ => Format.supp_atom ..), ?_, ?_⟩
  · intro r hr
    filter_upwards with i
    refine ⟨(z i).matᵀ, ?_, ?_⟩
    · intro j f x
      change (z i).mat (x,f) j = ∑ k : ((A ∘ t) i * F),
        (z i).mat k j * (if k = (x,f) then 1 else 0)
      simp
    · intro j k
      refine (scalar a i ((m (t i)).mat k j)).trans ?_
      rw [← WithBot.coe_zero, WithBot.coe_le_coe]
      change 0 ≤ r + 0 - (m (t i)).score j
      cash only [hr, hb (t i) j]
  · intro r hr
    filter_upwards with i
    refine ⟨(z i).invᵀ, ?_, ?_⟩
    · intro j f x
      change (if j = (x,f) then 1 else 0) = ((z i).invᵀ * (z i).matᵀ) j (x,f)
      rw [← Matrix.transpose_mul, (z i).right, Matrix.transpose_one, Matrix.one_apply]
    · intro j k
      refine (scalar a i ((m (t i)).inv k j)).trans ?_
      rw [← WithBot.coe_zero, WithBot.coe_le_coe]
      change 0 ≤ r + (m (t i)).score k - 0
      cash only [hr, hb (t i) k]

end Reed

variable {r : Run B} {v : B.V} {l : Gear} {I : Type 1} (T : Trial r v l I)
variable {D : Catalog Arena2} {G : Slot}

public abbrev _root_.OAI.NumberTheory.BSD.C02.Trial.reedMist (m : Reed (A * fun _ => F)) :=
  stream T.time m T.cv.U (B.K v)

public theorem _root_.OAI.NumberTheory.BSD.C02.Trial.reedMist_compare (m : Reed (A * fun _ => F)) {b : ℝ}
    (hb : ∀ n j, |(m n).score j| ≤ b) : (T.reedMist m).Compare T.cv.toAtmos b :=
  reed_compare _ _ _ hb

@[expose] public def tandem (m : Reed A) (z : Comb ℤ (G * F)) :
    Reed (A * (fun _ => G) * fun _ => F) :=
  ((m.prod (Reed.const z)).reix (Row.prodAssoc A (fun _ => G) (fun _ => F)).symm)

public theorem tandem_neat {m : Reed A} (hm : m.Neat) (z : Comb ℤ (G * F)) :
    (tandem m z).Neat :=
  (hm.prod (.const z)).reix _

private theorem tandem_match (R : Rack D) (m : Reed A) (z : Comb ℤ (G * R.slot))
    (i : I) :
    (T.reed (tandem m z) i).Match
      (((T.right (m.duo B) 1 i).kron (columnMist R z T.cv i)).remap
        (Rack.Iso.leftUnit R).perm) := by
  refine Format.Match.of_equiv (Equiv.refl ((m (T.time i)).col × z.col)) ?_ ?_ ?_
  · intro s x y
    change ((∀ a, (1 : ℝ) • a = s → a = 0 → x.1 = y.1) ∧
      (s = 0 → x.2 = y.2)) ↔ (s = 0 → x = y)
    erw [Prod.ext_iff (x := x) (y := y)]
    simp [imp_and]
  · intro x
    change 1 * (m (T.time i)).score x.1 + z.score x.2 =
      (m (T.time i)).score x.1 + z.score x.2
    rw [one_mul]
  · intro j
    funext r x
    let a := (m (T.time i)).mat x.1 j.1
    let b := z.mat (x.2,r) j.2
    change B.intEmb v (a : (NumberField.RingOfIntegers B.F)) * ((b : ℚ) : B.K v) =
      ((a*b : ℤ) : B.K v)
    simp

public theorem tandem_point (R : Rack D) (m : Reed A) (z : Comb ℤ (G * R.slot))
    (c : Coda T.cv D) (h : (m.duo B).Realized r)
    (hz : c.Gen R (columnMist R z T.cv)) :
    c.point R (T.reed (tandem m z)) =
      c.W.via (.leftUnit R)
        (c.W.ten (T.path c (m.duo B) 1) (c.point R (columnMist R z T.cv))) := by
  obtain ⟨_, p⟩ := h
  let x : Mist T.cv.U (B.K v) ((1 : Rack D).slot) (A ∘ T.time) := ⟨_,p.right T one_pos⟩
  have hg : c.Gen 1 x := (p.align T c one_pos).right
  rw [T.path_pos _ _ one_pos]
  change c.point R (T.reedMist (tandem m z)) =
    c.W.via (.leftUnit R) (c.W.ten (c.point 1 x) _)
  rw [← c.point_kron hg hz, ← c.point_remap (hg.kron hz)]
  exact c.point_match R (.of_forall (tandem_match T R m z))

end OAI.NumberTheory.BSD.C02.Transfer
