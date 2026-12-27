module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route.Ease
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route.Shave
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.MomentBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.ProductImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic

/-!
# Pointwise cut calculus: reconstruction and operations
-/


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route

open CategoryTheory BSD.Bound BSD.P3.Vol

variable {C : Type*} [Category C] [Preadditive C] [Linear ℝ C] [CostCat C] [CostLinear ℝ C]
variable {W : C}

open Log RMat Topology Filter

variable {X Y : RList}

variable {a : PMMF W (cut W Y).sh (cut W X).sh}

/-- Read off entry, zero outside cut. -/
def peek (a : PMMF W (cut W Y).sh (cut W X).sh) (y : Y) (x : X) (D : ℕ) :
    End (Formal.of W) :=
  if hy : Y.d y ≤ D then
    if hx : X.d x ≤ D then a D ⟨y,hy⟩ ⟨x,hx⟩ else 0
  else 0

omit [CostCat C] [CostLinear ℝ C] in
lemma peek_eq (y : Y) (x : X) (D : ℕ) (hy : Y.d y ≤ D) (hx : X.d x ≤ D) :
    peek a y x D = a D ⟨y,hy⟩ ⟨x,hx⟩ := by simp [peek,hy,hx]

lemma peek_step (y : Y) (x : X) (D : ℕ) (hy : Y.d y ≤ D) (hx : X.d x ≤ D+1) :
    peek a y x (D+1) - peek a y x D =
      diffRaw a D ⟨y,hy⟩ ⟨x,hx⟩ := by
  rw [peek_eq _ _ _ (hy.trans (Nat.le_succ D)) hx, peek, _root_.dite_eq_left hy, diffRaw]
  rfl

variable {I : Type*}

/-- Tails with gain in start+offset are summable with gain in start. -/
lemma tails {δ : ℝ} (d : I → ℕ) (f : I → ℕ → End (Formal.of W))
    (h : Decays (fun e : Σ _i : I, ℕ => ell (d e.1 + e.2 : ℕ)) δ
      (fun e => (d e.1 + e.2 : ℕ)) (fun e => f e.1 e.2)) :
    (∀ i, Summable (f i)) ∧ Decays (fun i => ell (d i)) δ (fun i => d i)
      (fun i => ∑' n, f i n) := by
  let G := Grading.nat (fun i => ell (d i))
  have hp : Poly G.param (fun e => ell (d e.1 + e.2 : ℕ)) := by
    change Poly (fun e : Σ _i : I, ℕ => |ell (d e.1)| + ell e.2) _
    push_cast
    growth_bound
  refine Decays.grade (Decays.pays_deg G) ((h.mono hp).of_le ?_) ((h.mono hp).of_le ?_)
  · intro e
    exact Nat.cast_le.mpr (Nat.le_add_left ..)
  · intro e
    exact Nat.cast_le.mpr (Nat.le_add_right ..)

/-! Faithfulness and support lifting: each fixed entry converges. -/

lemma peek_tendsto {g : CQ W X Y} {f : RMat W X Y}
    (h : CutOf g f) (ha : g.Represents a) (y : Y) (x : X) :
    Tendsto (peek a y x) atTop (𝓝 (f y x)) := by
  let D := max (Y.d y) (X.d x)
  have hy (n) : Y.d y ≤ D+n := Nat.le_add_right_of_le (le_max_left ..)
  have hx (n) : X.d x ≤ D+n := Nat.le_add_right_of_le (le_max_right ..)
  have hs := tails (fun _ : Unit => D)
    (fun _ n => a (D+n) ⟨y,hy n⟩ ⟨x,hx n⟩ - f y x)
    (small_entries (ha.rel h.repr) _ (fun _ => ⟨y,hy _⟩) (fun _ => ⟨x,hx _⟩))
  have ht := (hs.1 ()).tendsto_atTop_zero.add_const (f y x)
  rw [zero_add] at ht
  rw [← tendsto_add_atTop_iff_nat D]
  refine ht.congr fun n => ?_
  rw [Nat.add_comm n, peek_eq y x _ (hy n) (hx n), sub_add_cancel]

public lemma CutOf.faithful {g : CQ W X Y} {f f' : RMat W X Y}
    (h : CutOf g f) (h' : CutOf g f') : f = f' :=
  RMat.ext fun y x => tendsto_nhds_unique
    (peek_tendsto h g.represents_mat y x)
    (peek_tendsto h' g.represents_mat y x)

public lemma CutOf.rawSupported {g : CQ W X Y} {f : RMat W X Y}
    {S : Subalgebra ℝ (End W)}
    (h : CutOf g f) (hS : IsClosed (S : Set (End W)))
    (hg : g.Supported S) : RawSupported S f := by
  obtain ⟨a,ha,ea⟩ := hg
  intro y x n
  refine hS.mem_of_tendsto
    (Formal.end_tendsto_iff.mp (peek_tendsto h ha y x) n) ?_
  filter_upwards [eventually_ge_atTop (Y.d y), eventually_ge_atTop (X.d x)]
    with D hy hx
  rw [peek_eq _ _ _ hy hx]
  exact ea _ _ _ n

/-! Fullness. -/

/-- Decode via entrywise limits. -/
def decode (a : PMMF W (cut W Y).sh (cut W X).sh) :
    RMat W X Y :=
  fun y x => limUnder atTop (peek a y x)

variable {δ : ℝ}

lemma shave_cost (hδ : 0 < δ)
    {d : I → ℕ} {f : I → End (Formal.of W)}
    (wide : Decays (fun i => ell (d i)) 0 (fun i => d i) f)
    (sharp : Decays (fun i => ell (d i)) δ (fun _ => 0) f) :
    Decays (fun i => ell (d i)) (δ/2) (fun i => d i) f := by
  obtain ⟨b,c,_,hc,hw⟩ := wide.pm
  obtain ⟨t,ht,hs⟩ := sharp.pm_zero
  apply Decays.of_pm (b := max b t) (fun _ => by positivity) hc
  exact (shave hδ (ht.trans (le_max_right b t))
    (d := fun i => c * d i)
    ((hw.relax (fun _ => le_rfl) (fun _ => le_max_left _ t)).of_le (by intro; simp))
    (hs.relax (fun _ => le_rfl) (fun _ => le_max_right ..))
    (fun _ => by positivity) (by growth_bound)).of_le (by intro; simp)

omit [CostLinear ℝ C] in
lemma peek_sharp (ha : Ease δ a) (d : I → ℕ) (y : I → Y) (x : I → X)
    (hy : ∀ i, Y.d (y i) ≤ d i) :
    Decays (fun i => ell (d i)) δ (fun _ => 0) (fun i => peek a (y i) (x i) (d i)) := by
  apply Decays.cases (fun i => X.d (x i) ≤ d i)
  · let J := {i // X.d (x i) ≤ d i}
    exact (ha.entries (fun i : J => d i) (fun i => ⟨_,hy i⟩) (fun i => ⟨_,i.prop⟩)).congr
      fun i => (peek_eq _ _ _ (hy i) i.prop).symm
  · exact Decays.of_zero fun i => by rw [peek,_root_.dite_eq_left (hy i), _root_.dite_eq_right i.prop]

lemma decode_error (hδ : 0 < δ) (we : Ease δ a)
    (ha : (point W).ctrl.Small (diffRaw a))
    (d : I → ℕ) (y : I → Y) (x : I → X)
    (hy : ∀ i, Y.d (y i) ≤ d i) (hx : ∀ i, X.d (x i) ≤ d i+1) :
    Decays (fun i => ell (d i)) (δ/2) (fun i => d i)
      (fun i => decode a (y i) (x i) - peek a (y i) (x i) (d i)) := by
  let v i (n : ℕ) := peek a (y i) (x i) (d i+n)
  obtain ⟨hs,ht⟩ := tails (δ := δ/2) d (fun i n => v i (n+1) - v i n) (by
    let D (p : Σ _i : I, ℕ) := d p.1+p.2
    have hy' p : Y.d (y p.1) ≤ D p := Nat.le_add_right_of_le (hy _)
    have hx' p : X.d (x p.1) ≤ D p + 1 :=
      (hx _).trans (Nat.succ_le_succ (Nat.le_add_right ..))
    refine shave_cost hδ ?_ ?sharp
    case sharp =>
      exact ((peek_sharp we (fun p => D p+1) (fun p => y p.1) (fun p => x p.1)
        (fun p => (hy' p).trans (Nat.le_succ _))).mono
        (show Poly (fun p => ell (D p)) _ from by push_cast; growth_bound)).sub
          (peek_sharp we D _ _ hy')
    exact (small_entries ha D (fun p => ⟨_,hy' p⟩) (fun p => ⟨_,hx' p⟩)).congr
      (fun p => (peek_step _ _ _ (hy' p) (hx' p)).symm))
  refine ht.congr fun i => ?_
  apply (eq_sub_iff_add_eq).mpr
  symm
  apply Tendsto.limUnder_eq
  rw [← tendsto_add_atTop_iff_nat (d i)]
  refine ((hs i).hasSum.tendsto_sum_nat.add_const (v i 0)).congr fun n => ?_
  rw [Finset.sum_range_sub, sub_add_cancel, Nat.add_comm n]

lemma decode_forward (hδ : 0 < δ) (we : Ease δ a)
    (ha : (point W).ctrl.Small (diffRaw a)) :
    Decay (δ/2) (gap _ _ 1) (decode a) := by
  -- Start one depth early in case of a descending entry.
  let d (p : Y × X) := max (Y.d p.1) (X.d p.2 - 1)
  have hy p : Y.d p.1 ≤ d p := le_max_left ..
  have hx p : X.d p.2 ≤ d p + 1 := Nat.sub_le_iff_le_add.mp (le_max_right ..)
  have hp : Poly (size X Y) (fun p => ell (d p)) := by
    refine Moderate.ell (((moderate_dy X Y).max (moderate_dx X Y)).of_le' fun p => ?_)
    rw [abs_of_nonneg (Nat.cast_nonneg _), ← Nat.cast_max]
    exact Nat.cast_le.mpr (max_le_max le_rfl (Nat.sub_le ..))
  have herr := (decode_error hδ we ha d Prod.fst Prod.snd hy hx).mono hp
  have herr := herr.of_le_add (g' := fun p => gap X Y 1 p.1 p.2)
    (Poly.const _ 1) (fun p => (gap_le ..).trans (by exact_mod_cast hx p))
  have hini : Decays (fun p => ell (d p)) (δ/2) (fun p => gap X Y 1 p.1 p.2)
      (fun p => peek a p.1 p.2 (d p)) := by
    apply Decays.cases (fun p => X.d p.2 ≤ d p)
    · let J := {p : Y × X // X.d p.2 ≤ d p}
      have h := (we.relax (show δ/2 ≤ δ by linarith)).entries (fun p : J => d p)
        (fun p => ⟨_,hy p⟩) (fun p => ⟨_,p.prop⟩)
      refine (h.congr fun p => (peek_eq _ _ _ (hy p) p.prop).symm).of_le ?_
      rintro ⟨p,hp⟩
      dsimp [d] at hp ⊢
      rw [gap, one_mul, _root_.ite_eq_right (by omega)]
    · exact Decays.of_zero fun p => by rw [peek,_root_.dite_eq_left (hy p), _root_.dite_eq_right p.prop]
  exact (herr.add (hini.mono hp)).congr fun _ => sub_add_cancel ..

public lemma Compatible.fullness {g : CQ W X Y} (hg : Compatible g)
    (hw : ∃ a, g.Represents a ∧ ∃ δ > 0, Ease δ a) :
    ∃ f, CutOf g f ∧ ∃ ε > 0, Decay ε (gap _ _ 1) f := by
  obtain ⟨a,hr,δ,hδ,we⟩ := hw
  have ha := hr.compatible_iff.mp hg
  have h := decode_forward hδ we ha
  refine ⟨decode a, ⟨h.relax (half_pos hδ).le, hr.of_rel ?_⟩, _, half_pos hδ, h⟩
  apply point_small (cut W Y).size (cut W X).size
  have hd := decode_error hδ we ha (fun p : Σ D, Y.cut D × X.cut D => p.1)
    (fun p => p.2.1.val) (fun p => p.2.2.val)
    (fun p => p.2.1.prop) (fun p => p.2.2.prop.trans (Nat.le_succ _))
  refine (hd.relax (half_pos hδ).le).congr ?_
  rintro ⟨D,y,x⟩
  rw [peek_eq _ _ _ y.prop x.prop]
  rfl

/-! Discrete integration used in ghost-product correction. -/

abbrev StepMatrix (W : C) (X Y : RList) :=
  PMMF W (cut W Y).sh ((cut W X).pull point_next).sh

def pad (b : StepMatrix W X Y) (y : Y) (x : X) (D : ℕ) :
    End (Formal.of W) :=
  if h : Y.d y ≤ D ∧ X.d x ≤ D+1 then b D ⟨y,h.1⟩ ⟨x,h.2⟩ else 0

def primitive (b : StepMatrix W X Y) :
    PMMF W (cut W Y).sh (cut W X).sh :=
  fun D y x => ∑ E : Fin D, pad b y.val x.val E

variable {b : StepMatrix W X Y}

lemma diffRaw_primitive : diffRaw (primitive b) = b := by
  ext D y x : 3
  simp only [diffRaw, primitive, RList.cutMap_val]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]
  rw [show pad b y.val x.val D = b D y x from _root_.dite_eq_left ⟨y.prop,x.prop⟩]
  split_ifs with hx
  · exact add_sub_cancel_left ..
  rw [sub_zero, Finset.sum_eq_zero, zero_add]
  intro E _
  exact _root_.dite_eq_right fun h => hx (h.2.trans E.isLt)

lemma primitive_entries {S : Subalgebra ℝ (End W)} (he : QMat.Entries S b) :
    QMat.Entries S (primitive b) := by
  intro D y x
  apply (Formal.support S).sum_mem
  intro E _
  unfold pad
  split
  · exact he _ _ _
  · exact (Formal.support S).zero_mem

lemma pad_decays (hb : Ease δ b) (d : I → ℕ) (y : I → Y) (x : I → X) :
    Decays (fun i => ell (d i)) δ (fun _ => 0) (fun i => pad b (y i) (x i) (d i)) := by
  let p i := Y.d (y i) ≤ d i ∧ X.d (x i) ≤ d i+1
  apply Decays.cases p
  · exact (hb.entries (fun i : Subtype p => d i)
      (fun i => ⟨_,i.prop.1⟩) (fun i => ⟨_,i.prop.2⟩)).congr
      fun i => by rw [pad, _root_.dite_eq_left i.prop]
  · exact Decays.of_zero fun i => _root_.dite_eq_right i.prop

lemma primitive_ease (hb : Ease δ b) :
    Ease δ (primitive b) := by
  let J := Σ D, Y.cut D × X.cut D
  let K := Σ j : J, Fin j.1
  refine Decays.sum_variable
    (f := fun j : J => fun E : Fin j.1 => pad b j.2.1.val j.2.2.val E) ?_ ?_
  · simp only [Fintype.card_fin]
    growth_bound
  · refine (pad_decays hb (fun k : K => k.2)
      (fun k => k.1.2.1.val) (fun k => k.1.2.2.val)).mono ?_
    refine (Poly.refl _).of_le fun k => ?_
    simp [abs_of_nonneg (ell_nonneg _)]

public lemma integration {S : Subalgebra ℝ (End W)}
    {h : Rect W X Y} (he : Mellow S h) :
    ∃ g : CQ W X Y, Mellow S g ∧ diff g = h := by
  obtain ⟨b,hb,eb,δ,hδ,w⟩ := he
  have v := primitive_ease w
  have hp := QMat.represents_mk (X := cut W X) (Y := cut W Y)
    _ (point_good_decays (cut W Y).size (cut W X).size (v.relax hδ.le))
  exact ⟨_, ⟨_,hp,primitive_entries eb,_,hδ,v⟩, hp.diff.eq hb diffRaw_primitive⟩

/-! Products, both coefficient orders. -/

variable {Z : RList} {f : RMat W Y Z} {g : RMat W X Y}

public lemma gap_mul {a b : ℝ} {m n r : ℕ}
    (hf : Decay a (gap Y Z m) f) (hg : Decay b (gap X Y n) g)
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hr : r ≤ m*n) :
    Decay (a+b) (gap X Z r) (f*g) :=
  hf.mul_of_paid hg (pay_gap hm) (gap_triangle hn hr)

public lemma gap_rev {a b : ℝ} {m n r : ℕ}
    (hf : Decay a (gap Y Z m) f) (hg : Decay b (gap X Y n) g)
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hr : r ≤ m*n) :
    Decay (a+b) (gap X Z r) (g.t * f.t).t :=
  hf.mul_rev_of_paid hg (pay_gap hm) (gap_triangle hn hr)

omit [Linear ℝ C] [CostLinear ℝ C] in
lemma cut_tail (D : ℕ) (k : Y → End (Formal.of W)) (hk : Summable k) :
    ∑' y, ({y | Y.d y ≤ D}ᶜ : Set Y).indicator k y =
      (∑' y, k y) - ∑ y : Y.cut D, k y.val := by
  rw [eq_sub_iff_add_eq, add_comm, ← tsum_subtype, ← tsum_fintype (L := .unconditional _)]
  exact hk.tsum_subtype_add_tsum_subtype_compl {y | Y.d y ≤ D}

lemma moderate_r (d : I → ℕ) (x : I → X) (h : ∀ i, X.d (x i) ≤ d i) :
    Moderate (fun i => ell (d i)) (fun i => X.r (x i)) :=
  ell_r_poly h

lemma product_error (hf : ForwardBound f) (hg : ForwardBound g)
    (k : Z → X → Y → End (Formal.of W))
    (hk : ∀ z x y, k z x y = f z y * g y x ∨ k z x y = g y x * f z y)
    (hs : ∀ z x, Summable (k z x)) :
    (point W).ctrl.Rel
      (compress (fun z x => ∑' y, k z x y : RMat W X Z))
      (fun D z x => ∑ y : Y.cut D, k z.val x.val y.val) := by
  apply point_small (cut W Z).size (cut W X).size
  let J := Σ D, Z.cut D × X.cut D
  let z (p : J) := p.2.1.val
  let x (p : J) := p.2.2.val
  let t (p : J) := ({y | Y.d y ≤ p.1}ᶜ : Set Y).indicator (k (z p) (x p))
  refine ((Decay.inner (k := t) z x hf hg
    (moderate_r Sigma.fst z (fun p => p.2.1.prop))
    (moderate_r Sigma.fst x (fun p => p.2.2.prop))
    (pay_gap le_rfl) ?_ ?_).2.relax (by simp)).congr
      (fun p => cut_tail _ _ (hs _ _))
  · intro p y
    unfold t Set.indicator
    split
    · exact .inr (hk ..)
    · exact .inl rfl
  · intro p y h
    have hy : p.1 < Y.d y := by
      by_contra! e
      simp [t,e] at h
    refine le_add_of_le_of_nonneg (le_max_of_le_left ?_) (le_max_right ..)
    have hz : Z.d (z p) < Y.d y := p.2.1.prop.trans_lt hy
    rw [gap,one_mul,_root_.ite_eq_left hz]
    exact Nat.cast_le.mpr hy.le

public lemma CutOf.mul {F : CQ W Y Z} {G : CQ W X Y}
    (hf : CutOf F f) (hg : CutOf G g) :
    CutOf (F*G) (f*g) :=
  ⟨(gap_mul hf.forward hg.forward le_rfl le_rfl le_rfl).relax (by simp),
    (hf.repr.mul hg.repr).of_rel (product_error hf.forward hg.forward
      (fun z x y => f z y * g y x) (fun _ _ _ => .inl rfl)
      (Decay.summable hf.forward hg.forward (pay_gap le_rfl)))⟩

public lemma CutOf.rev {F : CQ W Y Z} {G : CQ W X Y}
    (hf : CutOf F f) (hg : CutOf G g) :
    CutOf (F.rev G) (g.t * f.t).t :=
  ⟨(gap_rev hf.forward hg.forward le_rfl le_rfl le_rfl).relax (by simp),
    (hg.repr.t.mul hf.repr.t).t.of_rel (product_error hf.forward hg.forward
      (fun z x y => g y x * f z y) (fun _ _ _ => .inr rfl)
      (Decay.summable_rev hf.forward hg.forward (pay_gap le_rfl)))⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route
