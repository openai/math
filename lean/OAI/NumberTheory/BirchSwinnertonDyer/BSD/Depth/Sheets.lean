module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Chart.Onboard
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Sum
public import Mathlib.Data.Finsupp.Order


@[expose] public noncomputable section

set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth
open CategoryTheory P3.Vol _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

/-! We want an auxiliary label with an additive valuation (the bid) surjecting
onto ℝ. Weakening the label must make the bid drop by at least one if it
changes: then we can afford to move a twist across *uniformly in the pair
of labels*, by scalar decay. The following order does just this. -/

abbrev Sheet := ℝ →₀ ℤ

private def loss : Sheet →+ ℝ where
  toFun s := s.sum fun x n => max 1 x * n
  map_zero' := by simp
  map_add' _ _ := Finsupp.sum_add_index' (by simp) (by simp [mul_add])

@[no_expose] def bid : Sheet →+ ℝ := -loss

private lemma bid_single {x : ℝ} (hx : 1 ≤ x) : bid (Finsupp.single x 1) = -x := by
  change -((Finsupp.single x (1 : ℤ)).sum fun x n => max 1 x * n) = _
  rw [Finsupp.sum_single_index (by simp)]
  simp [max_eq_right hx]

lemma bid_surjective : Function.Surjective bid := by
  intro b
  let x := max 1 (1 - b)
  refine ⟨Finsupp.single x 1 - Finsupp.single (x+b) 1, ?_⟩
  rw [map_sub,bid_single (le_max_left ..),bid_single (show 1 ≤ x+b by
    linarith [show 1-b ≤ x from le_max_right ..])]
  ring

private lemma loss_pos {s : Sheet} (hs : 0 < s) : 1 ≤ loss s := by
  obtain ⟨x,hx⟩ : s.support.Nonempty := Finsupp.support_nonempty_iff.mpr hs.ne'
  have hp y (hy : y ∈ s.support) : (1:ℝ) ≤ s y := by
    have hn : 0 ≤ s y := hs.le y
    have := Finsupp.mem_support_iff.mp hy
    exact_mod_cast (show 1 ≤ s y by omega)
  change 1 ≤ ∑ y ∈ s.support, max 1 y * (s y : ℝ)
  exact (one_le_mul_of_one_le_of_one_le (le_max_left 1 x) (hp x hx)).trans
    (Finset.single_le_sum (fun y hy =>
      mul_nonneg (by positivity) (zero_le_one.trans (hp y hy))) hx)

lemma bid_gap {s t : Sheet} (h : s < t) : 1 ≤ bid s - bid t := by
  change 1 ≤ -loss s - -loss t
  have := loss_pos (sub_pos.mpr h)
  rw [map_sub] at this
  linarith

open Chart

universe w
variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]
  [Linear ℝ C] [CostLinear ℝ C] {I : Type w}

section

variable {X Y Z : Formal C}

/-- Bundled form of the twist-and-substitute operation on formal series. -/
def twirl (b : ℝ) : (X ⟶ Y) →L[ℝ] (X ⟶ Y) where
  toFun f := tilt b f
  map_add' f g := by
    ext n
    simp only [Formal.add_apply, tilt_eq, smul_add, Finset.sum_add_distrib]
  map_smul' a f := by
    ext n
    simp only [RingHom.id_apply, Formal.smul_apply, tilt_eq, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => smul_comm _ a _
  cont := by
    refine (Formal.continuous_iff).2 fun n => ?_
    change Continuous fun f => tilt b f n
    simp only [tilt_eq]
    exact continuous_finsetSum _ fun i _ =>
      continuous_const.smul (Formal.continuous_iff.1 continuous_id i)

lemma twirl_eq (b : ℝ) (f : X ⟶ Y) (n : ℕ) :
    twirl b f n = ∑ i ∈ Finset.range (n+1), tilt_coeff b n i • f i :=
  tilt_eq b f n

lemma twirl_comp (b c : ℝ) (f : X ⟶ Y) (g : Y ⟶ Z) :
    twirl (b+c) (f ≫ g) = twirl b f ≫ twirl c g :=
  tilt_comp b c f g

lemma twirl_id (X : Formal C) : twirl 0 (𝟙 X) = 𝟙 X :=
  tilt_id X.base

private lemma twirl_chain {n : ℕ} {X : Fin (n+1) → Formal C} (r : Fin n → Sheet)
    (F : ∀ i, X (src i) ⟶ X (tgt i)) :
    twirl (bid (∑ i, r i)) (chain F) =
      chain (X := X) (fun i => twirl (bid (r i)) (F i)) := by
  induction n with
  | zero => rw [Fin.sum_univ_zero,map_zero,chain_nil,twirl_id,chain_nil]
  | succ n ih =>
    rw [sum_tgt r,map_add,chain_cons F,twirl_comp,
      ih (X := fun i => X (tgt i)) (fun i => r (tgt i)),chain_cons (X := X)]

end

/-- Pair of tests with auxiliary bid shifted into the second cost. -/
abbrev twinSys (C : Type*) [Category* C] [Preadditive C] [CostCat C]
    [Linear ℝ C] [CostLinear ℝ C] : WSys.{w} (Formal C) Sheet where
  Good u r w F :=
    (entireSys C).Good u (fun _ => ()) w F ∧
    (sixth.sys C).Good u (fun _ => ()) (fun i => w i - 3 * bid (r i))
      (fun i => twirl (bid (r i)) (F i))

section
variable {X Y : I → Formal C} {u w : I → ℝ} {r r' : I → Sheet}
  {F : ∀ i, X i ⟶ Y i}

/-- Drop the bid by any uniformly positive amount. -/
lemma WSys.Good.drop
    (h : (twinSys C).Good u r w F) {a : ℝ} (ha : 0 < a)
    (hr : ∀ i, a ≤ bid (r i) - bid (r' i)) :
    (twinSys C).Good u r' w F := by
  refine ⟨h.1, ?_⟩
  have hs : (sixth.sys C).Good u (fun _ => ()) (fun i => 3 * (bid (r i) - bid (r' i)))
      (fun i => twirl (-(bid (r i) - bid (r' i))) (𝟙 (Y i))) :=
    tilt_static u (fun i => (Y i).base) _ a ha hr
  have He := h.2.comp hs
  simp only [← twirl_comp, Category.comp_id, neg_sub, add_sub_cancel] at He
  exact He.of_le (fun i => by linarith)

private lemma rel
    (h : (twinSys C).Good u r w F) (hr : ∀ i, r i ≤ r' i) :
    (twinSys C).Good u r' w F := by
  refine ⟨h.1, ?_⟩
  let p i := r i = r' i
  apply WSys.Good.glue p
  · have hs := h.2.reindex (fun i : {i // p i} => i.1)
    simpa only [show ∀ i : {i // p i}, r i = r' i from fun i => i.2] using hs
  · let e (i : {i // ¬ p i}) := i.1
    have hs : (twinSys C).Good (fun i => u (e i)) (fun i => r (e i))
        (fun i => w (e i)) (fun i => F (e i)) :=
      ⟨h.1.reindex e,h.2.reindex e⟩
    exact (hs.drop zero_lt_one (fun i => bid_gap ((hr i).lt_of_ne i.2))).2

instance : (twinSys.{w} C).Law where
  reindex h e := ⟨h.1.reindex e,h.2.reindex e⟩
  mono h hu := ⟨h.1.mono hu,h.2.mono hu⟩
  relax := rel
  of_le_add h _ hp hw :=
    ⟨h.1.of_le_add hp hw, h.2.of_le_add hp (fun i => by linarith [hw i])⟩
  glue p hp hn := ⟨.glue p hp.1 hn.1, .glue p hp.2 hn.2⟩
  zero := ⟨.zero, by simp -proj only [map_zero]; exact .zero⟩
  id := ⟨.id, by simp -proj only [map_zero, mul_zero, sub_zero, twirl_id]; exact .id⟩
  add h h' := ⟨h.1.add h'.1, by simp -proj only [map_add]; exact h.2.add h'.2⟩
  neg h := ⟨h.1.neg, by simp -proj only [map_neg]; exact h.2.neg⟩
  comp h h' := by
    refine ⟨h.1.comp h'.1,?_⟩
    simp -proj only [map_add, twirl_comp]
    exact (h.2.comp h'.2).of_le fun _ => by linarith
  chain {_ _ _ X r w F} hn h := by
    refine ⟨.chain (r := fun _ _ => ()) hn h.1, ?_⟩
    simp -proj only [twirl_chain]
    simp -proj only [map_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    exact .chain (r := fun _ _ => ()) hn h.2
  series {_ _ _ _ _ w r F} d fin card h := by
    obtain ⟨hs,he⟩ := WSys.Good.series (w := w) (r := fun _ => ()) (F := F)
      d fin card h.1
    refine ⟨hs,he,?_⟩
    simp -proj only [show ∀ i b, twirl b (∑' j, F i j) = ∑' j, twirl b (F i j) from
      fun i b => (twirl b).map_tsum (hs i)]
    exact (WSys.Good.series (w := fun i => w i - 3 * bid (r i))
      (r := fun _ => ()) (F := fun i j => twirl (bid (r i)) (F i j))
      d fin card (h.2.of_le fun _ => by linarith)).2

instance : WSys.LawLinear ℝ (twinSys.{w} C) where
  smul h _ _ ha := by
    refine ⟨h.1.smul _ ha, ?_⟩
    simp -proj only [map_smul]
    exact (h.2.smul _ ha).of_le fun _ => by linarith

end

section
variable {X Y Z : I → DSeq (Formal C)} {u : I → ℝ} {l m : I → Label} {a b : ℝ}
  {F G : ∀ i, Mat (X i) (Y i)}

lemma DWt.drop {s s' : I → Sheet} {w}
    (h : DWt (twinSys C) u l s w F) (ha : 0 < a)
    (hs : ∀ i, a ≤ bid (s i) - bid (s' i)) :
    DWt (twinSys C) u l s' w F :=
  ⟨h.source,h.target,h.regular,h.entries.drop ha (fun _ => hs _)⟩

abbrev TWt (u : I → ℝ) (l : I → Label) (k : Sheet) (w : I → ℝ) (F : ∀ i, Mat (X i) (Y i)) :=
  DWt (twinSys C) u l (fun _ => k) w F

lemma DWt.entireTwin {k : Sheet} {w} (h : TWt u l k w F) : EWt u l w F :=
  ⟨h.source, h.target, h.regular, h.entries.1⟩

def Receipt (u : I → ℝ) (l : I → Label) (a : ℝ) (F : ∀ i, Mat (X i) (Y i)) : Prop :=
  ∀ k : Sheet, bid k < a → TWt u l k (fun _ => 0) F

lemma DWt.receipt {k : Sheet} (h : TWt u l k (fun _ => 0) F) (ha : a ≤ bid k) :
    Receipt u l a F :=
  fun _ hs => h.drop (sub_pos.mpr (hs.trans_le ha)) (fun _ => le_rfl)

namespace Receipt

lemma test (h : Receipt u l a F) : ∃ k, TWt u l k (fun _ => 0) F := by
  obtain ⟨k,hk⟩ := bid_surjective (a-1)
  exact ⟨k,h k (by linarith)⟩

lemma lower (h : Receipt u l a F) (hb : b ≤ a) : Receipt u l b F :=
  fun k hk => h k (hk.trans_le hb)

lemma weaken (h : Receipt u l a F) (hm : Regular u m) (hl : ∀ i, l i ≤ m i) :
    Receipt u m a F :=
  fun k hk => (h k hk).weaken hm hl

lemma neg (h : Receipt u l a F) : Receipt u l a (fun i => -F i) :=
  fun k hk => (h k hk).neg

lemma add (h : Receipt u l a F) (h' : Receipt u m a G) :
    Receipt u (fun i => l i ⊔ m i) a (fun i => F i + G i) := by
  intro k hk
  simpa only [sup_idem] using (h k hk).add_sup (h' k hk)

lemma comp (h : Receipt u l a F) {H : ∀ i, Mat (Y i) (Z i)} (h' : Receipt u m b H) :
    Receipt u (fun i => l i * m i) (a + b) (fun i => (F i).comp (H i)) := by
  intro k hk
  obtain ⟨t,ht⟩ := bid_surjective ((bid k + a - b) / 2)
  simpa only [add_sub_cancel, add_zero] using
    (h t (by linarith)).comp (h' (k-t) (by rw [map_sub]; linarith))

end Receipt

end

/-! ### Categories and delay -/

open SharedCat

variable (C)

/-- The propagator category for `twinSys`. On its own, it also has
a notion of delay like any `DCat` (ignoring the value of the auxiliary
bid); we'll refine that on the full subcategory `TwinN`. -/
abbrev Twin := DCat (twinSys.{0} C)

variable {C}

def TwoDelay {X Y : Twin C} (a : ℝ) (f : X ⟶ Y) : Prop :=
  ∃ l : Label, a ≤ l.a ∧ Receipt (fun _ : Unit => 0) (fun _ => l) a (fun _ => f.mat)

namespace TwoDelay

variable {X Y Z : Twin C} {f g : X ⟶ Y} {a b : ℝ}

lemma lower (hf : TwoDelay a f) (hb : b ≤ a) : TwoDelay b f := by
  obtain ⟨l,h,hf⟩ := hf
  exact ⟨l,hb.trans h,hf.lower hb⟩

lemma zero : TwoDelay a (0 : X ⟶ Y) :=
  ⟨.single a 1 one_pos,le_rfl,fun _ _ => DBound.zero⟩

lemma neg (hf : TwoDelay a f) : TwoDelay a (-f) := by
  obtain ⟨l,h,hf⟩ := hf
  exact ⟨l,h,hf.neg⟩

lemma add (hf : TwoDelay a f) (hg : TwoDelay a g) : TwoDelay a (f + g) := by
  obtain ⟨l,h,hf⟩ := hf
  obtain ⟨m,k,hg⟩ := hg
  exact ⟨l ⊔ m, le_min h k, hf.add hg⟩

lemma comp (hf : TwoDelay a f) {g : Y ⟶ Z} (hg : TwoDelay b g) : TwoDelay (a+b) (f ≫ g) := by
  obtain ⟨l,h,hf⟩ := hf
  obtain ⟨m,k,hg⟩ := hg
  exact ⟨l * m, add_le_add h k, hf.comp hg⟩

lemma level (h : f.mat.LevelId) : TwoDelay 0 f :=
  ⟨.basic,le_rfl, h.dbound.receipt (by simp)⟩

lemma some_delay (f : X ⟶ Y) : ∃ a, TwoDelay a f := by
  obtain ⟨l,k,h⟩ := f.bound
  exact ⟨min l.a (bid k), l, min_le_left .., h.receipt (min_le_right ..)⟩

lemma delayed (hf : TwoDelay a f) : Delayed a f := by
  obtain ⟨l,h,hf⟩ := hf
  obtain ⟨k,hk⟩ := hf.test
  exact ⟨l,k,h,hk⟩

end TwoDelay

variable (C)

structure Twin.Bright (X : Twin C) : Prop where
  nonneg : X.toShape.Nonneg

def bright : ObjectProperty (Twin C) := Twin.Bright C

/-- Twin propagators in nonnegative depths. Here we use `TwoDelay` as delay.
The wrapper keeps this distinct from `DNCat` (where delay would
ignore the bid). -/
abbrev TwinN := (bright C).FullSubcategory

namespace TwinN

variable {C}

lemma nonneg (X : TwinN C) : X.obj.toShape.Nonneg := Twin.Bright.nonneg X.property

instance : FDel (TwinN C) where
  del a f := TwoDelay a f.hom
  mono := TwoDelay.lower
  zero := TwoDelay.zero
  neg := TwoDelay.neg
  add := TwoDelay.add
  id X := TwoDelay.level (Mat.levelId_id X.obj.seq)
  comp hf hg := TwoDelay.comp hf hg
  exists_del f := TwoDelay.some_delay f.hom

lemma del_iff {X Y : TwinN C} {a : ℝ} {f : X ⟶ Y} :
    Del a f ↔ TwoDelay a f.hom := Iff.rfl

instance : HasFastSums (TwinN C) where
  -- As for DNCat; the canonical injections/projections respect even the paired delay.
  exists_sum X :=
    let T := DCat.sum (fun i => (X i).obj)
    ⟨{ obj := ⟨T.obj, ⟨Shape.Nonneg.sigma (fun i => (X i).nonneg)⟩⟩
       ι i := ⟨T.ι i⟩
       π i := ⟨T.π i⟩
       ι_π_self i := ObjectProperty.hom_ext _ (T.ι_π_self i)
       ι_π_ne h := ObjectProperty.hom_ext _ (T.ι_π_ne h)
       total := by
        intro _
        apply (bright C).ι.map_injective
        rw [Functor.map_sum]
        exact T.total
       ι_del i := TwoDelay.level (Mat.levelId_inj (fun j => (X j).obj.seq) i)
       π_del i := TwoDelay.level (Mat.levelId_proj (fun j => (X j).obj.seq) i) }⟩

end TwinN

/-- Keep only entire control. -/
abbrev monoLens : Twin C ⥤ EntCat C where
  obj X := ⟨X.seq⟩
  map f := ⟨f.mat, by
    obtain ⟨l,_,h⟩ := f.bound
    exact ⟨l,(), h.entireTwin⟩⟩
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (monoLens C).Additive where
  map_add := rfl

instance : PreservesDel (monoLens C) where
  map_del h := by
    obtain ⟨l,_,hl,hf⟩ := DCat.del_iff.mp h
    exact ⟨l,(),hl,hf.entireTwin⟩

instance : PreservesDel (bright C).ι where
  map_del h := (TwinN.del_iff.mp h).delayed

abbrev monoLensN : TwinN C ⥤ EntNCat C :=
  (DCat.nonneg _).lift ((bright C).ι ⋙ monoLens C) fun X => X.nonneg

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth
