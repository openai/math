module
public import OAI.NumberTheory.BSD.C02.Fiscal.Hist
public import OAI.NumberTheory.BSD.C02.Fiscal.Booth
public import OAI.NumberTheory.BSD.C02.Rot.Convex.API
import OAI.NumberTheory.RankCircuits.Cash
public import OAI.NumberTheory.RankCircuits.ScoreSector.Product

/-!
# Interpolating placements and scores

Lift the unscored convexity theorem with its growth-controlled error
to scored tensors by testing on histograms. Then take our asymptotic
limit: the error disappears.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C02.Mill.Sun
open Transcendence.Tensor Filter RankCircuits Rot
open scoped Classical

variable {α I J : Type} {r : ℝ}

/-- Ordinary convex combination at r. -/
def blend (r x y : ℝ) : ℝ := (1-r)*x + r*y

@[simp] lemma blend_self (r x) : blend r x x = x := by
  rw [blend, ← add_mul, sub_add_cancel, one_mul]

lemma blend_add (r x x' y y') :
    blend r (x+x') (y+y') = blend r x y + blend r x' y' := by
  rw [blend, mul_add, mul_add, add_add_add_comm]
  rfl

lemma blend_mono (hr : r ∈ Set.Icc 0 1) {x x' y y'} (hx : x ≤ x') (hy : y ≤ y') :
    blend r x y ≤ blend r x' y' :=
  add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hr.2))
    (mul_le_mul_of_nonneg_left hy hr.1)

lemma score_blend {X : Type} {L : Layout I X} {u v : X → ℝ}
    (hu : L.IsScore u) (hv : L.IsScore v) (r : ℝ) :
    L.IsScore (fun x => blend r (u x) (v x)) :=
  (hu.const_mul _).add (hv.const_mul _)

section
variable {X : Type} [Finite X] {t : ℕ+} {P : Rot.Warm t}
  {L : Layout I X} {u v : X → ℝ} {T : X → ℂ}

lemma light_blend {a b m : I → Site} {e : ℝ}
    (hr : r ∈ Set.Icc 0 1) (hu : L.IsScore u) (hv : L.IsScore v) (hne : T ≠ 0)
    (g : ∀ n V, P.real ((L.map m).pow n) V ≤
      blend r (P.real ((L.map a).pow n) V) (P.real ((L.map b).pow n) V) + n * e) :
    P.real (L.map m) (light t (fun x => blend r (u x) (v x)) T) ≤
      blend r (P.real (L.map a) (light t u T)) (P.real (L.map b) (light t v T)) + e := by
  refine Hist.warm_bound _ hne (score_blend hu hv _) fun h hg => ?_
  have eq : h.score (fun x => blend r (u x) (v x)) = blend r (h.score u) (h.score v) := by
    simp only [Hist.score, blend, Finset.sum_add_distrib, Finset.mul_sum]
  rw [eq]
  apply (add_le_add (g ..) le_rfl).trans
  rw [add_right_comm, ← blend_add, mul_add]
  apply add_le_add _ le_rfl
  apply (blend_mono hr (Hist.warm_le_map P h a hu hg) (Hist.warm_le_map P h b hv hg)).trans
  unfold blend; cash only

lemma light_blend_exact (P : Rot.Warm t) {L : Layout Site X}
    (hr : r ∈ Set.Icc 0 1) (hu : L.IsScore u) (hv : L.IsScore v) (hne : T ≠ 0) :
    P.real L (light t (fun x => blend r (u x) (v x)) T) ≤
      blend r (P.real L (light t u T)) (P.real L (light t v T)) := by
  simpa using light_blend (P := P) (a := id) (b := id) (m := id) (e := 0) hr hu hv hne (by simp)

lemma light_banded {a b m : I → Site} {err : ℝ}
    (hr : r ∈ Set.Icc 0 1) (hb : Banded r a b m P err)
    (hu : L.IsScore u) (hv : L.IsScore v) (hne : T ≠ 0)
    {B : ℝ} (hB : 0 ≤ B)
    (hd : ∀ i, Real.log (Nat.card (L.Leg i)) ≤ B * bandwidth (a i) (b i) t) :
    P.real (L.map m) (light t (fun x => blend r (u x) (v x)) T) ≤
      blend r (P.real (L.map a) (light t u T)) (P.real (L.map b) (light t v T)) + B * err := by
  refine light_blend hr hu hv hne fun n V => ?_
  have hg i : Real.log (Nat.card ((L.pow n).Leg i)) ≤ (n * B) * bandwidth (a i) (b i) t := by
    rw [Layout.leg_card_pow, Nat.cast_pow, Real.log_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hd i) (Nat.cast_nonneg n)
  rw [← mul_assoc, mul_comm (_ * _) err]
  simpa only [blend, Layout.pow, Layout.map_pi] using hb _ V _ (by positivity) hg

end

variable {X Y : Ix → Type}

/-- Post a moving layout with scores. -/
@[simps!]
abbrev lit [∀ d, Finite (X d)] (L : ∀ d, Layout I (X d))
    (T : ∀ d, X d → α → ℂ) (a : I → Site) (u : ∀ d, X d → ℝ) (d : Ix) : Post α :=
  .make ((L d).map a) (fun i lab => glow d.t (u d i) * T d i lab)

def blendScore (r : ℝ) (u v : ∀ d, X d → ℝ) := fun d i => blend r (u d i) (v d i)

/-- Growth condition on leg dimensions. -/
def BoundedLegs (L : ∀ d, Layout I (X d)) (a b : I → Site) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ d in tailF, ∀ i,
    Real.log (Nat.card ((L d).Leg i)) ≤ B * bandwidth (a i) (b i) d.t

/-- Relation between three ledger elements. -/
inductive Path (r : ℝ) : Ledger α → Ledger α → Ledger α → Prop
  | leg {I : Type} [Finite I] {a b m : I → Site}
      {X : Ix → Type} [∀ d, Finite (X d)] [∀ d, Nonempty (X d)]
      (L : ∀ d, Layout I (X d)) (T : ∀ d, X d → α → ℂ)
      (u v : ∀ d, X d → ℝ)
      (hm : ∀ i, Scene.Mix r (a i) (b i) (m i))
      (hu : ∀ d, (L d).IsScore (u d)) (hv : ∀ d, (L d).IsScore (v d))
      (hb : BoundedLegs L a b) :
      Path r (mint (lit L T a u)) (mint (lit L T b v))
        (mint (lit L T m (blendScore r u v)))

section

lemma total_lit [∀ d, Finite (X d)] (L : ∀ d, Layout I (X d))
    (T : ∀ d, X d → α → ℂ) (a : I → Site) (u : ∀ d, X d → ℝ) (d) :
    (lit L T a u d).total = light d.t (u d) (fun i => ∑ᶠ lab, T d i lab) :=
  funext fun _ => (mul_finsum _ _).symm

variable [Rot.WarmConvexAPI] [Finite α] [Nonempty α]

private lemma rate_blend [Finite I] [∀ d, Finite (X d)]
    {F : NF} (R : Rot.PF F) (σ : Arch F) (hr : r ∈ Set.Icc 0 1)
    {a b m : I → Site}
    {L : ∀ d, Layout I (X d)} {T : ∀ d, X d → α → ℂ}
    {u v : ∀ d, X d → ℝ}
    (hm : ∀ i, Scene.Mix r (a i) (b i) (m i))
    (hu : ∀ d, (L d).IsScore (u d)) (hv : ∀ d, (L d).IsScore (v d))
    (hb : BoundedLegs L a b) (hn : 0 ≤ mint (lit L T a u)) :
    Under (rate R σ (lit L T m (blendScore r u v)))
      (fun d => blend r (rate R σ (lit L T a u) d) (rate R σ (lit L T b v) d)) := by
  intro ε hε
  obtain ⟨B,hB,hb⟩ := hb
  have hh := WarmConvexAPI.estimate R σ hr a b m hm (show 0 < ε / (B+1) by positivity)
  filter_upwards [hb, eventually_total R σ hn, tendsto_t.eventually (hh.filter_mono divF_le_atTop)]
    with d hd hne he
  obtain ⟨err,_,herr,havg,hband⟩ := he
  have hBε := (mul_le_mul_of_nonneg_left havg hB).trans (show B * (ε / (B+1)) ≤ ε by cash)
  apply le_trans _ (add_le_add le_rfl hBε)
  unfold blend rate
  rw [← Mean.const_mul, ← Mean.const_mul, ← Mean.const_mul, ← Mean.add, ← Mean.add]
  refine Mean.mono _ (Post.bounded ..)
    (((Post.bounded ..).const_mul _).add ((Post.bounded ..).const_mul _) |>.add
     ((herr.comp _).const_mul _)) (fun i => ?_)
  simp only [Post.real, total_lit, ne_eq, light_eq_zero] at hne ⊢
  exact light_banded hr (hband _) (hu d) (hv d) hne hB hd

lemma Path.fits {x y z : Ledger α} (h : Path r x y z) (hr : r ∈ Set.Icc 0 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    {F : NF} {R : Rot.PF F} {σ : Arch F} {s t : ℝ}
    (hs : Fits R σ x s) (ht : Fits R σ y t) :
    Fits R σ z (blend r s t) := by
  cases h with | leg _ _ _ _ hm hu hv hb =>
  rw [fits_mint _ _ hx] at hs
  rw [fits_mint _ _ hy] at ht
  rw [fits_mint _ _ hz]
  exact (rate_blend _ _ hr hm hu hv hb hx).trans
    ((hs.const_mul (sub_nonneg.mpr hr.2)).add (ht.const_mul hr.1))

end

lemma BoundedLegs.map [∀ d, Nonempty (X d)] {f : I → J} {a b : J → Site}
    {L : ∀ d, Layout I (X d)} (h : BoundedLegs L (a ∘ f) (b ∘ f))
    (hf : Function.Injective f) :
    BoundedLegs (fun d => (L d).map f) a b := by
  obtain ⟨B,hB,h⟩ := h
  refine ⟨B,hB,?_⟩
  filter_upwards [h] with d hd j
  by_cases hj : j ∈ Set.range f
  · obtain ⟨i,rfl⟩ := hj
    rw [Layout.leg_card_map_of_injective _ _ hf]
    exact hd i
  · have hn : j ∉ ((L d).map f).supp := by
      rintro ⟨_,_,h⟩
      exact h (fun i hi => (hj ⟨i,hi⟩).elim)
    rw [Layout.leg_card_of_notMem _ hn, Nat.cast_one, Real.log_one]
    exact mul_nonneg hB (zero_le_one.trans (one_le_bandwidth ..))

lemma BoundedLegs.prod
    [∀ d, Finite (X d)] [∀ d, Nonempty (X d)]
    [∀ d, Finite (Y d)] [∀ d, Nonempty (Y d)]
    {L : ∀ d, Layout I (X d)} {M : ∀ d, Layout I (Y d)} {a b : I → Site}
    (h : BoundedLegs L a b) (g : BoundedLegs M a b) :
    BoundedLegs (fun d => (L d).prod (M d)) a b := by
  obtain ⟨B,hB,h⟩ := h
  obtain ⟨C,hC,g⟩ := g
  refine ⟨_, add_nonneg hB hC, ?_⟩
  filter_upwards [h,g] with d hd gd i
  rw [Layout.leg_card_prod, Nat.cast_mul, Real.log_mul
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (Nat.cast_ne_zero.mpr Nat.card_pos.ne'),
    add_mul]
  exact add_le_add (hd i) (gd i)

section

variable [∀ d, Finite (X d)] [∀ d, Finite (Y d)]
variable (L : ∀ d, Layout I (X d)) (M : ∀ d, Layout J (Y d))
variable (T : ∀ d, X d → α → ℂ) (U : ∀ d, Y d → α → ℂ)

private theorem add_lit (a : I → Site) (b : J → Site)
    (u : ∀ d, X d → ℝ) (v : ∀ d, Y d → ℝ) :
    mint (lit L T a u) + mint (lit M U b v) =
      mint (lit (fun d => ((L d).map Sum.inl).prod ((M d).map Sum.inr))
        (fun d i lab => T d i.1 lab * U d i.2 lab) (Sum.elim a b)
        (fun d i => u d i.1 + v d i.2)) := by
  rw [← mint_prod]
  refine mint_iso (fun _ => .refl _) (fun d => ?_) (fun d i lab => ?_)
  · simp only [Layout.map_prod, ← Layout.map_comp]
    exact fun _ _ _ h => h
  · simp only [Equiv.refl_apply, glow_add]
    exact mul_mul_mul_comm ..

end

lemma Path.add {x y z u v w : Ledger α} (h : Path r x y z) (g : Path r u v w) :
    Path r (x+u) (y+v) (z+w) := by
  cases h with | @leg I _ a b m _ _ _ L T s t hm hs ht hb =>
  cases g with | @leg J _ a' b' m' _ _ _ M U s' t' hm' hs' ht' hb' =>
  rw [add_lit, add_lit, add_lit]
  rw [show (fun d i => blendScore r s t d (Prod.fst i) + blendScore r s' t' d (Prod.snd i)) =
    blendScore r (fun d i => s d i.1 + s' d i.2) (fun d i => t d i.1 + t' d i.2) from
      funext fun _ => funext fun _ => (blend_add ..).symm]
  apply Path.leg
  · exact fun | .inl i => hm i | .inr i => hm' i
  · exact fun d => ((hs d).map _).prod ((hs' d).map _)
  · exact fun d => ((ht d).map _).prod ((ht' d).map _)
  · apply BoundedLegs.prod
    · exact BoundedLegs.map hb Sum.inl_injective
    · exact BoundedLegs.map hb' Sum.inr_injective

lemma BoundedLegs.of_card [∀ d, Finite (X d)] [∀ d, Nonempty (X d)]
    {L : ∀ d, Layout I (X d)} {a b : I → Site}
    {B : ℝ} (h : ∀ᶠ d in tailF, ∀ i,
      Real.log (Nat.card (X d)) ≤ B * bandwidth (a i) (b i) d.t) :
    BoundedLegs L a b := by
  refine ⟨max B 0, le_max_right .., ?_⟩
  filter_upwards [h] with d hd i
  have hc := Nat.card_le_card_of_surjective _ ((L d).coord_surjective i)
  exact (Real.log_le_log (by exact_mod_cast Nat.card_pos) (Nat.cast_le.mpr hc)).trans
    ((hd i).trans (mul_le_mul_of_nonneg_right (le_max_left ..)
      (zero_le_one.trans (one_le_bandwidth ..))))

lemma BoundedLegs.const {W : Type} [Finite W] [Nonempty W]
    (L : ∀ _ : Ix, Layout I W) (a b : I → Site) :
    BoundedLegs L a b :=
  BoundedLegs.of_card (.of_forall fun _ _ =>
    le_mul_of_one_le_right (Real.log_nonneg (by exact_mod_cast Nat.card_pos))
      (one_le_bandwidth ..))

private lemma stamp_lit [Finite α] {β : Type} (f : α → β) (p : Site) :
    stamp p f =
      mint (lit (fun _ => Layout.atom () (Set.range f))
       (fun _ i lab => if Set.rangeFactorization f lab = i then 1 else 0)
       (fun _ => p) (fun _ _ => 0)) := by
  unfold stamp token kiosk lit
  simp
  refine mint_iso (fun _ => .refl _) (fun _ _ _ _ h => h) ?_
  intro d i a
  dsimp
  split_ifs <;> rfl

lemma blendScore_self (r) (u : ∀ d, X d → ℝ) : blendScore r u u = u :=
  funext fun _ => funext fun _ => blend_self ..

lemma Path.stamp [Finite α] [Nonempty α] {β : Type} (f : α → β) {p q z : Site}
    (h : Scene.Mix r p q z) :
    Path r (stamp p f) (stamp q f) (stamp z f) := by
  rw [stamp_lit, stamp_lit, stamp_lit]
  simpa only [blendScore_self] using
    Path.leg (α := α) (a := fun _ => p) (b := fun _ => q) (m := fun _ => z)
      (fun _ => Layout.atom () (Set.range f))
      (fun _ i lab => if Set.rangeFactorization f lab = i then 1 else 0)
      (fun _ _ => 0) (fun _ _ => 0) (fun _ => h)
      (fun _ => .const ..) (fun _ => .const ..) (.const ..)

private lemma bill_lit (x : Ix → ℝ) :
    (bill x : Ledger α) =
      mint (lit (fun _ => Layout.atom () Unit) (fun _ _ _ => 1)
        (fun _ => 0) (fun d _ => x d)) := by
  rw [← mint_bill]
  refine mint_iso (fun _ => .refl _) ?_ ?_
  · intro d s i j _
    cases i; cases j
    exact Layout.refl ..
  · exact fun _ _ _ => (mul_one _).symm

lemma Path.cash (r : ℝ) (x y : Ix → ℝ) :
    Path r (bill x : Ledger α) (bill y) (bill fun d => blend r (x d) (y d)) := by
  rw [bill_lit, bill_lit, bill_lit]
  exact .leg _ _ _ _ (fun _ => .refl ..)
    (fun _ => .const ..) (fun _ => .const ..) (.const ..)

lemma Path.zero (r : ℝ) : Path r (0 : Ledger α) 0 0 := by
  simpa only [blend_self, map_zero] using Path.cash (α := α) r 0 0

/-- Dimension condition for a leg following a path in the base. -/
def SqrtDim (X : Ix → Type) :=
  ∃ C : ℝ, ∀ᶠ d in tailF, Real.log (Nat.card (X d)) ≤ C * Real.sqrt d.t

lemma SqrtDim.prod [∀ d, Finite (X d)] [∀ d, Nonempty (X d)]
    [∀ d, Finite (Y d)] [∀ d, Nonempty (Y d)]
    (hx : SqrtDim X) (hy : SqrtDim Y) : SqrtDim (fun d => X d × Y d) := by
  obtain ⟨C,hC⟩ := hx
  obtain ⟨D,hD⟩ := hy
  refine ⟨C+D, ?_⟩
  filter_upwards [hC,hD] with d hc hd
  rw [Nat.card_prod, Nat.cast_mul, Real.log_mul
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), add_mul]
  exact add_le_add hc hd

lemma SqrtDim.thin (h : SqrtDim X) : Thin X := by
  obtain ⟨C,hC⟩ := h
  apply Under.trans _ (Under.of_limit
    ((tendsto_const_nhds (x := C)).div_atTop
      (Real.tendsto_sqrt_atTop.comp tendsto_cast_t)))
  apply Under.of_eventually
  filter_upwards [hC] with d hd
  unfold vol
  rw [Function.comp_apply, div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul_of_nonneg_right hd (Real.sqrt_nonneg _)).trans
    (by rw [mul_assoc, Real.mul_self_sqrt (by positivity)])

lemma BoundedLegs.base [∀ d, Finite (X d)] [∀ d, Nonempty (X d)]
    (hx : SqrtDim X) (L : ∀ d, Layout I (X d)) (a b : I → Base) :
    BoundedLegs L (loc ∘ a) (loc ∘ b) := by
  obtain ⟨_,h⟩ := hx
  exact .of_card (h.mono fun _ hd _ => by rwa [Function.comp_apply, Function.comp_apply, bandwidth_loc])

section

abbrev grid (X Y : Type) : Layout Bool (X × Y) :=
  (Layout.atom false X).prod (Layout.atom true Y)

abbrev GridScore (X Y : Ix → Type) := ∀ d, X d × Y d → ℝ

def IsGrid (w : GridScore X Y) : Prop :=
  ∀ d, (grid (X d) (Y d)).IsScore (w d)

lemma IsGrid.pair (u : ∀ d, X d → ℝ) (v : ∀ d, Y d → ℝ) :
    IsGrid (fun d i => u d i.1 + v d i.2) :=
  fun _ => (Layout.isScore_atom ..).prod (Layout.isScore_atom ..)

variable [∀ d, Finite (X d)] [∀ d, Finite (Y d)]

def plate (p q : Site) (A : BeamData α X Y) (w : GridScore X Y) : Ledger α :=
  beam p q (fun d lab i j => glow d.t (w d (i,j)) * A d lab i j)

lemma plate_lit (a : Bool → Site) (A : BeamData α X Y) (w : GridScore X Y) :
    mint (lit (fun _ => grid _ _) (fun d i lab => A d lab i.1 i.2) a w) =
    plate (a false) (a true) A w := by
  unfold lit grid plate beam beamPost
  simp

lemma path_plate [∀ d, Nonempty (X d)] [∀ d, Nonempty (Y d)]
    {p q p' q' p'' q'' : Base}
    (hp : Scene.Mix r (loc p) (loc p') (loc p''))
    (hq : Scene.Mix r (loc q) (loc q') (loc q''))
    (hx : SqrtDim X) (hy : SqrtDim Y)
    (A : BeamData α X Y) {u v w : GridScore X Y}
    (hu : IsGrid u) (hv : IsGrid v)
    (hw : ∀ d i, blend r (u d i) (v d i) = w d i) :
    Path r (plate (loc p) (loc q) A u) (plate (loc p') (loc q') A v)
      (plate (loc p'') (loc q'') A w) := by
  let pair (p q : Base) (i : Bool) := if i then q else p
  have h (i) : Scene.Mix r ((loc ∘ pair p q) i) ((loc ∘ pair p' q') i)
      ((loc ∘ pair p'' q'') i) := by cases i; exact hp; exact hq
  have g := Path.leg (fun _ => grid _ _) (fun d i lab => A d lab i.1 i.2)
    u v h hu hv (.base (hx.prod hy) _ _ _)
  rw [plate_lit, plate_lit, plate_lit,
    show blendScore r u v = w from funext fun d => funext (hw d)] at g
  exact g

end

end OAI.NumberTheory.BSD.C02.Mill.Sun
