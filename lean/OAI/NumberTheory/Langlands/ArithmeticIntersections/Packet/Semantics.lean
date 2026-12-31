module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Imprint.Raw
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutDirect
import OAI.NumberTheory.Langlands.CutsGap
import OAI.NumberTheory.Langlands.PP.Prod
import OAI.NumberTheory.Langlands.RankPP.Emb.RankEmbHom
import OAI.NumberTheory.Langlands.ArrayBasic
import OAI.NumberTheory.Langlands.ArrayCost
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ChartBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MP.MPMass
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MobilePP.MobileMetric
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Support

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

/-! ## Layer semantics -/

namespace Strata.Layer

open scoped Ac NNReal
variable {S : RankPP Mat} (K : Layer S) {d e : ℝ≥0} (t : ℝ≥0) (h : t + d ≤ e)
  {a b : Mat} (x y : (K d).dst.pred a)

theorem lift_isometry : Isometry (K.lift t h (a := a)) :=
  Isometry.of_dist_eq fun x y => by
    rw [RankPP.dist_eq, RawPP.Length.dist_eq, K.lift_gap, K.lift_gap,
      ← RawPP.Length.dist_eq, ← RankPP.dist_eq]

theorem lift_le_lift :
    K.lift t h x ≤ K.lift t h y ↔ x ≤ y := by
  rw [← (K e).dst.strict.gap_nonpos, K.lift_gap, (K d).dst.strict.gap_nonpos]

theorem lift_surj (y : (K e).dst.pred a) :
    (∃ x, K.lift t h x = y) ↔ K.lift t h ⊥ ≤ y ∧ y ≤ K.lift t h ⊤ := by
  constructor
  · rintro ⟨x, rfl⟩
    simp [K.lift_le_lift]
  · rintro ⟨hb, ht⟩
    simpa only [inf_eq_left.mpr ht, sup_eq_left.mpr hb] using K.lift_mid t h y

theorem map_lift_le_iff (f : Mor a b) (z) :
    (K e).dst.map f (K.lift t h x) ≤ K.lift t h z ↔ (K d).dst.map f x ≤ z := by
  rw [← K.lift_le_lift t h ((K d).dst.map f x), K.lift_map,
    sup_le_iff, K.lift_le_lift, and_iff_left bot_le]

/-- Preserves products, hence compatible with amplification. -/
theorem lift_prod (z : (K d).dst.pred b) :
    K.lift t h ((K d).dst.prod x z) = (K e).dst.prod (K.lift t h x) (K.lift t h z) := by
  apply le_antisymm
  · rw [PP.le_prod_iff, K.map_lift_le_iff, K.map_lift_le_iff, ← PP.le_prod_iff]
  · rw [(K e).dst.prod_eq_sup, sup_le_iff, K.map_lift_le_iff, K.map_lift_le_iff,
      ← sup_le_iff, ← (K d).dst.prod_eq_sup]

theorem lift_cols (b) :
    K.lift t h ((K d).dst.cols b x) = (K e).dst.cols b (K.lift t h x) := by
  apply le_antisymm
  · rw [PP.le_cols]
    simp only [K.map_lift_le_iff, ← PP.le_cols, le_refl]
  · rw [PP.cols_le]
    simp only [K.map_lift_le_iff, ← PP.cols_le, le_refl]

theorem lift_rows (b) :
    K.lift t h ((K d).dst.rows b x) = (K e).dst.rows b (K.lift t h x) := by
  apply le_antisymm
  · rw [PP.le_rows]
    simp only [K.map_lift_le_iff, ← PP.le_rows, le_refl]
  · rw [PP.rows_le]
    simp only [K.map_lift_le_iff, ← PP.rows_le, le_refl]

end Strata.Layer

/-! ## Finite renamings of contexts are restrictions of finite permutations -/

namespace Imprint
open Set

def FinitePerm (g : Sym) : Prop := {w : Wire | g • w ≠ w}.Finite

theorem FinitePerm.one : FinitePerm 1 := by simp [FinitePerm]

theorem FinitePerm.mul {g h : Sym} (hg : FinitePerm g) (hh : FinitePerm h) :
    FinitePerm (g * h) := by
  refine ((show Set.Finite _ from hg).union hh).subset ?_
  intro w hw
  by_cases e : h • w = w
  · left
    simpa [mul_smul, e] using hw
  · exact Or.inr e

theorem FinitePerm.inv {g} (hg : FinitePerm g) : FinitePerm g⁻¹ := by
  refine Set.Finite.subset hg ?_
  intro w hw he
  exact hw (inv_smul_eq_iff.mpr he.symm)

private theorem swap (x y : Wire) (h : x.tag = y.tag) :
    ∃ g : Sym, FinitePerm g ∧ g • x = y ∧ ∀ z : Wire, z ≠ x → z ≠ y → g • z = z := by
  classical
  let g (t : Tag) := if t = x.tag then Equiv.swap x.copy y.copy else 1
  have hz (z : Wire) (hx : z ≠ x) (hy : z ≠ y) : g • z = z := by
    refine Wire.ext rfl ?_
    rw [smul_wire_copy]
    unfold g
    split
    next hzx =>
      exact Equiv.swap_apply_of_ne_of_ne
        (fun he => hx <| Wire.ext hzx he) (fun he => hy <| Wire.ext (hzx.trans h) he)
    next => rfl
  refine ⟨g, (finite_singleton y |>.insert x).subset ?_, ?_, hz⟩
  · intro z he
    by_contra hn
    exact he (hz z (fun h => hn (.inl h)) (fun h => hn (.inr h)))
  · exact Wire.ext h (by simp [smul_wire_copy, g])

/-- Any two contexts with the same types. -/
theorem rename {α : Type*} [Finite α] {x y : α → Wire}
    (hx : Function.Injective x) (hy : Function.Injective y)
    (h : ∀ i, (x i).tag = (y i).tag) :
    ∃ g, FinitePerm g ∧ ∀ i, g • x i = y i := by
  suffices ∀ s : Set α, s.Finite → ∃ g, FinitePerm g ∧ ∀ i ∈ s, g • x i = y i by
    simpa using this univ (finite_univ)
  intro s hs
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨1, FinitePerm.one, fun _ hi => hi.elim⟩
  | @insert i s hi _ ih =>
    obtain ⟨g, hg, hgy⟩ := ih
    obtain ⟨k, hk, hky, hm⟩ := swap (g • x i) (y i) (h i)
    refine ⟨k * g, hk.mul hg, ?_⟩
    intro j hj
    rw [mul_smul]
    rcases hj with rfl | hj
    · exact hky
    · have hji : j ≠ i := by rintro rfl; contradiction
      rw [hm _ ((MulAction.injective g).ne (hx.ne hji)) (by rw [hgy j hj]; exact hy.ne hji)]
      exact hgy j hj

end Imprint

/-! ## Local panes and deterministic renaming -/

namespace Imprint

open Set Filter
open scoped Ac Topology NNReal ENNReal
variable {S : Space} {a : Mat}

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
open Strata

/-- Transport data lifting a finite permutation to windows on a pane. -/
structure Trace (P : Pane G S) where
  perm : Sym
  fin : FinitePerm perm
  act : ∀ b, (P b).Hom (P b)
  sp (b d) {a} (x : S.pred a) :
    act b d ((P b d).sp x) = (P b d).sp (perm • x)
  len (b d) {a} (x : (P b d).dst.pred a) :
    (P b d).dst.len (act b d x) = (P b d).dst.len x
  res {b c : Bin G} (h : c ≤ b) d {a} (x : (P b d).dst.pred a) :
    act c d (P.res h d x) = P.res h d (act b d x)

def Traced (P : Pane G S) : Prop :=
  ∀ g, FinitePerm g → ∃ T : Trace P, T.perm = g

theorem Book.traced (B : Book G) {i j : ℝ} (h : i < j) : Traced (B.pane j i h) := by
  intro g hg
  obtain ⟨f, hf, hl, hr⟩ := B.compat h g hg
  exact ⟨⟨g, hg, f, hf, hl, hr⟩, rfl⟩

variable {P : Pane G S}
theorem Book.intersection (B : Book G) {i j : ℝ} (h : i < j) (b d)
    {a c : Mat} (x : B.carrier.pred a) (y : B.carrier.pred c) (hxy : Apart x y) :
    let w := B.pane j i h b d
    w.sp (B.carrier.rect x y) = w.sp (B.carrier.rect x (⊤ : B.carrier.pred c)) ⊓
      w.sp (B.carrier.rect (⊤ : B.carrier.pred a) y) := by
  dsimp only
  rw [B.rect h b d x y hxy, B.carrier.rect_top, B.carrier.top_rect,
    SpMap.sp_cols, SpMap.sp_rows]
  rfl

namespace Trace

def mul (T R : Trace P) : Trace P where
  perm := T.perm * R.perm
  fin := T.fin.mul R.fin
  act b := {
    onDepth := fun d => (T.act b d).comp (R.act b d)
    map_lift t h _ x := (congrArg _ ((R.act b).map_lift t h x)).trans
      ((T.act b).map_lift t h _)
  }
  sp b d _ x := by
    rw [mul_smul, ← T.sp, ← R.sp]
    rfl
  len b d _ x := (T.len b d _).trans (R.len b d x)
  res h d _ x := (congrArg _ (R.res h d x)).trans (T.res h d _)

theorem isometry (T : Trace P) (b d) :
    Isometry ((T.act b d).app (X := a)) := by
  let f : (P b d).dst.Emb (P b d).dst := ⟨T.act b d, T.len b d⟩
  exact Isometry.of_dist_eq f.dist_app

end Trace

/-- The raw window predicates in a context. -/
def localWindow (P : Pane G S) (s : Set Wire) (b d) : (P b d).dst.Closed :=
  fixed _ (fun T : Trace P => ∀ w ∈ s, T.perm • w = w)
    (fun T _ => T.act b d)

namespace localWindow

variable {b c : Bin G} {d e : ℝ≥0} {s u : Set Wire}

theorem closed (P : Pane G S) (s : Set Wire) (b d) :
    IsClosed {x : (P b d).dst.pred a | (localWindow P s b d).mem x} := by
  change IsClosed {x : (P b d).dst.pred a | ∀ T : Trace P, _ → T.act b d x = x}
  simp only [ofPred_forall]
  exact isClosed_iInter fun T => isClosed_iInter fun _ =>
    isClosed_eq (T.isometry b d).continuous continuous_id

theorem sp {x : S.pred a} (hx : Supports s x) :
    (localWindow P s b d).mem ((P b d).sp x) := by
  intro T h
  rw [T.sp, hx _ h]

variable {x : (P b d).dst.pred a}

theorem mono (hs : s ⊆ u) (hx : (localWindow P s b d).mem x) :
    (localWindow P u b d).mem x :=
  fun T h => hx T fun w hw => h w (hs hw)

theorem res (h : c ≤ b) (hx : (localWindow P s b d).mem x) :
    (localWindow P s c d).mem (P.res h d x) := by
  intro T ht
  rw [T.res, hx _ ht]

theorem lift (t : ℝ≥0) (h : t + d ≤ e) :
    (localWindow P s b e).mem ((P b).lift t h x) ↔
    (localWindow P s b d).mem x := by
  constructor
  · intro hx T ht
    apply ((P b).lift_isometry t h).injective
    rw [← (T.act b).map_lift]
    exact hx _ ht
  · intro hx T ht
    rw [(T.act b).map_lift, hx _ ht]

theorem undo (hx : (localWindow P s b d).mem x) (T R : Trace P)
    (h : ∀ w ∈ s, R.perm • T.perm • w = w) :
    R.act b d (T.act b d x) = x :=
  hx (R.mul T) fun w hw => (mul_smul _ _ _).trans (h w hw)

variable (hp : Traced P)
include hp

/-- Renaming is deterministic. -/
theorem rename_eq (hx : (localWindow P s b d).mem x) (T T' : Trace P)
    (h : ∀ w ∈ s, T.perm • w = T'.perm • w) :
    T.act b d x = T'.act b d x := by
  obtain ⟨R, hr⟩ := hp _ T.fin.inv
  apply (R.isometry b d).injective
  rw [undo hx T R, undo hx T' R]
  · intro w hw
    rw [← h w hw, hr, inv_smul_smul]
  · simp [hr]

theorem transport (hx : (localWindow P s b d).mem x) (T : Trace P)
    (h : MapsTo (T.perm • ·) s u) :
    (localWindow P u b d).mem (T.act b d x) := by
  intro R hr
  exact rename_eq hp hx (R.mul T) T fun w hw => (mul_smul _ _ _).trans (hr _ (h hw))

end localWindow
end Imprint

section

/-! ## Bare frames suffice to use the untyped tensor calculus on all shapes -/

open Set Filter
open scoped Ac Topology NNReal ENNReal
variable {S : Space} {a b : Mat}

namespace Imprint

/-- A placement of coordinates into bare keys, in a fixed context. -/
def Here (s : Set Wire) (e : Frame a) : Prop :=
  e.range ⊆ Key.zone s ∩ {k | k.2 = 0}

theorem exists_here {s : Set Wire} (hs : s.Nonempty) (a : Mat) : ∃ e : Frame a, Here s e := by
  classical
  obtain ⟨w, hw⟩ := hs
  obtain ⟨g, hg⟩ := exists_injective_nat (Idx a)
  let f (i : Idx a) : Key := (Finsupp.single w (g i), 0)
  refine ⟨⟨⟨f, ?_⟩⟩, ?_⟩
  · intro i j hij
    have := congrArg (fun k => k.1 w) hij
    apply hg
    simpa [f] using this
  · rintro _ ⟨i, rfl⟩
    refine ⟨?_, rfl⟩
    intro x hx
    have : x = w := Finset.mem_singleton.mp (Finsupp.support_single_subset hx)
    exact this ▸ hw

namespace Here

variable {s t : Set Wire} {e : Frame a} {f : Frame b}

theorem direct (he : Here s e) (hf : Here t f) (h : Disjoint s t) :
    DirectKeys e.range f.range :=
  (DirectKeys.zone h).mono (he.trans inter_subset_left) hf

theorem combine (he : Here s e) (hf : Here t f) (h : Disjoint s t) :
    Here (s ∪ t) (he.direct hf h).frame := by
  rintro _ ⟨i, rfl⟩
  have hm : e.across f i ∈ e.range ×ˢ f.range := by
    rw [← e.range_across f]
    exact mem_range_self i
  constructor
  · exact Key.zone_add (Key.zone_mono subset_union_left (he hm.1).1)
      (Key.zone_mono subset_union_right (hf hm.2).1)
  · exact (congrArg₂ (· + ·) (he hm.1).2 (hf hm.2).2).trans (zero_add _)

theorem bare (he : Here s e) (x : S.pred a) : (Cut.place e x).Bare :=
  (Cut.place_in ..).mono (he.trans inter_subset_right)

theorem supports (he : Here s e) (x : S.pred a) :
    Supports s (Cut.place e x) ↔ Supports s x := by
  have hs := Frame.supports (he.trans inter_subset_left)
  refine ⟨?_, Supports.place hs⟩
  intro hx g hg
  have := hx g hg
  rwa [Cut.smul_place, hs g hg, Cut.place_inj] at this

end Here
end Imprint

end

/-! ## Quotient charts realized in a Book -/

namespace Imprint

open Langlands

open Set Filter
open scoped Langlands.Ac Topology NNReal ENNReal
variable {S : Space} {a : Mat}

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

open Langlands.TimeGroup _root_.MeasureTheory

namespace Book
variable (B : Book G) (p : PacketName)

theorem slot_ae {f g : MP G ℝ}
    (h : ∀ i, (f i).toFun ≤ᵐ[kappa G] (g i).toFun) :
    B.slot p f ≤ B.slot p g := by
  have hz : (f - g).mass = 0 :=
    Finset.sum_eq_zero fun i _ => (Profile.mass_sub_eq_zero_iff _ _).mpr (h i)
  rw [← sup_eq_right]
  refine (B.carrier.strict.eq_of_le le_sup_right ?_).symm
  rw [← B.union, B.rank, B.rank, MP.mass_sup, hz, zero_add]

/-- The quotient chart with base b. -/
theorem quotient (b : MP G ℝ) (hb : b.mass ≤ p.width) :
    let y := B.slot p b
    let x := fun f => B.slot p (b + f)
    let w := p.width - b.mass
    (∀ f, y ≤ x f) ∧
    B.carrier.len (⊤ : B.carrier.pred p.shape) - B.carrier.len y = w ∧
    (∀ f, B.carrier.len (x f) - B.carrier.len y = min w f.mass) ∧
    (∀ f g, x (f ⊔ g) = x f ⊔ x g) := by
  dsimp only
  refine ⟨fun f => ?_, ?_, fun f => ?_, fun f g => ?_⟩
  · rw [← sup_eq_right, ← B.union, sup_of_le_right le_self_add]
  · rw [B.full, B.rank, min_eq_right hb]
  · rw [B.rank, B.rank, MP.mass_add, min_eq_right hb,
      ← min_sub_sub_right, add_sub_cancel_left]
  · rw [← B.union]
    apply congrArg
    ext
    simp [add_sup]

theorem countable_support (x : B.carrier.pred a) :
    ∃ s : Set Wire, s.Countable ∧ s ⊆ range PacketName.wire ∧ Supports s x := by
  obtain ⟨r, hr, hx, -⟩ := B.recover 0 x
  unfold Raw at hr
  choose s hf hs hh using hr
  refine ⟨⋃ n, s n, countable_iUnion (fun n => (hf n).countable), iUnion_subset hs, ?_⟩
  apply (B.carrier.isClosed_supports _).mem_of_tendsto hx
  exact Eventually.of_forall fun n => (hh n).mono (subset_iUnion _ n)

end Book

theorem exists_width (j w : ℝ) [T2Space G] :
    ∃ (p : PacketName) (b : MP G ℝ),
      (∀ i ∈ b.support, i < j) ∧ p.width - b.mass = w := by
  obtain ⟨n, hn⟩ := exists_nat_gt w
  let p : PacketName := ⟨n, default⟩
  have hw : w ≤ p.width := hn.le.trans (le_add_of_nonneg_right (by norm_num))
  obtain ⟨f, hf⟩ := exists_profile_mass (G := G) (sub_nonneg.mpr hw)
  obtain ⟨i, hi⟩ := exists_lt j
  refine ⟨p, Finsupp.single i f, fun k hk => ?_, ?_⟩
  · rwa [Finset.mem_singleton.mp (Finsupp.support_single_subset hk)]
  · rw [MP.mass_single, hf, sub_sub_cancel]

end Imprint

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
