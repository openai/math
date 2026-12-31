module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Pipeline
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Folner
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Average
public import OAI.NumberTheory.Langlands.UFrame.NSABasic
import OAI.NumberTheory.Langlands.LFieldCountable

/-!
# Window placement for Følner assembly
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Dance
open Mixed Filter Topology

abbrev G := (ℕ → ℚ) × Ix
abbrev I := ℕ × GField × Finset G

open scoped Classical
def U : UFrame I := ⟨Ultrafilter.of atTop⟩
lemma tail : U.f ≤ atTop := Ultrafilter.of_le _
lemma large : Tendsto (·.1) U.f atTop := by
  refine tendsto_atTop.2 (fun n => tail ?_)
  obtain ⟨F⟩ : Nonempty GField := inferInstance
  exact eventually_atTop.2 ⟨(n, F, ∅), fun _ hi => hi.1⟩

lemma watch (F : GField) : ∀ᶠ i in U.f, F ≤ i.2.1 := tail
  (eventually_atTop.2 ⟨(0, F, ∅), fun _ hi => hi.2.1⟩)

lemma includes (g : G) : ∀ᶠ i in U.f, g ∈ i.2.2 := by
  obtain ⟨F⟩ : Nonempty GField := inferInstance
  exact tail (eventually_atTop.2 ⟨(0, F, {g}), fun _ hi => hi.2.2 (by simp)⟩)

instance : U.CI := ⟨_, large⟩

open Cardinal in
lemma small : #I ≤ 𝔠 := by
  have c (X : Type) [Countable X] : #X ≤ 𝔠 := mk_le_aleph0.trans aleph0_le_continuum
  have p {X Y : Type} (x : #X ≤ 𝔠) (y : #Y ≤ 𝔠) : #(X × Y) ≤ 𝔠 := by
    rw [mk_prod, lift_id, lift_id]
    exact (mul_le_mul' x y).trans (mul_eq_self aleph0_le_continuum).le
  have f {X Y : Type} [Countable X] (y : #Y ≤ 𝔠) : #(X → Y) ≤ 𝔠 := by
    rw [mk_arrow, lift_id, lift_id]
    exact (power_le_power_right y).trans ((power_le_power_left (aleph0_pos.trans_le aleph0_le_continuum).ne' mk_le_aleph0).trans
      continuum_power_aleph0.le)
  refine p (c _) (p (c _) ?_)
  rw [mk_finset_of_infinite]
  refine p (f (c _)) ?_
  exact (mk_le_of_injective DFunLike.coe_injective).trans (f mk_real.le)

variable (i : I)

def ε : ℝ := 1 / (i.1 + 1 : ℝ)
lemma shrinks : Tendsto ε U.f (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp large

def cells : Cells i.2.2 (ε i) :=
  (cells_nonempty _ (by unfold ε; positivity)).some

abbrev C := {x // x ∈ (cells i).cells}

instance : Nonempty (C i) := (cells i).nonempty.to_subtype

def shift : G := ((cells i).cells.finite_toSet.bddBelow).choose

def val (x : C i) : G := x.val - shift i

lemma val_nonneg (x : C i) : 0 ≤ val i x := by
  have h : shift i ≤ x.val := (cells i).cells.finite_toSet.bddBelow.choose_spec x.property
  exact ⟨fun k => sub_nonneg.mpr (h.1 k), fun p => sub_nonneg.mpr (h.2 p)⟩

structure Enough (h : Hall) : Prop where
  g : h.g = i.1
  side (x : C i) {k} : k < h.g → (val i x).1 k + i.1 ≤ h.side
  w (x : C i) : i.1 + (val i x).2.degree ≤ h.w

lemma plenty : ∃ h, Enough i h := by
  obtain ⟨s, hs⟩ := (Set.finite_range (fun p : C i × Fin i.1 =>
    (val i p.1).1 p.2 + i.1)).bddAbove
  obtain ⟨w, hw⟩ := (Set.finite_range (fun x : C i =>
    i.1 + (val i x).2.degree)).bddAbove
  refine ⟨⟨i.1, max s 1, by positivity, max w 1, by positivity⟩, rfl, ?_, ?_⟩
  · intro x k hk
    exact le_max_of_le_left (hs (⟨(x, ⟨k, hk⟩), rfl⟩))
  · intro x
    exact le_max_of_le_left (hw (Set.mem_range_self x))

def H : Hall := (plenty i).choose

lemma enough : Enough i (H i) := (plenty i).choose_spec

def loc (a : Shape) (w : ℝ) (x : C i) : Loc where
  shape := a
  w := w
  lo k := if k < (H i).g then (val i x).1 k else 0
  idx := Ix.pad ⟨2, Nat.prime_two⟩ (H i).w w (val i x).2

lemma g_large : Tendsto (fun j => (H j).g) U.f atTop :=
  (funext (fun j => (enough j).g)).symm ▸ large

lemma finite (a : Shape) : ∀ᶠ j in U.f, a.Finite (H j).g := by
  obtain ⟨m, h⟩ := eventually_atTop.mp a.eventually_one
  exact (g_large.eventually (eventually_ge_atTop m)).mono fun _ h₁ k hk => h k (le_trans h₁ hk)

lemma bounded (a : Shape) : ∀ᶠ j in U.f, ∀ k, a k ≤ j.1 := by
  obtain ⟨m, h⟩ := eventually_atTop.mp a.eventually_one
  obtain ⟨r, hr⟩ := (Set.finite_range (fun k : Fin m => a k)).bddAbove
  filter_upwards [(tendsto_natCast_atTop_atTop.comp large).eventually
    (eventually_ge_atTop (max r 1))] with j hj k
  apply le_trans _ hj
  rcases lt_or_ge k m with h'|h'
  · exact le_max_of_le_left (hr ⟨⟨k, h'⟩, rfl⟩)
  · exact le_max_of_le_right (h _ h').le

lemma fits (a : Shape) {w} (hw : 0 ≤ w) :
    ∀ᶠ j in U.f, ∀ x, (H j).Fits (loc j a w x) := by
  filter_upwards [finite a, bounded a,
    (tendsto_natCast_atTop_atTop.comp large).eventually (eventually_ge_atTop w)]
    with j h b u x
  refine ⟨h, fun k => ?_, fun k => ?_, Ix.pad_hop _ (val_nonneg j x).2 hw
    ((add_le_add_left u _).trans ((enough j).w x))⟩
  · dsimp only [loc]
    split; exact (val_nonneg j x).1 k
    exact le_rfl
  · dsimp only [loc, Hall.cube]
    split
    · exact (add_le_add_right (b k) _).trans ((enough j).side x ‹_›)
    · rw [h k (by omega), zero_add]

variable {a b c : Shape} {w v : ℝ}

def move (f : Slice a b) (j : Ix) : Equiv.Perm (C i) :=
  (cells i).move (f.lo, j)

lemma via (f : Slice a b) {j} (hj : Hop w v j) :
    ∀ᶠ l in U.f, ∀ x ∉ (cells l).bad,
    (loc l a w x).Via (loc l b v (move l f j x)) f j := by
  filter_upwards [includes (f.lo, j), finite a, finite b] with l hf ha hb x hx
  have h : val l (move l f j x) = val l x + (f.lo, j) := by
    unfold val move
    rw [(cells l).moved _ _ ((cells l).translates_mem x hx _ hf), add_sub_right_comm]
  refine ⟨?_, ?_, hj⟩
  · funext k
    dsimp only [loc, Pi.add_apply]
    rw [h]
    split
    · rfl
    · rw [f.lo_zero (by rw [ha k (by omega), hb k (by omega)]), zero_add]
  · dsimp only [loc]
    rw [h]
    exact Ix.pad_add _ _ _ hj

lemma move_id (x : C i) : move i (.id a) 0 x = x := by
  have h : (x.val : G) + 0 ∈ (cells i).cells := by simp
  exact Subtype.ext (((cells i).moved _ _ h).trans (add_zero _))

lemma move_comp (f : Slice a b) (g : Slice b c) (j k : Ix) :
    ∀ᶠ l in U.f, ∀ x ∉ (cells l).bad,
    move l g k (move l f j x) = move l (f.trans g) (j+k) x := by
  filter_upwards [includes (f.lo, j), includes ((f.lo, j) + (g.lo, k))] with l h h' x hx
  exact (cells l).compose x hx _ _ h h'

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Dance
