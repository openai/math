module
public import OAI.NumberTheory.BSD.RADCOM.C03.Casting.Ledger

/-!
# Variation of palette

Same shape means same cuts and unchanged regularity. Cost differences
are bounded uniformly in tensor context, as required for glides.
Also line arithmetic at a single place.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C03.Casting
open OAI.NumberTheory.HeckeWeil AR G C02

variable {c : Loom} {X Y Z : Shape c} {a b d : c.g.G}
open Filter

namespace Palette

lemma rare (p : Palette X) : ∀ᶠ v in cofinite, p.layer v = 0 := by
  filter_upwards [eventually_all.mpr fun a : X.live => (p a).rare] with v h
  funext a
  rcases isEmpty_or_nonempty (X.Slot a) with e|e
  · exact Subsingleton.elim ..
  · exact h ⟨a,(X.mem_live a).mpr e⟩

def Near (p q : Palette X) (t : c.P → ℝ) :=
  (∀ v a, q.layer v a ≤ (p.layer v a).slide (t v)) ∧
  (∀ v a, p.layer v a ≤ (q.layer v a).slide (t v))

lemma near (p q : Palette X) :
    ∃ t, Near p q t ∧ Set.Finite {v | t v ≠ 0} ∧ ∀ v, 0 ≤ t v := by
  have k (v) : ∃ r : ℝ, 0 ≤ r ∧
      (p.layer v = q.layer v → r = 0) ∧
      ∀ a, q.layer v a ≤ (p.layer v a).slide r ∧ p.layer v a ≤ (q.layer v a).slide r := by
    by_cases e : p.layer v = q.layer v
    · exact ⟨0,le_rfl,fun _ => rfl,by simp [e]⟩
    obtain ⟨r,hr,h⟩ := ((eventually_ge_atTop 0).and (eventually_all.mpr fun a : X.live =>
      (Tile.slide_large (q.layer v a) (p.layer v a)).and
        (Tile.slide_large (p.layer v a) (q.layer v a)))).exists
    refine ⟨r,hr,fun h => (e h).elim,fun a => ?_⟩
    rcases isEmpty_or_nonempty (X.Slot a) with i|i
    · exact ⟨(Subsingleton.elim ..).le,(Subsingleton.elim ..).le⟩
    · exact h ⟨a,(X.mem_live a).mpr i⟩
  choose t ht tv h using k
  refine ⟨t,⟨fun v a => (h v a).1,fun v a => (h v a).2⟩,?_,ht⟩
  change ∀ᶠ v in cofinite, t v = 0
  filter_upwards [rare p, rare q] with v a b
  exact tv v (a.trans b.symm)

lemma Near.tensor {p q : Palette Y} {t} (h : Near p q t) (r : Palette X) :
    Near (tensor r p) (tensor r q) t :=
  ⟨fun v => Tiling.slide_mono (made _ _ v) (made _ _ v) (h.1 v),
   fun v => Tiling.slide_mono (made _ _ v) (made _ _ v) (h.2 v)⟩

open Ledger in
lemma Near.bound {p q : Palette X} {t} (h : Near p q t)
    (ht : Set.Finite {v | t v ≠ 0}) (x y : Ledger X) :
    |(deg q x - deg p x) - (deg q y - deg p y)| ≤
      (∑ᶠ v, c.ν v * t v) * d1 x y := by
  have a : x ⊓ y ≤ x := inf_le_left
  have b : x ⊓ y ≤ y := inf_le_right
  rw [d1_eq,gap_eq,gap_eq,inf_comm y,mul_add,abs_le]
  constructor
  · linarith only [deg_inc_le ht h.2 a,deg_inc_le ht h.1 b]
  · linarith only [deg_inc_le ht h.1 a,deg_inc_le ht h.2 b]

open Ledger in
theorem uniform (p q : Palette X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Y (r : Palette Y) (x y : Ledger (Y*X)),
      |(deg (tensor r q) x - deg (tensor r p) x) -
        (deg (tensor r q) y - deg (tensor r p) y)| ≤ C * d1 x y := by
  obtain ⟨t,h,f,u⟩ := near p q
  exact ⟨_,finsum_nonneg fun v => mul_nonneg (c.S.pos v).le (u v),
    fun _ r => (h.tensor r).bound f⟩

/-! ## Lines -/

def single (v : c.P) (z : Tiling (c.S.Y v) X) : Palette X :=
  fun a => Dye.single v (z a)

@[simp] lemma single_zero (v : c.P) : single v 0 = (0 : Palette X) :=
  funext fun _ => Dye.single_zero _

lemma single_mono {v : c.P} {z w : Tiling (c.S.Y v) X} (h : z ≤ w) :
    single v z ≤ single v w :=
  fun a => Dye.single_mono (h a)

@[simp] lemma layer_single (v : c.P) (z : Tiling (c.S.Y v) X) :
    (single v z).layer v = z := funext fun _ => Dye.hue_single ..

lemma layer_single_ne {v w : c.P} (h : w ≠ v) (z : Tiling (c.S.Y v) X) :
    (single v z).layer w = 0 := funext fun _ => Dye.hue_single_ne h _

def line (X : Shape c) (v : c.P) (s : ℝ) : Palette X :=
  single v fun _ => Tile.flat s

@[simp] lemma line_zero (X : Shape c) (v) : line X v 0 = 0 := by
  unfold line
  simp only [Tile.flat_zero]
  exact single_zero _

lemma line_mono (X : Shape c) (v) {s t} (h : s ≤ t) :
    line X v s ≤ line X v t :=
  single_mono fun _ => Tile.flat_mono h

lemma line_add (X Y : Shape c) (v) (s t : ℝ) :
    tensor (line X v s) (line Y v t) = line (X*Y) v (s+t) := by
  apply ext_layer
  intro w
  apply congrFun
  refine (made _ _ w).unique ?_
  unfold line
  by_cases h : w = v
  · subst w
    rw [layer_single,layer_single,layer_single]
    exact Tiling.flat ..
  rw [layer_single_ne h,layer_single_ne h,layer_single_ne h]
  exact Tiling.zero

lemma layer_pair {v : c.P} {p p' : Palette X} {q q' : Palette Y}
    (h : p.layer v = p'.layer v) (k : q.layer v = q'.layer v) :
    (pair p q).layer v = (pair p' q').layer v :=
  funext fun a => Dye.pair_hue _ (congrFun h a) (congrFun k a)

end Palette

namespace Chip
variable {P : Type} {ν : P → ℝ} {S : Stage ν} {A : S.F} {ι : Type} [Fintype ι]

lemma deg_single (v : P) (z : Tile (S.Y v) A ι) (x : Chip S A ι) (h) :
    deg (Dye.single v z) x - deg 0 x =
      Fintype.card ι * (ν v * charge (S.R v) (x.tile.row h) (z.row h)) := by
  rw [deg_eq _ _ h,deg_eq _ _ h,← mul_sub,Stage.val,Stage.val,
    sub_sub_sub_cancel_right,Dye.ref_zero,S.prize_zero,sub_zero,
    Stage.prize,finsum_eq_single _ v]
  · rw [Dye.ref,Dye.hue_single]
  · intro w ne
    rw [Dye.ref,Dye.hue_single_ne ne,Tile.row_zero,(S.solar w).charge_zero_right,mul_zero]

lemma deg_flat (v : P) (s : ℝ) (x : Chip S A ι) :
    deg (Dye.single v (Tile.flat s)) x - deg 0 x =
      (ν v * s) * x.mass := by
  cases isEmpty_or_nonempty ι with
  | inl _ => simp [deg_empty,mass_empty]
  | inr h =>
    rw [deg_single _ _ _ h,mass_eq x h,Tile.row_flat,anchor,
      (S.solar v).charge_shift_right,(S.solar v).charge_zero_right]
    ring

end Chip

namespace Ledger

lemma deg_line (v : c.P) (s : ℝ) (x : Ledger X) :
    deg (Palette.line X v s) x - deg 0 x = (c.ν v * s) * len x :=
  ((tally_deg _ x).sub (tally_deg 0 x)).same ((tally_len x).scale _)
    (fun _ => Chip.deg_flat ..)

open Palette in
lemma indep_pair {v w : c.P} (h : v ≠ w) (s t : ℝ) (x : Ledger (X.plus Y)) :
    deg (Palette.pair (line X v s) (line Y w t)) x - deg 0 x =
      (deg (Palette.pair (line X v s) 0) x - deg 0 x) +
      (deg (Palette.pair 0 (line Y w t)) x - deg 0 x) := by
  suffices deg (Palette.pair (line X v s) (line Y w t)) x + deg 0 x =
      deg (Palette.pair (line X v s) 0) x + deg (Palette.pair 0 (line Y w t)) x by
    linarith only [this]
  rw [← pair_zero (X := X) (Y := Y)]
  refine deg_indep _ _ _ _ ?_ x
  intro u
  rcases ne_or_eq u w with k|rfl
  · have e : (line Y w t).layer u = (0 : Palette Y).layer u := layer_single_ne k _
    exact .inl ⟨layer_pair rfl e,layer_pair rfl e.symm⟩
  · have e : (line X v s).layer u = (0 : Palette X).layer u := layer_single_ne h.symm _
    exact .inr ⟨layer_pair e rfl,layer_pair e.symm rfl⟩

end Ledger
end OAI.NumberTheory.BSD.RADCOM.C03.Casting
