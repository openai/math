module
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Coupon.Skin
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Coupon.Reading
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Assay.Etch.EtchWitness
import OAI.NumberTheory.Langlands.LMS.Embedding
import OAI.NumberTheory.Langlands.LMS.ShearLe
import OAI.NumberTheory.Langlands.LMS.Basic

/-!
Reading a Tri via polar realization of an etching.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Coupon

open Real Filter Tensor
open Tri


namespace Skin

open scoped Ac Classical

variable {F B D : Type} [Field F] [NumberField F] [Fintype D] {a : Assay F B} {N : Fabric a.C}
variable {p : B → ℕ+} {b : B}
variable (v : Skin N p b D)

variable {S₀ : Sheet F} {h : S₀.Sym a p} (r : h.volume.Realization)
variable {T : LMS N.C} (e : T.Embedding (N.pull r.S))

variable {S : Type} (u : RawX F S) (fmt : Format S D)


/-- The required coverage by the subsystem. -/
def Rich : Prop :=
  ∀ (W : Row N.C) (y : a.Page p (N.drop W)), y.Small → ∃ w : T W, N.view (e w) = r.point y

def Ceiling (h : S₀.Sym a p) : Prop :=
  ∀ {R C} [Fintype R] [Nonempty R] [Fintype C]
    {X : Tri F R D C} {x}, v.Print X x → u.val fmt X ≤ h.val x

variable {R C C' : Type} [Fintype R] [Nonempty R] [Fintype C] [Fintype C']
variable {X : Tri F R D C} {Y : Tri F R D C'} {x y : a.Page p (v.line R)}

omit [Fintype D] in
private theorem point_le (hx : v.Print X x) (hy : v.Print Y y) (le : X.Free Y) :
    r.point x ≤ r.point y := by
  rw [← r.S.shear_sum_eq_iff]
  apply r.witness
  rw [h.volume_W]
  obtain ⟨M,mat,score⟩ := le
  exact hx.etch.witness S₀ hy.etch M mat score

variable (rich : Rich r e)

include rich in
private theorem liftable (X : Tri F R D C) :
    ∃ t : T (v.core.reps R), ∀ x, v.Print X x → N.view (e t) = r.point x := by
  by_cases g : ∃ x, v.Print X x
  · obtain ⟨x,hx⟩ := g
    obtain ⟨w,hw⟩ := rich _ x hx.etch.small
    exact ⟨w, fun y hy ↦ hw.trans
      ((point_le v r hx hy (.refl X)).antisymm (point_le v r hy hx (.refl X)))⟩
  · exact ⟨0,fun x hx ↦ (g ⟨x,hx⟩).elim⟩


variable {r e}
namespace Rich

@[no_expose] def read (X : Tri F R D C) : T (v.core.reps R) :=
  (liftable v _ _ rich X).choose

variable {v}

private theorem image (hx : v.Print X x) :
    N.view (e (rich.read v X)) = r.point x :=
  (liftable v _ _ rich X).choose_spec x hx

private theorem rk_read (hx : v.Print X x) :
    rk (rich.read v X) = rk (r.point x) := by
  rw [← rich.image hx]
  exact (e.rk_map _).symm

private theorem dist_read (hx : v.Print X x) (hy : v.Print Y y) :
    dist (rich.read v X) (rich.read v Y) = dist (r.point x) (r.point y) := by
  rw [← rich.image hx, ← rich.image hy]
  exact (e.dist_map ..).symm

private theorem value (hx : v.Print X x) :
    rk (rich.read v X) + h.offset (a.bath b) = h.val x := by
  rw [rich.rk_read hx, r.value, h.volume_v_refl, h.offset_eq (v.bath R), sub_add_cancel]

variable [QLinear N.C] {u fmt}

@[no_expose] def light (ceiling : v.Ceiling u fmt h) : Reading u fmt T v.core where
  read := rich.read v
  offset := h.offset (a.bath b)
  dom hf := by
    obtain ⟨x,hx⟩ := v.print_exists hf
    rw [rich.value hx]
    exact ceiling hx
  mono hf le := by
    obtain ⟨x,hx⟩ := v.print_exists hf
    obtain ⟨y,hy⟩ := v.print_exists (le.full hf)
    apply e.map_le_map.mp
    change N.view _ ≤ N.view _
    rw [rich.image hx, rich.image hy]
    exact point_le v r hx hy le
  origin R := fun {_ _} ↦ by
    apply e.injective _
    change N.view _ = N.view _
    have hx : v.Print (.base F R D) ((a.charts p).origin _) := Assay.Etch.base _ _
    rw [rich.image hx, r.origin, e.map_zero]
    rfl
  shift hf t := by
    obtain ⟨x,hx⟩ := v.print_exists hf
    apply e.injective _
    change N.view _ = N.view _
    rw [rich.image (show v.Print _ ((a.charts p).shift x t) from hx.etch.shift t), r.shift,
      ← rich.image hx, e.map_shift]
    rfl
  gate g hf := by
    obtain ⟨x,hx⟩ := v.print_exists hf
    apply e.injective _
    change N.view _ = N.view _
    rw [rich.image (hx.gate g), r.act, ← rich.image hx, LMS.gate, e.map_act]
    rfl
  pair f f' g g' := by
    obtain ⟨x,hx⟩ := v.print_exists f
    obtain ⟨x',hx'⟩ := v.print_exists f'
    obtain ⟨y,hy⟩ := v.print_exists g
    obtain ⟨y',hy'⟩ := v.print_exists g'
    dsimp only
    constructor
    · rw [rich.rk_read (hx.pair hy), r.act, r.sum, r.S.rk_act, rich.rk_read hx,
        rich.rk_read hy, ← v.dim_line, ← v.dim_line, ← Row.dim_sum (v.same _ _), r.S.rk_sum]
    · rw [rich.dist_read (hx.pair hy) (hx'.pair hy'), r.act, r.act, r.sum, r.sum,
        r.S.dist_act, rich.dist_read hx hx', rich.dist_read hy hy', ← v.dim_line,
        ← v.dim_line, ← Row.dim_sum (v.same _ _), r.S.dist_sum_sq]

end Rich

section

omit [NumberField F]

variable {A : Row a.C}

theorem shift_zero (x : a.Page p A) : (a.charts p).shift x 0 = x := by
  have eqn : (x.shift 0).tri = x.tri := funext fun _ ↦ Tri.shift_zero _
  change x.shift 0 = _
  cases x; unfold Assay.Page.shift; congr

private theorem gap_shift (V : (a.charts p).Volume) (x y : a.Page p A) (t : ℝ) :
    V.gap ((a.charts p).shift x (-t)) y = V.gap x ((a.charts p).shift y t) := by
  have eqn :
      (a.charts p).shift ((a.charts p).sum .rfl ((a.charts p).shift x (-t)) y) t =
      (a.charts p).sum .rfl x ((a.charts p).shift y t) := by
    change ((x.shift (-t)).pair .rfl y).shift t = x.pair .rfl (y.shift t)
    unfold Assay.Page.shift Assay.Page.pair
    congr 1
    funext K
    refine Tri.ext rfl (funext fun j ↦ ?_)
    cases j with
    | inl i => exact neg_add_cancel_right ((x.tri K).score i) t
    | inr i => rfl
  unfold Charts.Volume.gap Charts.Volume.v
  rw [← eqn, V.shift, V.shift]
  ring

end


variable [QLinear N.C] {v u fmt}

omit [Fintype D] in
private theorem iso_move (h : S₀.Sym a p) (τ : Equiv.Perm R)
    (hx : v.Print X x) (hy : v.Print (X.move τ) y) :
    h.volume.W.Iso x (v.gate (.ofEquiv τ)) y := by
  let g := v.gate (.ofEquiv τ)
  have w := h.volume.theory.act g x
  have m := hx.gate (.ofEquiv τ)
  rw [gate_ofEquiv] at m
  have e : h.volume.W.Iso ((a.charts p).act g x) (.refl _) y := by
    rw [h.volume_W]
    exact m.etch.iso S₀ hy.etch
  constructor
  · rw [← Mor.seq_aid g.hom]
    exact h.volume.theory.seq .rfl .rfl w.1 e.1
  · rw [← Mor.aid_seq g.inv]
    exact h.volume.theory.seq .rfl .rfl e.2 w.2

variable {s : ℝ} {ts : Set ℝ} {G : ℝ → ℝ → ℝ}

/-- Given touch at X and the Bulk-style bound for printed pairs with X, use
recovery on these coupons. -/
theorem Rich.good (ceiling : v.Ceiling u fmt h) {k} (d : Desk u fmt k)
    (dyad : DyadBound N r s ts G)
    (hx : v.Print X x) (touch : h.val x = u.val fmt X)
    (lower : ∀ {Y : Tri F R D C} {y}, v.Print Y y →
      ∀ (k : ℕ), ∀ t ∈ ts,
        let n := Fin (2^k)
        let c := -(s * √(2^k)*t)
        u.val (.pi fun _ ↦ fmt) (((Y.pow n).shift c).cat (X.pow n)) - 2^k * h.val x ≤
          h.volume.gap ((a.charts p).shift ((a.charts p).sq y k) c) ((a.charts p).sq x k)) :
    (rich.light ceiling).Good s ts G X where
  hit := (rich.value hx).trans touch
  dyad τ inv t ht ε hε := by
    let y := (a.charts p).act (v.gate (.ofEquiv τ)) x
    have hy : v.Print (X.move τ) y := by
      rw [← gate_ofEquiv]
      exact hx.gate _
    have hx' : v.Print ((X.move τ).move τ) x := by
      rw [move_move, show τ.trans τ = Equiv.refl _ from Equiv.ext inv]
      exact hx
    filter_upwards [dyad (v.core.reps R) x y hx.etch.small hy.etch.small _
      (iso_move h τ hx hy) (iso_move h τ hy hx') t ht ε hε] with j hj
    have lo := lower hy j t ht
    dsimp only at lo
    rw [touch, gap_shift] at lo
    rw [press, (d.power _).cat_swap (hx.etch.sound.pow _), Fintype.card_fin,
      Nat.cast_pow, Nat.cast_ofNat]
    rw [← rich.dist_read hx hy] at hj
    exact lo.trans hj

end Skin

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Coupon
