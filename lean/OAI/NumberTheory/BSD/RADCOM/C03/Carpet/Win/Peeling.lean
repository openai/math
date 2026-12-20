module
public import OAI.NumberTheory.BSD.RADCOM.C03.Carpet.Win.Exposure

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Carpet.Product

open OAI.NumberTheory.HeckeWeil.AR

variable {S : Studio} {Q : Carpet S} (p : Q.Product)
variable {A B : S.Obj} {x x' : Q.Cut A} {y y' : Q.Cut B} {z : Q.Cut (A*B)}
include p

lemma row_anchor (t : Tint (Q.Cut B)) (u) (hx : Q.Reg x) :
    (Q.dyed (Q.col A t)).score u (Q.right x B) =
      (Q.D A).score u x * (Q.dyed t).slope.mass +
      len x * (Q.dyed t).slope.moment := by
  rw [Deg.score, Deg.score, (Q.full_dyed t).mass, (Q.full_dyed t).moment,
    dyed_deg, dyed_deg, p.right hx, Q.len_right, Q.col_right,
    p.len_box, p.len_box, t.val_top]
  unfold rk total deg
  ring

/-- First exposure: convolve row interval with dyed column law. -/
lemma row_peel (hx : Q.Reg x) (hx' : Q.Reg x') (a : x ≤ x')
    (t : Tint (Q.Cut B)) (u) (hz : Q.Reg z)
    (lo : Q.right x B ≤ z) (hi : z ≤ Q.right x' B) :
    (Q.dyed (Q.col A t)).score u z - (Q.dyed (Q.col A t)).score u (Q.right x B) ≤
      ((Q.D A).seg x x' * (Q.dyed t).slope).call u := by
  rw [sub_le_iff_le_add', p.row_anchor t u hx]
  refine Tint.exposure (Q.full A) hx hx' a _ u ?_
  intro s h k
  have val : (Q.row s B).val z = s.w * (len x * Q.rk B + len z) := by
    rw [row, Tint.val, Tint.map_u, Tint.map_v, h, k, inf_eq_right.mpr lo,
      inf_eq_left.mpr hi, Q.len_right, Tint.map_w]
  refine le_trans ?_ (p.call s t (u+s.w))
  rw [(Q.full_joint s t).call]
  refine le_trans ?_ ((Q.full_joint s t).score_le_H (x := z) _ hz)
  rw [Deg.score, Deg.score, dyed_deg, joint_deg, val, (Q.full_dyed t).mass]
  unfold rk
  exact le_of_eq (by ring)

omit p in
private lemma pair_gain (a : x ≤ x') (z) (y : Q.Cut B)
    (lo : Q.right x B ≤ z) (hi : z ≤ Q.right x' B) :
    len (z ⊓ Q.left A y) - len (Q.right x B ⊓ Q.left A y) =
      len (z ⊓ Q.strip x x' y) - len (Q.right x B) := by
  have e : Q.right x B ⊔ (z ⊓ Q.left A y) = z ⊓ Q.strip x x' y := by
    rw [Q.strip_eq_inf a, inf_left_comm z (_ ⊔ _), inf_eq_left.mpr hi,
      sup_inf_assoc_of_le _ lo, inf_comm]
  have h := len_val (Q.right x B) (z ⊓ Q.left A y)
  rw [e, ← inf_assoc, inf_eq_left.mpr lo] at h
  linarith only [h]

/-- Second exposure on strip interval. Not yet assuming degree
of the bottom strip equals prediction. -/
lemma strip_peel (hx : Q.Reg x) (hx' : Q.Reg x') (a : x ≤ x')
    (hy : Q.Reg y) (hy' : Q.Reg y') (b : y ≤ y')
    (hz : Q.Reg z) (lo : Q.strip x x' y ≤ z) (hi : z ≤ Q.strip x x' y') (u) :
    (Q.D _).score u z - (Q.D _).score u (Q.right x B) ≤
      (Q.D B).score u y * (len x' - len x) + len y * (Q.deg x' - Q.deg x) +
      ((Q.D A).seg x x' * (Q.D B).seg y y').call u := by
  have l := (Q.strip_bounds a _).1.trans lo
  have r := hi.trans (Q.strip_bounds a _).2
  have seg := (Q.full A).segment hx hx' a
  unfold deg
  rw [← seg.mass, ← seg.moment, mul_comm ((Q.D A).seg ..)]
  apply Tint.exposure (Q.full B) hy hy' b
  intro t h k
  rw [mul_comm _ ((Q.D A).seg ..)]
  refine le_trans ?_ (p.row_peel hx hx' a t (u+t.w) hz l r)
  have val : (Q.col A t).val z - (Q.col A t).val (Q.right x B) =
      t.w * ((len x' - len x) * len y + (len z - len (Q.right x B))) := by
    rw [col, Tint.val, Tint.val, Tint.map_u, Tint.map_v, Tint.map_w, h, k, ← mul_sub,
      add_sub_add_comm, pair_gain a z y l r, pair_gain a z y' l r,
      inf_eq_right.mpr lo, inf_eq_left.mpr hi,
      Q.len_strip a (p.len_box ..) (p.len_box ..), Q.len_right]
    ring
  rw [seg.mass]
  simp only [Deg.score, dyed_deg, deg]
  linarith only [val]

lemma reg_box (hx : Q.Reg x) (hy : Q.Reg y) : Q.Reg (Q.box x y) :=
  Q.reg_inf (p.reg_right hx _) (p.reg_left hy _)

lemma strip_bound (hx : Q.Reg x) (hx' : Q.Reg x') (a : x ≤ x') (hy : Q.Reg y) :
    Q.deg (Q.strip x x' y) - Q.deg (Q.right x B) ≤
      Q.deg y * (len x' - len x) + len y * (Q.deg x' - Q.deg x) := by
  have h := p.strip_peel hx hx' a hy hy le_rfl
    (z := Q.strip x x' y) (Q.reg_sup (p.reg_right hx _) (p.reg_box hx' hy)) le_rfl le_rfl 0
  simpa only [(Q.full B).seg_self hy, mul_zero, SLaw.call_zero, add_zero, Deg.score,
    zero_mul, sub_zero] using h

lemma grid_pair (hx : Q.Reg x) (hy : Q.Reg y) :
    Q.deg (Q.box x y) = Q.prediction x y ∧
      Q.deg (Q.right x B ⊔ Q.left A y) =
        Q.deg (Q.right x B) + Q.deg (Q.left A y) - Q.deg (Q.box x y) := by
  have h₁ := p.strip_bound (Q.reg_bot A) hx bot_le hy
  rw [Q.bot_strip, Q.right_bot, Q.deg_bot, len_bot_eq, Q.deg_bot] at h₁
  have h₂ := p.strip_bound hx (Q.reg_top A) le_top hy
  rw [Q.top_strip] at h₂
  have s := Q.supermod (p.reg_right hx B) (p.reg_left hy A)
  rw [← box] at s
  have l := p.left hy A
  unfold total rk at l
  unfold prediction
  constructor <;> linarith only [h₁, h₂, s, l]

lemma grid : Q.Grid where
  reg_box := p.reg_box
  deg_box hx hy := (p.grid_pair hx hy).1
  deg_cylinders hx hy := (p.grid_pair hx hy).2

private lemma elbow_score (hx : Q.Reg x) (hx' : Q.Reg x') (a : x ≤ x')
    (hy : Q.Reg y) (hy' : Q.Reg y') (b : y ≤ y') (u) :
    (Q.D _).score u (Q.elbow x x' y y') = (Q.D _).score u (Q.box x y') +
      ((Q.D B).score u y * (len x' - len x) + len y * (Q.deg x' - Q.deg x)) := by
  unfold Deg.score
  rw [p.len_elbow a b, p.len_box]
  change Q.deg _ - _ = Q.deg _ - _ + ((Q.deg _ - _) * _ + _)
  rw [p.grid.deg_elbow hx hx' a hy hy' b, p.grid.deg_box hx hy']
  unfold prediction
  ring

lemma upper : Q.Upper where
  convol {A B x x' y y'} hx hx' a hy hy' b u := by
    have f := Q.full (A*B)
    have s := f.segment (p.grid.reg_elbow hx hx' hy hy') (p.reg_box hx' hy') (Q.elbow_le a b)
    change ((Q.D _).seg _ _).call u ≤ ((Q.D A).seg x x' * (Q.D B).seg y y').call u
    rw [s.call, sub_le_iff_le_add', s.H_le_iff, p.elbow_score hx hx' a hy hy' b]
    rintro z ⟨hz,lo,hi⟩
    have l := sup_le_sup (le_refl (Q.right x B)) lo
    rw [Q.elbow_sup] at l
    have meet : Q.right x B ⊓ z = Q.box x y' := by
      refine le_antisymm ((inf_le_inf le_rfl hi).trans ?_) ?_
      · rw [inf_comm, box_inf_right, inf_eq_right.mpr a]
      · rw [← Q.elbow_inf a b]
        exact inf_le_inf le_rfl lo
    have hr := p.reg_right hx B
    have mod := f.score_supermod hr hz u
    rw [meet] at mod
    have step := p.strip_peel hx hx' a hy hy' b (Q.reg_sup hr hz) l
      (sup_le_sup le_rfl hi) u
    linarith only [mod, step]

end OAI.NumberTheory.BSD.RADCOM.Carpet.Product

namespace OAI.NumberTheory.BSD.RADCOM.Carpet

theorem peeling : Win.Peeling where
  peel _ p := ⟨p.grid,p.upper⟩

end OAI.NumberTheory.BSD.RADCOM.Carpet
