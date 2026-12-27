module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.VenuePurity
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Sylvester
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Convolution

/-!
# Multiplicative earnings via Venue purity
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row

open MeasureTheory

open Flat H2 CategoryTheory MonoidalCategory
open Mat hiding pull pull_one
open Band
open scoped Classical

variable {I J K R : Type} [Nonempty I] [Field K] {M : Menu I} [CommRing R] [CharZero R]
  {X Y Z W X' Y' Z' : M.rig R}

namespace Venue

variable (v : Venue J K M R)


variable {v} {x y : v.Bands X} {a b : v.raw.pt X} {d : ℝ}

theorem mgf_earnings (hx : Holds a x) (hy : Holds b y) (hd : 0 < d) :
    Integrable (fun t => Real.exp (t/d)) (disp (v.raw.cmp b) (v.raw.cmp a)) ∧
    ∫ t, Real.exp (t/d) ∂disp (v.raw.cmp b) (v.raw.cmp a) =
      earnings v.axis (v.lot X) d x 1 y / wt X := by
  unfold earnings
  rw [← integral_div]
  simp_rw [mul_div_assoc]
  refine mgf_transfer hd _ _ ?_ fun s => ⟨?_,?_⟩
  · simp_rw [← mul_div_assoc]
    exact (curve.integrable hx.ok hy.ok (v.hub.limited_one _) hd).div_const _
  · exact ((disp_integrable ..).sub (integrable_const (-s))).pos_part
  · rw [disp_call,← Raw.cmp_shift,gap,← Raw.cmp_sup,
      Raw.vol_cmp,Raw.vol_cmp,← gap,hx.call hy,neg_neg]

private theorem mgf_prod {G : Rig} {S : Raw G} [S.Factor] [S.AllTight]
    {A B : G} (a a' : S.pt A) (b b' : S.pt B) (d : ℝ) :
    ∫ t, Real.exp (t/d) ∂disp (a ⊗ₛ b) (a' ⊗ₛ b') =
      (∫ t, Real.exp (t/d) ∂disp a a') * (∫ t, Real.exp (t/d) ∂disp b b') := by
  have h : IsTensorFactor (fun (x : S.pt A) (y : S.pt B) => x ⊗ₛ y) :=
    ⟨S.mass_eq _, S.mass_eq _, Raw.ten_mono,S.shift_ten,(fun _ _ _ => Raw.ten_shift ..),
      fun _ _ _ _ => by rw [dist_ten_sq,Raw.Factor.eq]; ring⟩
  rw [h.convolution,Measure.conv,integral_map (by fun_prop) (by fun_prop)]
  simp_rw [add_div,Real.exp_add]
  exact integral_prod_mul (fun t => Real.exp (t/d)) (fun t => Real.exp (t/d))


theorem product {z w : v.Bands Y}
    (hx : v.Valid X x) (hy : v.Valid X y) (hz : v.Valid Y z) (hw : v.Valid Y w)
    (hd : 0 < d) :
    earnings v.axis (v.lot (X ⊗ Y)) d (bind x z) 1 (bind y w) =
      earnings v.axis (v.lot X) d x 1 y * earnings v.axis (v.lot Y) d z 1 w := by
  have h := v.holds_usher X hx
  have k := v.holds_usher X hy
  have h' := v.holds_usher Y hz
  have k' := v.holds_usher Y hw
  apply div_left_inj' (wt_pos (X ⊗ Y)).ne' |>.mp
  rw [← (mgf_earnings (h.ten h') (k.ten k') hd).2]
  have ce (a : v.raw.pt X) (b : v.raw.pt Y) : v.raw.cmp (ten a b) = _ := v.raw.cmp_ten a b
  rw [ce,ce, mgf_prod,(mgf_earnings h k hd).2,(mgf_earnings h' k' hd).2,wt_tensor]
  ring

end Venue


theorem logVal_int (f : LogVal K) (z : ℤ) : f (z : K) ≤ 0 := by
  induction z using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [Int.cast_add,Int.cast_one]
    exact (f.map_add_le_max ..).trans (max_le ih (by simp))
  | pred i ih =>
    rw [Int.cast_sub,Int.cast_one,sub_eq_add_neg]
    refine (f.map_add_le_max ..).trans (max_le ih ?_)
    by_contra! h
    have := h.trans_le (le_add_of_nonneg_right h.le)
    rw [← f.map_mul] at this
    simp at this

variable {A B : Shape J} {m : Hub J K} {g : Lot J} {e : Axis}
  {x y : Band m A} {d : ℝ}

namespace earnings

section
variable {l : Lot J} {C D : Shape J}
variable {y' : Band m B} {z : Band m C} {w : Band m D}
variable {a : Mat B A K} {b : Mat D C K}

theorem transport (hx : Ready e g x) (hy : Ready e g y') (ha : m.Limited a)
    {p : Mat C A K} {q : Mat D B K} {q'} (hq : m.Frame q q')
    (h : q ◆ a = b ◆ p) :
    earnings e g d x a y' = earnings e g d (push p x) b (push q y') := by
  rw [← out, ← h]
  unfold earnings
  refine integral_congr_ae (.of_forall fun s => ?_)
  simp only [curve, gain, ← push_push, ← push_sup,
    (hy.sup_push (hx.raise s) ha).value_frame hq, hy.value_frame hq]

theorem frame (hx : Ready e g x) (hy : Ready e g y)
    {p : Mat B A K} {q} (h : m.Frame p q) :
    earnings e g d (push p x) 1 (push p y) = earnings e g d x 1 y := by
  symm
  exact transport hx hy (m.limited_one _) h (by simp)

theorem unit_product {z w : Band m B} {l : Lot J}
    (hx : Ready e g x) (hy : Ready e g y) (hz : Ready e l z) (hw : Ready e l w)
    (ha : g.Whole A) (hb : l.Whole B) (hd : 0 < d) :
    earnings e (g*l) d (bind x z) 1 (bind y w) = earnings e g d x 1 y * earnings e l d z 1 w := by
  have : Nonempty J := Filter.nonempty_of_neBot (m.u : Filter J)
  let N : Menu J := ⟨Lot J,fun g => grid g.val,
    fun g j => by rw [card_grid]; exact g.property _⟩
  let v : Venue J K N ℤ := ⟨m,e,id,Int.castRingHom K,fun _ _ => logVal_int ..⟩
  have realizes {A : Shape J} {g : Lot J} (ha : g.Whole A) :
      ∃ Y, v.lot Y = g ∧ Nonempty (Reindex A (v.shape Y)) := by
    let X : N.rig ℤ := Reg.atom g
    have hxg : v.lot X = g := Subtype.ext (card_grid _)
    obtain ⟨Y,k,r⟩ := Venue.find_reg (v:=v) (X:=X) (A:=A) (by rw [hxg];exact ha)
    exact ⟨Y,(v.lot_eq k).symm.trans hxg,r⟩
  obtain ⟨S, rfl, ⟨r⟩⟩ := realizes ha
  obtain ⟨T, rfl, ⟨s⟩⟩ := realizes hb
  have hr := m.frame_mat r
  have hs := m.frame_mat s
  rw [← earnings.frame hx hy hr, ← earnings.frame hz hw hs,
    ← earnings.frame (hx.bound hz) (hy.bound hw) (hr.kron hs),
    bind_basis hr.basis hs.basis, bind_basis hr.basis hs.basis]
  exact Venue.product (v:=v) (X:=S) (Y:=T) (hx.basis hr.basis) (hy.basis hr.basis)
    (hz.basis hs.basis) (hw.basis hs.basis) hd

/-- To verify the product against a fixed second factor, suffices to test
identity matrices and positive integral multiples of lots. -/
private theorem reduce (hx : Ready e g x) (hy : Ready e g y') (ha : m.Limited a)
    (hz : Ready e l z) (hw : Ready e l w) (hb : m.Limited b) (hd : 0 < d)
    (base : ∀ {U} {u v : Band m U}, Ready e g u → Ready e g v → g.Whole U →
      earnings e (g*l) d (bind u z) (1 ⍟ b) (bind v w) =
        earnings e g d u 1 v * earnings e l d z b w) :
    earnings e (g*l) d (bind x z) (a ⍟ b) (bind y' w) =
      earnings e g d x a y' * earnings e l d z b w := by
  obtain ⟨U,hU,u,hu,c,hc,hc0,p,q⟩ := Covered.square hx hy ha
  rw [(p.le hx hy hu hu hc hd).antisymm (q.le hu hu hx hy ha hd),
      ((p.tensor b).le (hx.bound hz) (hy.bound hw) (hu.bound hz) (hu.bound hw) (hc.kron hb) hd).antisymm
        ((q.tensor b).le (hu.bound hz) (hu.bound hw) (hx.bound hz) (hy.bound hw) (ha.kron hb) hd)]

  refine tendsto_nhds_unique_of_eventuallyEq
    (tendsto (hu.bound hz) (hu.bound hw) (hc.kron hb) ((m.limited_one _).kron hb) hd)
    ((tendsto hu hu hc (m.limited_one _) hd).mul_const _) (.of_forall fun t => ?_)
  obtain ⟨_,h⟩ := hc.perturb hc0 t
  have h0 := base (hu.basis h) hu hU
  have h1 := bind_basis h (m.frame_one C).basis u z
  rw [push_one] at h1
  rw [← h1, ← out, ← out, kron_mm, mm_one, one_mm, add_kron, smul_kron] at h0
  exact h0

theorem swap (hx : Ready e g x) (hy : Ready e g y') (ha : m.Limited a)
    (hz : Ready e l z) (hw : Ready e l w) (hb : m.Limited b) :
    earnings e (g*l) d (bind x z) (a ⍟ b) (bind y' w) =
      earnings e (l*g) d (bind z x) (b ⍟ a) (bind w y') := by
  rw [← hx.bind_swap hz, ← hy.bind_swap hw, ← Lot.mul_comm g]
  exact transport (hx.bound hz) (hy.bound hw) (ha.kron hb) (m.frame_mat _) (Reindex.swap_nat ..)

theorem product (hx : Ready e g x) (hy : Ready e g y') (ha : m.Limited a)
    (hz : Ready e l z) (hw : Ready e l w) (hb : m.Limited b) (hd : 0 < d) :
    earnings e (g*l) d (bind x z) (a ⍟ b) (bind y' w) =
      earnings e g d x a y' * earnings e l d z b w := by
  apply reduce hx hy ha hz hw hb hd
  intro U u v hu hv hU
  rw [swap hu hv (m.limited_one U) hz hw hb, mul_comm (earnings _ _ _ _ _ _)]
  apply reduce hz hw hb hu hv (m.limited_one U) hd
  intro U' u' v' hu' hv' hU'
  rw [kron_one, unit_product hu' hv' hu hv hU' hU hd]

end
end earnings

theorem earnings.unit_square (hx : Ready e g x) (hy : Ready e g y) (hd : 0 < d) :
    earnings e (g*g) d (bind x x) 1 (bind y y) =
      earnings e g d x 1 y ^ 2 := by
  simpa [sq] using earnings.product hx hy (m.limited_one _) hx hy (m.limited_one _) hd

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row
