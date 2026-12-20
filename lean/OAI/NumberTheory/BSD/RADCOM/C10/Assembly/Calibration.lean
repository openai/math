module
public import OAI.NumberTheory.BSD.RADCOM.C10.Assembly.Display
public import OAI.NumberTheory.BSD.RADCOM.C11.Variation.Statement
public import OAI.NumberTheory.BSD.RADCOM.Cat.FullScale
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.MapDefs
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Map
import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Length
import OAI.NumberTheory.BSD.RADCOM.C10.Assembly.Profile
import OAI.NumberTheory.BSD.RADCOM.C10.Assembly.Eval
import OAI.NumberTheory.BSD.RADCOM.C10.Assembly.Stamp
import OAI.NumberTheory.BSD.RADCOM.HMat.Basic

/-!
# Calibration

Variance for displays on a one-sided probe, and the one-pair
audit system for Matcher.
-/

namespace OAI.NumberTheory.BSD.RADCOM.C10.Gallery
open Sheet OAI.NumberTheory.HeckeWeil.AR
attribute [local instance_reducible] Scale.raw

variable {s : Kit} {G : Sheet} {Φ : s.N.Map G}
  [G.Tensor] [G.Rectangle] [G.Length] [Φ.Sym] [Φ.PP]
variable (g : Gallery Φ)
open C11 Variation Assembly

variable [s.Law] [s.CostLimit] [s.EndpointLaw]
variable [G.Complete] [G.PureRects] [G.Linear KB] {gd : Guard G}

namespace Frame
variable {g}
variable {C R Λ : Type} [Fintype C] [Fintype R] [Fintype Λ]
  {a : R × Bool ↪ C} {M : Match R Λ} {y : Φ.Link}
variable [Nonempty R] [DecidableEq R] [Nonempty C]
variable {t : G.Slice} {W : G.Ob} {w : Quat W (R × Bool)} {d : w.Display}
  (h : g.Frame a M y t W)
  (pass : g.S.Pass s.beta gd a y t (g.d.P.mean M) d)

include h pass

private theorem variance (x : QCol (Unit × R × Bool)) (δ m : ℝ)
    (hm : ∀ l, (g.d.shade (M.place l)).quad (separate x ()) = m)
    (hv : ∀ l, (∑ i : R, g.d.P.err *
      ‖QMat.slot Bool i * (QMat.select (M.place l) * separate x ())‖ ^ 4) ≤ δ) :
    ((d.one Unit).h x).slope.ms ≤ δ := by
  let z := separate x ()
  have v := h.paint.varGood z hm hv
  have eq := v.mean
  rw [h.paint.moment, mac_eq_mean, h.paint.slope_mass, h.sum, one_mul] at eq

  rw [show x = combine fun _ => z from rfl, pass.slope_one, pass.slope, eq]
  simpa only [h.paint.slope_mass, h.sum, one_mul] using! v.centered

public theorem oneSide (x : QCol (Unit × R × Bool)) (b : Bool)
    (hx : ∀ i, ‖x ((), i, b) ()‖ = 1)
    (hz : ∀ i, x ((), i, !b) () = 0) :
    ((d.one Unit).h x).slope.ms ≤ g.d.P.err * Fintype.card R := by
  let p (l) := if b then M.π l else Equiv.refl R
  have split (l i) :
      QMat.slot Bool i * (QMat.select (M.place l) * separate x ()) =
      QMat.slot Bool (p l i) * separate x () := by
    ext1 c k
    cases k; cases b <;> cases c <;> simp at hz <;> simp [QMat.slot, p, hz]
  refine h.variance pass x _ ((g.d.P.diag R).quad (separate x ())) ?_ ?_
  · intro l
    rw [Site.shade, HMat.pull_quad, PairData.diag, HMat.quad_blockDiag, HMat.quad_blockDiag]
    exact Fintype.sum_equiv (p l) _ _ (fun i => by rw [split])
  · intro l
    have n (i : R) : ‖QMat.slot Bool i * separate x ()‖ ^ 4 = 1 := by
      rw [show 4 = 2*2 from rfl, pow_mul, norm_sq_col]
      cases b <;> simp at hz <;> simp [QMat.slot, hx, hz]
    simp [split, n, mul_comm]

end Frame

variable [s.N.FullScale] [G.Ab] [G.ProductLength]
variable [Φ.Total] [Φ.Rect] [Φ.LengthPreserving] [s.Var]

public theorem audit (gate : g.S.Gateway s.beta gd) :
    Audit G s.beta g.d.P := by
  obtain ⟨X,hX⟩ := s.N.exists_rk_eq (inv_pos.mpr g.laws.m_pos).le
  let y := Φ.link X
  let a := Function.Embedding.refl (Unit × Bool)
  let e := (g.joint Unit).withCut y.tgt.full
  have mass : e.mass = 1 := by
    rw [Ends.mass_withCut (g.valid_joint Unit) le_rfl, mass_joint, g.laws.mass,
      Fintype.card_unit, pow_one, Ob.len_full, y.rk_tgt, Φ.src_link (Φ.dom_all X), hX,
      mul_inv_cancel₀ g.laws.m_pos.ne']
  have patch : g.Patch a y y.src.full e := by
    refine ⟨le_rfl, _, Bag.fits_center Unit, ?_⟩
    rw [← g.joint_eq_tile, y.cut_full]
  let M : Match Unit Unit := ⟨fun _ => Equiv.refl Unit, fun _ => e.mass⟩
  have place (l) : M.place l = Equiv.refl _ := by
    ext1 ⟨i,b⟩; cases b <;> rfl
  let t := (g.host (Unit × Bool) y).slice e.lo e.hi
  have ht : t.Valid := Ob.valid_slice ..
  have lo : t.lo = e.lo := Ob.lo_slice patch.valid.le patch.valid.hi
  have hi : t.hi = e.hi := Ob.hi_slice patch.valid.hi
  have h : g.Frame a M y t t.obj := by
    refine ⟨?_,ht,Ob.host_slice ..,rfl,?_⟩
    · rw [lo, hi, MatchPattern, funext place]
      exact Pattern.single patch
    · rw [ht.rk_obj, lo, hi]
      exact mass
  obtain ⟨w,d,pass,good⟩ := h.display gate
  refine ⟨M,t.obj,w,d,h.valid,good, fun x => ?_⟩
  refine h.variance pass x _ _ (fun l => show _ = (g.d.shade (M.place ())).quad _ from rfl)
    (fun l => ?_)
  rw [Fintype.sum_unique, place]
  apply le_of_eq
  rw [show 4 = 2*2 from rfl, pow_mul, pow_mul, norm_sq_col, norm_sq_col]
  simp [Fintype.sum_prod_type, QMat.slot]

end OAI.NumberTheory.BSD.RADCOM.C10.Gallery
