module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Jump
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Cloud
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Draft.Ready.Receipt
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Paths
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Affordable

/-! # Recovering sections from Betti readings -/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory P2 P3 P4 BSD.Bound Log SharedCat

variable {α : Type} {b : Budget α} {C : Context} {P : Primary}
variable {c c' : α → ℝ} {B : α → AxBlock ℝ Unit}
variable (u : Bill C P b B () c) (v : Bill C P b B () c')
variable {d : OTb b.loose Unit} {s : Cut (Ctrl b.loose.u ℝ)}
theorem Bill.psm_jump (h : c ≤ c')
    (cash : Bool) (room : ∀ i, Roomy C (B i) 5)
    (den : cash = true → Poly b.loose.u (u.ratio d))
    (hw : 0 ≤ d.width ()) (hc : Concentrated u.dress.Y d) :
    ((u.ward d).opt cash).PSM ((v.ward d).opt cash) ((Γmap (u.jump v)).app d) := by
  exact u.cloud_jump v h cash room den hw hc

namespace Bill

open Real

private lemma tune {x : ℝ} (pos : 0 < x) (w : Ctrl b.loose.u ℝ) (le : u.hc.mult x ≤ w) :
    ∃ a, ∃ z : Bill C P b B () a, c ≤ a ∧ z.hc.mult x = w := by
  let f i := w i / x
  let a i := Real.log (f i)
  have bnd i : Real.exp (c i) ≤ f i := (le_div_iff₀' pos).mpr (le i)
  have p i := lt_of_lt_of_le (Real.exp_pos _) (bnd i)
  have l i : c i ≤ a i := (le_log_iff_exp_le (p i)).mpr (bnd i)
  have ef := (w.expLin.mul (.const _ (x⁻¹))).congr (g := f) (fun _ => (div_eq_mul_inv ..).symm)
  have la : Lin b.loose.u a := by
    apply (u.hc.abs.add ef).of_le'
    intro i
    rw [abs_le']
    constructor
    · exact le_add_of_nonneg_of_le (abs_nonneg _) (Real.log_le_log (p i)
        (le_add_of_nonneg_of_le zero_le_one (le_abs_self _)))
    · exact le_add_of_le_of_nonneg ((neg_le_neg (l i)).trans (neg_le_abs _)) (ell_nonneg _)
  refine ⟨a,u.edit la,l,Ctrl.ext (funext fun i => ?_)⟩
  change x * Real.exp (Real.log (f i)) = _
  rw [Real.exp_log (p i)]
  exact mul_div_cancel₀ _ pos.ne'

variable (cash : Bool) (room : ∀ i, Roomy C (B i) 5)
  (den : cash = true → Poly b.loose.u (u.ratio d))

include room den

/-- Detect at a band that becomes short after raising the cutoff. -/
theorem psm_post_long
    (hw : 0 ≤ d.width ()) (hd : Uniform d ∨ u.rent ≤ d.width ())
    (hs : d.width () + (u.rent ⊔ d.width ()) ≤ s.val) :
    ((u.ward d).opt cash).PSM ((u.sheet d s).opt cash) (u.post d s) := by
  obtain ⟨a,z,h,w⟩ := u.tune (fee_pos ..) (u.rent ⊔ d.width ()) le_sup_left
  change z.rent = _ at w
  have cu := hd.elim (fun hy => u.sharp_focus hy hw) (fun hy => u.lamp.conc hy)
  have cz := hd.elim (fun hy => z.sharp_focus hy hw)
    (fun hy => z.lamp.conc (w.le.trans (sup_le hy le_rfl)))
  let t : Cut (Ctrl b.loose.u ℝ) := ⟨_,add_nonneg hw z.rent_nonneg⟩
  have jump := u.psm_jump z h cash room den hw cu
  have read := z.short_post cz (s := t)
    ((z.slate.of_le (le_sup_right.trans w.ge)).add z.slate) le_rfl
  have lt : t ≤ s := (add_le_add le_rfl w.le).trans hs
  have ps := (jump.comp (read.opt cash)).congr
    ((u.jump_post z h d t).trans (u.post_tear d lt).symm)
  exact ps.of_comp ((u.paid_post _ _).opt cash) ((u.pse_tear d lt).paid.opt cash)

theorem psm_post_double (hw : u.rent ≤ d.width ()) (hs : d.width () + d.width () ≤ s.val) :
    ((u.ward d).opt cash).PSM ((u.sheet d s).opt cash) (u.post d s) :=
  u.psm_post_long cash room den (u.rent_nonneg.trans hw) (.inr hw)
    ((add_le_add le_rfl (sup_le hw le_rfl)).trans hs)


/-- Factor a longer detecting reading through a shorter one. A raised
cutoff is picked to use the available excess. The short band has length
`s` at least width plus that excess.

Ready here means to use *any* recovery at the raised cutoff; the last
identity is integral with its multiplier. Thus one may also use recovery
with the more general price involving width/excess. -/
theorem trade {excess : Ctrl b.loose.u ℝ} (h : Uniform d) (hw : 0 ≤ d.width ())
    (he : u.charge ≤ excess) (hs : d.width () + excess ≤ s.val) :
    ∃ t ≥ s, ((u.ward d).opt cash).PSM ((u.sheet d t).opt cash) (u.post d t) ∧
    ∃ a, ∃ z : Bill C P b B () a,
      c ≤ a ∧ z.charge = excess ∧
      z.ratio d = (fun i => gauge C P * (d.width () i / excess i)) ∧
      z.Ready d s ∧ ∀ g : z.Recovery d s,
        u.post d s ≫ g.get ≫ z.post d t =
          g.n.center.onObj.app _ ≫ u.post d t := by
  let v := d.width () + (u.rent ⊔ d.width ())
  let t : Cut (Ctrl b.loose.u ℝ) := ⟨s.val ⊔ v,s.prop.trans le_sup_left⟩
  obtain ⟨a,z,k,w⟩ := u.tune (gauge_pos ..) excess he
  refine ⟨t,show s.val ≤ t.val from le_sup_left,u.psm_post_long cash room den hw (.inl h) le_sup_right,
    a,z,k,w,?_,⟨z.space,h,z.focus z.space h hw,hw,
      (add_le_add le_rfl w.le).trans hs⟩,?_⟩
  · funext i
    rw [← w,Draft.ratio,Lin.mult_apply]
    have := gauge_pos C P
    field_simp
  · intro g
    rw [← u.jump_post z k d s, Category.assoc, ← Category.assoc (z.post d s), g.ret,
      ← u.jump_post z k d t]
    rw [← Category.assoc,← Category.assoc]
    congr 1
    exact g.n.center.onObj.naturality _

/-- Sharp price also through a shorter band, at subquadratic ratio. -/
theorem psm_post {excess : Ctrl b.loose.u ℝ} (h : Uniform d) (hw : 0 ≤ d.width ())
    (he : u.charge ≤ excess) (hs : d.width () + excess ≤ s.val)
    (small : Subquad b.loose.u (fun i => d.width () i / excess i)) :
    ((u.ward d).opt cash).PSM ((u.sheet d s).opt cash) (u.post d s) := by
  obtain ⟨t,k,ps,a,z,-,-,ratio,r,eq⟩ := u.trade cash room den h hw he hs
  obtain ⟨g⟩ := r.receipt (ratio.symm ▸ small.const_mul (gauge C P))
  exact (((g.fare.psm _).comp ps).congr (eq g.toRecovery).symm).of_comp
    ((u.paid_post d s).opt cash) ((g.paid t k).opt cash)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Bill
