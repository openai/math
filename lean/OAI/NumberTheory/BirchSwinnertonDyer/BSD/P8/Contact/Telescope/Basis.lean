module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Contact.Telescope.BasisLead
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Contact.Two
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LawsImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CurveLaws
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Genus

/-!
# The five-function basis
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Contact.Telescope
open BSD.Common Cubic Ratio

set_option backward.isDefEq.respectTransparency false

attribute [local instance] Ratio.integral

variable {K : Type} [Field K] {W : WeierstrassCurve K}

structure Fix (W : WeierstrassCurve K) where
  one : W.a₁ = 0
  three : W.a₃ = 0
  r : K
  s : K
  q : Pt W
  xy : XY q r s

namespace Fix
variable (d : Fix W)

lemma ne : d.q ≠ 0 := d.xy.aff.ne

local notation "ι" => algebraMap K (F W)

def L := (Y W + ι d.s) / (X W - ι d.r)

lemma den_lead : Lead 0 2 (X W - ι d.r) 1 := by
  simpa using (x_top W).sub ((lead_const 0 d.r).raise 2 (by decide))

lemma l_top : Lead 0 1 d.L (-1) := by
  simpa [L] using
    ((y_top W).add ((lead_const 0 d.s).raise 3 (by decide))).div d.den_lead one_ne_zero

open WeierstrassCurve.Affine

lemma chord :
    d.L^2 = xc (translate d.q) + X W + ι (d.r + W.a₂) ∧
    d.L * (xc (translate d.q) - ι d.r) = -yc (translate d.q) + ι d.s := by
  have h : XY ((sm W).extend K (F W) d.q) (ι d.r) (ι d.s) := d.xy.map _ _
  have k : XY (-((sm W).extend K (F W) d.q)) (ι d.r) (-ι d.s) := by
    simpa [negY,d.one,d.three] using h.neg
  have ne := d.den_lead.ne one_ne_zero
  have m : d.L * (ι d.r - X W) = -ι d.s - Y W := by
    rw [← neg_sub, mul_neg,L,div_mul_cancel₀ _ ne]; abel
  have c := k.chord (generic_xy W) (Ne.symm (sub_ne_zero.mp ne)) m
  rw [translate, sub_eq_add_neg,add_comm (η W), c.x_eq,c.y_eq]
  simp [addX,addY,negAddY,negY,d.one,d.three]
  abel

lemma l_q : Lead d.q 1 d.L 1 := by
  have den : Lead d.q 2 (xc (translate d.q) - ι d.r) 1 := by
    simpa using (x_top_translate d.q).sub ((lead_const d.q d.r).raise 2 (by decide))
  rw [← mul_div_cancel_right₀ d.L (den.ne one_ne_zero), d.chord.2]
  simpa using ((y_top_translate d.q).neg.add ((lead_const d.q d.s).raise 3 (by decide))).div
    den one_ne_zero

lemma l_else {x : Pt W} (h : x ≠ 0) (k : x ≠ d.q) : ∃ a, Lead x 0 d.L a := by
  have u := (coords_at_translate (aff_iff.mpr (sub_ne_zero.mpr k)).xy).1
  have v := (coords_at (aff_iff.mpr h).xy).1
  have w := (u.add v).add (lead_const x (d.r + W.a₂))
  rw [← d.chord.1] at w
  exact w.of_sq

lemma l_at {x : Pt W} {r s : K} (h : XY x r s) (k : r ≠ d.r) :
    Lead x 0 d.L ((s+d.s)/(r-d.r)) :=
  ((coords_at h).2.add (lead_const x d.s)).div
    ((coords_at h).1.sub (lead_const x d.r)) (sub_ne_zero.mpr k)

/-! ### The basis -/

def P : (Fin 5 → K) →ₗ[K] F W where
  toFun a := ι (a 0) + a 1 • X W + a 2 • Y W + a 3 • (X W * X W) + a 4 • d.L
  map_add' a b := by simp only [Pi.add_apply, map_add,add_smul]; abel
  map_smul' a b := by simp [Algebra.smul_def, mul_assoc, mul_add]

lemma p_top (a : Fin 5 → K) : Lead 0 4 (d.P a) (a 3) := by
  simpa [P] using
    (((((lead_const _ (a 0)).raise 4 (by decide)).add
      (((x_top W).smul (a 1)).raise 4 (by decide))).add
      (((y_top W).smul (a 2)).raise 4 (by decide))).add
      (((x_top W).mul (x_top W)).smul (a 3))).add
      ((d.l_top.smul (a 4)).raise 4 (by decide))

lemma poly_at (a : Fin 5 → K) {x : Pt W} {r s} (h : XY x r s) : Lead x 0
    (ι (a 0) + a 1 • X W + a 2 • Y W + a 3 • (X W * X W))
    (a 0 + a 1*r + a 2*s + a 3*(r*r)) :=
  let ⟨u,v⟩ := coords_at h
  (((lead_const _ _).add (u.smul _)).add (v.smul _)).add ((u.mul u).smul _)

lemma p_at (a : Fin 5 → K) {x : Pt W} {r s} (h : XY x r s) (k : r ≠ d.r) :
    Lead x 0 (d.P a)
    (a 0 + a 1*r + a 2*s + a 3*(r*r) + a 4*((s+d.s)/(r-d.r))) :=
  (poly_at _ h).add ((d.l_at h k).smul _)

lemma p_q (a : Fin 5 → K) : Lead d.q 1 (d.P a) (a 4) := by
  simpa [P] using ((poly_at a d.xy).raise 1 (by decide)).add (d.l_q.smul (a 4))

lemma p_else (a : Fin 5 → K) {x : Pt W} (h : x ≠ 0) (k : x ≠ d.q) :
    ∃ b, Lead x 0 (d.P a) b := by
  obtain ⟨_,l⟩ := d.l_else h k
  exact ⟨_,(poly_at _ (aff_iff.mpr h).xy).add (l.smul _)⟩

lemma inj : Function.Injective d.P := by
  rw [injective_iff_map_eq_zero]
  intro a h
  have e3 := (d.p_top a).unique (by rw [h]; exact lead_zero)
  have e4 := (d.p_q a).unique (by rw [h]; exact lead_zero)
  simp [P,e3,e4] at h
  have l := ((lead_const _ (a 0)).raise 2 (by decide)).add ((x_top W).smul (a 1))
  have e2 : a 2 = 0 := by
    have k := (l.raise 3 (by decide)).add ((y_top W).smul (a 2))
    rw [h] at k
    simpa using k.unique lead_zero
  rw [e2, zero_smul,add_zero] at h
  rw [h] at l
  have e1 : a 1 = 0 := by simpa using l.unique lead_zero
  simp [e1] at h
  funext i; fin_cases i <;> assumption

open Sch Cartier

def D : (sm W).space.Cartier := 4 • point (0 : Pt W) + point d.q

lemma dc0 : d.D.coeff (0 : Pt W) = 4 := by simp [D,coeff_point_of_ne (X := (sm W).space) (Ne.symm d.ne)]

lemma dcq : d.D.coeff d.q = 1 := by simp [D,coeff_point_of_ne (X := (sm W).space) d.ne]

lemma dce {x : Pt W} (h : x ≠ 0) (k : x ≠ d.q) : d.D.coeff x = 0 := by
  simp [D,coeff_point_of_ne (X := (sm W).space) h, coeff_point_of_ne (X := (sm W).space) k]

lemma p_mem [IsAlgClosed K] (a : Fin 5 → K) : d.P a ∈ d.D.sections := by
  apply mem_sections.mpr
  intro x
  by_cases h : x = 0
  · rw [h,d.dc0]; exact ⟨_,d.p_top a⟩
  by_cases k : x = d.q
  · rw [k,d.dcq]; exact ⟨_,d.p_q a⟩
  rw [d.dce h k]
  exact d.p_else a h k

variable [W.IsElliptic]

lemma isAV : (sm W).IsAV := .of_iso (upgrade W)
attribute [local instance] isAV

lemma curve : (sm W).space.IsCurve :=
  ⟨⟨(sm W).space.model, inferInstance, inferInstance, inferInstance⟩⟩

attribute [local instance] curve

variable [IsAlgClosed K]

lemma finrank : Module.finrank K d.D.sections = 5 := by
  have g : (sm W).space.genus = 1 :=
    @AV.genus_eq_one _ _ ⟨sm W, isAV⟩ curve
  have e : d.D.line.degree = 5 := by
    rw [LineBundle.degree_eq_rational,degree_line]
    simp [D]
  have h := LineBundle.finrank_large (L := d.D.line) (by omega)
  rw [← d.D.sectionsLine.finrank_eq]
  omega

lemma expand {f : F W} (h : f ∈ d.D.sections) : ∃ a, d.P a = f := by
  let m := d.P.codRestrict _ d.p_mem
  have inj' : Function.Injective m :=
    fun _ _ e => d.inj (congrArg Subtype.val e)
  let : Module.Finite K d.D.sections := finite_ac _
  have sur := (m.injective_iff_surjective_of_finrank_eq_finrank (by simp [d.finrank])).mp inj'
  obtain ⟨a,ha⟩ := sur ⟨f,h⟩
  exact ⟨a,congrArg Subtype.val ha⟩

end Fix

/-! ### Coordinates of the contact function on distinct tuples -/

structure Tuple (d : Fix W) where
  U : ZMod 5 → Pt W
  inj : Function.Injective U
  r : ZMod 5 → K
  s : ZMod 5 → K
  xy : ∀ l, XY (U l) (r l) (s l)
  good : ∀ l, r l ≠ d.r

namespace Tuple
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Contact.Flag

variable {d : Fix W} (T : Tuple d)

lemma nonzero (l : ZMod 5) : T.U l ≠ 0 := (T.xy l).aff.ne

lemma ne (l : ZMod 5) : T.U l ≠ d.q :=
  fun e => T.good l ((T.xy l).x_eq.symm.trans (e.symm ▸ d.xy.x_eq))

variable {T} {g : F W} {α : K}

lemma lead (h : Normalized T.U d.q d.q α g) {x : Pt W} {n : ℤ}
    (e : ((∏ l, part (T.U l) x) / part d.q x) * tau x ^ n = 1) :
    ∃ a, Lead x n g a ∧ a ≠ 0 ∧ (x = 0 → a = 1) ∧ (x = d.q → a = α) := by
  obtain ⟨u,r,top,q⟩ := h.test (v x) (i x) (gen x) (j x) x (resid x)
  exact ⟨j x u,⟨u, by rw [r,mul_assoc,e,mul_one],rfl⟩,
    (u.isUnit.map _).ne_zero,top, by simpa using q⟩

lemma part_zero {z : Pt W} (h : z ≠ 0) : part z (0 : Pt W) = 1 / tau 0 := by
  rw [part,GS.extend_self,zero_sub, spot_off (neg_ne_zero.mpr h),
    spot_zero,factorAt,factorAt, tau, translate_zero]

lemma top (h : Normalized T.U d.q d.q α g) : Lead 0 4 g 1 := by
  obtain ⟨_,l,-,e,-⟩ := lead h (x := 0) (n := 4) (by
    simp_rw [part_zero (T.nonzero _), part_zero d.ne]
    rw [Finset.prod_const,Finset.card_univ,ZMod.card,zpow_ofNat]
    field_simp [tau_ne])
  rwa [e rfl] at l

lemma part_diag {x : Pt W} (h : x ≠ 0) : part x x = tau x := by
  rw [part,GS.extend_self,sub_self, spot_zero,spot_off h,factorAt,factorAt,div_one]
  rfl

lemma part_away {x z : Pt W} (h : x ≠ 0) (k : x ≠ z) : part z x = 1 := by
  rw [part,GS.extend_self,spot_off (sub_ne_zero.mpr k),spot_off h]
  exact div_one _

lemma prod_away {x : Pt W} (h : x ≠ 0) (k : ∀ l, x ≠ T.U l) :
    ∏ l, part (T.U l) x = 1 :=
  Finset.prod_eq_one fun l _ => part_away h (k l)

lemma mark (h : Normalized T.U d.q d.q α g) : Lead d.q 1 g α ∧ α ≠ 0 := by
  obtain ⟨_,l,n,-,e⟩ := lead h (x := d.q) (n := 1) (by
    rw [prod_away d.ne (fun l => Ne.symm (T.ne l)),part_diag d.ne,zpow_one,
      div_mul_cancel₀ _ (tau_ne _)])
  rw [← e rfl]
  exact ⟨l,n⟩

lemma hit (h : Normalized T.U d.q d.q α g) (l : ZMod 5) :
    ∃ a, Lead (T.U l) (-1) g a ∧ a ≠ 0 := by
  obtain ⟨a,r,n,-⟩ := lead h (x := T.U l) (n := -1) (by
    rw [Finset.prod_eq_single l, part_diag (T.nonzero _),
      part_away (T.nonzero _) (T.ne _), div_one,zpow_neg,zpow_one,mul_inv_cancel₀ (tau_ne _)]
    · exact fun _ _ k => part_away (T.nonzero _) (fun e => k (T.inj e.symm))
    · simp)
  exact ⟨a,r,n⟩

lemma miss (h : Normalized T.U d.q d.q α g) {x : Pt W} (u : x ≠ 0) (v : x ≠ d.q)
    (k : ∀ l, x ≠ T.U l) : ∃ a, Lead x 0 g a ∧ a ≠ 0 := by
  obtain ⟨a,r,n,-⟩ := lead h (x := x) (n := 0) (by
    rw [prod_away u k,part_away u v, div_one,zpow_zero,mul_one])
  exact ⟨a,r,n⟩

def Fits (T : Tuple d) (a : Fin 5 → K) : Prop :=
  a 3 = 1 ∧ ∀ l,
    a 0 + a 1*T.r l + a 2*T.s l + a 3*(T.r l*T.r l) +
      a 4*((T.s l + d.s)/(T.r l - d.r)) = 0

lemma fits_of_eq (h : Normalized T.U d.q d.q α g) {a} (e : d.P a = g) : T.Fits a := by
  subst g
  refine ⟨(d.p_top a).unique (top h), fun l => ?_⟩
  obtain ⟨_,r,-⟩ := hit h l
  exact (d.p_at a (T.xy l) (T.good l)).unique (r.raise 0 (by decide))

attribute [local instance] Fix.isAV Fix.curve
variable [IsAlgClosed K] [W.IsElliptic]

lemma eq_of_fits (h : Normalized T.U d.q d.q α g) {a} (f : T.Fits a) : d.P a = g := by
  have l : Lead 0 0 (d.P a / g) 1 := by
    simpa [f.1] using (d.p_top a).div (top h) one_ne_zero
  have m : d.P a / g ∈ (0 : (sm W).space.Cartier).sections := by
    apply mem_sections.mpr
    intro x
    rw [Sch.Cartier.coeff_zero]
    by_cases u : x = 0
    · rw [u]; exact ⟨_,l⟩
    by_cases v : x = d.q
    · rw [v]; exact ⟨_, (d.p_q a).div (mark h).1 (mark h).2⟩
    by_cases k : ∀ l, x ≠ T.U l
    · obtain ⟨_,p⟩ := d.p_else a u v
      obtain ⟨_,r,n⟩ := miss h u v k
      exact ⟨_,p.div r n⟩
    push Not at k
    obtain ⟨l,rfl⟩ := k
    obtain ⟨_,r,n⟩ := hit h l
    have p := d.p_at a (T.xy l) (T.good l)
    rw [f.2 l] at p
    obtain ⟨_,p⟩ := p.lower
    exact ⟨_,p.div r n⟩
  obtain ⟨c,e⟩ := Sch.regular_constant_curve (d.P a / g)
    (fun p => by simpa using m p 1 rfl)
  rw [← e] at l
  obtain rfl := (lead_const _ c).unique l
  exact (div_eq_one_iff_eq h.ne).mp (e.symm.trans (map_one _))

theorem interpolate (h : Ratio T.U d.q d.q α) :
    ∃ a, T.Fits a ∧ (∀ b, T.Fits b → b = a) ∧ a 4 = α := by
  obtain ⟨g,h⟩ := h
  have m : g ∈ d.D.sections := by
    apply mem_sections.mpr
    intro x
    by_cases u : x = 0
    · rw [u,d.dc0]; exact ⟨_,top h⟩
    by_cases v : x = d.q
    · rw [v,d.dcq]; exact ⟨_,(mark h).1⟩
    rw [d.dce u v]
    by_cases k : ∀ l, x ≠ T.U l
    · obtain ⟨_,r,-⟩ := miss h u v k
      exact ⟨_,r⟩
    push Not at k
    obtain ⟨l,rfl⟩ := k
    obtain ⟨_,r,-⟩ := hit h l
    exact ⟨_,r.raise 0 (by decide)⟩
  obtain ⟨a,rfl⟩ := d.expand m
  exact ⟨a,fits_of_eq h rfl, fun b f => d.inj (eq_of_fits h f), (d.p_q a).unique (mark h).1⟩

end Tuple
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Contact.Telescope
