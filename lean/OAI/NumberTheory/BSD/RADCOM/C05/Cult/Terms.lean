module
public import OAI.NumberTheory.BSD.RADCOM.C05.Cult.Farm
import OAI.NumberTheory.BSD.RADCOM.C05.Probe.Support
import OAI.NumberTheory.BSD.RADCOM.C05.Post.Grade
import OAI.NumberTheory.BSD.RADCOM.C05.Post.BorderBasic
import OAI.NumberTheory.BSD.RADCOM.HMat.Tactic

/-!
# Terms under shifts

First variation, grade fractions, static properties for the orchard shift.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Post.Cult

open Energy OAI.NumberTheory.HeckeWeil.AR

variable {T : Tower} {C : Sheet} {W : World T C} {v : Dims kindBlocks} {G : Grove C v}
variable [C.Tensor] [C.Length]

theorem total (c : Carrier C) (B : Border) (W : World T C) (s) :
    ∑ a, B.mass s ((c.lane a).full W) = B.mass s (c.full W) := by
  simp only [Border.mass, Lane.full_apply, Carrier.full_apply, Sheet.Ob.len_full]
  rw [← Finset.mul_sum, c.rk_sum]

theorem pieceMass (c : Carrier C) (B : Border) (W : World T C) (s a) :
    B.mass s (c.piece W {a}) = B.mass s ((c.lane a).full W) := by
  rw [Border.mass, Border.mass, Lane.full_apply, Carrier.len_piece_singleton,
    Sheet.Ob.len_full]

namespace Farm

variable (F : Farm W G) {X : Form v}
include F

theorem sumWeight : ∑ a, (G.orchard W).w a = 1 :=
  (total G.carrier _ _ _).trans F.ok.one

variable [C.Linear KB] [W.Good]

public theorem setup : (G.orchard W).Setup where
  fresh_bot i := Term.bot (F.carrier i)
  fresh_top i := Term.full (F.carrier i)
  fresh_inf hu hv := Term.inf hu hv
  fresh_sup hu hv := Term.sup hu hv
  fresh_mono le hu := Term.mono hu (F.above le)
  fresh_piece i := Term.piece (F.carrier i)
  piece_empty := Subtype.ext (G.carrier.piece_empty W)
  piece_univ := Subtype.ext (G.carrier.piece_univ W)
  piece_inter S R := Subtype.ext (G.carrier.piece_inter W S R)
  piece_union S R := Subtype.ext (G.carrier.piece_union W S R)
  weight_sum := F.sumWeight
  kappa _ := rfl

variable [T.Laws] [C.Ranked] [C.Ab]
  [C.Rectangle] [C.ProductLength] [C.Biexact] [C.Compatible KB]
variable [HMat.RegionTheory]
variable [Appending]

theorem ranks (hx : X ∈ F.shift.dom) :
    (G.orchard W).Ranks (F.shift.r X) (F.shift.w X) where
  r_bot i := mul_eq_zero_of_right _ Sheet.Cut.len_bot
  r_mono i _ _ h := mul_le_mul_of_nonneg_left (len_mono (h _ _ _))
    (F.weather_valid i hx.1).pos.le
  r_val i U V := by
    simp only [r_eq, Border.mass, ← mul_add]
    exact congrArg (_ * ·) (len_val _ _)
  r_stable le hu := F.mass_stable hx.1 le hu
  w_pos := F.w_pos hx
  r_piece i a := (pieceMass G.carrier _ _ _ a).trans (F.w_eq i hx.1 a).symm

end Farm

/-! ## Grade fractions -/

namespace Farm

variable (F : Farm W G)

theorem grade_eq [LinearOrder G.carrier.idx] (X : Form v) (i : G.Tree W)
    (U : G.Terms W) (a) :
    (G.orchard W).grade (F.shift.r X i) U a =
      (weather i X).border.mass i.axes (G.carrier.grade W U.val a) := by
  simp only [Orchard.grade, r_eq, Border.mass, Carrier.len_grade, ← mul_sub]
  rfl

theorem sum_grade [LinearOrder G.carrier.idx] (X : Form v) (i : G.Tree W) (U : G.Terms W) :
    ∑ a, (G.orchard W).grade (F.shift.r X i) U a = F.shift.r X i U := by
  simp_rw [grade_eq]
  rw [r_eq]
  simp only [Border.mass]
  rw [← Finset.mul_sum, Carrier.sum_len_grade _ _ (U.property ..)]

variable [C.Linear KB] [W.Good]
variable [T.Laws] [C.Ranked] [C.Ab]
  [C.Rectangle] [C.ProductLength] [C.Biexact] [C.Compatible KB]
variable [Variation]

theorem fraction_aux {l : Lane C} {s u} (hu : Term W s l.single u)
    {b c : Border} (hb : W.Valid s b.A) (hc : W.Valid s c.A)
    (hb' : 0 < b.μ) (hc' : 0 < c.μ) (le : c.A ≤ b.A) :
    c.mass s u * b.mass s (l.full W) ≤ b.mass s u * c.mass s (l.full W) := by
  simp only [Border.mass, Lane.full_apply, Sheet.Ob.len_full]
  rw [mul_mul_mul_comm, mul_mul_mul_comm b.μ, mul_comm b.μ c.μ]
  exact mul_le_mul_of_nonneg_left (hu.fraction hc hb le) (mul_pos hc' hb').le

variable [HMat.RegionTheory]
variable [Appending]

theorem fraction [LinearOrder G.carrier.idx] {X Y} (hx : X ∈ F.shift.dom)
    (hy : Y ∈ F.shift.dom) (le : X ≤ Y)
    {i : G.Tree W} {U : G.Terms W} (hu : Term W i.axes G.carrier U.val) :
    F.shift.r Y i U ≤ ∑ a, (G.orchard W).grade (F.shift.r X i) U a *
      (F.shift.w Y a / F.shift.w X a) := by
  rw [← F.sum_grade]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [grade_eq, grade_eq, ← mul_div_assoc, le_div_iff₀ (F.w_pos hx a),
    F.w_eq i hx.1, F.w_eq i hy.1]
  have hb := F.weather_valid i hx.1
  have hc := F.weather_valid i hy.1
  exact fraction_aux (hu.grade a) hb.border.A hc.border.A hb.pos hc.pos
    ((F.stage i).flowable.A_anti (F.push hx.1).input (G.coords.lift_mono le))

end Farm

/-! ## First variation of mass -/

open Filter Topology

section
variable [HMat.RegionTheory]
variable [C.Linear KB] [W.Good]
variable [T.Laws] [C.Ranked] [C.Ab]
  [C.Rectangle] [C.ProductLength] [C.Biexact] [C.Compatible KB]
variable [Variation]

theorem expansion_aux {c : Carrier C} {s u} (hu : Term W s c u)
    {p} {B : Border} (hb : B.Valid W.k s p) (hf : B.Flowable p)
    {D} (hd : Push W.k p D)
    {α : Type*} {l : Filter α} {t : α → ℝ} {Z : α → HMat ℕ}
    (ht : Tendsto t l (𝓝[>] 0)) (hz : Tendsto Z l (𝓝 D))
    (hv : ∀ᶠ a in l, W.k.Valid p true (Z a) ∧ Push W.k p (t a • Z a)) :
    Tendsto (fun a => ((B.flow p (t a • Z a)).mass s u - B.mass s u) / t a) l
      (𝓝 (B.degree s u D)) := by
  let b (a) := B.flow p (t a • Z a)
  have hy : Tendsto (fun a => t a • Z a) l (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_iff.mp ht).1.smul hz
  have hc : Tendsto (fun a => (b a).C) l (𝓝 B.C) := by
    simpa only [hf.flow_zero, Function.comp_def, b] using
      (hf.continuousAt_C (Input.zero p)).tendsto.comp hy
  have hm : Tendsto (fun a => (b a).μ) l (𝓝 B.μ) := by
    simpa only [hf.flow_zero, Function.comp_def, b] using ((B.continuous_μ p).tendsto 0).comp hy

  let q (a) := (B.C * (Z a).mat * (b a).C.adj).herm
  have hq : Tendsto q l (𝓝 (D.push B.C)) := by
    rw [show D.push B.C = (B.C * D.mat * B.C.adj).herm by hmat]
    exact (QMat.continuous_herm.tendsto _).comp
      ((tendsto_const_nhds.qmat_mul hz.hmat_mat).qmat_mul hc.qmat_adj)
  have hqv : ∀ᶠ a in l, W.Valid s (q a) := hv.mono fun a ha =>
    ((hb.C.mul ha.1.cross).mul (hb.flow ha.2.valid).C.adj).herm
  have hlen := hu.tendsto_dec_of_tendsto hb.A (hb.C.push hd.valid)
    (HMat.push_nonneg hd.nonneg B.C) ht hq hqv
  rw [Border.degree, Border.mass, ← mul_assoc, mul_comm _ B.μ]
  apply (((hf.μ_expansion ht hz).mul_const _).add (hm.mul hlen)).congr'
  filter_upwards [hv] with a ha
  have ea : B.A - t a • q a = (b a).A := by
    have e := hf.A_res (Input.zero p) ha.2.input
    rw [hf.flow_zero] at e
    dsimp only [q, b]
    hmat [e]
  rw [ea, Border.mass]
  dsimp only [b]
  ring

variable [Appending]

public theorem Farm.terms (F : Farm W G) : F.shift.Terms where
  radius_pos := F.radius_pos
  r_zero := F.r_zero
  ranks := F.ranks
  cont_r {i U} hu := (weatherMassCont F.ok i hu).mono fun _ hx => hx.1
  fraction _ {X Y} hx hy le {i U} hu := F.fraction hx hy le hu
  expansion {i U} hu {D} hd := by
    let l := 𝓝[>] (0:ℝ) ×ˢ 𝓝[Set.Ici 0] D
    have ht : Tendsto Prod.fst l (𝓝[>] 0) := tendsto_fst
    have hs : Tendsto Prod.snd l (𝓝[Set.Ici 0] D) := tendsto_snd
    have hz : Tendsto (fun a => G.coords.lift a.2) l (𝓝 (G.coords.lift D)) :=
      (G.coords.lift.continuous.tendsto D).comp (tendsto_nhdsWithin_iff.mp hs).1
    simp only [r_eq, weather_border, map_smul]
    rw [Appending.dot_deg hu F.ok.coords (F.stage i).border hd]
    refine expansion_aux hu (F.stage i).border (F.stage i).flowable (F.push hd) ht hz ?_
    filter_upwards [(tendsto_nhdsWithin_iff.mp ht).2, (tendsto_nhdsWithin_iff.mp hs).2]
      with a (ha : 0 < a.1) (hb : 0 ≤ a.2)
    rw [← map_smul]
    exact ⟨(F.push hb).valid, F.push (smul_nonneg ha.le hb)⟩

end
end OAI.NumberTheory.BSD.RADCOM.C05.Post.Cult
