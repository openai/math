module
public import OAI.NumberTheory.BSD.RADCOM.C06.Orientation.Theory
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Rank
import OAI.NumberTheory.BSD.RADCOM.Pencil.Linearity
import OAI.NumberTheory.BSD.RADCOM.Pencil.ProdMap
import OAI.NumberTheory.BSD.RADCOM.Pencil.Positive.Product
import OAI.NumberTheory.BSD.RADCOM.C06.Euler.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product
import OAI.NumberTheory.BSD.RADCOM.HMat.Cross
import Mathlib.Tactic.Module

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Ori.Syn

open Sheet Pen Filter
open scoped Topology

/-! ## Excess rank in one variable -/

/-- Excess over linear function. Midpoint convex and zero on positive axis
implies antitone, thus nonnegative. -/
structure Slack (δ : ℚ → ℝ) : Prop where
  mid (x : ℚ) {d : ℚ} : 0 < d → 2 * δ (x+d) ≤ δ x + δ (x+d+d)
  tail {x : ℚ} : 0 < x → δ x = 0

namespace Slack
variable {δ : ℚ → ℝ} (h : Slack δ)
include h

lemma slope (x : ℚ) {d : ℚ} (hd : 0 < d) (n : ℕ) :
    δ (x+d) - δ x ≤ δ (x+n*d+d) - δ (x+n*d) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
    linarith [h.mid (x+n*d) hd]

lemma anti : Antitone δ := by
  rintro x y hxy
  obtain rfl | hxy := hxy.eq_or_lt
  · exact le_rfl
  obtain ⟨n, hn⟩ := exists_nat_gt (-x / (y-x))
  have hn' : 0 < x + n*(y-x) := by
    rw [div_lt_iff₀ (sub_pos.mpr hxy)] at hn
    linarith
  have := h.slope x (sub_pos.mpr hxy) n
  rw [h.tail (add_pos hn' (sub_pos.mpr hxy)), h.tail hn', add_sub_cancel] at this
  linarith

lemma nonneg (x) : 0 ≤ δ x :=
  (h.tail (show 0 < max x 1 by positivity)).symm.le.trans (h.anti (le_max_left _ _))

lemma zero {x y : ℚ} (hxy : 0 < x+y)
    (hz : ∀ z : ℚ, z+y < 0 → δ z = - ((z:ℝ)+y)) :
    δ x = 0 := by
  by_contra hne
  obtain ⟨ε, he, he'⟩ := exists_rat_btwn ((h.nonneg x).lt_of_ne (Ne.symm hne))
  have heq : 0 < ε := by exact_mod_cast he
  have := h.anti (show -y-ε ≤ x by linarith)
  rw [hz (-y-ε) (by linarith)] at this
  push_cast at this
  linarith

end Slack

/-! ## Width calculations -/

open HMat (diagId)
open QMat (unitRow)

lemma bound {x y : ℚ} (h : x+y < 0) (i j : ℕ) :
    ∃ r : ℚ, 0 ≤ r ∧
      x • diagId {i} + y • diagId {j} ≤ r • (unitRow j - unitRow i).sq := by
  rw [← QMat.sq_unitRow, ← QMat.sq_unitRow]
  have hx :
      (x+y) • (x • (unitRow i).sq + y • (unitRow j).sq) =
      (x*y) • (unitRow j - unitRow i).sq + (y • unitRow j + x • unitRow i).sq := by
    rw [QMat.sq_sub, QMat.sq_add, QMat.rat_smul_cross, QMat.cross_rat_smul,
      QMat.sq_rat_smul, QMat.sq_rat_smul]
    module
  have hz := congrArg ((x+y)⁻¹ • ·) hx
  rw [inv_smul_smul₀ h.ne, smul_add, smul_smul] at hz
  refine ⟨max 0 ((x+y)⁻¹ * (x*y)), le_max_left .., ?_⟩
  rw [hz]
  refine (add_le_of_nonpos_right ?_).trans (smul_le_smul_of_nonneg_right
    (le_max_right ..) (QMat.sq_nonneg _))
  exact smul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr h.le) (QMat.sq_nonneg _)

lemma width_spike {i j : ℕ} {s : Finset ℕ} (hi : i ∈ s) (hj : j ∈ s)
    (hc : color i = color j) : (unitRow j - unitRow i).sq.Width s := by
  have a : (unitRow i).Ray (color j) := hc ▸ .unitRow _
  exact ((show (unitRow j).Ray _ from .unitRow _).sub a).width
    ((QMat.cols_unitRow hj).sub (QMat.cols_unitRow hi))

variable {x y : ℚ}

private def d (e : Face) (x y : ℚ) := x • diagId {e.a} + y • diagId {e.b}

lemma d_width (e : Face) (x y : ℚ) : (d e x y).Width e.supp :=
  .add (((HMat.Width.diagId _).mono (by simp)).rat_smul _)
    (((HMat.Width.diagId _).mono (by simp)).rat_smul _)

lemma d_pd (e : Face) (hx : 0 < x) (hy : 0 < y) : (d e x y).PD e.supp := by
  simpa [Face.supp, d] using ((HMat.PD.diagId {e.a}).rat_smul hx).add_union
    ((HMat.PD.diagId {e.b}).rat_smul hy)

lemma d_step_a (e : Face) (x y q : ℚ) :
    d e x y + q • diagId {e.a} = d e (x+q) y := by
  rw [d, d, add_smul, add_right_comm]

lemma d_step_b (e : Face) (x y q : ℚ) :
    d e x y + q • diagId {e.b} = d e x (y+q) := by
  rw [d, d, add_smul, add_assoc]

/-- Grid extending PD domain to include positive-sum diagonals. -/
def beyond (e : Face) : Set (HMat ℕ) :=
  pdDom e.supp ∪ {W | ∃ x y : ℚ, 0 < x+y ∧ W = d e x y}

lemma grid (e : Face) : Grid e.supp (beyond e) where
  width := by
    rintro W (hw | ⟨x,y,_,rfl⟩)
    · exact (mem_pdDom.mp hw).width
    · exact d_width ..
  lower := by
    rintro W (hw | ⟨x,y,h,rfl⟩)
    · obtain ⟨q,hq,h⟩ := (mem_pdDom.mp hw).lower
      exact ⟨q,hq,Or.inl h.mem⟩
    · let q := (x+y)/3
      refine ⟨q,by unfold q; positivity,Or.inr ⟨x-q,y-q,by unfold q; linarith, ?_⟩⟩
      have hs : e.supp = {e.a} ∪ {e.b} := by simp [Face.supp]
      rw [d,d,hs,HMat.diagId_union (by simp [e.ne]), smul_add, sub_smul, sub_smul]
      abel
  step := by
    rintro W i (hw | ⟨x,y,h,rfl⟩) hi q hq
    · exact Or.inl ((mem_pdDom.mp hw).step hi hq)
    · rcases (e.mem_supp i).mp hi with rfl|rfl
      · exact Or.inr ⟨x+q,y,by linarith,d_step_a ..⟩
      · exact Or.inr ⟨x,y+q,by linarith,d_step_b ..⟩

/-! ## Rank lower bound -/

variable {T : Tower} {C : Sheet} [C.Linear KB] [C.Length]
  {F G : Pen T C} {e f : Face}

lemma fill_dom_of (h : Single e F) {W : HMat ℕ} (hw : W.Width e.supp) :
    W ∈ F.fill.dom := by
  rw [fill_dom, h.supp]
  exact hw

variable [T.Laws] [Pen.Laws] [C.Reg]

lemma rank_pd (h : Single e F) (hx : 0 < x) (hy : 0 < y) :
    (F.fill.obj (d e x y)).rk = (x:ℝ)+y := by
  rw [h.lex.rawLex.fill_eqOn.obj (h.mem (d_pd e hx hy))]
  simpa only [d,Face.diag,Rat.cast_smul_eq_qsmul] using h.diag hx hy

lemma rank_mid (h : Single e F) (x y : ℚ) {i : ℕ} (hi : i ∈ e.supp) {q : ℚ} (hq : 0 ≤ q) :
    let v := q • diagId {i}
    2 * (F.fill.obj (d e x y + v)).rk ≤
      (F.fill.obj (d e x y)).rk + (F.fill.obj (d e x y + v + v)).rk :=
  h.lex.rawLex.fill_lex.rank_convex (ℓ := Length.loc C) (fun _ _ => trivial)
    (fill_dom_of h (d_width ..))
    (((HMat.on_diagId _).mono (by simpa [h.supp] using hi)).rat_smul q)
    ((HMat.Step.axis i).rat_smul hq)

def slackFn (e : Face) (F : Pen T C) (x y : ℚ) : ℝ :=
  (F.fill.obj (d e x y)).rk - ((x:ℝ)+y)

lemma slack_a (h : Single e F) (hy : 0 < y) :
    Slack (fun x => slackFn e F x y) where
  mid x {q} hq := by
    have := rank_mid h x y e.a_mem hq.le
    simp only [d_step_a] at this
    simp only [slackFn,Rat.cast_add]
    linarith
  tail hx := sub_eq_zero.mpr (rank_pd h hx hy)

lemma slack_b (h : Single e F) (hx : 0 < x) : Slack (slackFn e F x) where
  mid y {q} hq := by
    have := rank_mid h x y e.b_mem hq.le
    simp only [d_step_b] at this
    simp only [slackFn,Rat.cast_add]
    linarith
  tail hy := sub_eq_zero.mpr (rank_pd h hx hy)

lemma rank_pos (h : Single e F) (hxy : 0 < x+y) :
    0 < (F.fill.obj (d e x y)).rk := by
  have hs : 0 ≤ slackFn e F x y := by
    by_cases hx : 0 < x
    · exact (slack_b h hx).nonneg y
    · exact (slack_a h (by linarith)).nonneg x
  exact lt_of_lt_of_le (by exact_mod_cast hxy) (sub_nonneg.mp hs)

/-! ## Product upper bound by Euler on PSD -/

omit [C.Reg] in
lemma boundPD {K H : Pen T C} {s}
    (hk : K.Lex) (sk : K.supp = s) (hh : H.PD s) {a} (iso : K.Iso H a)
    {X V : HMat ℕ} (hv : V ∈ K.dom)
    (hw : X.Width s) (hx : 0 ≤ X) (hle : V ≤ X) :
    (K.obj V).rk ≤ H.ep Ob.rk X := by
  let g (q : ℚ) := X + q • diagId s
  have lim : Tendsto g (𝓝[>] 0) (𝓝 X) := by
    have cg : Continuous g := by
      unfold g
      simp only [← Rat.cast_smul_eq_qsmul ℝ]
      fun_prop
    simpa [ContinuousWithinAt,g] using (cg.continuousAt (x:=0)).continuousWithinAt (s:=Set.Ioi 0)
  refine ge_of_tendsto ((H.ep Ob.rk).continuous.continuousAt.tendsto.comp lim)
    (mem_of_superset self_mem_nhdsWithin ?_)
  intro q hq
  have hd := (HMat.PD.diagId s).rat_smul hq
  have pd : (g q).PD s := by unfold g; rw [add_comm]; exact hd.add_nonneg hw hx
  have le : V ≤ g q := hle.trans (le_add_of_nonneg_right hd.nonneg)
  have hkq := hk.upper hv (sk.symm ▸ pd.width) le
  have hn := hh.mem pd
  have hmem : g q ∈ K.dom ∩ H.dom := And.intro hkq hn
  have eq := (iso.isIso hmem).rk_eq
  rw [(iso.on hmem).src,(iso.on hmem).tgt] at eq
  change (K.obj V).rk ≤ H.ep _ (g q)
  rw [hh.ex.ep_rank hn, ← eq]
  exact hk.toSeparated.rank_mono (ℓ := Length.loc C) (fun _ _ => trivial) hv hkq le

lemma fill_iso (h : Single e F) : F.fill.Iso F F.fill.id :=
  h.lex.rawLex.fill_eqOn.isoOn.mono Set.inter_subset_right

section
variable [C.Tensor] [C.Compatible KB] [C.Biexact] [C.Rectangle] [C.ProductLength]

lemma upper (h : Single e F) (k : Single f G) (dj : Disjoint e.supp f.supp)
    {u v X : HMat ℕ} (hu : u ∈ F.fill.dom) (hv : v ∈ G.fill.dom)
    (hw : X.Width (e.supp ∪ f.supp)) (hx : 0 ≤ X) (hle : u+v ≤ X) :
    (F.fill.obj u).rk * (G.fill.obj v).rk ≤ (F.prod G).ep Ob.rk X := by
  have rd := h.ready k.toPD dj
  have r : F.fill.Ready G.fill := .of_biexact rd.disjoint
    h.lex.rawLex.fill_lex k.lex.rawLex.fill_lex
    (h.lex.rawLex.fill_linear h.linear h.nonempty)
    (k.lex.rawLex.fill_linear k.linear k.nonempty)
  have iso := (Iso.prodMap (fill_iso h) (fill_iso k) r rd rfl rfl).1
  rw [← Ob.rk_mul, ← r.product.obj hu hv]
  exact boundPD r.lex (by simp [h.supp,k.supp]) (h.prod k.toPD dj) iso
    (r.product.mem hu hv) hw hx hle

lemma rank_formula (h : Single e F) (k : Single f G)
    (sh : e.shape = f.shape) (dj : Disjoint e.supp f.supp)
    (spike : ∀ r u : ℝ, (F.prod G).ep Ob.rk
      (r • (unitRow f.a - unitRow e.a).sq +
       u • (unitRow f.b - unitRow e.b).sq) = 0)
    (hxy : 0 < x+y) :
    (F.fill.obj (d e x y)).rk = (x:ℝ) + y := by
  have hz (a b : ℚ) (hab : a+b < 0) : (F.fill.obj (d e a b)).rk = 0 := by
    obtain ⟨s,t,hs,ht,hst⟩ : ∃ s t, a+s < 0 ∧ b+t < 0 ∧ 0 < s+t :=
      ⟨-a+(a+b)/3, -b+(a+b)/3, by linarith, by linarith, by linarith⟩
    obtain ⟨r,hr,hle⟩ := bound hs e.a f.a
    obtain ⟨u,hu,hle'⟩ := bound ht e.b f.b
    have le := upper h k dj
      (fill_dom_of h (d_width e a b)) (fill_dom_of k (d_width f s t))
      (((width_spike (by simp) (by simp) (congrArg Shape.src sh)).rat_smul r).add
        ((width_spike (by simp) (by simp) (congrArg Shape.tgt sh)).rat_smul u))
      (add_nonneg (smul_nonneg hr (QMat.sq_nonneg _)) (smul_nonneg hu (QMat.sq_nonneg _)))
      (by rw [d,d,add_add_add_comm]; exact add_le_add hle hle')
    rw [← Rat.cast_smul_eq_qsmul ℝ, ← Rat.cast_smul_eq_qsmul ℝ u, spike] at le
    exact le_antisymm (nonpos_of_mul_nonpos_left le (rank_pos k hst)) (Ob.rk_nonneg _)
  apply sub_eq_zero.mp
  by_cases hy : 0 < y
  · exact (slack_a h hy).zero hxy fun z hz' => by rw [slackFn, hz _ _ hz', zero_sub]
  · exact (slack_b h (by linarith : 0 < x)).zero
      (show 0 < y+x by linarith)
      fun z hz' => by rw [slackFn, hz _ _ (by linarith), zero_sub, add_comm]

end

/-! ## Extension -/

variable [C.Ranked]

lemma raw (h : Single e F)
    (form : ∀ {a b : ℚ}, 0 < a+b → (F.fill.obj (d e a b)).rk = (a:ℝ)+b) :
    (F.fill.over (beyond e)).RawEx := by
  have hs : beyond e ⊆ F.fill.dom := fun _ hw => fill_dom_of h ((grid e).width hw)
  have hf := h.lex.rawLex.fill_lex
  have gr : Grid F.supp (beyond e) := h.supp.symm ▸ grid e
  refine { gr, hf.toAct.over hs with exists_ex := ?_ }
  intro i hi
  change i ∈ F.supp at hi
  have hd := (HMat.Step.axis i).rat_smul (show (0:ℚ) ≤ 1 from zero_le_one)
  have hon := ((HMat.on_diagId _).mono (Finset.singleton_subset_iff.mpr hi)).rat_smul 1
  obtain ⟨s,t,hp⟩ := T.exists_pencil hd
  refine ⟨1,s,t,one_pos,hp,?_⟩
  intro W hw
  change F.fill.ExAt _ _ _ _
  have hfmem := hs hw
  rcases hw with hw | ⟨a,b,hab,rfl⟩
  · have h₁ := h.mem (mem_pdDom.mp hw)
    have h₂ := h.add_step h₁ hon hd
    exact (h.lex.rawLex.fill_eqOn.exAt h₁ h₂ (h.add_step h₂ hon hd) hp).mpr
      (h.ex.exAt h₁ hon hd hp)
  · refine (hf.lexAt hfmem hon hd hp).ex_of_rank (ℓ := Length.loc C) trivial trivial ?_
    simp only [Length.loc_obj]
    rw [form hab]
    rw [h.supp] at hi
    rcases (e.mem_supp i).mp hi with rfl|rfl
    · rw [d_step_a, d_step_a, form (by linarith), form (by linarith)]
      push_cast
      linarith
    · rw [d_step_b, d_step_b, form (by linarith), form (by linarith)]
      push_cast
      linarith

variable [C.Tensor] [C.Compatible KB] [C.Biexact] [C.Rectangle] [C.ProductLength]

/-- Extend a single pen to positive-sum diagonals by spike vanishing. -/
public theorem extend_diag (h : Single e F) (k : Single f G)
    (sh : e.shape = f.shape) (dj : Disjoint e.supp f.supp)
    (spike : ∀ r u : ℝ, (F.prod G).ep Ob.rk
      (r • (unitRow f.a - unitRow e.a).sq +
       u • (unitRow f.b - unitRow e.b).sq) = 0) :
    ∃ H : Pen T C, H.Fine ∧ H.supp = e.supp ∧ F.dom ⊆ H.dom ∧ H.EqOn F F.dom ∧
      ∀ a b : ℚ, 0 < a+b → e.diag a b ∈ H.dom := by
  let R := F.fill.over (beyond e)
  have hr : R.RawEx := raw h (rank_formula h k sh dj spike)
  have lin : R.Linear :=
    (h.lex.rawLex.fill_linear h.linear h.nonempty).over
      fun _ hw => fill_dom_of h ((grid e).width hw)
  have sub : F.dom ⊆ R.dom := fun _ hw => Or.inl (h.pd hw)
  have step : R.dom ⊆ R.up.dom := fun _ hw => ⟨hr.width hw,_,hw,le_rfl⟩
  have eq : R.EqOn F F.dom :=
    ⟨h.lex.rawLex.fill_eqOn.obj, h.lex.rawLex.fill_eqOn.map⟩
  refine ⟨R.up, ⟨hr.up_ex, hr.rawLex.up_linear lin, h.nonempty.mono (sub.trans step)⟩,
    h.supp, sub.trans step, (hr.rawLex.up_eqOn.mono sub).trans eq, ?_⟩
  intro a b hab
  exact step (Or.inr ⟨a,b,hab,by simp only [Face.diag,d,Rat.cast_smul_eq_qsmul]⟩)

end OAI.NumberTheory.BSD.RADCOM.Ori.Syn
