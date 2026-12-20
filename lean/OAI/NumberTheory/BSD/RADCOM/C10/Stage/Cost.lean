module

public import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Rank
public import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Pressure
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.StarLaw
import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Cost
import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Legal

/-!
# Stage pressure and cost APIs

Finite penalties are integrable and satisfy the basic inequalities.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open MeasureTheory

variable {s : Kit} {Ω : Samples} {D C : Type} {a : D → C}
  {ι : Type} [Fintype ι]

namespace Stage

variable (S : Stage s Ω a) {Z : HMat D} {t r : ℝ} {p : Pens ι S.Tpl}

theorem ll_avg_cov {E F : Type*} [PseudoEMetricSpace E] [NormedAddCommGroup F]
    [LocallyCompactSpace F] {f : HMat S.I × F → ℝ} {g : E → F}
    (hf : LocallyLipschitzOn {v | S.P.Legal v.1} f)
    (hg : LocallyLipschitz g) :
    LocallyLipschitzOn {v : HMat D × E | v.1 ∈ S.dom}
      (fun v => S.avg (fun ω => f (S.cov v.1 ω, g v.2))) := by
  have h := S.ll_avg_noise hf (n := fun ω => (S.noise ω, 0))
    (S.continuous_noise.prodMk continuous_const)
    (u := {v | S.P.Legal v.1}) ((Pins.isOpen_legal _).preimage continuous_fst)
    (fun _ hx ω => Pins.Legal.mono hx (le_add_of_nonneg_right (S.noise_nonneg ω)))
  have hker : LocallyLipschitz (fun v : HMat D × E => (S.base v.1, g v.2)) :=
    ((S.base_lipschitz.choose_spec.comp .prod_fst).locallyLipschitz).prodMk
      (hg.comp LipschitzWith.prod_snd.locallyLipschitz)
  have h' := ll_comp (s := {v : HMat D × E | v.1 ∈ S.dom}) h
    hker.locallyLipschitzOn (fun _ hx => hx)
  simpa only [Function.comp_def, Prod.mk_add_mk, add_zero, Geo.cov] using h'

variable [s.StarLaw]

theorem continuous_W (h : Z ∈ S.dom) (x : QCol D) (hp : p.Nonneg) (t : ℝ) :
    Continuous (fun ω => s.W (S.cov Z ω) (S.B * x) p t) :=
  (Kit.locallyLipschitzOn_W hp).continuousOn.comp_continuous
    ((S.continuous_cov_right Z).prodMk (continuous_const (y := (S.B * x, t)))) (S.cov_legal h)

theorem spread_W (h : Z ∈ S.dom) (x : QCol D) (hp : p.Nonneg) (t : ℝ) :
    Spread Ω S.r (S.W Z x p t) (fun ω => s.W (S.cov Z ω) (S.B * x) p t) :=
  S.spread_avg (Samples.integrable (S.continuous_W h x hp t))

theorem locallyLipschitzOn_W (hp : p.Nonneg) :
    LocallyLipschitzOn {v : HMat D × QCol D × ℝ | v.1 ∈ S.dom}
      (fun v => S.W v.1 v.2.1 p v.2.2) :=
  S.ll_avg_cov (g := fun v : QCol D × ℝ => (S.B * v.1, v.2))
    (Kit.locallyLipschitzOn_W hp)
    ((((QMat.mulL S.B).lipschitzWith.comp .prod_fst).prodMk .prod_snd).locallyLipschitz)

theorem continuousAt_W (hp : p.Nonneg) {v : HMat D × QCol D × ℝ} (h : v.1 ∈ S.dom) :
    ContinuousAt (fun w => S.W w.1 w.2.1 p w.2.2) v :=
  (S.locallyLipschitzOn_W hp).continuousOn.continuousAt
    ((S.isOpen_dom.preimage continuous_fst).mem_nhds h)

theorem W_nonneg (h : Z ∈ S.dom) (x : QCol D) (hp : p.Nonneg) (t : ℝ) :
    0 ≤ S.W Z x p t :=
  Spread.le S.r_pos .zero (S.spread_W h x hp t) fun ω =>
    Kit.W_nonneg (S.cov_legal h ω) (S.B * x) hp t

theorem W_scale (h : Z ∈ S.dom) (x : QCol D) (hp : p.Nonneg) (t : ℝ)
    {c : ℝ} (hc : 0 < c) :
    S.W Z (c • x) (p.scale (c^2)) (c^2 * t) = c^2 * S.W Z x p t := by
  have hp' : (p.scale (c^2)).Nonneg := fun i => mul_nonneg (sq_nonneg _) (hp i)
  refine Spread.congr S.r_pos (S.spread_W h _ hp' _) ((S.spread_W h _ hp t).const_mul _) ?_
  intro ω
  rw [QMat.mul_smul, Kit.W_scale (S.cov_legal h ω) _ hp t hc]

theorem Ext.raw_W_lift {S T : Stage s Ω a} (e : S.Ext T)
    (h : Z ∈ T.dom) (x : QCol D) {p : Pens ι S.Tpl} (hp : p.Nonneg) (t : ℝ) (ω : Ω) :
    s.W (T.cov Z ω) (T.B * x) (p.map e.lift) t =
      s.W (S.cov Z ω) (S.B * x) p t * e.amp.W.rk := by
  let p₁ := p.map (·.lift e.geo.pe)
  let p₂ := p₁.map (·.amp e.amp.W)
  have hp₁ : p₁.Nonneg := hp
  have hp₂ : p₂.Nonneg := hp
  have hx := T.cov_legal h ω
  calc
    _ = s.W (T.cov Z ω) (T.B * x) p₂ t :=
      Kit.W_map hx _ hp₂ t e.amp.f_on e.amp.f_iso
    _ = _ := by
      rw [Kit.W_amp hx _ hp₁, Kit.W_lift hx _ e.geo.free hp, e.geo.cov_eq,
        ← QMat.mul_assoc, e.geo.B_eq]

theorem Ext.W_lift {S T : Stage s Ω a} (e : S.Ext T)
    (h : Z ∈ T.dom) (x : QCol D) {p : Pens ι S.Tpl} (hp : p.Nonneg) (t : ℝ) :
    T.W Z x (p.map e.lift) t = S.W Z x p t :=
  e.avg_eq (e.raw_W_lift h x hp t)

variable [s.PPLL]

theorem continuous_F (h : Z ∈ S.dom) (x : QCol D) (U : S.Tpl) (ht : 0 ≤ t) (hr : 0 ≤ r) :
    Continuous (fun ω => U.F (S.cov Z ω) (S.B * x) t r) :=
  (U.locallyLipschitzOn_F ht hr).continuousOn.comp_continuous
    ((S.continuous_cov_right Z).prodMk (continuous_const (y := S.B * x))) (S.cov_legal h)

theorem spread_F (h : Z ∈ S.dom) (x : QCol D) (U : S.Tpl) (ht : 0 ≤ t) (hr : 0 ≤ r) :
    Spread Ω S.r (S.F Z x U t r) (fun ω => U.F (S.cov Z ω) (S.B * x) t r) :=
  S.spread_avg (Samples.integrable (S.continuous_F h x U ht hr))

theorem locallyLipschitzOn_F (U : S.Tpl) (ht : 0 ≤ t) (hr : 0 ≤ r) :
    LocallyLipschitzOn {v : HMat D × QCol D | v.1 ∈ S.dom}
      (fun v => S.F v.1 v.2 U t r) :=
  S.ll_avg_cov (g := fun x : QCol D => S.B * x)
    (U.locallyLipschitzOn_F ht hr) (QMat.mulL S.B).lipschitzWith.locallyLipschitz

theorem continuousAt_F (U : S.Tpl) (ht : 0 ≤ t) (hr : 0 ≤ r)
    {v : HMat D × QCol D} (h : v.1 ∈ S.dom) :
    ContinuousAt (fun w => S.F w.1 w.2 U t r) v :=
  (S.locallyLipschitzOn_F U ht hr).continuousOn.continuousAt
    ((S.isOpen_dom.preimage continuous_fst).mem_nhds h)

section

variable (h : Z ∈ S.dom) (x : QCol D)
include h

theorem le_W_top (hp : p.Nonneg) (t : ℝ) :
    t * S.total - ∑ i, p.w i * (S.total - S.ρ Z (p.tgt i)) ≤ S.W Z x p t :=
  Spread.le S.r_pos
    ((S.spread_total.const_mul _).sub
      (Spread.sum Finset.univ
        (fun i _ => (S.spread_total.sub (S.spread_ρ h (p.tgt i))).const_mul (p.w i))))
    (S.spread_W h _ hp _) fun ω =>
      Kit.le_W_top (S.cov_legal h ω) _ hp t

theorem F_def (U : S.Tpl) (ht : 0 ≤ t) (hr : 0 ≤ r) :
    S.F Z x U t r = t * S.ρ Z U - S.W Z x (.single (t+r) U) t :=
  Spread.congr S.r_pos (S.spread_F h _ _ ht hr)
    (((S.spread_ρ h _).const_mul _).sub
      (S.spread_W h _ (p := .single (t+r) U) (fun _ => add_nonneg ht hr) _))
    fun _ => rfl

theorem F_le (U : S.Tpl) (ht : 0 ≤ t) (hr : 0 ≤ r) :
    S.F Z x U t r ≤ t * S.ρ Z U :=
  Spread.le S.r_pos (S.spread_F h _ _ ht hr) ((S.spread_ρ h _).const_mul _) fun ω =>
    U.F_le (S.cov_legal h ω) _ ht hr

theorem F_le' (U : S.Tpl) (ht : 0 ≤ t) (hr : 0 ≤ r) :
    S.F Z x U t r ≤ r * (S.total - S.ρ Z U) :=
  Spread.le S.r_pos (S.spread_F h _ _ ht hr)
    ((S.spread_total.sub (S.spread_ρ h _)).const_mul _) fun ω =>
      U.F_le' (S.cov_legal h ω) _ ht hr

theorem F_submod (U V : S.Tpl) (ht : 0 ≤ t) (hr : 0 ≤ r) :
    S.F Z x (U ⊓ V) t r + S.F Z x (U ⊔ V) t r ≤ S.F Z x U t r + S.F Z x V t r :=
  Spread.le S.r_pos ((S.spread_F h _ _ ht hr).add (S.spread_F h _ _ ht hr))
    ((S.spread_F h _ _ ht hr).add (S.spread_F h _ _ ht hr)) fun ω =>
      U.F_submod (S.cov_legal h ω) _ V ht hr

theorem F_scale (U : S.Tpl) (ht : 0 ≤ t) (hr : 0 ≤ r) {c : ℝ} (hc : 0 < c) :
    S.F Z (c • x) U (c^2 * t) (c^2 * r) = c^2 * S.F Z x U t r := by
  refine Spread.congr S.r_pos
    (S.spread_F h _ _ (mul_nonneg (sq_nonneg _) ht) (mul_nonneg (sq_nonneg _) hr))
    ((S.spread_F h _ _ ht hr).const_mul _) ?_
  intro ω
  rw [QMat.mul_smul, U.F_scale (S.cov_legal h ω) _ ht hr hc]

theorem F_sub_le (U V : S.Tpl) (ht : 0 ≤ t) (hr : 0 ≤ r) :
    S.F Z x U t r - S.F Z x V t r ≤
      t * (S.ρ Z (U ⊔ V) - S.ρ Z V) + r * (S.ρ Z (U ⊔ V) - S.ρ Z U) :=
  Spread.le S.r_pos ((S.spread_F h _ _ ht hr).sub (S.spread_F h _ _ ht hr))
    ((((S.spread_ρ h _).sub (S.spread_ρ h _)).const_mul _).add
      (((S.spread_ρ h _).sub (S.spread_ρ h _)).const_mul _)) fun ω =>
        U.F_sub_le (S.cov_legal h ω) _ V ht hr

variable [s.PPRank]

theorem F_mono (U : S.Tpl) (ht : 0 ≤ t) (hr : 0 ≤ r)
    {t' r'} (ht' : t ≤ t') (hr' : r ≤ r') :
    S.F Z x U t r ≤ S.F Z x U t' r' :=
  Spread.le S.r_pos (S.spread_F h _ _ ht hr) (S.spread_F h _ _ (ht.trans ht') (hr.trans hr'))
    fun ω => U.F_mono (S.cov_legal h ω) _ ht hr ht' hr'

theorem F_nonneg (U : S.Tpl) (ht : 0 ≤ t) (hr : 0 ≤ r) :
    0 ≤ S.F Z x U t r :=
  Spread.le S.r_pos .zero (S.spread_F h _ _ ht hr) fun ω =>
    U.F_nonneg (S.cov_legal h ω) _ ht hr

theorem F_bot (ht : 0 ≤ t) (hr : 0 ≤ r) :
    S.F Z x ⊥ t r = 0 :=
  Spread.congr S.r_pos (S.spread_F h _ _ ht hr) .zero fun ω =>
    Term.F_bot (S.cov_legal h ω) _ ht hr

theorem F_top (ht : 0 ≤ t) (hr : 0 ≤ r) :
    S.F Z x ⊤ t r = 0 :=
  Spread.congr S.r_pos (S.spread_F h _ _ ht hr) .zero fun ω =>
    Term.F_top (S.cov_legal h ω) _ ht hr

theorem F_zero (U : S.Tpl) (ht : 0 ≤ t) (hr : 0 ≤ r) :
    S.F Z 0 U t r = 0 :=
  Spread.congr S.r_pos (S.spread_F h _ _ ht hr) .zero fun ω => by
    rw [QMat.mul_zero, U.F_zero (S.cov_legal h ω) ht hr]

theorem abs_F_sub_le (U V : S.Tpl) (ht : 0 ≤ t) (hr : 0 ≤ r) :
    |S.F Z x U t r - S.F Z x V t r| ≤ max t r * S.dist Z U V :=
  Spread.abs_le S.r_pos ((S.spread_F h _ _ ht hr).sub (S.spread_F h _ _ ht hr))
    ((S.spread_dist h _ _).const_mul _) fun ω =>
      U.abs_F_sub_le (S.cov_legal h ω) _ V ht hr

end

omit [s.PPLL] in
theorem Ext.raw_F_lift [s.PPRank] {S T : Stage s Ω a} (e : S.Ext T)
    (h : Z ∈ T.dom) (x : QCol D) (U : S.Tpl) (ht : 0 ≤ t) (hr : 0 ≤ r) (ω : Ω) :
    (e.lift U).F (T.cov Z ω) (T.B * x) t r =
      U.F (S.cov Z ω) (S.B * x) t r * e.amp.W.rk := by
  have hx := T.cov_legal h ω
  rw [lift, Term.fat, Term.F_map hx _ e.amp.f_on e.amp.f_iso _ ht hr,
    Term.F_amp hx _ _ _ ht hr, Term.F_lift hx _ e.geo.free _ ht hr,
    e.geo.cov_eq, ← QMat.mul_assoc, e.geo.B_eq]

omit [s.PPLL] in
theorem Ext.F_lift [s.PPRank] {S T : Stage s Ω a} (e : S.Ext T)
    (h : Z ∈ T.dom) (x : QCol D) (U : S.Tpl) (ht : 0 ≤ t) (hr : 0 ≤ r) :
    T.F Z x (e.lift U) t r = S.F Z x U t r :=
  e.avg_eq (e.raw_F_lift h x U ht hr)

end Stage
end OAI.NumberTheory.BSD.RADCOM.C10
