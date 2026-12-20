module

public import OAI.NumberTheory.BSD.RADCOM.C05.EI.Cross
public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.SideRay

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Deg
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Set MeasureTheory Filter
open scoped unitInterval Topology ENNReal

open Energy

variable {B : Blocks} {v : Dims B} {L : Type*} [RankLat L]
  {d : Deg L (Form v)} {e : Euler v}
  {ι : Type*} [Fintype ι]
  {f : ι → F L} {a b c z : Side v ι} {k : ℝ}

lemma tendsto_cross (d : Deg L (Form v)) (e : Euler v)
    {J : Type*} {l : Filter J}
    {g : J → ι → F L} {a' b' : J → Side v ι}
    (hg : ∀ i, Tendsto (fun j => g j i) l (𝓝 (f i)))
    (hd : ∀ i, Tendsto (fun j => d.fd (g j i)) l (𝓝 (d.fd (f i))))
    (ha : Tendsto a' l (𝓝 a)) (hb : Tendsto b' l (𝓝 b)) :
    Tendsto (fun j => d.cross e (g j) (a' j) (b' j)) l (𝓝 (d.cross e f a b)) :=
  tendsto_payment tendsto_const_nhds hd (fun i i' => (hg i).pair (hg i')) ha hb

lemma Ineq.adm (h : d.Ineq e) (hd : d.EBase)
    (hf : ∀ i, d.Adm (f i)) (hc : Compatible a b z k) :
    (d.side f a).energy + (d.adjust e f a b z k : EReal) ≤
      (d.side f (a+b)).energy := by
  choose xs hx hxt hxd using fun i => hd.approx (hf i)
  let g := Function.swap xs
  have hg : Tendsto g atTop (𝓝 f) := tendsto_pi_nhds.mpr hxt
  have hadj : Tendsto (fun n => d.adjust e (g n) a b z k) atTop
      (𝓝 (d.adjust e f a b z k)) :=
    (d.tendsto_cross e (g := g) hxt hxd tendsto_const_nhds tendsto_const_nhds).sub
      ((d.tendsto_cross 0 (g := g) hxt hxd tendsto_const_nhds tendsto_const_nhds).const_mul k)
  have ha := hd.tendsto_energy_side hc.left hg
  have hab := hd.tendsto_energy_side (add_nonneg hc.left hc.right) hg
  have hat := Filter.Tendsto.comp (EReal.continuousAt_add (by simp) (by simp))
    (ha.prodMk_nhds (EReal.tendsto_coe.mpr hadj))
  exact le_of_tendsto_of_tendsto' hat hab
    (fun n => h.any (fun i => hx i n) hc)

namespace EI

variable (h : d.EI e)
include h

lemma ineq_s (hf : ∀ i, d.Adm (f i)) (hc : Compatible a b z k) :
    (d.side f a).s + d.adjust e f a b z k ≤ (d.side f (a+b)).s := by
  rw [← EReal.coe_le_coe_iff, EReal.coe_add, (h.side f hc.left).coe_s,
    (h.side f (add_nonneg hc.left hc.right)).coe_s]
  exact Ineq.adm h.ineq h.toEBase hf hc

lemma ineq_pure (hf : ∀ i, d.Adm (f i)) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (d.side f a).s + d.cross e f a b ≤ (d.side f (a+b)).s := by
  simpa using h.ineq_s hf (.pure ha hb)

lemma ineq_ray (hf : ∀ i, d.Adm (f i)) (hc : Compatible a b z k)
    {t : ℝ} (ht : 0 ≤ t) :
    (d.side f a).s + t * d.adjust e f a b z k ≤ (d.side f (a+t•b)).s := by
  rw [← d.adjust_scale_right _ _ _ _ _ _ ht]
  exact h.ineq_s hf (hc.scale_right ht)

/-- Adding a charge at x on the left adds a linear term with the right
degree. -/
lemma charge_left (hf : ∀ i, d.Adm (f i)) (ha : 0 ≤ a) (hb : 0 ≤ b)
    {x : F L} (hx : d.Adm x) {t : ℝ} (ht : 0 ≤ t) :
    ((d.side f a).charge x t).s + (d.cross e f a b + t * (d.side f b).fd x)
      ≤ ((d.side f (a+b)).charge x t).s := by
  have hi := h.ineq_pure (prepend_all hx hf)
    (Side.cons_nonneg ht ha) (Side.cons_nonneg le_rfl hb)
  rw [cross_cons (hx := hx), Side.cons_add, side_cons, side_cons] at hi
  simpa using hi

/-- Blend. Energy of A+B with large charge tX controls two different
flags X,Y, evaluated by B,A respectively. -/
lemma blend_local (hf : ∀ i, d.Adm (f i)) (ha : 0 ≤ a) (hb : 0 ≤ b)
    {x y : F L} (hx : d.Adm x) (hy : (d.side f a).Adm y) {t : ℝ} (ht : 0 ≤ t) :
    d.cross e f a b + t * ((d.side f a).fd y + (d.side f b).fd x)
      + t^2 * (size x ^ 2 - dist x y ^ 2) / 2
      ≤ ((d.side f (a+b)).charge x t).s := by
  have hd := h.side f ha
  have hi := h.charge_left hf ha hb hx ht
  have hj := (hd.charge x ht).obj_le ((hd.adm_dil hy t).charge x t)
  rw [obj, (hd.adm_dil hy t).fd_charge, hd.fd_dil ht, size_dil ht,
    pair_dil_right ht, smul_eq_mul, smul_eq_mul] at hj
  rw [dist_sq_eq]
  linarith only [hi,hj]

lemma blend (hf : ∀ i, d.Adm (f i)) (ha : 0 ≤ a) (hb : 0 ≤ b)
    {x y : F L} (hx : d.Adm x) (hy : (d.side f a).Adm y) {t : ℝ} (ht : 0 ≤ t) :
    t * ((d.side f a).fd y + (d.side f b).fd x - pair (d.side f (a+b)).opt x) ≤
      (d.side f (a+b)).s - d.cross e f a b + t^2 * dist x y ^ 2 / 2 := by
  linarith only [h.blend_local hf ha hb hx hy ht,
    (h.side f (add_nonneg ha hb)).s_charge_upper x ht]

omit h in
private lemma quadratic {u s r : ℝ} (hr : 0 ≤ r)
    (h : ∀ t : ℝ, 0 ≤ t → t * u ≤ s + t^2 * r^2 / 2) :
    u ≤ √(2*s) * r := by
  by_contra! hu
  have hs : 0 ≤ s := by simpa using h 0 le_rfl
  have hu' : 0 < u := lt_of_le_of_lt (by positivity) hu
  rcases hr.eq_or_lt with hr | hr
  · have hh := h ((s+1)/u) (by positivity)
    rw [div_mul_cancel₀ _ hu'.ne', ← hr] at hh
    linarith only [hh]
  · have hh := h (u/r^2) (by positivity)
    have hv : (√(2*s) * r)^2 < u^2 :=
      pow_lt_pow_left₀ hu (by positivity) (by decide)
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hv
    field_simp at hh
    linarith only [hh,hv]

lemma blend_dist (hf : ∀ i, d.Adm (f i)) (ha : 0 ≤ a) (hb : 0 ≤ b)
    {x y : F L} (hx : d.Adm x) (hy : (d.side f a).Adm y) :
    (d.side f a).fd y + (d.side f b).fd x ≤ pair (d.side f (a+b)).opt x +
      √(2 * ((d.side f (a+b)).s - d.cross e f a b)) * dist x y :=
  sub_le_iff_le_add'.mp (quadratic dist_nonneg (fun _ ht => h.blend hf ha hb hx hy ht))

lemma blend_limit (hf : ∀ i, d.Adm (f i)) (ha : 0 ≤ a) (hb : 0 ≤ b)
    {x y : ℕ → F L} {p : F L} {A B' : ℝ}
    (hx : ∀ n, d.Adm (x n)) (hy : ∀ n, (d.side f a).Adm (y n))
    (hx' : Tendsto x atTop (𝓝 p)) (hy' : Tendsto y atTop (𝓝 p))
    (hA : Tendsto (fun n => (d.side f a).fd (y n)) atTop (𝓝 A))
    (hB : Tendsto (fun n => (d.side f b).fd (x n)) atTop (𝓝 B')) :
    A + B' ≤ pair (d.side f (a+b)).opt p := by
  let C := √(2 * ((d.side f (a+b)).s - d.cross e f a b))
  have hl := le_of_tendsto_of_tendsto' (hA.add hB)
    ((tendsto_const_nhds.pair hx').add ((hx'.dist hy').const_mul C))
    (fun n => h.blend_dist hf ha hb (hx n) (hy n))
  simpa using hl

end EI

lemma EGrowth.approx_direction (h : d.EGrowth)
    (ha : 0 ≤ a) (hb : 0 ≤ b) {r : ℝ}
    (hr : ∀ t : ℝ, 0 < t → (d.side f a).s + t*r ≤ (d.side f (a+t•b)).s) :
    ∃ x : ℕ → F L, (∀ n, d.FinReg (x n)) ∧
      Tendsto x atTop (𝓝 (d.side f a).opt) ∧
      Tendsto (fun n => (d.side f a).fd (x n)) atTop (𝓝 (2 * (d.side f a).s)) ∧
      ∃ r' ≥ r, Tendsto (fun n => (d.side f b).fd (x n)) atTop (𝓝 r') := by
  have hd := h.side f ha
  obtain ⟨x,hx,hxt,hxr⟩ :=
    (hd.direction_iff (h.side f hb) r).mp (by simpa only [side_add, side_smul] using hr)
  have hx' := Eventually.of_forall (f := atTop) (fun n => hd.adm (hx n).1)
  exact ⟨x,fun n => (hx n).1,hd.tendsto_opt hx' hxt,hd.tendsto_fd hx' hxt,hxr⟩

/-- Additive directional bound; formulated without derivative assumptions. -/
lemma EI.blend_add (h : d.EI e)
    (hf : ∀ i, d.Adm (f i)) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    {r s : ℝ}
    (hr : ∀ t : ℝ, 0 < t → (d.side f a).s + t*r ≤ (d.side f (a+t•b)).s)
    (hs : ∀ t : ℝ, 0 < t → (d.side f a).s + t*s ≤ (d.side f (a+t•c)).s) :
    ∀ t : ℝ, 0 < t → (d.side f a).s + t*(r+s) ≤ (d.side f (a+t•(b+c))).s := by
  obtain ⟨y,hy,hy',-,r',hr',hyr⟩ := h.approx_direction ha hb hr
  obtain ⟨x,hx,hx',hxa,s',hs',hxs⟩ := h.approx_direction ha hc hs
  intro t ht
  let A := d.side f a
  let D := d.side f (a+t•(b+c))
  have hp : t*r' + (2 * A.s + t*s') ≤ pair D.opt A.opt := by
    dsimp [D]
    rw [show a+t•(b+c) = t•b+(a+t•c) by rw [smul_add, add_left_comm]]
    refine h.blend_limit hf (smul_nonneg ht.le hb) (add_nonneg ha (smul_nonneg ht.le hc))
      (fun n => h.adm (hx n)) (fun n => (h.adm (hy n)).side ..) hx' hy' ?_ ?_
    · simpa only [fd_side_smul] using hyr.const_mul t
    · refine (hxa.add (hxs.const_mul t)).congr (fun n => ?_)
      rw [(h.adm (hx n)).fd_side_add, fd_side_smul]
  have hq : pair D.opt A.opt ≤ D.s + A.s := by
    have hz := sq_nonneg (dist D.opt A.opt)
    have hd : D.EFin := h.side f (add_nonneg ha (smul_nonneg ht.le (add_nonneg hb hc)))
    have ha' : A.EFin := h.side f ha
    rw [dist_sq_eq, hd.size_sq_opt, ha'.size_sq_opt] at hz
    linarith only [hz]
  change A.s + t * (r+s) ≤ D.s
  linarith only [hp.trans hq, mul_le_mul_of_nonneg_left (add_le_add hr' hs') ht.le]

end OAI.NumberTheory.BSD.RADCOM.Deg
