module

public import OAI.NumberTheory.BSD.RADCOM.C04.Lift.Receiver
public import OAI.NumberTheory.ShaFiniteness.Flags.Interval
public import OAI.NumberTheory.BSD.RADCOM.C03.Core
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Defs
public import OAI.NumberTheory.BSD.RADCOM.C04.Lift.CostLim
import OAI.NumberTheory.BSD.RADCOM.C04.Lift.CostLimAPI
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Admissible
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Spec.Basic
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.BundleLaw
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawConv

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Lift
open Sheet Arr Ob Cut Coh OAI.NumberTheory.HeckeWeil.AR
open scoped ENNReal

/-- Receiver data. -/
structure RawRx (W : Coh) (L : Type*) where
  obj : W.C.Ob
  cut : L → W.G.Cut

variable {L : Type*} [RankLat L] {W : Coh} [W.Core]
  {h : L → ℝ≥0∞} {δ : ℝ → L → L → ℝ} {v : W.Place} {r : ℝ}

namespace RawRx

instance : Inhabited (RawRx W L) := ⟨⟨0, ⊥⟩⟩

variable (R : RawRx W L)

/-- Approximate receiver (bundle nonnegative, degree bounded by the top cost).
The input length is scaled by `r` upon reception; `h` already incorporates
this length scaling in the cost. -/
structure Good (r : ℝ) (h : L → ℝ≥0∞) : Prop where
  bundle : W.Bundle R.obj
  lower : (W.slope R.obj).Lower 0
  degree : W.d R.obj ≤ (h ⊤).toReal
  rank : W.r R.obj = r * total L
  reg {x} : h x ≠ ⊤ → W.Reg R.obj (R.cut x)
  cost {x} : h x ≠ ⊤ → - W.deg R.obj (R.cut x) ≤ (h x).toReal
  len_cut {x} : h x ≠ ⊤ → len (R.cut x) = r * (total L - len x)
  cut_sup {x y} : h x ≠ ⊤ → h y ≠ ⊤ → R.cut (x ⊔ y) = R.cut x ⊓ R.cut y
  cut_inf {x y} : h x ≠ ⊤ → h y ≠ ⊤ → R.cut (x ⊓ y) = R.cut x ⊔ R.cut y
  cut_bot : R.cut ⊥ = (W.η.ob R.obj).full
  cut_top : R.cut ⊤ = ⊥

def Matches (r : ℝ) (h : L → ℝ≥0∞) (v : W.Place) (δ : ℝ → L → L → ℝ) : Prop :=
  ∀ ⦃t : ℝ⦄ ⦃x y⦄, 0 < t → h x ≠ ⊤ → h y ≠ ⊤ →
  r * δ t x y = t * (r * total L) -
    W.charge (v.spec t R.obj (R.cut x) ⊔ v.spec t R.obj (R.cut y)) / v.weight

end RawRx

/-! ## Restriction, using quotient bundle -/

namespace Receiver

variable (R : Receiver W h) {c : L} (hc : h c ≠ ⊤)

/-- Restrict to a finite-cost interval. -/
def restrict (c : L) : RawRx W (Set.Iic c) where
  obj := W.post R.obj (R.cut c)
  cut x := ((W.η.ob R.obj).proj (R.cut c)).map (R.cut x)

include hc

omit [W.Core] in
lemma restr_le {x : Set.Iic c} (hx : h x ≠ ⊤) : R.cut c ≤ R.cut x :=
  inf_eq_left.mp (by rw [← R.cut_sup hc hx, sup_eq_left.mpr x.prop])

lemma good_restrict :
    (R.restrict c).Good 1 (fun x => h x) := by
  have a := R.reg hc
  unfold restrict
  constructor <;> dsimp only
  · exact a.bundle_post
  · refine a.bundle_post.lower_iff.mpr fun X b => ?_
    have := R.neutral.le (a.reg_proj_comap b)
    rw [a.deg_proj_comap b] at this
    rw [a.d_post, R.neutral.eq, zero_mul]
    linarith
  · rw [a.d_post, R.neutral.eq, zero_sub]
    exact R.cost hc
  · rw [a.r_post, R.rank, R.len_cut hc, sub_sub_cancel, OAI.NumberTheory.ShaFiniteness.total_Iic, one_mul]
  · exact fun hx => a.reg_proj_map (R.reg hx)
  · intro x hx
    rw [a.deg_proj_map (R.reg hx) (R.restr_le hc hx)]
    linarith [R.cost hx, R.neutral.le a]
  · intro x hx
    rw [len_map_proj a.le (R.reg hx).le, gap,
      inf_eq_right.mpr (R.restr_le hc hx), R.len_cut hc, R.len_cut hx,
      OAI.NumberTheory.ShaFiniteness.total_Iic, OAI.NumberTheory.ShaFiniteness.len_Iic]
    ring
  · intro x y hx hy
    rw [Set.Iic.coe_sup, R.cut_sup hx hy, Arr.map_inf]
    rw [ker_proj a.le]
    exact R.restr_le hc hy
  · intro x y hx hy
    rw [Set.Iic.coe_inf, R.cut_inf hx hy, Arr.map_sup]
  · rw [Set.Iic.coe_bot, R.cut_bot, map_full (Ob.src_proj ..), (Ob.epi_proj ..).im,
        Ob.tgt_proj, a.eta_post]
  · rw [Set.Iic.coe_top, Arr.map_eq_bot_iff, ker_proj a.le]
    simpa using a.le

lemma spec_restrict {t : ℝ} (ht : 0 ≤ t)
    {x : Set.Iic c} (hx : h x ≠ ⊤) :
    v.spec t (R.restrict c).obj ((R.restrict c).cut x) =
      (v.redArr t (W.proj R.obj (R.cut c))).map (v.spec t R.obj (R.cut x)) := by
  have a := R.reg hc
  have b := R.reg hx
  simp only [restrict]
  rw [(a.reg_proj_map b).spec_eq_reduce v ht, b.spec_eq_reduce v ht,
      a.sat_proj_map b (R.restr_le hc hx), v.map_redArr_reduce t (W.proj_on ..)]

lemma matches_restrict (p : R.Matches v δ) :
    (R.restrict c).Matches 1 (fun x => h x) v (fun t x y => δ t x y) := by
  intro t x y ht hx hy
  have a := (R.reg hc).dom v
  have b := (R.reg hx).dom v
  have b' := (R.reg hy).dom v
  have le := a.mono ht.le b (R.restr_le hc hx)
  dsimp only
  rw [one_mul, p ht hx hy, R.spec_restrict hc ht.le hx, R.spec_restrict hc ht.le hy,
      ← Arr.map_sup, Charge.map_eq_gap, Charge.gap, (R.reg hc).ker_red_proj v ht.le,
      inf_eq_right.mpr (le.trans le_sup_left), a.charge_spec ht.le,
      R.len_cut hc, OAI.NumberTheory.ShaFiniteness.total_Iic]
  · field_simp [v.pos.ne']
    ring
  · rw [Place.src_redArr, W.src_proj]
    exact sup_le (b.spec_le ht.le) (b'.spec_le ht.le)

end Receiver

/-! ## Length scaling, using neutral tensors -/

namespace RawRx

def scale (R : RawRx W L) (B : W.C.Ob) : RawRx W L where
  obj := R.obj * B
  cut x := R.cut x * (W.η.ob B).full

variable {R : RawRx W L} (g : R.Good 1 h)
  {k : L → ℝ≥0∞} {B : W.C.Ob} (b : W.Neutral B) (br : W.r B = r)
  (hr : 0 < r) (hk : ∀ x, k x = ENNReal.ofReal r * h x)

include hk hr

omit [RankLat L] in
private lemma finite {x} (hx : k x ≠ ⊤) : h x ≠ ⊤ := by
  intro ht
  exact hx (by rw [hk, ht, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hr).ne'])

omit [RankLat L] in
private lemma value (x) : (k x).toReal = r * (h x).toReal := by
  rw [hk, ENNReal.toReal_mul, ENNReal.toReal_ofReal hr.le]

include g b br

lemma Good.scale : (R.scale B).Good r k := by
  have rank : len (W.η.ob B).full = r := br
  have z := b.bundle.reg_full
  unfold RawRx.scale
  constructor <;> dsimp only
  · exact g.bundle.mul b.bundle
  · rw [W.slope_mul g.bundle b.bundle]
    simpa using g.lower.mul b.lower
  · rw [W.d_mul g.bundle, br, b.eq, value hr hk, mul_zero, zero_add, mul_comm]
    exact mul_le_mul_of_nonneg_left g.degree hr.le
  · rw [W.r_mul, g.rank, one_mul, br, mul_comm]
  · exact fun hx => (g.reg (finite hr hk hx)).mul z
  · intro x hx
    have hx := finite hr hk hx
    rw [(g.reg hx).deg_mul z, W.deg_full, b.eq, rank, mul_zero, zero_add, value hr hk,
      ← neg_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (g.cost hx) hr.le
  · intro x hx
    have hx := finite hr hk hx
    rw [len_mul (g.reg hx).le le_rfl, rank, g.len_cut hx, one_mul, mul_comm]
  · intro x y hx hy
    have hx := finite hr hk hx
    have hy := finite hr hk hy
    rw [g.cut_sup hx hy, mul_inf_mul_cut (g.reg hx).le (g.reg hy).le le_rfl le_rfl, inf_idem]
  · intro x y hx hy
    rw [g.cut_inf (finite hr hk hx) (finite hr hk hy), sup_mul_cut]
  · rw [g.cut_bot, W.η.ob_mulT, full_mul]
  · simp [g.cut_top]

lemma Good.matches_scale (m : R.Matches 1 h v δ) : (R.scale B).Matches r k v δ := by
  intro t x y ht hx hy
  have hx := finite hr hk hx
  have hy := finite hr hk hy
  have a := (g.reg hx).dom v
  have c := (g.reg hy).dom v
  have z := b.bundle.dom_full v
  have rank : len (W.η.ob B).full = r := br
  have e := m ht hx hy
  rw [one_mul] at e
  simp only [RawRx.scale]
  rw [e, a.spec_mul ht.le z, c.spec_mul ht.le z, ← sup_mul_cut, z.charge_mul' ht.le g.bundle
    (sup_le (a.spec_le ht.le) (c.spec_le ht.le)), rank]
  ring

end RawRx

end OAI.NumberTheory.BSD.RADCOM.C04.Lift

end
end

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Lift.RawRx
open Sheet OAI.NumberTheory.HeckeWeil.AR Coh Ultra Filter Topology
open scoped ENNReal

/-! ## Limit -/

variable {ι : Type*} {U : Ultrafilter ι}
  {L : ι → Type*} [∀ i, RankLat (L i)] {M : Type*} [RankLat M]
  {W : ι → Coh} [∀ i, (W i).Core] {V : Coh} [V.Core]
  {r : ι → ℝ}

public structure Series (c : RankCone U L M r)
    (R : ∀ i, RawRx (W i) (L i)) (h : ∀ i, L i → ℝ≥0∞) : Prop where
  surj : Function.Surjective c.lim
  good : ∀ᶠ i in U, (R i).Good (r i) (h i)
  submod : ∀ᶠ i in U, ∀ x y, h i (x ⊓ y) + h i (x ⊔ y) ≤ h i x + h i y
  bot : ∀ᶠ i in U, h i ⊥ ≠ ⊤
  top : Tendsto (fun i => h i ⊤) U (𝓝 0)

namespace Series

variable {c : RankCone U L M r} {R : ∀ i, RawRx (W i) (L i)} {h : ∀ i, L i → ℝ≥0∞}
  (s : Series c R h)

include s

omit [∀ i, (W i).Core] in
lemma rank : Tendsto (fun i => (W i).r (R i).obj) U (𝓝 (total M)) :=
  c.tendsto_total.congr' (s.good.mono fun _ g => g.rank.symm)

lemma d : Tendsto (fun i => (W i).d (R i).obj) U (𝓝 0) := by
  have ht : Tendsto (fun i => (h i ⊤).toReal) U (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.tendsto_toReal (by simp)).comp s.top
  refine squeeze_zero' ?_ (s.good.mono fun _ g => g.degree) ht
  exact s.good.mono fun _ g => by simpa [g.bundle.slope_moment] using g.lower.moment

lemma adm : Adm U W (fun i => (R i).obj) := by
  refine ⟨s.good.mono fun _ g => g.bundle, ?_, fun ε he => ⟨0, ?_⟩⟩
  · obtain ⟨C,hC⟩ := exists_gt (total M)
    refine ⟨C, ?_⟩
    filter_upwards [s.good, s.rank.eventually_lt_const hC] with i g hi
    rw [g.bundle.slope_mass]; exact hi.le
  · filter_upwards [s.good, s.d.eventually_lt_const he] with i g hi
    rw [neg_zero, g.lower.put]
    rw [← g.bundle.slope_moment, SLaw.moment_eq, g.lower.put, sub_zero] at hi
    exact ⟨hi.le, he.le⟩

variable {x y : ∀ i, L i}

omit [∀ i, (W i).Core] in
lemma closed
    (hx : ∀ᶠ i in U, h i (x i) ≠ ⊤)
    (hy : ∀ᶠ i in U, h i (y i) ≠ ⊤) :
    (∀ᶠ i in U, h i ((x ⊓ y) i) ≠ ⊤) ∧
      (∀ᶠ i in U, h i ((x ⊔ y) i) ≠ ⊤) := by
  rw [← eventually_and]
  filter_upwards [s.submod,hx,hy] with i sub a b
  exact ENNReal.add_ne_top.mp (ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨a,b⟩) (sub _ _))

omit [∀ i, (W i).Core] in
lemma recover [FreeUl U] {z} (hz : c.relax h z ≠ ⊤) :
    ∃ x, c.lim x = z ∧ (∀ᶠ i in U, h i (x i) ≠ ⊤) ∧
      Tendsto (fun i => (h i (x i)).toReal) U (𝓝 (c.relax h z).toReal) := by
  obtain ⟨x,e,t⟩ := c.recover h s.surj z
  exact ⟨x,e,t.eventually (eventually_ne_nhds hz), (ENNReal.tendsto_toReal hz).comp t⟩

variable [Small.{1} ι] [UPTheory] (D : Limit U W V)

def link : D.toUltra.BLink := D.bLink s.adm

variable {X Y : V.G.Cut}

omit [V.Core] in
lemma cut_exists (hx : ∀ᶠ i in U, h i (x i) ≠ ⊤) :
    ∃ X, (s.link D).g.Cut (fun i => (R i).cut (x i)) X :=
  ⟨_, (s.link D).cut_self ((s.good.and hx).mono fun _ ⟨g,a⟩ => (g.reg a).toHost)⟩

variable {D}
  (hx : ∀ᶠ i in U, h i (x i) ≠ ⊤) (hy : ∀ᶠ i in U, h i (y i) ≠ ⊤)
  (px : (s.link D).g.Cut (fun i => (R i).cut (x i)) X)
  (py : (s.link D).g.Cut (fun i => (R i).cut (y i)) Y)

section

include hx px

omit [V.Core] in
lemma length : len X = total M - len (c.lim x) := by
  apply tendsto_nhds_unique px.len
  refine (c.tendsto_total.sub (c.tendsto_len x)).congr' ?_
  filter_upwards [s.good, hx] with i g a
  rw [g.len_cut a, mul_sub]

include hy py

omit [V.Core] in
lemma sup : (s.link D).g.Cut (fun i => (R i).cut ((x ⊔ y) i)) (X ⊓ Y) := by
  refine (px.inf py).congr ?_
  filter_upwards [s.good,hx,hy] with i g a b using (g.cut_sup a b).symm

omit [V.Core] in
lemma inf : (s.link D).g.Cut (fun i => (R i).cut ((x ⊓ y) i)) (X ⊔ Y) := by
  refine (px.sup py).congr ?_
  filter_upwards [s.good,hx,hy] with i g a b using (g.cut_inf a b).symm

omit [V.Core] in
lemma unique (e : c.lim x = c.lim y) : X = Y := by
  have l := s.length (s.closed hx hy).2 (s.sup hx hy px py)
  rw [show c.lim (x ⊔ y) = _ from c.lim_sup x y, e, sup_idem] at l
  have ex : X ⊓ Y = X :=
    eq_of_len_eq inf_le_left (by rw [l, s.length hx px, e])
  exact ex.symm.trans (eq_of_len_eq inf_le_right (by rw [l, s.length hy py]))

end

variable (D)

omit [V.Core] in
lemma exists_cut : ∃ f : M → V.G.Cut, ∀ x,
    (∀ᶠ i in U, h i (x i) ≠ ⊤) →
    (s.link D).g.Cut (fun i => (R i).cut (x i)) (f (c.lim x)) := by
  let P z X := ∃ x, c.lim x = z ∧ (∀ᶠ i in U, h i (x i) ≠ ⊤) ∧
    (s.link D).g.Cut (fun i => (R i).cut (x i)) X
  refine ⟨fun z => Classical.epsilon (P z), ?_⟩
  intro x hx
  obtain ⟨X,px⟩ := s.cut_exists D hx
  have H : ∃ Y, P (c.lim x) Y := ⟨X,x,rfl,hx,px⟩
  obtain ⟨y,e,hy,py⟩ := Classical.epsilon_spec H
  dsimp only
  exact (s.unique hx hy px py e.symm) ▸ px

lemma neutral : V.Neutral (s.link D).tgt := by
  let a := s.link D
  have lo : (V.slope a.tgt).Lower 0 :=
    a.lower (s.good.mono fun _ g => g.lower) tendsto_const_nhds
  have d : V.d a.tgt = 0 := tendsto_nhds_unique a.d s.d
  exact a.bundle_tgt.semi_iff.mpr ⟨lo, lo.upper (by rw [a.bundle_tgt.slope_moment, d, mul_zero])⟩

variable [FreeUl U]

lemma receiver_aux :
    ∃ q : Receiver V (c.relax h),
      q.obj = (s.link D).tgt ∧ ∀ x,
        (∀ᶠ i in U, h i (x i) ≠ ⊤) →
        (s.link D).g.Cut (fun i => (R i).cut (x i)) (q.cut (c.lim x)) := by
  let a := s.link D
  obtain ⟨f,hf⟩ := s.exists_cut D
  have reg {x} (hx : c.relax h x ≠ ⊤) :
      V.Reg a.tgt (f x) ∧ - V.deg a.tgt (f x) ≤ (c.relax h x).toReal := by
    obtain ⟨x,rfl,hx,t⟩ := s.recover hx
    rw [neg_le]
    exact a.relax.lower_bound (hf x hx)
      ((s.good.and hx).mono fun _ ⟨g,h⟩ => g.reg h) t.neg
      ((s.good.and hx).mono fun _ ⟨g,h⟩ => neg_le.mpr (g.cost h))
  refine ⟨⟨a.tgt, s.neutral D, tendsto_nhds_unique a.r s.rank, f,
    (fun hx => (reg hx).1), (fun hx => (reg hx).2), ?_, ?_, ?_, ?_, ?_⟩, rfl, hf⟩
  · intro x hx
    obtain ⟨x,rfl,hx,_⟩ := s.recover hx
    exact s.length hx (hf x hx)
  · intro x y hx hy
    obtain ⟨x,rfl,hx,_⟩ := s.recover hx
    obtain ⟨y,rfl,hy,_⟩ := s.recover hy
    rw [← c.lim_sup]
    exact (hf _ (s.closed hx hy).2).unique (s.sup hx hy (hf x hx) (hf y hy))
  · intro x y hx hy
    obtain ⟨x,rfl,hx,_⟩ := s.recover hx
    obtain ⟨y,rfl,hy,_⟩ := s.recover hy
    rw [← c.lim_inf]
    exact (hf _ (s.closed hx hy).1).unique (s.inf hx hy (hf x hx) (hf y hy))
  · rw [← c.lim_bot, a.eta_tgt]
    apply Sheet.Map.UPLink.Cut.unique _ (.full a.g)
    refine (hf (fun _ => ⊥) s.bot).congr ?_
    filter_upwards [s.good,a.eta_src] with i g e
    rw [g.cut_bot, ← e]
    rfl
  · rw [← c.lim_top]
    apply Sheet.Map.UPLink.Cut.unique _ (.bot a.g)
    exact (hf _ (s.top.eventually (eventually_ne_nhds (by simp)))).congr
      (s.good.mono fun _ g => g.cut_top)

/-- A receiver in the unrestricted limit, matching whenever local numerical
data are given by limits (simultaneously for all such places). -/
public theorem receiver :
    ∃ q : Receiver V (c.relax h), ∀ v w, D.Lines v w →
      ∀ (δ : ∀ i, ℝ → L i → L i → ℝ) δ',
        (∀ᶠ i in U, (R i).Matches (r i) (h i) (v i) (δ i)) →
        (∀ t : ℝ, 0 < t → ∀ x y, Tendsto (fun i => r i * δ i t (x i) (y i)) U
          (𝓝 (δ' t (c.lim x) (c.lim y)))) →
        q.Matches w δ' := by
  let a := s.link D
  obtain ⟨q,e,f⟩ := s.receiver_aux D
  refine ⟨q, ?_⟩
  intro v w p δ δ' m tδ t x y ht hx hy
  obtain ⟨x,rfl,hx',_⟩ := s.recover hx
  obtain ⟨y,rfl,hy',_⟩ := s.recover hy
  rw [e]
  have spec (x) (hx : c.relax h (c.lim x) ≠ ⊤)
      (hx' : ∀ᶠ i in U, h i (x i) ≠ ⊤) :
      (p.red ht.le a).Cut
        (fun i => (v i).spec t (R i).obj ((R i).cut (x i)))
        (w.spec t a.tgt (q.cut (c.lim x))) := by
    exact PlaceLaws.spec_reg p ht.le a (f x hx')
      ((s.good.and hx').mono fun i ⟨g,h⟩ => (g.reg h).dom (v i))
      (e ▸ q.reg hx)
  have ts := CutLaws.charge (CutLaws.sup (spec x hx hx') (spec y hy hy'))
  refine tendsto_nhds_unique (tδ t ht x y)
    (((c.tendsto_total.const_mul t).sub (ts.div_const w.weight)).congr' ?_)
  filter_upwards [m, p.weight, hx', hy'] with i mi e hi hj
  simpa only [e, Pi.sup_apply] using (mi ht hi hj).symm

end Series

end OAI.NumberTheory.BSD.RADCOM.C04.Lift.RawRx
