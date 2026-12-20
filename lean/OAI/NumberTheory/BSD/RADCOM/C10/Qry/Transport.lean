module

public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Pool
import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Desc
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Saturation
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Tensor
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Neutral
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.ProductTopology

/-!
# Calculus for degree witnesses: transport

Recovering lower rates on images and preimages, and the loss formula
for images under a span. Tensoring with clear cuts.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Room
open Sheet OAI.NumberTheory.HeckeWeil.AR Filter Topology
variable {W : Coh}
local notation "Idx" => NW × ℕ
local notation "u₀" => (NW.ul : Filter NW)
local notation "flt " μ:arg => (NW.total μ : Filter (NW × ℕ))

variable [UPTheory] {μ : Ultrafilter ℕ}
    {v w : Idx → W.G.Cut} {V Z : (limN W).Cut}

namespace Pool

/-- Proxy for an arrow with actual representatives carrying domain into domain,
between pools of same shift. -/
structure Carrier (p q : Pool W) (μ : Ultrafilter ℕ) (F : (limN W).Arr) where
  f : NW → W.N.Arr
  rep : UP.RepArr f F
  on : ∀ᶠ i in u₀, f i :ₒ p.x i ⟶ q.x i
  le : ∀ᶠ i in flt μ, (W.νη.arr (f i.1)).map (p.k i) ≤ q.k i
  shift : p.shift = q.shift

namespace Carrier

variable {p q : Pool W} {F : (limN W).Arr} (h : p.Carrier q μ F)

def image (v : Idx → W.G.Cut) : Idx → W.G.Cut :=
  fun i => (W.νη.arr (h.f i.1)).map (v i)

def pre (w : Idx → W.G.Cut) : Idx → W.G.Cut :=
  fun i => (W.νη.arr (h.f i.1)).comap (w i)

def ker (v : Idx → W.G.Cut) : Idx → W.G.Cut :=
  v ⊓ h.pre (fun _ => ⊥)

lemma shadow_image (hv : Shadow μ p.x v V) :
    Shadow μ q.x (h.image v) (F.map V) := by
  obtain ⟨u,hu,hl,ht⟩ := hv
  refine ⟨_,h.rep.map hu,?_,?_⟩
  · filter_upwards [h.on] with i hi
    rw [← hi.tgt]
    exact Arr.map_le_full ..
  · filter_upwards [h.on,hl,ht] with i hi he hg
    rw [W.νη.cut_mapT (by rwa [hi.src])]
    exact (Arr.continuous_map _ |>.tendsto _).comp hg

lemma shadow_pre (hv : Shadow μ q.x v V) :
    Shadow μ p.x (h.pre v) (F.comap V) := by
  obtain ⟨u,hu,hl,ht⟩ := hv
  refine ⟨_,h.rep.comap hu,?_,?_⟩
  · filter_upwards [h.on] with i hi
    rw [← hi.src]
    exact Arr.comap_le_full ..
  · filter_upwards [h.on,hl,ht] with i hi he hg
    rw [W.νη.cut_comapT (by rwa [hi.tgt])]
    exact (Arr.continuous_comap _ |>.tendsto _).comp hg

lemma regular_image (hv : p.Regular μ v) : q.Regular μ (h.image v) := by
  filter_upwards [total_outer.eventually h.on,h.le,hv] with i hi he hr
  rw [reg_iff] at hr
  refine ⟨hr.1.map (W.bundle_widen _) (Arr.widen_on.mpr hi), (?_ : _ ≤ _).trans he⟩
  exact Arr.map_mono _ hr.2

lemma regular_pre (hv : p.Regular μ v) (hw : q.Regular μ w) :
    p.Regular μ (v ⊓ h.pre w) := by
  filter_upwards [total_outer.eventually h.on,hv,hw] with i hi hr hs
  rw [reg_iff] at hr hs
  exact ⟨hr.1.inf (hs.1.comap (W.bundle_widen _) (Arr.widen_on.mpr hi)),
    inf_le_left.trans hr.2⟩

lemma rep_image (hv : p.Rep μ v V) : q.Rep μ (h.image v) (F.map V) :=
  ⟨h.shadow_image hv.shadow, h.regular_image hv.regular⟩

lemma rep_pre (hv : p.Rep μ v V) (hw : q.Rep μ w Z) :
    p.Rep μ (v ⊓ h.pre w) (V ⊓ F.comap Z) :=
  ⟨hv.shadow.inf (h.shadow_pre hw.shadow), h.regular_pre hv.regular hw.regular⟩

lemma balance (hv : p.Regular μ v) (hw : q.Regular μ w) :
    ∀ᶠ i in flt μ, p.degree v i + q.degree w i ≤
      p.degree (v ⊓ h.pre w) i + q.degree (w ⊔ h.image v) i := by
  filter_upwards [total_outer.eventually h.on,hv,hw] with i hi hr hs
  rw [reg_iff] at hr hs
  let g := W.νη.arr (h.f i.1)
  have hg := g.gap_map (U := v i) (by unfold g; rw [W.νη.src_arr, hi.src]; exact hr.1.le) (w i)
  rw [gap_eq_sup, gap_eq, sup_comm] at hg
  have he : len (v i) + len (w i) = len (v i ⊓ g.comap (w i)) + len (w i ⊔ g.map (v i)) := by
    linarith only [hg]
  let a := (p.x i.1).widen
  let b := (q.x i.1).widen
  have rearr (x y) :
      W.deg a x + p.shift i * len x + (W.deg b y + q.shift i * len y) =
      W.deg a x + W.deg b y + p.shift i * (len x + len y) := by rw [h.shift]; ring
  refine le_of_eq_of_le (rearr (v i) (w i)) (le_trans ?_ (rearr _ _).ge)
  rw [he]
  exact add_le_add (W.map_supermod (Arr.widen_on.mpr hi) hr.1 hs.1) le_rfl

variable (hp : p.Sound μ) (hq : q.Sound μ) {a b c : ℝ}

include hq

lemma low_pre (hv : p.Regular μ v) (hw : q.Regular μ w)
    (ha : Low (flt μ) (p.degree v) a) (hb : Low (flt μ) (q.degree w) b) :
    Low (flt μ) (p.degree (v ⊓ h.pre w)) (a+b) := by
  have hs : q.Regular μ (w ⊔ h.image v) :=
    (hw.and (h.regular_image hv)).mono fun _ hh => (hq.good _).sup hh.1 hh.2
  rw [← sub_zero (a+b)]
  exact ((ha.add hb).sub (hq.high hs)).trans
    ((h.balance hv hw).mono fun _ hh => sub_le_iff_le_add.mpr hh)

lemma rep_ker (hv : p.Rep μ v V) : p.Rep μ (h.ker v) (V ⊓ F.ker) := by
  rw [← F.comap_bot]
  exact h.rep_pre hv ⟨.bot,.of_forall fun _ => (hq.good _).bot⟩

lemma split_degree (hv : p.Regular μ v) :
    ∀ᶠ i in flt μ, p.degree v i ≤ p.degree (h.ker v) i + q.degree (h.image v) i := by
  filter_upwards [h.balance hv (w := ⊥) (.of_forall fun _ => (hq.good _).bot)] with i hi
  rw [bot_sup_eq, show q.degree ⊥ i = 0 from (hq.good i).deg_bot, add_zero] at hi
  exact hi

lemma low_image (hv : p.Regular μ v) (ha : Low (flt μ) (p.degree v) a)
    (hk : High (flt μ) (p.degree (h.ker v)) b) :
    Low (flt μ) (q.degree (h.image v)) (a-b) :=
  (ha.sub hk).trans
    ((h.split_degree hq hv).mono fun _ hh => sub_le_iff_le_add'.mpr hh)

include hp h

lemma high_of_image (hv : p.Rep μ v V) (hi : High (flt μ) (q.degree (h.image v)) b) :
    High (flt μ) (p.degree v) b := by
  rw [← zero_add b]
  exact ((hp.high (h.rep_ker hq hv).regular).add hi).trans
    (h.split_degree hq hv.regular)

lemma has_image (hv : p.Has μ V a) : q.Has μ (F.map V) a := by
  obtain ⟨v,hv,hc⟩ := hv
  rw [← sub_zero a]
  exact ⟨_, h.rep_image hv,
    h.low_image hq hv.regular hc (hp.high (h.rep_ker hq hv).regular)⟩

/-- Transport via a span. For source pool q and given representative
of cut Z, obtain representatives of the kernel and image via fraction span
p → q, p → q'. The recovered rate on the latter can
charge the degree lost on the former. -/
lemma fraction {q' : Pool W} {G : (limN W).Arr} (k : p.Carrier q' μ G)
    (hq' : q'.Sound μ)
    {D} (hd : Shadow μ p.x p.k D)
    (hw : q.Rep μ w Z) (ha : Low (flt μ) (q.degree w) a) :
    let U := D ⊓ F.comap Z
    ∃ t, q.Rep μ t (F.map (U ⊓ G.ker)) ∧
      (∀ᶠ i in flt μ, t i ≤ w i) ∧
      ∀ b, High (flt μ) (q.degree t) b → q'.Has μ (G.map U) (a-b) := by
  intro U
  have hD : p.Rep μ p.k D := ⟨hd, .of_forall fun _ => (hp.good _).top⟩
  let u := p.k ⊓ h.pre w
  have hu : p.Rep μ u U := h.rep_pre hD hw
  have hk := k.rep_ker hq' hu
  refine ⟨_, h.rep_image hk, .of_forall fun i => ?_, fun b hb => ?_⟩
  · let g := W.νη.arr (h.f i.1)
    change g.map ((_ ⊓ g.comap (w i)) ⊓ _) ≤ w i
    apply le_trans (g.map_mono (inf_le_left.trans inf_le_right))
    rw [g.map_comap]
    exact inf_le_right
  · have hl : Low (flt μ) (p.degree u) a := by
      rw [← zero_add a]
      exact h.low_pre hq hD.regular hw.regular hp.low ha
    exact ⟨_, k.rep_image hu, k.low_image hq' hu.regular hl
      (h.high_of_image hp hq hk hb)⟩

end Carrier

variable [W.Core]
/-- Tensor pool by exterior. -/
def times (p : Pool W) (y : NW → W.N.Ob) : Pool W where
  x i := p.x i * y i
  k i := p.k i * (W.νη.ob (y i.1)).full
  shift := p.shift

variable {y : NW → W.N.Ob} {Y : (limN W).Ob}

lemma _root_.OAI.NumberTheory.BSD.RADCOM.C10.Room.Shadow.times {x : NW → W.N.Ob}
    (hv : Shadow μ x v V) (hy : UP.RepOb y Y) :
    Shadow μ (fun i => x i * y i) (fun i => v i * (W.νη.ob (y i.1)).full) (V * Y.full) := by
  obtain ⟨u,hu,hl,ht⟩ := hv
  refine ⟨_,hu.mul hy.full,?_,?_⟩
  · filter_upwards [hl] with i hi
    rw [Ob.full_mul]
    exact mul_le_mul' hi le_rfl
  · filter_upwards [ht] with i hi
    rw [W.νη.cut_mul, W.νη.cut_fullT]
    exact hi.mul tendsto_const_nhds

lemma Has.times {p : Pool W} {a}
    (hv : p.Has μ V a) (hy : UP.RepOb y Y) :
    (p.times y).Has μ (V * Y.full) (a * Y.rk) := by
  obtain ⟨v,⟨hs,hv⟩,ha⟩ := hv
  refine ⟨_, ⟨hs.times hy,?_⟩,?_⟩
  · filter_upwards [hv] with i hi
    rw [reg_iff] at hi
    exact ⟨hi.1.mul (W.bundle_widen _).reg_full, mul_le_mul' hi.2 le_rfl⟩
  · refine (ha.mul (hy.rk.comp total_outer) (fun _ => Ob.rk_nonneg _)).trans ?_
    filter_upwards [hv] with i hi
    rw [reg_iff] at hi
    let b := (y i.1).widen
    let x := (p.x i.1).widen
    change (W.deg x (v i) + p.shift i * len (v i)) * (y i.1).rk ≤
      W.deg (x*b) (v i * (W.η.ob b).full) + p.shift i * len (v i * (W.η.ob b).full)
    rw [hi.1.deg_mul_full (W.bundle_widen _), Cut.len_mul hi.1.le le_rfl,
      Ob.len_full, W.rk_eta, (W.neutral_widen _).eq, W.r_widen]
    exact le_of_eq (by ring)

/-- Stable ambient pool: the setup to take images by exterior arrows. -/
structure Stable (p : Pool W) (μ : Ultrafilter ℕ) (X : (limN W).Ob) (K : (limN W).Cut) :
    Prop where
  rep : UP.RepOb p.x X
  shadow : Shadow μ p.x p.k K
  le (i) : p.k i ≤ (W.νη.ob (p.x i.1)).full
  sound {y : _} : UP.Fits NW.ul y → (p.times y).Sound μ

variable {p : Pool W} {X Y' : (limN W).Ob} {K : (limN W).Cut} {y' : NW → W.N.Ob}

omit [W.Core] in
lemma rep_eq {X₂ : (limN W).Ob} (hy : UP.RepOb y X) (hy' : UP.RepOb y' X₂) (e : X = X₂) :
    y =ᶠ[u₀] y' :=
  (UP.ob_eq hy.fits hy'.fits).mp (hy.eq.trans (e.trans hy'.eq.symm))

lemma sub_times (hy : UP.RepOb y X) (hy' : UP.RepOb y' X) :
    (p.times y).Sub (p.times y') μ 0 where
  x := (rep_eq hy hy' rfl).mono fun _ h => congrArg (_ * ·) h
  k := by
    filter_upwards [total_outer.eventually (rep_eq hy hy' rfl)] with i hi
    simp only [times,hi,le_refl]
  shift := by simp only [times,sub_self]; exact tendsto_const_nhds

variable (hp : p.Stable μ X K)

include hp

lemma Stable.carrier (hy : UP.RepOb y Y) (hy' : UP.RepOb y' Y')
    {F : (limN W).Arr} (hF : F :ₒ Y ⟶ Y') {f} (hf : UP.RepArr f F) :
    Nonempty ((p.times y).Carrier (p.times y') μ (X.id * F)) := by
  have he : ∀ᶠ i in u₀, f i :ₒ y i ⟶ y' i := by
    filter_upwards [rep_eq hf.src hy hF.src, rep_eq hf.tgt hy' hF.tgt] with i hl hr
    exact ⟨hl,hr⟩
  refine ⟨⟨_, hp.rep.id.mul hf, he.mono fun i hi =>
    (show (p.x i).id :ₒ p.x i ⟶ p.x i from ⟨rfl,rfl⟩).mul hi, ?_, rfl⟩⟩
  filter_upwards [total_outer.eventually he] with i hi
  simp only [times]
  rw [W.νη.arr_mulT, W.νη.arr_idT, ← hi.src, ← hi.tgt,
    ← W.νη.src_arr, ← W.νη.tgt_arr, Arr.map_id_mul (hp.le i) le_rfl]
  exact mul_le_mul' le_rfl (Arr.map_le_full ..)

/-- The loss formula. In a stable pool, push by any exterior arrow f. The loss
is charged to actual witnesses of the kernel intersection, spaces pointwise below
the input witness (eventually). -/
lemma Stable.image_kernel (hy : UP.RepOb y Y) (hy' : UP.RepOb y' Y')
    {f : (limN W).Arr} (hf : f :ₒ Y ⟶ Y') {a} (hv : (p.times y).Rep μ v V)
    (ha : Low (flt μ) ((p.times y).degree v) a) :
    ∃ t, (p.times y).Rep μ t (V ⊓ (X.id * f).ker) ∧
      (∀ᶠ i in flt μ, t i ≤ v i) ∧
      ∀ b, High (flt μ) ((p.times y).degree t) b →
        (p.times y').Has μ ((X.id * f).map V) (a-b) := by
  obtain ⟨s,g,hs,hg,he,hfrac⟩ := UP.exists_fraction f
  let S := UP.arr NW.ul s
  have hs' : S :ₒ S.src ⟶ Y := ⟨rfl,he.trans hf.src⟩
  have hb : UP.RepOb (fun i => (s i).src) S.src := hs.fits.rep.src
  have hr : UP.RepArr g (f ⊚ S) := ⟨hg, hfrac.symm⟩
  obtain ⟨F⟩ := hp.carrier hb hy hs' hs.fits.rep
  obtain ⟨G⟩ := hp.carrier hb hy' (hf.comp hs') hr
  have h := F.fraction (hp.sound hb.fits) (hp.sound hy.fits) G
    (hp.sound hy'.fits) (hp.shadow.times hb) hv ha
  have hV : V ≤ K * Y.full :=
    hv.shadow.le (hp.shadow.times hy)
      (hv.regular.mono fun _ hi => hi.2)
  have hm : (X.id * S).tgt = (X.id * f).src := by
    rw [Arr.tgt_mul, Arr.src_mul, hs'.tgt, hf.src]
    rfl
  have hm' : X.id * (f ⊚ S) = (X.id * f) ⊚ (X.id * S) := by
    rw [← Arr.comp_mul_comp rfl he, Arr.id_comp]
    rfl
  dsimp only at h
  rw [hm', Arr.map_comp, Arr.ker_comp hm, Arr.map_inf_comap,
    Arr.map_inf_comap, Arr.map_id_mul (hp.shadow.le_full hp.rep) le_rfl,
    Arr.map_full rfl, hs.iso.epi.im, hs'.tgt, inf_eq_right.mpr hV] at h
  exact h

lemma Stable.image (hy : UP.RepOb y Y) (hy' : UP.RepOb y' Y')
    {f : (limN W).Arr} (hf : f :ₒ Y ⟶ Y') {a} (hv : (p.times y).Has μ V a) :
    (p.times y').Has μ ((X.id * f).map V) a := by
  obtain ⟨_,hv,ha⟩ := hv
  obtain ⟨_,ht,_,h⟩ := hp.image_kernel hy hy' hf hv ha
  rw [← sub_zero a]
  exact h 0 ((hp.sound hy.fits).high ht.regular)

end Pool
end OAI.NumberTheory.BSD.RADCOM.C10.Room
