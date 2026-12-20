module

public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Trial
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Map
import OAI.NumberTheory.BSD.RADCOM.Pressure.Basic

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Room
open Sheet OAI.NumberTheory.HeckeWeil.AR Filter Topology
variable {W : Coh}
local notation "Idx" => NW × ℕ
local notation "u₀" => (NW.ul : Filter NW)
local notation "flt " μ:arg => (NW.total μ : Filter (NW × ℕ))

section
variable {ι : Type*}

/-- Minorize by a convergent sequence; for degree liminf. -/
def Low (l : Filter ι) (f : ι → ℝ) (c : ℝ) : Prop :=
  ∃ g, Tendsto g l (𝓝 c) ∧ ∀ᶠ i in l, g i ≤ f i

/-- Majorize by a convergent sequence. -/
def High (l : Filter ι) (f : ι → ℝ) (c : ℝ) : Prop :=
  ∃ g, Tendsto g l (𝓝 c) ∧ ∀ᶠ i in l, f i ≤ g i

variable {l : Filter ι} {f g : ι → ℝ} {a b : ℝ}

lemma Low.of_tendsto (hf : Tendsto f l (𝓝 a)) : Low l f a :=
  ⟨f, hf, .of_forall fun _ => le_rfl⟩

lemma High.of_tendsto (hf : Tendsto f l (𝓝 a)) : High l f a :=
  ⟨f, hf, .of_forall fun _ => le_rfl⟩

lemma Low.trans (h : Low l f a) (he : ∀ᶠ i in l, f i ≤ g i) : Low l g a := by
  obtain ⟨k,hk,h⟩ := h
  exact ⟨k,hk,(h.and he).mono fun _ ⟨x,y⟩ => le_trans x y⟩

lemma Low.add (h : Low l f a) (hg : Low l g b) :
    Low l (fun i => f i + g i) (a+b) := by
  obtain ⟨k,hk,h⟩ := h
  obtain ⟨m,hm,j⟩ := hg
  exact ⟨_, hk.add hm, (h.and j).mono fun _ ⟨x,y⟩ => add_le_add x y⟩

lemma Low.sub (h : Low l f a) (hg : High l g b) :
    Low l (fun i => f i - g i) (a-b) := by
  obtain ⟨k,hk,h⟩ := h
  obtain ⟨m,hm,j⟩ := hg
  exact ⟨_, hk.sub hm, (h.and j).mono fun _ ⟨x,y⟩ => sub_le_sub x y⟩

lemma High.trans (h : High l f a) (he : ∀ᶠ i in l, f i ≥ g i) : High l g a := by
  obtain ⟨k,hk,h⟩ := h
  exact ⟨k,hk,(h.and he).mono fun _ ⟨x,y⟩ => le_trans y x⟩

lemma High.add (h : High l f a) (hg : High l g b) :
    High l (fun i => f i + g i) (a+b) := by
  obtain ⟨k,hk,h⟩ := h
  obtain ⟨m,hm,j⟩ := hg
  exact ⟨_, hk.add hm, (h.and j).mono fun _ ⟨x,y⟩ => add_le_add x y⟩

lemma High.sub (h : High l f a) (hg : Low l g b) :
    High l (fun i => f i - g i) (a-b) := by
  obtain ⟨k,hk,h⟩ := h
  obtain ⟨m,hm,j⟩ := hg
  exact ⟨_, hk.sub hm, (h.and j).mono fun _ ⟨x,y⟩ => sub_le_sub x y⟩

lemma Low.mono (h : Low l f a) (le : b ≤ a) : Low l f b := by
  rw [← sub_sub_cancel a b]
  exact (h.sub (.of_tendsto tendsto_const_nhds)).trans
    (.of_forall fun _ => sub_le_self _ (sub_nonneg.mpr le))

lemma Low.mul (h : Low l f a) (hg : Tendsto g l (𝓝 b)) (pos : ∀ i, 0 ≤ g i) :
    Low l (fun i => f i * g i) (a*b) := by
  obtain ⟨k,hk,h⟩ := h
  exact ⟨_, hk.mul hg, h.mono fun _ x => mul_le_mul_of_nonneg_right x (pos _)⟩

lemma low_iff : Low l f a ↔ ∀ b < a, ∀ᶠ i in l, b < f i := by
  refine ⟨fun ⟨_,hk,h⟩ b hb =>
    ((hk.eventually (lt_mem_nhds hb)).and h).mono fun _ ⟨x,y⟩ => x.trans_le y,
    fun h => ⟨fun i => min a (f i), ?_, .of_forall fun _ => min_le_right ..⟩⟩
  exact tendsto_order.2 ⟨fun b hb => (h b hb).mono fun _ hi => lt_min hb hi,
    fun _ hb => .of_forall fun _ => lt_of_le_of_lt (min_le_left ..) hb⟩

lemma Low.le [l.NeBot] (h : Low l f a) (hb : High l f b) : a ≤ b := by
  obtain ⟨k,hk,h⟩ := h
  obtain ⟨m,hm,j⟩ := hb
  exact le_of_tendsto_of_tendsto hk hm ((h.and j).mono fun _ ⟨x,y⟩ => x.trans y)

end

variable [UPTheory]

abbrev limN (W : Coh) := UP NW.ul (fun _ => W.N)
/-- Proxy for a limit cut, approximated already at each inner index
by a clear cut within the host. -/
def Shadow (μ : Ultrafilter ℕ) (x : NW → W.N.Ob) (v : Idx → W.G.Cut)
    (V : (limN W).Cut) : Prop :=
  ∃ u, UP.RepCut u V ∧ (∀ᶠ i in u₀, u i ≤ (x i).full) ∧
    ∀ᶠ i in u₀, Tendsto (fun j => v (i,j)) μ (𝓝 (W.νη.cut (u i)))

/-- A host, domain and shift for recovery. -/
structure Pool (W : Coh) where
  x : NW → W.N.Ob
  k : Idx → W.G.Cut
  shift : Idx → ℝ

namespace Pool

def D (p : Pool W) (i : Idx) : Deg W.G.Cut ℝ :=
  ((W.D (p.x i.1).widen).restrict (· ≤ p.k i)).shift (p.shift i)

def Regular (p : Pool W) (μ : Ultrafilter ℕ) (v : Idx → W.G.Cut) : Prop :=
  ∀ᶠ i in flt μ, (p.D i).Reg (v i)

def degree (p : Pool W) (v : Idx → W.G.Cut) : Idx → ℝ :=
  fun i => (p.D i).deg (v i)

structure Rep (p : Pool W) (μ : Ultrafilter ℕ) (v : Idx → W.G.Cut)
    (V : (limN W).Cut) : Prop where
  shadow : Shadow μ p.x v V
  regular : p.Regular μ v

def Has (p : Pool W) (μ : Ultrafilter ℕ) (V : (limN W).Cut) (d : ℝ) : Prop :=
  ∃ v, p.Rep μ v V ∧ Low (NW.total μ) (p.degree v) d

/-- Healthy ambient pool. -/
structure Sound (p : Pool W) (μ : Ultrafilter ℕ) : Prop where
  good (i) : (p.D i).FullOn (p.k i)
  high {v} : p.Regular μ v → High (NW.total μ) (p.degree v) 0
  low : Low (NW.total μ) (p.degree p.k) 0

end Pool

variable {μ : Ultrafilter ℕ} {x y : NW → W.N.Ob} {v w : Idx → W.G.Cut}
    {V Z : (limN W).Cut}

omit [UPTheory] in
lemma total_outer : Tendsto Prod.fst (flt μ) u₀ :=
  tendsto_iff_forall_eventually_mem.mpr fun _ hs =>
    fubiniOn.eventually.mpr (Eventually.mono hs fun _ h => .of_forall fun _ => h)


omit [UPTheory] in
lemma reflect_cut {x : W.N.Ob} {a b : W.N.Cut} (ha : a ≤ x.full) (hb : b ≤ x.full)
    (h : W.νη.cut a ≤ W.νη.cut b) : a ≤ b :=
  W.νη.reflects_of_length.le_of (W.νη.dom_all _) ha hb h

namespace Shadow

lemma len (h : Shadow μ x v V) :
    Tendsto (fun i => len (v i)) (flt μ) (𝓝 (len V)) := by
  obtain ⟨a,ha,hb,hc⟩ := h
  refine fubiniOn.tendsto ?_ ha.len
  filter_upwards [hb,hc] with i hi hj
  rw [← W.νη.len_cut (W.νη.dom_all _) hi]
  exact hj.len

lemma host (h : Shadow μ x v V) (he : x =ᶠ[u₀] y) : Shadow μ y v V := by
  obtain ⟨a,ha,hb,hc⟩ := h
  exact ⟨a,ha,(hb.and he).mono fun _ ⟨hi,e⟩ => e ▸ hi, hc⟩

lemma le_full (h : Shadow μ x v V) {X : (limN W).Ob} (hx : UP.RepOb x X) : V ≤ X.full := by
  obtain ⟨_,ha,hb,-⟩ := h
  exact ha.le hx.full hb

lemma bot : Shadow μ x (fun _ => ⊥) ⊥ :=
  ⟨_, .bot, .of_forall (fun _ => bot_le),
    .of_forall (fun _ => by rw [W.νη.cut_bot]; exact tendsto_const_nhds)⟩

variable (hv : Shadow μ x v V) (hw : Shadow μ x w Z)
include hv hw

lemma le (h : ∀ᶠ i in flt μ, v i ≤ w i) : V ≤ Z := by
  obtain ⟨a,ha,hax,hav⟩ := hv
  obtain ⟨b,hb,hbx,hbw⟩ := hw
  apply ha.le hb
  filter_upwards [hax,hbx,hav,hbw,fubiniOn.eventually.mp h] with i h₁ h₂ h₃ h₄ h₅
  exact reflect_cut h₁ h₂ (le_of_tendsto_of_tendsto h₃ h₄ h₅)

lemma inf : Shadow μ x (fun i => v i ⊓ w i) (V ⊓ Z) := by
  obtain ⟨a,ha,hax,hav⟩ := hv
  obtain ⟨b,hb,hbx,hbw⟩ := hw
  refine ⟨_,ha.inf hb,hax.mono (fun _ h => inf_le_left.trans h),?_⟩
  filter_upwards [hax,hbx,hav,hbw] with i h₁ h₂ h₃ h₄
  rw [W.νη.cut_inf (W.νη.dom_all _) h₁ h₂]
  exact h₃.inf_nhds h₄

lemma sup : Shadow μ x (fun i => v i ⊔ w i) (V ⊔ Z) := by
  obtain ⟨a,ha,hax,hav⟩ := hv
  obtain ⟨b,hb,hbx,hbw⟩ := hw
  refine ⟨_,ha.sup hb,(hax.and hbx).mono (fun _ h => sup_le h.1 h.2),?_⟩
  filter_upwards [hav,hbw] with i h₃ h₄
  rw [W.νη.cut_sup]
  exact h₃.sup_nhds h₄

end Shadow

namespace Pool
variable {p q : Pool W} {a b d : ℝ}

omit [UPTheory] in
lemma reg_iff {i u} :
    (p.D i).Reg u ↔ W.Reg (p.x i.1).widen u ∧ u ≤ p.k i := Iff.rfl

lemma Has.weaken (h : p.Has μ V a) (hle : b ≤ a) : p.Has μ V b := by
  obtain ⟨v,hv,hd⟩ := h
  exact ⟨v,hv,hd.mono hle⟩

namespace Sound
variable (hp : p.Sound μ)
include hp

lemma top (h : Shadow μ p.x p.k V) : p.Has μ V 0 :=
  ⟨p.k, ⟨h,.of_forall fun _ => (hp.good _).top⟩, hp.low⟩

lemma bot : p.Has μ ⊥ 0 :=
  ⟨fun _ => ⊥, ⟨Shadow.bot, .of_forall fun _ => (hp.good _).bot⟩,
    ⟨fun _ => 0, tendsto_const_nhds, .of_forall fun _ => (hp.good _).deg_bot.ge⟩⟩

lemma inf_sup (hv : p.Has μ V a) (hw : p.Has μ Z b) :
    p.Has μ (V ⊓ Z) (a+b) ∧ p.Has μ (V ⊔ Z) (a+b) := by
  obtain ⟨v,⟨hvr,hv⟩,ha⟩ := hv
  obtain ⟨w,⟨hwr,hw⟩,hb⟩ := hw
  have hi : p.Regular μ (v ⊓ w) :=
    (hv.and hw).mono fun _ h => (hp.good _).inf h.1 h.2
  have hs : p.Regular μ (v ⊔ w) :=
    (hv.and hw).mono fun _ h => (hp.good _).sup h.1 h.2
  have h : Low (flt μ) (fun i => p.degree (v ⊓ w) i + p.degree (v ⊔ w) i) (a+b) :=
    (ha.add hb).trans ((hv.and hw).mono fun _ h => (hp.good _).supermod h.1 h.2)
  rw [← sub_zero (a+b)]
  exact ⟨⟨_, ⟨hvr.inf hwr,hi⟩, (h.sub (hp.high hs)).trans
      (.of_forall fun _ => (add_sub_cancel_right ..).le)⟩,
    ⟨_, ⟨hvr.sup hwr,hs⟩, (h.sub (hp.high hi)).trans
      (.of_forall fun _ => (add_sub_cancel_left ..).le)⟩⟩

end Sound

/-- Narrower pool, with converging shift difference. -/
structure Sub (p q : Pool W) (μ : Ultrafilter ℕ) (d : ℝ) : Prop where
  x : p.x =ᶠ[u₀] q.x
  k : ∀ᶠ i in flt μ, p.k i ≤ q.k i
  shift : Tendsto (fun i => p.shift i - q.shift i) (flt μ) (𝓝 d)

namespace Sub
variable (h : p.Sub q μ d)
include h

lemma up (hv : p.Rep μ v V) : q.Rep μ v V := by
  refine ⟨hv.shadow.host h.x, ?_⟩
  filter_upwards [hv.regular, total_outer.eventually h.x, h.k] with i hi he hk
  rw [reg_iff, ← he]
  exact ⟨hi.1, hi.2.trans hk⟩

lemma restrict (hv : q.Rep μ v V) (hle : ∀ᶠ i in flt μ, v i ≤ p.k i) :
    p.Rep μ v V := by
  refine ⟨hv.shadow.host h.x.symm, ?_⟩
  filter_upwards [hv.regular, total_outer.eventually h.x, hle] with i hi he hk
  rw [reg_iff, he]
  exact ⟨hi.1, hk⟩

lemma diff (hv : p.Rep μ v V) :
    Tendsto (fun i => p.degree v i - q.degree v i) (flt μ) (𝓝 (d * len V)) := by
  refine (h.shift.mul hv.shadow.len).congr' ?_
  filter_upwards [total_outer.eventually h.x] with i he
  change _ = (W.deg (p.x i.1).widen (v i) + p.shift i * len (v i)) -
    (W.deg (q.x i.1).widen (v i) + q.shift i * len (v i))
  rw [he, add_sub_add_left_eq_sub, sub_mul]

lemma low (hv : p.Rep μ v V) (hl : Low (flt μ) (p.degree v) a) :
    Low (flt μ) (q.degree v) (a - d * len V) :=
  (hl.sub (.of_tendsto (h.diff hv))).trans (.of_forall fun _ => (sub_sub_cancel ..).le)

lemma high (hv : p.Rep μ v V) (hl : High (flt μ) (p.degree v) a) :
    High (flt μ) (q.degree v) (a - d * len V) :=
  (hl.sub (.of_tendsto (h.diff hv))).trans (.of_forall fun _ => (sub_sub_cancel ..).ge)

end Sub

lemma Sub.move (h : p.Sub q μ 0) (hv : p.Has μ V a) : q.Has μ V a := by
  obtain ⟨v,hv,hc⟩ := hv
  exact ⟨v,h.up hv, by simpa using h.low hv hc⟩

lemma Sub.clamp (h : p.Sub q μ 0) (hp : p.Sound μ) (hq : q.Sound μ)
    {K} (hk : Shadow μ p.x p.k K) (hv : q.Has μ V a) (hle : V ≤ K) :
    p.Has μ V a := by
  obtain ⟨v,hv,hc⟩ := hv
  have hr : p.Rep μ p.k K := ⟨hk, .of_forall fun _ => (hp.good _).top⟩
  have hk' := h.up hr
  have hkq : Low (flt μ) (q.degree p.k) 0 := by simpa using h.low hr hp.low
  have hi : p.Rep μ (v ⊓ p.k) V := by
    apply h.restrict _ (.of_forall fun _ => inf_le_right)
    refine ⟨?_, (hv.regular.and hk'.regular).mono fun _ g => (hq.good _).inf g.1 g.2⟩
    rw [← inf_eq_left.mpr hle]
    exact hv.shadow.inf hk'.shadow
  have hs : q.Regular μ (v ⊔ p.k) :=
    (hv.regular.and hk'.regular).mono fun _ g => (hq.good _).sup g.1 g.2
  have had : Low (flt μ) (q.degree (v ⊓ p.k)) (a+0-0) :=
    ((hc.add hkq).sub (hq.high hs)).trans ((hv.regular.and hk'.regular).mono fun _ g =>
      sub_le_iff_le_add.mpr ((hq.good _).supermod g.1 g.2))
  refine ⟨_,hi,?_⟩
  rw [show a = 0 * len V + (a+0-0) by ring]
  exact ((Low.of_tendsto (h.diff hi)).add had).trans
    (.of_forall fun _ => (sub_add_cancel ..).le)

end Pool
end OAI.NumberTheory.BSD.RADCOM.C10.Room
