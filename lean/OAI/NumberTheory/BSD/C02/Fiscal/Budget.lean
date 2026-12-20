module
public import OAI.NumberTheory.BSD.C02.Fiscal.Issue
import OAI.NumberTheory.BSD.C02.Fiscal.Carriage
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Definition and properties of archimedean cost

Infimum of fitting budgets for some issuance. Assuming for now that
the set of such budgets is nonempty on valid configurations, we derive
most of the cost properties, in particular the sharp final-test estimate.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C02.Mill.Sun
open RankCircuits hiding Config
open Config Filter NumberField

variable {F : NF} {α β X Y : Type} [Finite α]

def Budget (R : Rot.PF F) (σ : Arch F) (x : Spec F α) (a : ℝ) : Prop :=
  ∃ v, Issued σ x v ∧ Fits R σ v a

/-- Archimedean cost. -/
def ask (R : Rot.PF F) (σ : Arch F) (x : Spec F α) : ℝ :=
  sInf {a | Budget R σ x a}

/-- Every valid configuration admits at least one budget. -/
def Solvent (R : Rot.PF F) : Prop :=
  ∀ (σ : Arch F) {α : Type} [Finite α] [Nonempty α] ⦃x : Spec F α⦄,
    x.Valid → ∃ a, Budget R σ x a

variable {R : Rot.PF F} (sol : Solvent R) {σ : Arch F} {x y : Spec F α} {a b : ℝ}

lemma Budget.weaken (h : Budget R σ x a) (hab : a ≤ b) : Budget R σ x b := by
  obtain ⟨_,hv,h⟩ := h
  exact ⟨_,hv,h.weaken hab⟩

variable [Nonempty α]

lemma Budget.nonneg (h : Budget R σ x a) (hx : x.Good) : 0 ≤ a := by
  obtain ⟨_,hv,h⟩ := h
  exact h.nonneg (hv.nonneg hx)

lemma Budget.bound (h : Budget R σ x a) (hx : x.Good) : ask R σ x ≤ a :=
  csInf_le ⟨0,fun _ ha => Budget.nonneg ha hx⟩ h

variable (σ)
include sol

lemma ask_budget (hx : x.Valid) {ε : ℝ} (hε : 0 < ε) :
    Budget R σ x (ask R σ x + ε) := by
  obtain ⟨_,ha,h⟩ := exists_lt_of_csInf_lt (sol σ hx : {a | Budget R σ x a}.Nonempty)
    (lt_add_of_pos_right _ hε)
  exact Budget.weaken ha h.le

lemma le_ask (hx : x.Valid) (h : ∀ b, Budget R σ x b → a ≤ b) :
    a ≤ ask R σ x :=
  le_csInf (sol σ hx) h

lemma ask_nonneg (hx : x.Valid) : 0 ≤ ask R σ x :=
  le_ask sol σ hx fun _ h => h.nonneg hx.good

lemma ask_mono (hx : x.Valid) (hy : y.Good) : ask R σ x ≤ ask R σ (x+y) := by
  refine le_ask sol σ (hx.add hy) ?_
  rintro b ⟨_,hu,h⟩
  obtain ⟨_,_,hu₁,hu₂,rfl⟩ := hu.split
  exact Budget.bound ⟨_,hu₁,h.mono (hu₁.nonneg hx.good)
    (le_add_of_nonneg_right (hu₂.nonneg hy))⟩ hx.good

lemma ask_free (hx : x.Valid) {p : Site} {f : α → β} (hh : x.Holds p f) :
    ask R σ (x + record p f) = ask R σ x := by
  refine le_antisymm (le_ask sol σ hx ?_) (ask_mono sol σ hx good_record)
  rintro b ⟨_,hv,h⟩
  exact Budget.bound ⟨_,hv.add (.record ..),by rwa [hv.absorb hh]⟩ hx.record.good

lemma ask_move {p q : Site} {d : ℝ} (hm : Scene.Step p q d) {f : α → β}
    (hx : (x + record p f).Valid) :
    ask R σ (x + record q f) ≤ ask R σ (x + record p f) + d * rangeLog f := by
  rw [← sub_le_iff_le_add]
  refine le_ask sol σ hx ?_
  rintro b ⟨_,hv,h⟩
  obtain ⟨_,_,hv₁,hv₂,rfl⟩ := hv.split
  have hq := ((valid_move_record q).mp hx).good
  refine sub_le_iff_le_add.mpr (Budget.bound
    ⟨_, hv₁.add (.record ..), h.pay ((hv₁.add (.record ..)).nonneg hq) (hv.nonneg hx.good) ?_⟩ hq)
  rw [add_assoc, Issued.record_iff.mp hv₂, ← step_iff_rho.mp hm]
  exact add_le_add le_rfl (stamp_move ..)

lemma ask_pull [Finite β] [Nonempty β] (hx : x.Valid) (e : β ≃ α) :
    ask R σ (pull e x) = ask R σ x := by
  have hy := hx.pull e.injective
  apply le_antisymm
  · refine le_ask sol σ hx ?_
    rintro b ⟨_,hv,h⟩
    exact Budget.bound ⟨_,hv.pull e e.surjective,(fits_pre e (hv.nonneg hx.good)).mpr h⟩ hy.good
  · refine le_ask sol σ hy ?_
    rintro b ⟨_,hu,h⟩
    obtain ⟨_,hv,rfl⟩ := hu.pull_split e e.surjective
    exact Budget.bound ⟨_,hv,(fits_pre e (hv.nonneg hx.good)).mp h⟩ hx.good

lemma ask_prod [Finite β] [Nonempty β] {y : Spec F β} (hx : x.Valid) (hy : y.Valid) :
    ask R σ (x.prod y) = ask R σ x + ask R σ y := by
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨_,hv,h⟩ := ask_budget sol σ hx (half_pos hε)
    obtain ⟨_,hw,g⟩ := ask_budget sol σ hy (half_pos hε)
    refine Budget.bound ⟨_, (hv.pull _ Prod.fst_surjective).add (hw.pull _ Prod.snd_surjective),
      (fits_prod (hv.nonneg hx.good) (hw.nonneg hy.good)).mpr ⟨_,_,h,g,?_⟩⟩ (hx.prod hy).good
    rw [add_add_add_comm, add_halves]
  · refine le_ask sol σ (hx.prod hy) ?_
    rintro b ⟨_,hu,h⟩
    obtain ⟨_,_,hu₁,hu₂,rfl⟩ := hu.split
    obtain ⟨_,hv,rfl⟩ := hu₁.pull_split _ Prod.fst_surjective
    obtain ⟨_,hw,rfl⟩ := hu₂.pull_split _ Prod.snd_surjective
    obtain ⟨_,_,hv',hw',hb⟩ := (fits_prod (hv.nonneg hx.good) (hw.nonneg hy.good)).mp h
    exact (add_le_add (Budget.bound ⟨_,hv,hv'⟩ hx.good)
      (Budget.bound ⟨_,hw,hw'⟩ hy.good)).trans hb

lemma ask_held (hx : x.Valid) {z : Sensor F α} (hz : 0 ≤ z.size)
    (hh : x.Holds (scene.core z.plus) z.read)
    {B : ℝ} (hB : 1 ≤ B) (hb : ∀ i, B + Real.log (max 1 ‖σ (z.read i)‖) ≤ z.size * z.band.a) :
    ask R σ (x + sensor z) ≤ ask R σ x + 100 * Real.exp (-B) / z.band.a := by
  rw [← sub_le_iff_le_add]
  refine le_ask sol σ hx ?_
  rintro b ⟨_,hv,h⟩
  have hu := hv.add (.sensor σ z le_rfl)
  have hgood := hx.good.add (good_sensor.mpr hz)
  refine sub_le_iff_le_add.mpr (Budget.bound
    ⟨_,hu,h.pay (hu.nonneg hgood) (hv.nonneg hx.good) ?_⟩ hgood)
  apply (add_le_add le_rfl (Echo.net_held σ z hB hb)).trans
  rw [← add_assoc, hv.absorb hh]

omit sol in
lemma ask_cert (R : Rot.PF F) (σ : Arch F) {I : Type} [Fintype I]
    {b : I → Band} {z : I → α → 𝓞 F} {u : α → β} {d : ℝ}
    (hd : 0 < d) (c : Cert b z u σ d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s : ℝ in atTop,
      ask R σ (cluster scene b z s + record (scene.core d) u)
        ≤ s * (Real.log (Nat.card α) + ∑ i, (b i).rate) + d * rangeLog u + c.bound + ε := by
  filter_upwards [eventually_ge_atTop (0 : ℝ), Echo.net_cert hd c hε] with s hs h
  have hv : Issued σ (cluster scene b z s + record (scene.core d) u)
      (stamp 0 id + stamp (scene.core (-s)) id + (∑ i, Echo.net σ ⟨b i,z i,0,s⟩ 0)
        + stamp (scene.core d) u) :=
    .add (.add (.add (.record ..) (.record ..)) (.sum fun _ => .sensor _ _ le_rfl)) (.record ..)
  have hg : Config.Good (cluster (O := .cash F) scene b z s + record (scene.core d) u) := by
    simp [cluster,hs]
  refine Budget.bound ⟨_,hv,?_⟩ hg
  simpa only [zero_add] using (fits_stamp_id R σ 0).pay (hv.nonneg hg) (stamp_nonneg ..) h

variable [Rot.WarmConvexAPI]

lemma ask_convex {z : Spec F α} (hx : x.Valid) (hy : y.Valid)
    {r : ℝ} (hr : r ∈ Set.Icc 0 1) (hz : Mix r x y z) :
    ask R σ z ≤ blend r (ask R σ x) (ask R σ y) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨_,hv,h⟩ := ask_budget sol σ hx hε
  obtain ⟨_,hw,g⟩ := ask_budget sol σ hy hε
  obtain ⟨_,hu,hp⟩ := mix_issued hr hz hv hw
  have hgood := hz.good hr hx.good hy.good
  have hb := Budget.bound ⟨_,hu,hp.fits hr (hv.nonneg hx.good) (hw.nonneg hy.good)
    (hu.nonneg hgood) h g⟩ hgood
  rwa [blend_add, blend_self] at hb

omit sol [Finite α] [Nonempty α] [Rot.WarmConvexAPI] in
private lemma mix_shift (x : Spec F α) (r c d : ℝ) :
    Mix r (Config.shift c x) (Config.shift d x) (Config.shift (blend r c d) x) := by
  have ht e : (1-r)*e+r*e = e := blend_self ..
  have hs e : (1-r)*(e+c)+r*(e+d) = e+blend r c d :=
    (blend_add ..).trans (by rw [blend_self])
  induction x using Config.induction_on with
  | zero => simp only [map_zero]; exact .refl _
  | add _ _ h g => simpa using h.add g
  | record p f =>
    simp only [shift_record]; apply Mix.record
    simpa only [hs, Scene.shift] using Scene.Mix.horiz p.2 r (p.1+c) (p.1+d)
  | mask =>
    rw [shift_mask, shift_mask, shift_mask]
    convert Mix.mask using 1
    rw [ht,hs]
  | matrix =>
    rw [shift_matrix, shift_matrix, shift_matrix]
    convert Mix.matrix using 1
    rw [ht,hs]

lemma ask_shift (hx : x.Valid) (d : ℝ) (hb : ∃ B, ∀ c, ask R σ (Config.shift c x) ≤ B) :
    ask R σ (Config.shift d x) = ask R σ x := by
  let f c := ask R σ (Config.shift c x)
  have hb' : BddAbove (Set.range f) := by
    obtain ⟨B,hB⟩ := hb
    exact ⟨B,Set.forall_mem_range.mpr hB⟩
  have e c : f c = ⨆ i, f i := by
    have h : (⨆ i, f i) ≤ blend (1/2) (f c) (⨆ i, f i) := by
      refine ciSup_le fun i => ?_
      have hr : (1/2:ℝ) ∈ Set.Icc 0 1 := by constructor <;> norm_num
      have hz := mix_shift x (1/2) c (2*i-c)
      rw [show blend (1/2) c (2*i-c) = i by unfold blend; ring] at hz
      exact (ask_convex sol σ ((valid_shift _).mpr hx) ((valid_shift _).mpr hx) hr hz).trans
        (blend_mono hr le_rfl (le_ciSup hb' _))
    unfold blend at h
    cash only [h, le_ciSup hb' c]
  exact ((e d).trans (e 0).symm).trans (by simp [f])

variable [Finite Y] [Nonempty Y]

def delta (R : Rot.PF F) (σ : Arch F) (x : Spec F α) (f : α → X) (T : Spec F (X × Y)) (s : ℝ) :=
  ask R σ (pull (@Prod.fst α Y) x + pull (Prod.map f id) (scale s T)) - ask R σ x

omit sol [Rot.WarmConvexAPI] in
private lemma extend_budget (hx : x.Valid) {f : α → X} (hf : x.Holds 0 f)
    (h : Budget R σ x a) :
    ∃ v, Issued σ (pull (@Prod.fst α Y) x) v ∧ Fits R σ (v + stamp 0 (Prod.map f id)) a := by
  obtain ⟨u,hu,hfit⟩ := h
  refine ⟨_,hu.pull _ Prod.fst_surjective,?_⟩
  have e :
      pre (@Prod.fst α Y) u + stamp 0 (Prod.map f id) =
      pre Prod.fst u + pre Prod.snd (stamp 0 id) := by
    have hs := stamp_pair 0 (f ∘ @Prod.fst α Y) (id ∘ Prod.snd)
    change _ = stamp 0 (Prod.map f id) at hs
    rw [← hs, ← pre_stamp, ← pre_stamp, ← add_assoc, ← map_add, hu.absorb hf]
  rw [e]
  exact (fits_prod (hu.nonneg hx.good) (stamp_nonneg ..)).mpr
    ⟨_,_,hfit,fits_stamp_id ..,by rw [add_zero]⟩

/-- Sharp final-test estimate. -/
lemma ask_sharp (T : Spec F (X × Y)) (hT : T.Final) :
    ∃ C : ℝ, ∀ᶠ s in atTop, ∀ r : ℝ, 1 ≤ r →
      ∀ {γ : Type} [Finite γ] [Nonempty γ] (x : Spec F γ) (f : γ → X),
      x.Valid → x.Holds 0 f →
      (pull (@Prod.fst γ Y) x + pull (Prod.map f id) T).Valid →
      delta R σ x f T s ≤ (delta R σ x f T (r*s) + C) / r + charge σ T := by
  obtain ⟨C,hC⟩ := final_issued σ T hT
  refine ⟨C,?_⟩
  filter_upwards [hC, eventually_ge_atTop (0 : ℝ)] with s hfin hs r hr γ _ _ x f hx hf hv
  let bg := pull (@Prod.fst γ Y) x
  have hbg : bg.Good := (good_pull _).mpr hx.good
  let finalCfg t := pull (Prod.map f id) (scale t T)
  have valid {t} (ht : 0 ≤ t) : (bg + finalCfg t).Valid := by
    refine ⟨?_, hbg.add ((good_pull _).mpr (hT.good.scale ht))⟩
    simpa only [bg, finalCfg, sep_iff, same_add, same_pull, same_scale] using hv.sep
  have hr' := one_pos.trans_le hr
  have hm : r⁻¹ ∈ Set.Icc 0 1 := ⟨by positivity, inv_le_one_of_one_le₀ hr⟩
  have vs := valid hs
  have vr := valid (mul_nonneg hr'.le hs)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  -- Stand-alone budget extended at zero; and budget including final test at scale r*s.
  obtain ⟨u₀,hu₀,h₀⟩ := extend_budget (Y := Y) σ hx hf (ask_budget sol σ hx hε)
  obtain ⟨_,huv,h₁⟩ := ask_budget sol σ vr hε
  obtain ⟨u₁,v₁,hu₁,hv₁,rfl⟩ := huv.split

  -- Path of background bookings plus plain final-test path.
  obtain ⟨u,hu,pu⟩ := mix_issued hm (Mix.refl bg) hu₀ hu₁
  obtain ⟨p₀,p₁,p,w,pp,i,j,k,hstart,hend,hw,hedge⟩ := hfin hr' (Prod.map f id) hv₁
  have n₀ := add_nonneg (hu₀.nonneg hbg) i
  have n₁ := add_nonneg (hu₁.nonneg hbg) j
  have n := add_nonneg (hu.nonneg hbg) k
  have mid := (pu.add pp).fits hm n₀ n₁ n
    (h₀.mono n₀ (add_le_add le_rfl hstart))
    (h₁.pay (b := C) n₁ (huv.nonneg vr.good) (by rw [add_assoc]; exact add_le_add le_rfl hend))

  -- Change plain booking to actual.
  have act := mid.pay (b := charge σ T) ((hu.add hw).nonneg vs.good) n
    (by rw [add_assoc]; exact add_le_add le_rfl hedge)
  have est := Budget.bound ⟨_,hu.add hw,act⟩ vs.good
  unfold blend bg finalCfg at est
  unfold delta
  cash only [est]

end OAI.NumberTheory.BSD.C02.Mill.Sun
