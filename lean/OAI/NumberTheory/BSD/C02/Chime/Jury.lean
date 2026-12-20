module

public import OAI.NumberTheory.BSD.C02.Chime.Spread
public import OAI.NumberTheory.BSD.C02.Chime.Plate
public import OAI.NumberTheory.BSD.C02.Chime.Outcome
import OAI.NumberTheory.BSD.C02.Chime.Hot
import OAI.NumberTheory.BSD.C02.Fiscal.Nonarch

/-!
# Laws of the nonarchimedean prices

We show these are given by limits of actual settlement costs. All use of
these limits is for valid configurations, where the costs (at each sample)
are uniformly bounded. The axioms follow uniformly for any such prices.
-/

@[expose] public section
noncomputable section
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.RankCircuits (Band Sensor Scene Cp Mean)
open OAI.NumberTheory.RankCircuits.Bose OAI.NumberTheory.RankCircuits.Aero
open Filter OAI.NumberTheory.ExtendedRiemannHypothesis

namespace OAI.NumberTheory.BSD.C02
open Mill

variable {K L α : Type} [Field K] [Field L]

abbrev Rot.NA.counter {v : AbsoluteValue L ℝ} (A : Rot.NA v) : Chime.Counter L where
  W := A.W
  v := v
  P := A.price
  metric x y := by rw [← A.pair,Price.d]; congr 1; ext; simp

namespace Chime

local notation "Tab" => Config (Objects.cash K) scene K

variable {I : ℕ+ → Type}

structure Jury (q : Quote K) (σ : K →+* L) (m : ∀ t, Mean (I t))
    (r : ∀ t, I t → Counter L) (l : L → ℝ) : Prop where
  judge {α : Type} [Finite α] [Nonempty α] {x : Tab α} (hx : x.Valid) :
    Judged m (fun t i => cost ((r t i).basket σ t x)) (q.cost x)
  thermal (t i) : (r t i).Thermal t l
  space (t i) : SpaceEnough (r t i).v
  shift (t i d) : (r t i).P.Extends (shift d) (r t i).P

namespace Jury

variable {q : Quote K} {σ : K →+* L} {m : ∀ t, Mean (I t)}
  {r : ∀ t, I t → Counter L} {l : L → ℝ} (J : Jury q σ m r l)

include J

open Mill.Config

lemma cost_mask [Finite α] [Nonempty α] {x : Tab α} (hx : x.Valid) (b f c) :
    q.cost (x + mask b f c 0) = q.cost (x + record (scene.core c) f) := by
  have h := J.judge (hx.add (good_mask (b:=b) (f:=f) (c:=c) |>.mpr le_rfl))
  have k := J.judge (hx.record (p:=scene.core c) (f:=f))
  apply le_antisymm
  · refine h.mono k (.of_forall fun t i => cost_mono ?_)
    rw [map_add,map_add,Counter.basket_record]
    exact add_le_add le_rfl ((r t i).mask_le ..)
  · apply k.mono_approx h
    intro ε he
    filter_upwards [Counter.mask_recover σ b f c l he] with t ht i
    rw [← cost_coin,map_add,map_add (Counter.basket _ _ _),Counter.basket_record,add_assoc]
    exact cost_mono (add_le_add le_rfl (ht _ (J.thermal t i)))

lemma laws : q.Laws where
  nonneg hx := by
    obtain ⟨b,_,h⟩ := Counter.cost_bounds σ hx
    exact (Judged.const 0).mono (J.judge hx)
      (h.mono fun _ ht i => by rw [EReal.coe_zero]; exact (ht _).1)
  prod hx hy := by
    refine (J.judge (hx.prod hy)).eq ((J.judge hx).add (J.judge hy)) ?_
    exact .of_forall fun _ _ => by rw [Config.prod,map_add,Counter.basket_pull,Counter.basket_pull,cost_prod]

  pull hx e := (J.judge (hx.pull e.injective)).eq (J.judge hx)
    (.of_forall fun _ _ => by rw [Counter.basket_pull,cost_equiv])
  mono hx hy := (J.judge hx).mono (J.judge (hx.add hy))
    ((Counter.eventually_nn σ hy).mono fun _ ht i =>
      cost_mono (by rw [map_add]; exact le_add_of_nonneg_right (ht _)))
  free := fun hx => fun h =>
    (J.judge hx.record).eq (J.judge hx) (.of_forall fun t i => by
      rw [map_add,Counter.basket_record, ((r t i).basket_held σ t h).eq])
  shift hx c := by
    refine (J.judge ((valid_shift c).mpr hx)).eq (J.judge hx) (.of_forall fun t i => ?_)
    rename_i x
    obtain ⟨a,h,k⟩ := plate_shift σ t c x
    rw [k.cost,h.cost]
    exact Price.Extends.sector (J.shift t i _) a.few a.isScore _
  convex := fun hx hy => fun ht hz => by
    refine (J.judge (hz.valid ht hx hy)).mono
      (((J.judge hx).mul _).add ((J.judge hy).mul _)) (.of_forall fun t i => ?_)
    obtain ⟨a,b,c,ha,hb,hc,h⟩ := plate_mix σ t ht hz
    rw [hc.cost,ha.cost,hb.cost]
    exact (r t i).path_price (h.maps _) ht
  move := fun h => fun hx => by
    refine (J.judge ((valid_move_record _).mp hx)).mono
      ((J.judge hx).add (.const _)) (.of_forall fun t i => ?_)
    rw [← cost_coin,map_add,map_add (Counter.basket _ _ _),Counter.basket_record,Counter.basket_record,
      add_assoc, ← step_iff_rho.mp h]
    exact cost_mono (add_le_add le_rfl ((r t i).move_stamp ..))

  diag := fun β => fun a => fun hs => by
    refine (J.judge ?_).eq (.const _) (.of_forall fun t i => ?_)
    · classical
      obtain ⟨p,hp⟩ := hs
      rw [← Finset.add_sum_erase _ _ hp]
      exact valid_id.add (by simp)
    · simp only [map_sum,Counter.basket_record]
      exact (r t i).cost_stamps_diag (rho_apt a) hs β
  pair := fun _ => fun h =>
    (J.judge valid_id.record).eq (.const _) (.of_forall fun _ _ => by
      rw [map_add,Counter.basket_record,Counter.basket_record, ← step_iff_rho.mp h,
        Counter.cost_stamps_pair])
  copy := fun hx a => fun hs hr => fun h => by
    refine (J.judge (hx.add (by simp))).mono ((J.judge hx).add (.const _))
      (.of_forall fun t i => ?_)
    rw [← cost_coin,map_add,map_sum]
    simp only [Counter.basket_record]
    exact cost_mono ((hand_sum fun _ hp => (r t i).basket_held σ t (h _ hp)).pay
      ((r t i).copy (rho_apt a) hs hr (J.space ..) _))
  held_sensor := fun hx => fun hz h =>
    (J.judge (hx.add (good_sensor.mpr hz))).eq (J.judge hx) (.of_forall fun t i =>
      let k := (r t i).sensor_bounds σ t hz
      by rw [map_add, (((r t i).basket_held σ t h).free k.1 k.2).eq])
  mask_zero := J.cost_mask
  collapsed := fun hx _ => fun h =>
    (J.judge (hx.add (good_matrix.mpr le_rfl))).eq (J.judge hx) (.of_forall fun t i => by
      rw [map_add,matrix,Counter.basket_matrix _ _ _ _ rfl]
      exact congrArg _ ((r t i).basket_held σ t h).eq)

end Jury

lemma cold_jury [Infinite K] (C : Rot.Cold K) (m : ∀ t, Mean (I t)) :
    Jury C.offer (.id K) m (fun _ _ => C.toNA.counter) (fun _ => 0) where
  thermal t _ x := by
    change Real.log (trivAV K x) = _
    rw [trivAV_apply]
    split <;> simp
  space _ _ := .inr ⟨inferInstance,fun _ => trivAV_eq_one⟩
  shift _ _ d := C.val_shift d
  judge := by
    intro α _ _ x hx
    obtain ⟨b,hb,h⟩ := Counter.cost_bounds (.id K) hx
    let f : ℕ+ → EReal := fun t => cost (C.toNA.counter.basket (.id K) t x)
    have hh : ∀ᶠ t in divF, ∀ _ : I t, -(b:EReal) ≤ f t ∧ f t ≤ b :=
      h.mono fun _ ht _ => ⟨le_trans
        (by rw [← EReal.coe_neg]; exact EReal.coe_nonpos.mpr (neg_nonpos.mpr hb))
        (ht _).1, (ht _).2⟩
    have e := Judged.of_bound (m:=m) hh
    simp only [Mean.const] at e
    have g : C.offer.cost x = limUnder divF (fun t => (f t).toReal) := by
      simp_rw [f,Plate.cost (Plate.settle _ _ _)]
      rfl
    exact g.symm ▸ e

def singleton (_ : ℕ+) : Mean Unit where
  avg f := f ()
  add _ _ := rfl
  const _ := rfl
  const_mul _ _ := rfl
  mono _ _ h := h ()

lemma cold_scales [Infinite K] (C : Rot.Cold K) : C.offer.Scales := by
  intro α _ _ x hx u hu
  let σ := RingHom.id K
  have h {x : Tab α} (hx : x.Valid) {k : ℝ} (hk : 0 < k) :
      C.offer.cost (Config.scale k x) = k*C.offer.cost x := by
    have j := cold_jury C singleton
    refine (j.judge (hx.scale hk.le)).eq ((j.judge hx).mul k)
      (.of_forall fun t _ => ?_)
    obtain ⟨a,h,l⟩ := plate_scale σ t hk.le x
    rw [l.cost,h.cost]
    let f := fun i => ∑ᶠ y, a.val i y
    have eq := C.price.sector_scale C.price a.few (k • ·) id a.isScore f hk
      (fun M _ D => by
        rw [Layout.map_id,FlexPrice.real,C.hom M D hk,FlexPrice.real]
        cases C.price.val M D using WithBot.recBotCoe <;> simp [scaleBot])
    rw [Layout.map_id] at eq
    exact eq
  rcases hu.eq_or_lt with rfl | hu
  · have e := h (hx.scale (le_refl 0)) (show (0:ℝ) < 2 by norm_num)
    rw [Config.scale_scale (by norm_num) le_rfl, mul_zero] at e
    linarith
  · exact h hx hu

variable {F : NF} (R : Rot.PF F) (v : F.Pl)

lemma hot_jury (m : R.Stake v) :
    Jury (Mill.offer v.2 (R.market v m)) v.2 m (fun t i => (R.hot t v i).counter)
      (fun x => Real.log ‖x‖) where
  thermal t i := (R.hot t v i).rate.log_v
  space _ _ := .inl inferInstance
  shift t i d := (R.hot t v i).val_shift d
  judge := by
    intro α _ _ x hx
    have := api
    have h := API.enc_safe v.2 hx
    have minted : Bell.Mints (enc v.2 x) (fun t P => P.counter.basket v.2 t x) := by
      rw [enc_settle]
      exact Bell.Mints.byDev fun _ P => P.counter.make_settle ..
    have j := Inquire.judgment (R.market v m) minted h
    exact ⟨j.good.mono (fun _ ht => ⟨fun _ => ht.1 _,ht.2.comp _⟩), j.lim⟩

/-! ## Domination and parts -/

set_option backward.isDefEq.respectTransparency false in
private lemma compatible [Finite α] (x : Tab α) (σ : K →+* L) (t) :
    ∃ a, Plate (.id K) t x a ∧ Plate σ t x (a.maps (σ ∘ ·)) ∧
      ∀ i j, IsIntegral ℤ (a.val i j) := by
  induction x using Config.induction_on with
  | zero =>
    refine ⟨_,Plate.zero _ _,fun P => Eq.trans ?_ (Plate.zero _ _ P),fun _ _ => isIntegral_one⟩
    exact mint_eq (.refl _) (fun _ _ _ h => h) (fun _ => funext fun _ => map_one σ)
      (fun _ => rfl)
  | add x y h k =>
    obtain ⟨a,h,i,g⟩ := h
    obtain ⟨b,k,j,f⟩ := k
    refine ⟨_, h.add k, fun P => Eq.trans ?_ (i.add j P), fun p q => (g p.1 q).mul (f p.2 q)⟩
    exact mint_eq (.refl _) (fun _ _ _ h => h) (fun _ => funext fun _ => map_mul σ ..)
      (fun _ => rfl)
  | record p f =>
    refine ⟨_, Plate.record _ _ _ _, fun P => Eq.trans ?_ (Plate.record _ _ _ _ P), ?_⟩
    · exact mint_eq (.refl _) (fun _ _ _ h => h) (by intro; ext; simp)
        (fun _ => rfl)
    · intro i j; simp; split
      · exact isIntegral_one
      · exact isIntegral_zero

  | mask b f c s =>
    refine ⟨_, Plate.mask _ _ _ _ _ _, fun P => Eq.trans ?_ (Plate.mask _ _ _ _ _ _ P), ?_⟩
    · exact mint_eq (.refl _) (fun _ _ _ h => h) (by intro; ext; simp [Lens.pascal]) (fun _ => rfl)
    · exact fun _ j => (isIntegral_natCast _).mul ((f j).property.pow _)
  | matrix v f c s =>
    exact ⟨_, Plate.matrix _ _ _ _ _ _, Plate.matrix _ _ _ _ _ _,
      fun _ _ => Cash.coeff_integral ..⟩

open RankCircuits.ScoreSector

private lemma sector_dom {X : Type} (t i) (L : Layout Site X) (w) {u : X → F}
    (hu : ∀ j, IsIntegral ℤ (u j)) :
    (R.hot t v i).price.sector L w (v.2 ∘ u) ≤ R.cold.price.sector L w u := by
  apply Price.sector_le
  intro q h a ha
  have e : q.read (v.2 ∘ u) = v.2 ∘ q.read u := by ext; simp [Trial.read]
  have h' : q.read u a ≠ 0 := by
    intro g
    simp [e,g] at ha
  refine le_trans ?_ (Price.payoff_le_sector _ h h')
  rw [EReal.coe_le_coe_iff,Trial.payoff,Trial.payoff]
  apply div_le_div_of_nonneg_right _ q.cast_len_pos.le
  refine add_le_add ?_ le_rfl
  rw [← WithBot.coe_le_coe, ← (R.hot t v i).price.val_eq_real _ (fun f => ha (congrFun f a)),
    ← R.cold.price.val_eq_real _ (fun f => h' (congrFun f a)),e]

  exact R.hot_dom _ _ t v i (fun x => ultraval (v:=NormedField.toAbsoluteValue (Cp v.1))
    (fun x y => IsUltrametricDist.norm_add_le_max x y) v.2 (IsIntegral.prod _ (fun _ _ => hu _)))

lemma hot_dom (m : R.Stake v) :
    (offer v.2 (R.market v m)).Dom R.cold.offer := by
  intro α _ _ x hx
  refine ((hot_jury R v m).judge hx).mono ((cold_jury R.cold m).judge hx)
    (.of_forall fun t i => ?_)
  obtain ⟨a,h,k,g⟩ := compatible x v.2 t
  rw [k.cost,h.cost]
  let := Fintype.ofFinite α
  change (R.hot t v i).price.sector a.loc a.w (fun u => ∑ᶠ j, v.2 (a.val u j)) ≤
    R.cold.price.sector a.loc a.w (fun u => ∑ᶠ j, a.val u j)
  simp only [finsum_eq_sum_of_fintype, ← map_sum]
  exact sector_dom R v t i _ _ (fun u => IsIntegral.sum _ (fun _ _ => g u _))

lemma hot_part {m : R.Stake v} (h : R.Part v m) :
    Quote.Part R.cold.offer (R.finQuote v) (offer v.2 (R.market v m)) := by
  obtain ⟨m',c,hc,hc',h⟩ := h
  refine ⟨(hot_jury R v m).laws, hot_dom _ _ _, offer v.2 (R.market v m'),c,hc,hc',
    (hot_jury R v m').laws, hot_dom _ _ _, ?_⟩
  intro α _ _ x hx
  have a := (hot_jury R v m).judge hx
  have b := (hot_jury R v m').judge hx
  have g := (hot_jury R v (R.whole v)).judge hx
  refine tendsto_nhds_unique g.lim (((a.lim.const_mul c).add (b.lim.const_mul (1-c))).congr' ?_)
  filter_upwards [g.good,h] with t ht k
  exact (k _ ht.2).symm

end Chime
end OAI.NumberTheory.BSD.C02
