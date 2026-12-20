module
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.WallDomain
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Rectangle
import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.ActBasic
import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Part
import OAI.NumberTheory.BSD.RADCOM.C03.SpecArrow.Basic

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh

open LitMult Sheet Arr Ob WallDom WallRep

section Abstract

variable {E : Curve} {a : Color} {s : Finset ℕ} {C : Sheet}
    {X : HMat ℕ → C.Ob} {d : HMat ℕ → HMat ℕ → LitMult E → C.Arr}

local notation "D" => horizontal a s
local notation "P" => Wall (Curve.dyadic (a.curve E))
local notation "R" => fromPD s X (fun p A => d A (A + Wall.wt p) (Wall.multiplier E a p))

private lemma full_of_not_pd {A : HMat ℕ} (h : ¬A.PD s) :
    ((R).X A).full = ⊥ := by
  simp [fromPD, h]

private lemma ext_pd {A : HMat ℕ} {Y : C.Ob} {f g : C.Arr}
    (hf : f :ₒ (R).X A ⟶ Y) (hg : g :ₒ (R).X A ⟶ Y)
    (h : A.PD s → f = g) : f = g := by
  by_cases hpd : A.PD s
  · exact h hpd
  refine hf.ext hg fun x hx => ?_
  rw [full_of_not_pd hpd] at hx
  have : x = 0 := hx
  simp [this]

private lemma laws [Arithmetic] (act : HorizontalActs E X d) :
    (R).Laws D := by
  have on {A : HMat ℕ} {p : P} (hp : (D).Step p) :
      (R).d p A :ₒ (R).X A ⟶ (R).X (A+p.wt) := by
    by_cases h : A.PD s
    · rw [fromPD_d _ _ _ _ h, fromPD_X _ _ _ h, fromPD_X _ _ _ (hp.add_pd h)]
      exact act.on ..
    · simp only [fromPD, ite_eq_right h]
      exact ⟨rfl,rfl⟩
  refine ⟨fun _ => on, ?_, ?_, ?_⟩
  · intro A p _ hp h0
    apply ext_pd (on hp)
    · rw [Wall.wt_zero h0, add_zero]
      exact ⟨rfl,rfl⟩
    intro ha
    rw [fromPD_d _ _ _ _ ha, fromPD_X _ _ _ ha, Wall.wt_zero h0, add_zero, ← act.one ha]
    exact (act.congr ha ha (by rw [sub_self]; exact .one) (hp.multiplier_zero h0).symm).symm
  · intro A p q _ hp hq he
    have hs := (horizontal_closed a s).step_add hp hq
    apply ext_pd (on hs)
    · rw [he.wt_add, ← add_assoc]
      exact (on hq).comp (on hp)
    intro ha
    have hb := hp.add_pd ha
    have hc := hq.add_pd hb
    rw [fromPD_d _ _ _ _ ha, fromPD_d _ _ _ _ hb, fromPD_d _ _ _ _ ha,
      act.comp ha hb hc (by simpa using hp.adm) (by simpa using hq.adm)]
    rw [add_assoc, ← he.wt_add, mul_comm]
    exact act.congr ha (hs.add_pd ha) (by simpa using hs.adm)
      (hp.multiplier_add hq he)
  · intro A p q _ hp hq
    apply ext_pd ((on hq).comp (on hp))
    · rw [add_right_comm A p.wt q.wt]
      exact (on hp).comp (on hq)
    intro ha
    have hb := hp.add_pd ha
    have hc := hq.add_pd ha
    rw [fromPD_d _ _ _ _ hb, fromPD_d _ _ _ _ hc, fromPD_d _ _ _ _ ha,
      fromPD_d _ _ _ _ ha, add_right_comm A q.wt p.wt]
    exact act.central ha hb hc (hq.add_pd hb) (by abel)
      (by simpa using hp.adm) (by simpa using hq.adm)

private def covers (a : Color) (s : Finset ℕ) (d : HMat ℕ → HMat ℕ → LitMult E → C.Arr) : Prop :=
  ∀ {A} {p q : Wall (a.curve E).dyadic}, HMat.PD A s →
    (horizontal a s).Step p → (horizontal a s).Step q → p.Alt q →
    ((d (A+q.wt) (A+p.wt+q.wt) (p.multiplier E a)).copair
      (d (A+p.wt) (A+p.wt+q.wt) (q.multiplier E a))).Epi

private lemma isDet [Arithmetic] (act : HorizontalActs E X d)
    (cv : covers a s d) (ℓ : C.LocLen) (c : ℝ)
    (loc : ∀ {A}, HMat.PD A s → ℓ.Local (X A).full)
    (len : ∀ {A}, HMat.PD A s → ℓ.obj (X A) = c * (A.restr s).det) :
    (R).IsDet D ℓ s c where
  laws := laws act
  cover := by
    intro A p q _ hp hq ha hne
    have h : A.PD s := not_not.mp fun h => hne (full_of_not_pd h)
    rw [fromPD_d _ _ _ _ (hp.add_pd h), fromPD_d _ _ _ _ (hq.add_pd h),
      fromPD_X _ _ _ (hq.add_pd (hp.add_pd h)),
      add_right_comm A q.wt p.wt, sup_comm]
    have e := cv h hp hq ha
    rw [Epi, im_copair, tgt_copair, (act.on ..).tgt] at e
    · exact e
    · rw [(act.on ..).tgt, (act.on ..).tgt]
  isLocal := by
    intro A _
    by_cases h : A.PD s
    · rw [fromPD_X _ _ _ h]
      exact loc h
    · rw [full_of_not_pd h]
      exact ℓ.local_bot
  len := by
    intro A hA
    by_cases h : A.PD s
    · rw [fromPD_X _ _ _ h, len h, (HMat.posDef_restr_iff.mpr h.pd).detP_eq]
    · have hz : (A.restr s).detP = 0 :=
        HMat.detP_eq_zero.mpr fun pos => h ⟨hA, HMat.posDef_restr_iff.mp pos⟩
      rw [LocLen.obj, full_of_not_pd h, ℓ.zero, hz, mul_zero]

end Abstract

variable (W : Coh) [W.Coords] (E : Curve) (a : Color) (s : Finset ℕ) {q : Nat.Primes} {b : ℝ}
variable [HorizontalAPI] [Arithmetic] [WallGeometry]

private lemma coverFamily (hq : E.Good q) (hb : 0 ≤ b)
    {A : HMat ℕ} (hA : A.PD s)
    {v : QRow ℕ} (hv : v.HorizontalRay a s)
    {P : Bool → (a.curve E).dyadic} (hP : P false ≠ P true)
    {r : Bool → ℚ} (hr : ∀ i, 0 ≤ r i)
    (sub : ∀ i, (A - r i • v.sq).PD s)
    (res : (A - r false • v.sq - r true • v.sq).PD s) :
    let f i := W.actAt E q b (A - r i • v.sq) A (wall E a v (P i) (r i))
    ((f false).copair (f true)).Epi := by
  have tr := W.actAt_image_le (d := 0) (S := ⊤)
    (e := fun i => r i • v.sq) (t := fun i => wall E a v (P i) (r i))
    hq hb hA (by simpa using hA) sub .one
    (fun i => hv.adm ((a.curve E).dyadic_le_tors (P i).property) (hr i))
    (fun x _ => WallGeometry.imgLEAt_cover E x b hq hv.integral hv.cols hv.ne
      (fun i => (P i).property) (mt Subtype.ext hP) hr hA res)
  rw [sub_zero, W.actAt_one E q hb hA, im_id,
    W.part_zone_top ((W.place q).local_red hb _) le_rfl,
    show Finset.univ = ({false,true} : Finset Bool) by decide, Finset.sup_insert,
    Finset.sup_singleton] at tr
  dsimp only
  apply le_antisymm (im_le_full _)
  rw [tgt_copair, tgt_actAt, im_copair (by simp)]
  exact tr

private lemma covers_local (hq : E.Good q) (hb : 0 ≤ b) :
    covers a s (W.actAt E q b) := by
  intro A p z hA hp hz alt
  obtain ⟨v,j,m,hv,hm,rfl⟩ := hp.horizontal_cases
  obtain ⟨v',k,n,_,hn,rfl⟩ := hz.horizontal_cases
  change v = v' ∧ j ≠ k at alt
  obtain ⟨rfl, hne⟩ := alt
  rw [Wall.wt_rat, Wall.wt_rat, Wall.multiplier_mk, Wall.multiplier_mk]
  have h1 := hv.add_pd hA hm
  have h2 := hv.add_pd hA hn
  have t := hv.add_pd h1 hn
  have e : A + m • v.sq + n • v.sq - m • v.sq = A + n • v.sq := by abel
  have f : A + m • v.sq + n • v.sq - n • v.sq = A + m • v.sq := add_sub_cancel_right ..
  have cv := coverFamily W E a s hq hb t hv
    (P := fun b => cond b k j) hne
    (r := fun b => cond b n m)
    (by rintro (_|_); exact hm; exact hn)
    (by rintro (_|_); exact e.symm ▸ h2; exact f.symm ▸ h1)
    (by simpa only [Bool.cond_false, Bool.cond_true, e, add_sub_cancel_right] using hA)
  simpa only [Bool.cond_false, Bool.cond_true, e, f] using cv

private lemma covers_generic : covers a s (W.act E) := by
  obtain ⟨q,hq⟩ := E.eventually_good.exists
  intro A p z hA hp hz alt
  have t := hz.add_pd (hp.add_pd hA)
  have f := W.spec_act q zero_le_one (hz.add_pd hA) t (m := p.multiplier E a)
    (by rw [add_right_comm A, add_sub_cancel_left]; exact hp.adm)
  have g := W.spec_act q zero_le_one (hp.add_pd hA) t (m := z.multiplier E a)
    (by rw [add_sub_cancel_left]; exact hz.adm)
  exact (f.copair g (W.extended _)).epi (W.extended _) one_pos
    (covers_local W E a s hq zero_le_one hA hp hz alt)

private lemma det_generic :
    (W.hwalls E a s).IsDet (horizontal a s) (Length.loc W.G) s 1 :=
  isDet (W.hActs E) (covers_generic W E a s) _ _ (fun _ => trivial) fun h => by
    rw [one_mul]
    exact W.r_horiz E h

private lemma det_local (hq : E.Good q) (hb : 0 ≤ b) :
    (W.hwallsAt E a s q b).IsDet (horizontal a s) W.charge.loc s b :=
  isDet (W.hActsAt E q hb) (covers_local W E a s hq hb) _ _
    (fun _ => ((W.place q).tor_red hb _).strict) fun h => by
      change W.d _ = _
      rw [(W.place q).d_red hb (W.neutral_horiz E h).bundle,
        W.place_weight, one_mul, W.r_horiz E h]

variable [WallDetTheory]

private lemma wall_mono_local {A : HMat ℕ} {v : QRow ℕ} {j : (a.curve E).Point KB} {r : ℚ}
    (hq : E.Good q) (hb : 0 ≤ b) (h : A.PD s) (hv : v.HorizontalRay a s)
    (hj : j ∈ (a.curve E).dyadic) (hr : 0 ≤ r) :
    (W.actAt E q b A (A + r • v.sq) (wall E a v j r)).Mono := by
  have := (det_local W E a s hq hb).mono (horizontal_on a s) h.width
    (step_mk ⟨j,hj⟩ hv hr)
  rwa [W.hwallsAt_d_mk E a s q b _ v r h] at this

public theorem hwallsAPI : HWallsAPI where
  hwalls_det W _ E a s := det_generic W E a s
  hwallsAt_det W _ E a s := det_local W E a s
  act_wall_mono := by
    intro W _ E a s A v j r h hv hj hr
    have := (det_generic W E a s).mono (horizontal_on a s) h.width
      (step_mk ⟨j,hj⟩ hv hr)
    rwa [W.hwalls_d_mk E a s _ v r h] at this
  actAt_wall_mono := by
    intro W _ E a s A v j r q b
    exact wall_mono_local W E a s
  spec_act_wall_im := by
    intro W _ E a s A v j r q b hq hb h hv hj hr
    have mono := wall_mono_local W E a s hq hb h hv hj hr
    have spec := W.spec_act q hb h (hv.add_pd h hr) (m := wall E a v j r)
      (by rw [add_sub_cancel_left]; exact hv.adm ((a.curve E).dyadic_le_tors hj) hr)
    have e := spec.spec_map_of_mono (W.extended _) mono le_rfl
    rwa [(W.place q).spec_full hb spec.left, map_full (by simp), map_full (by simp)] at e

end OAI.NumberTheory.BSD.RADCOM.Coh
