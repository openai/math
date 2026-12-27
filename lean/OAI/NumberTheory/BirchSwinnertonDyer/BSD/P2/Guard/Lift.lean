module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Guard.Spans
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rx.Poly
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Guard.Trim
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardControl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rx.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Pins

/-!
# Splits at common guards
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open Set Filter Topology

namespace Guard

open scoped ENNReal Classical

variable {F : Level}

variable {P Q : Rx} {w : Place F}

/-- Choose positive scaling coefficients. If the charges needn't be
positive on both sides then the whole partition is free at w. -/
private lemma shares (hp : Input F P) (hq : Input F Q)
    {v : ℝ} (h : Funded w (ENNReal.ofReal v) P Q) :
    ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ x+y=1 ∧ ∃ a b, Charges w P Q a b ∧
      a ≤ ENNReal.ofReal x * ENNReal.ofReal v ∧ b ≤ ENNReal.ofReal y * ENNReal.ofReal v := by
  by_cases hm : Unmixed w P Q
  · exact ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,0,0,hm.charges,zero_le,zero_le⟩
  obtain ⟨a,b,hc,hb⟩ := h
  have pa := hc.pos (hp.regular.reg.lsc.lsc.comp F.continuous_liftTime) hm
  have pb := hc.symm.pos (hq.regular.reg.lsc.lsc.comp F.continuous_liftTime)
    (fun m => hm m.symm)
  have hs := hb.trans_lt ENNReal.ofReal_lt_top
  obtain ⟨fa,fb⟩ := ENNReal.add_lt_top.mp hs
  have xa := ENNReal.toReal_pos pa.ne' fa.ne
  have xb := ENNReal.toReal_pos pb.ne' fb.ne
  have ys : 0 < (a+b).toReal := by
    rw [ENNReal.toReal_add fa.ne fb.ne]
    exact add_pos xa xb
  have claim {z : ℝ≥0∞} (fz : z < ⊤) :
      z ≤ ENNReal.ofReal (z.toReal / (a+b).toReal) * ENNReal.ofReal v := by
    refine le_trans ?_ (mul_le_mul' le_rfl hb)
    conv_rhs => rhs; rw [← ENNReal.ofReal_toReal hs.ne]
    rw [← ENNReal.ofReal_mul (by positivity),div_mul_cancel₀ _ ys.ne',
      ENNReal.ofReal_toReal fz.ne]
  refine ⟨_,_,div_pos xa ys,div_pos xb ys,?_,a,b,hc,claim fa,claim fb⟩
  rw [← add_div,← ENNReal.toReal_add fa.ne fb.ne,div_self ys.ne']

private lemma split (hp : Input F P) (hq : Input F Q)
    {v : ℝ} (h : Funded w (ENNReal.ofReal v) P Q) :
    ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ x+y=1 ∧ ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → s+t=1 →
      cost F w ((s/x) • P) ((t/y) • Q) ≤ ENNReal.ofReal v := by
  obtain ⟨x,y,hx,hy,e,a,b,hc,hax,hby⟩ := shares hp hq h
  refine ⟨x,y,hx,hy,e,?_⟩
  intro s t hs ht he
  have hx' := div_nonneg hs hx.le
  have hy' := div_nonneg ht hy.le
  refine Budget.cost_le ((hc.smul hx' hy').budget ?_) (smul_nonneg hx' hp.nonneg) (smul_nonneg hy' hq.nonneg)
  refine (add_le_add (mul_le_mul' le_rfl hax) (mul_le_mul' le_rfl hby)).trans ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul hx',div_mul_cancel₀ _ hx.ne',
    ← mul_assoc, ← ENNReal.ofReal_mul hy',div_mul_cancel₀ _ hy.ne',
    ← add_mul, ← ENNReal.ofReal_add hs ht,he,ENNReal.ofReal_one,one_mul]

/-- Raise V arbitrarily high off w, at the same level. -/
private def raise (V : Pole) (w : Place F) (e : Pole) : Pole :=
  V ⊔ (Pole.ofPlaces F (e.downFinsupp F) - e.down F w • (Cell.place F w).pole)

private lemma le_raise (V : Pole) (w : Place F) (e) : V ≤ raise V w e := le_sup_left

variable {V : Pole}

private lemma raise_pin (hv : V.IsPin) (w : Place F) (e) : (raise V w e).IsPin :=
  hv.sup ((Pole.isPin_ofPlaces _ _).sub ((Cell.isPin_place _ _).smul _))

private lemma raise_level (hv : V.AtLevel F) (w : Place F) (e) : (raise V w e).AtLevel F :=
  hv.sup ((Pole.atLevel_ofPlaces ..).sub ((Cell.atLevel _).smul _))

private lemma raise_eq (hv : 0 ≤ V) (w : Place F) (e) :
    (raise V w e).down F w = V.down F w := by
  simp [raise,Pole.down_place,Pole.down_nonneg hv]

private lemma raise_high (V e : Pole) {w u : Place F} (hne : u ≠ w) :
    e.down F u ≤ (raise V w e).down F u := by
  simp [raise,Pole.down_place,hne]

private lemma lift_one (hv : 0 ≤ V) (pin : V.IsPin) (lv : V.AtLevel F)
    (hp : Input F P) (hq : Input F Q) (hd : P ⊓ Q = 0)
    (h : Funded w (ENNReal.ofReal (V.down F w)) P Q) :
    ∀ᶠ e in atTop, AllSplits F P Q (raise V w e) := by
  obtain ⟨x,y,hx,hy,e,hc⟩ := split hp hq h
  have f : FiniteCosts F P Q := finiteCosts_smooth hd hp.smooth hq.smooth hp.compact hq.compact
  let R := max (1/x) (1/y)
  have hR : 0 ≤ R := by unfold R; positivity
  have base := (f.guardsAt hp.level hq.level).smul hR
  filter_upwards [eventually_ge_atTop (R • leastGuard F P Q)] with b hb
  refine ⟨x,y,hx,hy,e,fun s t hs ht he =>
    ⟨hv.trans (le_raise _ _ _),raise_pin pin _ _,hp.level.smul _,hq.level.smul _,raise_level lv _ _,?_⟩⟩
  intro u
  by_cases hu : u = w
  · subst u; rw [raise_eq hv]; exact hc s t hs ht he
  have h₁ : s/x ≤ R := le_max_of_le_left (div_le_div_of_nonneg_right (by linarith) hx.le)
  have h₂ : t/y ≤ R := le_max_of_le_right (div_le_div_of_nonneg_right (by linarith) hy.le)
  exact (cost_mono (smul_le_smul_of_nonneg_right h₁ hp.nonneg)
    (smul_le_smul_of_nonneg_right h₂ hq.nonneg)).trans
      ((base.bound u).trans (ENNReal.ofReal_le_ofReal
        ((Pole.down_mono _ _ _ _ hb).trans (raise_high V b hu))))

private lemma lift_w (hv : 0 ≤ V) (pin : V.IsPin) (lv : V.AtLevel F)
    (h : Marked F (Funded w (ENNReal.ofReal (V.down F w))) P Q) :
    ∀ᶠ e in atTop, Marked F (fun A B => AllSplits F A B (raise V w e)) P Q := by
  obtain ⟨ι,_,ink,a,m,rfl,rfl,sp⟩ := h
  let S : Set (Set ι) := {b | Funded w (ENNReal.ofReal (V.down F w)) (ink b) (ink bᶜ)}
  have : ∀ᶠ e in atTop, ∀ b ∈ S, AllSplits F (ink b) (ink bᶜ) (raise V w e) :=
    (eventually_all_finite S.toFinite).mpr (fun _ hb =>
      lift_one hv pin lv (m.input _) (m.input _) (m.apart _ _ disjoint_compl_right) hb)
  exact this.mono (fun _ he => ⟨_,inferInstance,ink,a,m,rfl,rfl,sp.mono he⟩)

/-- A free global generating mask at twice the guard. Thus it suffices
to tighten at places in the support of V. -/
private lemma double (v : GuardsAt F P Q V) {r} (h : Marked F r P Q) :
    Marked F (fun A B => AllSplits F A B ((2:ℝ) • V)) P Q := by
  obtain ⟨ι,_,ink,a,m,rfl,rfl,-⟩ := h
  refine ⟨_,inferInstance,ink,a,m,rfl,rfl,Spans.mem
    (show AllSplits _ _ _ _ from ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩)⟩
  intro s t hs ht e
  exact (v.smul (by norm_num : (0:ℝ) ≤ 2)).weaken
    (smul_le_smul_of_nonneg_right (by linarith) (m.input _).nonneg)
    (smul_le_smul_of_nonneg_right (by linarith) (m.input _).nonneg)
    (v.left.smul _) (v.right.smul _)

theorem mask_trim (hp : Input F P) (hq : Input F Q) (hd : P ⊓ Q = 0)
    (v : GuardsAt F P Q V) {ε : ℝ} (he : 0 < ε) :
    ∃ A B, Input F A ∧ Input F B ∧ A ≤ P ∧ B ≤ Q ∧ P.contact Q - A.contact B < ε ∧
      ∃ (S : Finset Pole) (ne : S.Nonempty), S.inf' ne id = V ∧
        ∀ U ∈ S, Marked F (fun X Y => AllSplits F X Y U) A B := by
  obtain ⟨w₀⟩ := (Common.nonempty_iPlace F).map Place.infinite
  let W := insert w₀ (V.finite_support_down F).toFinset
  obtain ⟨A,B,ha,hb,ap,bq,gap,m⟩ := trim_reg hp.regular hq.regular hd W
    (fun w => ENNReal.ofReal (V.down F w)) (fun w _ => ⟨ENNReal.ofReal_lt_top,v.bound w⟩) he
  have many : ∀ᶠ e in atTop, ∀ w ∈ W,
      Marked F (fun X Y => AllSplits F X Y (raise V w e)) A B :=
    (eventually_all_finite W.finite_toSet).mpr (fun _ hw => lift_w v.nonneg v.pin v.level (m _ hw))
  obtain ⟨e,he⟩ := many.exists
  let S := insert ((2:ℝ) • V) (W.image (fun w => raise V w e))
  have mem : (2:ℝ) • V ∈ S := Finset.mem_insert_self ..
  have ne : S.Nonempty := ⟨_,mem⟩
  refine ⟨_,_,ha,hb,ap,bq,gap,S,ne,le_antisymm ?_ (Finset.le_inf' _ _ ?_), ?_⟩
  · have low := Finset.inf'_le id mem
    change S.inf' ne id ≤ (2:ℝ) • V at low
    rintro (x|x)
    · by_cases h : V.down F (x.res F) = 0
      · have hz : V (.inl x) = 0 := by rw [← v.level.down_res,h]
        refine (low _).trans ?_
        simp [hz]
      · have hw : x.res F ∈ W :=
          Finset.mem_insert_of_mem ((Finite.mem_toFinset _).mpr h)
        have mem' : raise V (x.res F) e ∈ S :=
          Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hw)
        have low' : S.inf' ne id ≤ raise V (x.res F) e := Finset.inf'_le id mem'
        refine (low' _).trans ?_
        rw [← (raise_level v.level _ _).down_res,← v.level.down_res,raise_eq v.nonneg]
    · refine (low _).trans ?_
      simp [v.pin x]
  · intro U hu
    rcases Finset.mem_insert.mp hu with rfl|hu
    · exact le_smul_of_one_le_left v.nonneg (by norm_num)
    obtain ⟨w,-,rfl⟩ := Finset.mem_image.mp hu
    exact le_raise _ _ _
  · intro U hu
    rcases Finset.mem_insert.mp hu with rfl|hu
    · exact double (v.weaken ap bq ha.level hb.level) (m w₀ (Finset.mem_insert_self ..))
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hu
    exact he w hw

end Guard
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
