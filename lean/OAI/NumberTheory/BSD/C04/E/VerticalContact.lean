module
public import OAI.NumberTheory.BSD.C04.E.VerticalExact
public import OAI.NumberTheory.BSD.C04.B.Complete.JetLocal
import OAI.NumberTheory.BSD.C02.Tape.HubOps
import OAI.NumberTheory.BSD.C02.Entropy.PageOps
import OAI.NumberTheory.BSD.C04.Down.Flag

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C02.Hub
open ShaFiniteness.Stage.Obj
open Filter HeckeWeil.AR ShaFiniteness RankCircuits

variable {C : ℝ} {s : Scale} {K : NF} (H : Hub C s K) {X : Coord s}
  {B : Box} {v : K.Pl} {A : Finset K.Gal} {d : ℝ} {k : ℕ}

/-- If entries are bounded locally by the radix, on-slot action can
factor out the radix. -/
private lemma onD_radix_of_bound (he : Enough v.1 k B d)
    {M : Tbl X X ℂ} (hM : M.DefinedAt v A) (u : ℝ)
    (hb : ∀ g ∈ A, ∀ᶠ n in divF, ∀ i j,
      ‖(v.twist g).lift (M n i j)‖ ≤ ‖((Modulus.radix v.1 u).val n : Cp v.1)‖) :
    (H.onD v d k M).map (H.slot v d k X B A) ≤
      (H.onD v d k (Tbl.radix X ℂ v.1 u)).map (H.slot v d k X B A) := by
  classical
  let r := Modulus.radix v.1 u
  let N : Tbl X X ℂ := fun n ↦ .of fun i j ↦ M n i j / r.val n
  have hn : N.DefinedAt v A := by
    intro g hg
    constructor
    · exact (hM g hg).based.mono fun n hn i j ↦
        K.field.div_mem (hn i j) (natCast_mem _ _)
    · refine (hb g hg).mono fun n hn i j ↦ ?_
      dsimp only [N, Matrix.of_apply]
      rw [map_div₀, map_natCast, norm_div]
      exact div_le_one_of_le₀ (hn i j) (norm_nonneg _)
  have heq : N.mul (Tbl.radix X ℂ v.1 u) = M := by
    ext n i j
    rw [Tbl.mul_apply, Tbl.radix_apply, Matrix.mul_diagonal]
    exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (r.pos _).ne')
  rw [← heq]
  intro y hy
  obtain ⟨x,hx,rfl⟩ := Hom.mem_map.mp hy
  rw [H.onD_mul_slot he hn ((Tbl.intg_radix ..).definedAt _ _) hx]
  exact Hom.map_mem _ (H.maps_slot A N he (Hom.map_mem _ hx))

/-- Through thickness `t`, mask at `u ≤ t` says good vs bad columns.
If bad portion drops to thickness well below `u`, assemble all of `z`
into the target. -/
private lemma mem_rowSlot_descent (he : Enough v.1 k B d)
    {p : ℝ → ∀ n, X n → Prop} (hp : Antitone p)
    {J : Tbl X X ℂ} (hj : J.DefinedAt v A)
    (t : Set.Ioo 0 B.h) {z} (hz : z ∈ H.slot v d k X (B.subHeight t) A)
    {η : ℝ} (hη : 0 < η)
    (hdrop : ∀ u : Set.Ioo 0 B.h, u ≤ t →
      let x := H.onD v d k (Tbl.diag X ℂ (fun n i ↦ ¬ p u n i)) z
      x = 0 ∨ ∃ r : Set.Ioo 0 B.h, (r : ℝ) ≤ (u : ℝ) - η ∧
        x ∈ H.slot v d k X (B.subHeight r) A) :
    H.onD v d k J z ∈ H.rowSlot v d k B A J p := by
  let bad (u : Set.Ioo 0 B.h) := Tbl.diag X ℂ (fun n i ↦ ¬ p u n i)
  have hi u : (bad u).Intg K := (Tbl.price_diag K _).intg
  let V := (H.onD v d k J).comap (H.rowSlot v d k B A J p)
  have hsplit (u : Set.Ioo 0 B.h) {w} (hw : w ∈ H.slot v d k X (B.subHeight u) A)
      (h : H.onD v d k (bad u) w ∈ V) : w ∈ V := by
    have hg := (Tbl.price_diag K (p u)).intg
    have ha := H.onD_add v d k hg (hi u)
    rw [show _ + bad u = _ from Tbl.diag_add_compl (p u), H.onD_ident] at ha
    change (H.D v d k X).id w ∈ V
    rw [ha, Hom.add_apply]
    refine V.add_mem ?_ h
    change H.onD v d k J _ ∈ H.rowSlot v d k B A J p
    rw [← H.onD_mul_slot (B.subHeight_enough u he) (hg.definedAt _ _) hj hw]
    exact le_iSup
      (fun u : Set.Ioo 0 B.h ↦ (H.onD v d k ((Tbl.diag X ℂ (p u)).mul J)).map
        (H.slot v d k X (B.subHeight u) A)) u (Hom.map_mem _ hw)
  have hall (n : ℕ) (u : Set.Ioo 0 B.h) (hu : u ≤ t) (hun : (u : ℝ) ≤ n * η) :
      H.onD v d k (bad u) z ∈ V := by
    induction n generalizing u with
    | zero =>
      rw [Nat.cast_zero, zero_mul] at hun
      exact (not_lt.mpr hun u.prop.1).elim
    | succ n ih =>
      rcases hdrop u hu with heq|⟨r,hr,hx⟩
      · rw [show H.onD v d k (bad u) z = 0 from heq]
        exact V.zero_mem
      refine hsplit r hx ?_
      have hru : r ≤ u := hr.trans (sub_le_self _ hη.le)
      have hbr : (bad u).mul (bad r) = bad r := by
        dsimp only [bad]
        rw [Tbl.diag_mul_diag]
        exact congrArg (Tbl.diag X ℂ) (funext fun n ↦ funext fun i ↦ propext
          ⟨And.right, fun h ↦ ⟨fun hu' ↦ h (hp hru n i hu'), h⟩⟩)
      rw [← Hom.comp_apply, ← H.onD_mul _ _ _ (hi u) (hi r), hbr]
      rw [Nat.cast_succ, add_mul, one_mul] at hun
      exact ih r (hru.trans hu) (hr.trans (sub_le_iff_le_add.mpr hun))
  obtain ⟨n,hn⟩ := exists_nat_gt ((t : ℝ) / η)
  exact hsplit t hz (hall n t le_rfl ((div_lt_iff₀ hη).mp hn).le)

/-- Carry a source matrix to the row slot for J provided bad columns,
after changing basis on the right, decay at the indicated rate locally. -/
private lemma le_rowSlot_decay (he : Enough v.1 k B d)
    {p : ℝ → ∀ n, X n → Prop} (hp : Antitone p)
    {J M : Tbl X X ℂ} (hj : J.DefinedAt v A) (hM : M.DefinedAt v A)
    (t : Set.Ioo 0 B.h) {D : ℝ} (hd : d / B.band.lower < D)
    (hb : ∀ u : Set.Ioo 0 B.h, u ≤ t → ∀ g ∈ A,
      ∀ᶠ n in divF, ∀ i j, ¬ p u n j →
        ‖(v.twist g).lift (M n i j)‖ ≤
          ‖((Modulus.radix v.1 (D + ((t : ℝ) - u) * logp v.1)).val n : Cp v.1)‖) :
    (H.onD v d k (M.mul J)).map (H.slot v d k X (B.subHeight t) A) ≤
      H.rowSlot v d k B A J p := by
  classical
  intro y hy
  obtain ⟨x,hx,rfl⟩ := Hom.mem_map.mp hy
  have ht := B.subHeight_enough t he
  rw [H.onD_mul_slot ht hM hj hx]
  have hl := logp_pos v.1
  obtain ⟨η,hη,hη'⟩ := exists_between (div_pos (sub_pos.mpr hd) hl)
  refine H.mem_rowSlot_descent he hp hj t (H.maps_slot A M ht (Hom.map_mem _ hx)) hη ?_
  intro u hu
  let bad := Tbl.diag X ℂ fun n i ↦ ¬ p u n i
  have hi : bad.DefinedAt v A := (Tbl.price_diag K _).intg.definedAt _ _
  dsimp only
  rw [← H.onD_mul_slot ht hM hi hx]
  let D' := D + ((t : ℝ) - u) * logp v.1
  have hx' : H.onD v d k (M.mul bad) x ∈
      (H.onD v d k (Tbl.radix X ℂ v.1 D')).map (H.slot v d k X (B.subHeight t) A) := by
    refine H.onD_radix_of_bound ht (hM.mul hi) D'
      (fun g hg ↦ (hb u hu g hg).mono fun n hn i j ↦ ?_) (Hom.map_mem _ hx)
    rw [Tbl.mul_diag_apply]
    split
    · exact hn i j ‹_›
    · rw [map_zero,norm_zero]
      exact norm_nonneg _
  have hd' (r : ℝ) (hr : (u : ℝ) - η ≤ r) :
      d < (D' - ((t : ℝ) - r) * logp v.1) * B.band.lower := by
    rw [← div_lt_iff₀ B.band.lower_pos]
    have hr' := mul_le_mul_of_nonneg_right hr hl.le
    dsimp [D']
    linarith only [hr', (lt_div_iff₀ hl).mp hη']
  rcases le_or_gt ((u : ℝ) - η) 0 with h₀|h₀
  · left
    have hn := hd' 0 h₀
    rw [sub_zero] at hn
    obtain ⟨z,hz,hze⟩ := Hom.mem_map.mp hx'
    exact hze.symm.trans (Hom.mem_ker.mp (H.slot_radix_null X A ht hn hz))
  · right
    let r : Set.Ioo 0 B.h := ⟨(u : ℝ) - η,h₀,(sub_lt_self _ hη).trans u.prop.2⟩
    have hru : r ≤ u := (sub_lt_self _ hη).le
    exact ⟨r,le_rfl,H.slot_radix_le (B' := B.subHeight r) X A ht
      rfl (hru.trans hu) (hd' r le_rfl) hx'⟩

end OAI.NumberTheory.BSD.C02.Hub

namespace OAI.NumberTheory.BSD
open C02 Filter RankCircuits RankCircuits.EC Real ShaFiniteness Topology

namespace C04.Layout

variable {s : Scale} {X : Coord s} {ι : Type} [Fintype ι] {a : ι → ℝ} (l : Layout X a)
  {j : ι} {β : ι → ℝ} {q q' t u : ℝ}

private lemma gap_le_index (hj : 0 < β j) {n} {r c : X n}
    (hs : Hub.gate l q β t n r) (hf : ¬ Hub.gate l q' β u n c)
    (he : ∀ i, i ≠ j → (l.idx n r).2 i = (l.idx n c).2 i) :
    ((q' - q) + (t - u)) / β j * (l.d n j / a j) ≤
      ((((l.idx n c).2 j).val - ((l.idx n r).2 j).val : ℕ) : ℝ) := by
  have heq :
      (∑ i, max (β i) 0 * l.y n c i) - ∑ i, max (β i) 0 * l.y n r i =
        β j * (l.y n c j - l.y n r j) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · rw [max_eq_left hj.le, mul_sub]
    · intro i _ hi
      rw [y, y, he i hi, sub_self]
  rw [Hub.gate, mem_profileSupport] at hs hf
  have hle : ((q' - q) + (t - u)) / β j ≤ l.y n c j - l.y n r j := by
    rw [div_le_iff₀' hj, ← heq]
    dsimp only at hs hf
    linarith only [hs, hf]
  refine (mul_le_mul_of_nonneg_right hle
    (div_nonneg (Nat.cast_nonneg _) (l.pos _).le)).trans ?_
  have hd : (l.d n j : ℝ) ≠ 0 := (Nat.cast_pos.mpr (l.pos_d n r j)).ne'
  rw [y, y, ← sub_div, div_mul_div_cancel₀ hd, ← mul_sub, add_sub_add_right_eq_sub,
    mul_div_cancel_left₀ _ (l.pos _).ne', sub_le_iff_le_add]
  rw [← Nat.cast_add, Nat.cast_le]
  exact Nat.sub_le_iff_le_add.mp le_rfl

omit [Fintype ι] in
private lemma radix_norm_bound (p : Nat.Primes) (j : ι) {T G : ℝ}
    (ht : 0 ≤ T) (hg : T < G) :
    ∀ᶠ n in divF, exp (-(G * (l.d n j / a j))) ≤
      ‖((Modulus.radix p T).val n : Cp p)‖ := by
  have h₁ := (Modulus.radix p T).tendsto
  rw [Modulus.radix_w,max_eq_left ht] at h₁
  have h₂ := ((l.tendsto j).div_const (a j)).const_mul G
  rw [div_self (l.pos _).ne',mul_one] at h₂
  filter_upwards [h₁.eventually_lt h₂ hg] with n hn
  have hp : (0 : ℝ) < p.val := Nat.cast_pos.mpr p.prop.pos
  rw [Modulus.radix_val,Nat.cast_pow,norm_pow,cp_norm_p,
    ← le_log_iff_exp_le (by positivity), log_pow, log_inv, mul_neg, neg_le_neg_iff]
  rw [Modulus.radix_val,Nat.cast_pow,log_pow,div_right_comm _ (n:ℝ), ← mul_div_assoc,
      div_lt_div_iff_of_pos_right (by positivity)] at hn
  exact hn.le

variable [AG.JetMatAPI] [AG.JetLocalAPI]

private lemma jet_decay {E : Geo} {K : NF} {P Q : ι → Pt}
    (hP : ∀ i, P i ∈ Defined E K.field)
    (hQ : ∀ i, Q i ∈ Defined E K.field)
    (he : ∀ i, i ≠ j → P i = Q i)
    (hj : 0 < β j)
    {p : Nat.Primes} (hg : E.Good p) (e : ℂ ≃+* Cp p)
    {b D : ℝ} (hl : β j * logp p ≤ b)
    (hb : b ≤ contact E (.fin e) (P j) (Q j))
    (hD : 0 ≤ D)
    (hq : D < (b / β j) * (q' - q))
    (hut : u ≤ t) :
    ∀ᶠ n in divF, ∀ r c, ¬ Hub.gate l q' β u n c →
      ‖e ((Tbl.diag X ℂ (Hub.gate l q β t)).mul
        ((l.jet E K P p).mul (l.jetInv E K Q p)) n r c)‖ ≤
        ‖((Modulus.radix p (D + (t - u) * logp p)).val n : Cp p)‖ := by
  classical
  have hb₀ := (mul_pos hj (logp_pos p)).trans_le hl
  have hne : P j ≠ Q j := fun h ↦
    (contact_eq_zero_of_eq E (.fin e) h).not_gt (hb₀.trans_le hb)
  have hup : D + (t-u) * logp p < b * (((q' - q)+(t-u)) / β j) := by
    rw [← mul_div_assoc,mul_div_right_comm,mul_add,mul_comm _ (t-u)]
    exact add_lt_add_of_lt_of_le hq
      (mul_le_mul_of_nonneg_left ((le_div_iff₀' hj).mpr hl) (sub_nonneg.mpr hut))
  refine (l.radix_norm_bound p j
    (add_nonneg hD (mul_nonneg (sub_nonneg.mpr hut) (logp_pos p).le)) hup).mono ?_
  intro n hn r c hf
  rw [Tbl.diag_mul_apply]
  split
  case isFalse => rw [map_zero,norm_zero]; exact norm_nonneg _
  rename_i hs
  apply le_trans _ hn
  rw [Tbl.mul_apply, jet, jetInv, prod_mul_prod]
  let M := fun i ↦ AG.jetMat E (l.d n i) K.field (P i) p *
    (AG.jetMat E (l.d n i) K.field (Q i) p)⁻¹
  change ‖e (l.prod n M r c)‖ ≤ _
  by_cases hz : l.prod n M r c = 0
  · rw [hz,map_zero,norm_zero]
    exact (exp_pos _).le
  have hM (i) (hi : i ≠ j) : M i = 1 := by
    unfold M; rw [he i hi]
    exact Matrix.mul_nonsing_inv _ (AG.isUnit_det_jetMat (hQ i) _ _)
  have heq (i) (hi : i ≠ j) : (l.idx n r).2 i = (l.idx n c).2 i := by
    by_contra h
    apply l.factor_ne n M hz i
    rw [hM i hi, Matrix.one_apply_ne h]
  apply (l.prod_norm_le n M e r c).trans
  rw [Finset.prod_eq_single_of_mem j (Finset.mem_univ j)]
  · apply (AG.JetLocalAPI.contact hg e (hP j) (hQ j) _ _ _).trans
    rw [rho_eq_exp e hg hne, ← exp_nat_mul, exp_le_exp,
      mul_neg, neg_le_neg_iff, mul_comm _ (contact ..), mul_assoc b]
    exact mul_le_mul_of_nonneg_left (l.gap_le_index hj hs hf heq) hb₀.le |>.trans
      (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _))
  · intro i _ hi
    rw [hM i hi, heq i hi, Matrix.one_apply_eq, map_one,norm_one]

end C04.Layout

namespace C02.Hub
open C04 HeckeWeil.AR

variable [AG.JetMatAPI] [AG.JetLocalAPI] [DownAPI] [CellAPI] [RepAPI]
    {C : ℝ} {s : Scale} {K : NF} (H : Hub C s K) {E : Geo}
    {X : Coord s} {ι : Type} [Fintype ι] {a : ι → ℝ} (l : Layout X a)
    {w : ℝ} {B : Box} {c : Tint} (hc : c.F ≤ K)
    {v : K.Pl} (ha : B.h * logp v.1 ≤ w) (hg : E.Good v.1)
    {P Q : ι → Pt}
    (hP : ∀ i, P i ∈ Defined E K.field)
    (hQ : ∀ i, Q i ∈ Defined E K.field)
    (β : ι → ℝ) (j : ι) (hj : 0 < β j) (he : ∀ i, i ≠ j → P i = Q i)
    {b : ℝ} (hl : β j * logp v.1 ≤ b)
    (hb : ∀ g ∈ c.colors hc, b ≤ contact E (.fin (v.twist g).lift) (P j) (Q j))
    {q q' : ℝ}

include ha hg hP hQ hj he hl hb

private lemma contact_strict {d : ℝ} (hd₀ : 0 < d)
    (hd : d / B.band.lower < (b / β j) * (q' - q)) :
    H.spec v d ((H.vdown E l w B c P).cut (profileSupport q β)) ≤
      H.spec v d ((H.vdown E l w B c Q).cut (profileSupport q' β)) := by
  classical
  obtain ⟨k,hk⟩ := (eventually_enough v.1 B d).exists
  obtain ⟨D,hD,hq⟩ := exists_between hd
  rw [H.spec_vdown l hc ha hk hP, H.spec_vdown l hc ha hk hQ]
  apply (H.send v d k X w).map_mono
  refine iSup_le fun t ↦ ?_
  let M := (Tbl.diag X ℂ (gate l q β t)).mul
    ((l.jet E K P v.1).mul (l.jetInv E K Q v.1))
  have hm : M.mul (l.jet E K Q v.1) = (Tbl.diag X ℂ (fun n i ↦
      ((t : ℝ), l.y n i) ∈ profileSupport q β)).mul (l.jet E K P v.1) := by
    unfold M
    rw [Tbl.mul_assoc, Tbl.mul_assoc]
    funext n
    rw [Tbl.mul_apply, Tbl.mul_apply,Tbl.mul_apply,l.jetInv_mul_jet hQ,mul_one]
    rfl
  rw [← hm]
  refine H.le_rowSlot_decay hk (p := gate l q' β) ?_ (fun _ _ ↦ l.jet_local hQ _ _) ?_
    t hD ?_
  · exact fun _ _ h _ _ ↦ (profileSupport q' β).lower ⟨h, le_rfl⟩
  · intro g _
    exact ((Tbl.price_diag K _).intg.localAt _).mul
      ((l.jet_local hP v.1 _).mul (l.jetInv_local hQ (v.twist g)))
  · intro u hu g hgv
    exact l.jet_decay hP hQ he hj hg (v.twist g).lift hl (hb g hgv)
      ((div_pos hd₀ B.band.lower_pos).trans hD).le hq hu

lemma vdown_contact_proof (_hq : q' ≤ B.h)
    {d : ℝ} (hd : d ≤ (b / β j) * B.band.lower * (q' - q)) :
    H.spec v d ((H.vdown E l w B c P).cut (profileSupport q β)) ≤
      H.spec v d ((H.vdown E l w B c Q).cut (profileSupport q' β)) := by
  rcases le_or_gt d 0 with hn|hd₀
  · exact H.spec_le_nonpos hn _ _
  rw [mul_right_comm, ← div_le_iff₀ B.band.lower_pos] at hd
  have h : profileSupport q β = ⨆ t : Set.Iio q, profileSupport t β := by
    refine le_antisymm ?_ (iSup_le fun t ↦ profileSupport_mono β t.prop.le)
    intro x hx
    obtain ⟨t, ht, htq⟩ := exists_between (mem_profileSupport.mp hx)
    exact le_iSup (fun t : Set.Iio q ↦ profileSupport t β) ⟨t,htq⟩
      (mem_profileSupport.mpr ht)
  rw [h, DownRep.cut_iSup]
  refine le_of_tendsto' (((H.continuous_spec v d _).tendsto _).comp
    (tendsto_atTop_iSup ?_)) (fun t ↦ ?_)
  · exact fun _ _ h ↦ DownRep.cut_mono _ (profileSupport_mono β h)
  · exact H.contact_strict l hc ha hg hP hQ β j hj he hl hb hd₀
      (hd.trans_lt (mul_lt_mul_of_pos_left (sub_lt_sub_left t.prop q')
        (div_pos ((mul_pos hj (logp_pos _)).trans_le hl) hj)))

end C02.Hub
end OAI.NumberTheory.BSD
