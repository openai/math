module
public import OAI.NumberTheory.BSD.RADCOM.C04.First.Stages
import OAI.NumberTheory.BSD.RADCOM.C04.First.Bracket
import OAI.NumberTheory.BSD.RADCOM.C04.First.Paint
import OAI.NumberTheory.BSD.RADCOM.C04.First.Supplement
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.BoxBasic
import OAI.NumberTheory.BSD.RADCOM.C04.Join.Complement
import OAI.NumberTheory.BSD.RADCOM.C04.Lift.ECost

/-!
# Complementary portraits with uniform prices

Both properties follow from a common induction. Add portrait terms in
order of decreasing age. Peel off a new row supplement to the previously
added row spaces. This yields a direct sum (even in different blocks)
rather than a mere join.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.First
open Tape OAI.NumberTheory.HeckeWeil.AR Filter Topology


section Closure

variable {L : Type*} [RankLat L]

private structure ExtProp (P : L → Prop) : Prop where
  bot : P ⊥
  join : ∀ {x y a b}, x ≤ a → y ≤ b → Disjoint a b → IsComplemented (a ⊔ b) →
    P x → P y → P (x ⊔ y)
  limit : ∀ {f : ℕ → L}, Monotone f → (∀ n, P (f n)) → P (⨆ n, f n)

private lemma pass {P : L → Prop} (hP : ExtProp P)
    {ι : Type*} (f : ι → L) (h : ∀ s : Finset ι, P (s.sup f)) :
    P (⨆ i, f i) := by
  classical
  let g (s : Finset ι) := s.sup f
  have hg : Monotone g := fun _ _ => Finset.sup_mono
  have : (⨆ i, f i) = ⨆ s, g s :=
    le_antisymm (iSup_le fun i => le_iSup_of_le {i} (Finset.le_sup (by simp)))
      (iSup_le fun _ => Finset.sup_le fun i _ => le_iSup _ i)
  rw [this]
  have hc : (⨆ s, g s) ∈ closure (Set.range g) :=
    mem_closure_of_tendsto (tendsto_atTop_iSup hg)
      (.of_forall fun s => Set.mem_range_self s)
  obtain ⟨x,hx,ht⟩ := mem_closure_iff_seq_limit.mp hc
  choose s hs using hx
  let u n := (Finset.range (n+1)).sup s
  have hu : Monotone u := fun _ _ hm =>
    Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ hm))
  have : (⨆ s, g s) = ⨆ n, g (u n) := by
    refine le_antisymm (le_of_tendsto' ht (fun n => ?_)) (iSup_le fun _ => le_iSup ..)
    rw [← hs]
    exact le_iSup_of_le n (hg (Finset.le_sup (by simp)))
  rw [this]
  exact hP.limit (hg.comp hu) (fun n => h (u n))

private lemma compExt : ExtProp (L := L) IsComplemented where
  bot := isComplemented_bot
  limit := complemented_iSup_nat
  join := by
    intro x y a b hx hy hd hc hcx hcy
    have h : IsComplemented (a ⊔ y) := by
      rw [sup_comm]
      apply complemented_of_sup_inf (y := b)
      · rwa [sup_comm y a, sup_assoc, sup_eq_right.mpr hy]
      · rwa [sup_inf_assoc_of_le _ hy, hd.eq_bot, sup_bot_eq]
    apply complemented_of_sup_inf (y := a)
    · rwa [sup_comm, ← sup_assoc, sup_eq_left.mpr hx]
    · rwa [sup_inf_assoc_of_le _ hx, (hd.symm.mono_left hy).eq_bot, sup_bot_eq]

end Closure

variable (T : First) [T.Seed] [T.Slots] [AngleAPI.{1,0}]
variable {d : Dim T.M} {B : Box} {w : ℝ}

private def joint (G : Set T.Color) (w : ℝ) (B : Box) (S : Row d) : T.L d w :=
  ⨆ g : G, T.cyl w B g S

section Joint
variable (G : Set T.Color) {S S' : Row d}

private lemma joint_len (hw : B.mass ≤ w) (hS : S.Good T.K) :
    len (T.joint G w B S) = (Nat.card G : ℝ) * (S.ratio * B.mass) := by
  classical
  have hi := (T.indep_slot d hw).comp (f := fun g : G => g.val) Subtype.val_injective
  rw [joint, hi.len_iSup_of_le (fun g => T.raw_le hw g hS)]
  simp only [T.raw_len hw _ hS, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Nat.card_eq_fintype_card]

private lemma joint_bot (d : Dim T.M) (hw : B.mass ≤ w) :
    T.joint (d := d) G w B ⊥ = ⊥ := by
  rw [← len_eq_zero, T.joint_len G hw Row.good_bot, Row.ratio_bot, zero_mul, mul_zero]

private lemma joint_sup (hw : B.mass ≤ w) (hS : S.Good T.K) (hS' : S'.Good T.K) :
    T.joint G w B (S ⊔ S') = T.joint G w B S ⊔ T.joint G w B S' := by
  simp only [joint, T.raw_sup hw _ hS hS', iSup_sup_eq]

private lemma joint_mono {B' : Box} (hb : B' ≤ B) (hw : B.mass ≤ w) (hS : S.Good T.K) :
    T.joint G w B' S ≤ T.joint G w B S :=
  iSup_mono fun _ => T.raw_mono hb hw _ hS hS (.of_forall fun _ => le_rfl)

omit [T.Seed] [T.Slots] [AngleAPI.{1,0}] in
private lemma joint_congr (w B) (h : ∀ᶠ i in limFilter, S i = S' i) :
    T.joint G w B S = T.joint G w B S' :=
  iSup_congr fun _ => T.cyl_congr w B _ h

private lemma joint_disjoint (hw : B.mass ≤ w) (hS : S.Good T.K) (hS' : S'.Good T.K)
    (hd : S ⊓ S' = ⊥) :
    Disjoint (T.joint G w B S) (T.joint G w B S') := by
  have hi := (T.indep_slot d hw).comp (f := fun g : G => g.val) Subtype.val_injective
  rw [disjoint_iff, joint, joint, hi.inf_iSup_iSup (fun g => T.raw_le hw g hS)
    (fun g => T.raw_le hw g hS')]
  exact bot_unique (iSup_le fun g => (T.raw_disjoint hw g hS hS' hd).eq_bot.le)

private lemma joint_complemented (hw : B.mass ≤ w) (hS : S.Good T.K) :
    IsComplemented (T.joint G w B S) := by
  obtain ⟨f,R,hR,hs,hd,-⟩ := IMat.complement_row S T.K
  apply complemented_of_disjoint_of_sup (T.joint_disjoint G hw hS hR.good hd)
  rw [← T.joint_sup G hw hS hR.good, hs, joint]
  simp_rw [T.raw_top d hw]
  exact T.complemented_slots d (B.mass_nonneg.trans hw) (fun _ => B) (fun g : G => g.val)
    (fun _ _ h h' => (h (Subtype.ext h')).elim)

end Joint

private lemma palette
    {S : ℝ → Row d} (hw : B.mass ≤ w) (hS : Portrait T.K B.h S)
    (G : Set T.Color)
    {P : T.L d w → Prop} (hP : ExtProp P)
    (step : ∀ u ∈ Set.Ioc 0 B.h, ∀ Q : Row d, ∃ R : Row d,
      R.Good T.K ∧ (∀ᶠ i in limFilter, Q i ⊔ R i = Q i ⊔ S u i) ∧ Q ⊓ R = ⊥ ∧
      P (T.joint G w (B.band.box u) R)) :
    P (⨆ g : G, T.paint w B g S) := by
  let cell u := T.joint (d := d) G w (B.band.box u)
  let f (u : Set.Ioc 0 B.h) := cell u (S u)
  have : (⨆ g : G, T.paint w B g S) = ⨆ u, f u := by
    simp only [paint, ← iSup_subtype'']
    exact iSup_comm
  rw [this]
  have usable (u : Set.Ioc 0 B.h) : (B.band.box u).mass ≤ w :=
    (Box.mass_le_mass (Box.band_box_le u.2.2)).trans hw
  suffices aux : ∀ s : Finset (Set.Ioc 0 B.h), P (s.sup f) ∧ ∃ Q : Row d, Q.Good T.K ∧
      s.sup f ≤ T.joint G w B Q ∧
      ∀ t : Set.Ioc 0 B.h, (∀ u ∈ s, t ≤ u) → cell t Q ≤ s.sup f by
    exact pass hP f (fun s => (aux s).1)
  intro s
  induction s using Finset.induction_on_min with
  | empty =>
    exact ⟨hP.bot, ⊥, Row.good_bot, bot_le,
      fun t _ => (T.joint_bot G d (usable t)).le⟩
  | insert u s hs ih =>
    obtain ⟨px,Q,hQ,hx,hl⟩ := ih
    obtain ⟨R,hR,he,hd,py⟩ := step _ u.2 Q
    have hy : cell u R ≤ T.joint G w B R :=
      T.joint_mono G (Box.band_box_le u.2.2) hw hR
    have e : cell u Q ⊔ cell u R = cell u Q ⊔ f u := by
      dsimp only [f, cell]
      rw [← T.joint_sup G (usable u) hQ hR,
        ← T.joint_sup G (usable u) hQ (hS.good u.2)]
      exact T.joint_congr G _ _ he
    have e' : s.sup f ⊔ cell u Q = s.sup f :=
      sup_eq_left.mpr (hl u (fun a ha => (hs a ha).le))
    have ee : (insert u s).sup f = s.sup f ⊔ cell u R := by
      rw [Finset.sup_insert, sup_comm, ← e', sup_assoc, sup_assoc, e]
    rw [ee]
    constructor
    · refine hP.join hx hy (T.joint_disjoint G hw hQ hR hd) ?_ px py
      rw [← T.joint_sup G hw hQ hR]
      exact T.joint_complemented G hw (hQ.sup hR)
    · refine ⟨Q ⊔ R, hQ.sup hR, ?_, ?_⟩
      · rw [T.joint_sup G hw hQ hR]
        exact sup_le_sup hx hy
      · intro t ht
        dsimp only [cell]
        rw [T.joint_sup G (usable t) hQ hR]
        have htu : t.val ≤ u.val := ht u (Finset.mem_insert_self ..)
        exact sup_le_sup (hl t (fun a ha => ht a (Finset.mem_insert_of_mem ha)))
          (T.joint_mono G (Box.box_le_box le_rfl htu) (usable u) hR)

private lemma by_piece
    {S : ℝ → Row d} (hw : B.mass ≤ w) (hS : Portrait T.K B.h S)
    (G : Set T.Color)
    {P : T.L d w → Prop} (hP : ExtProp P)
    (piece : ∀ u ∈ Set.Ioc 0 B.h, ∃ a : ℝ,
      (∃ (e : Dim T.M) (A : IMat e d),
        A.Small T.K a ∧ ∀ᶠ i in limFilter, A.row i = S u i) ∧
      ((B.band.box u).mass ≤ w → ∀ (f : Dim T.M) (R : IMat f d),
        R.Small T.K a → R.row.ratio = f.ratio →
        P (T.joint G w (B.band.box u) R.row))) :
    P (⨆ g : G, T.paint w B g S) := by
  apply T.palette hw hS G hP
  intro u hu Q
  obtain ⟨a,⟨e,A,hA,he⟩,h⟩ := piece u hu
  obtain ⟨f,R,hR,hs,hd,hr⟩ := hA.supplement Q
  refine ⟨R.row,hR.good, ?_, hd,
    h ((Box.mass_le_mass (Box.band_box_le hu.2)).trans hw) f R hR hr⟩
  filter_upwards [he] with i hi
  rw [← hi]
  exact congrFun hs i

private lemma complemented (hw : B.mass ≤ w) (g)
    {S : ℝ → Row d} (hS : Portrait T.K B.h S) :
    IsComplemented (T.paint w B g S) := by
  have eq : T.paint w B g S = ⨆ g' : ({g} : Set T.Color), T.paint w B g' S :=
    le_antisymm (le_iSup_of_le ⟨g,rfl⟩ le_rfl)
      (iSup_le fun g' => by rw [show (g' : T.Color) = g from g'.2])
  rw [eq]
  apply T.by_piece hw hS _ compExt
  intro u hu
  obtain ⟨e,A,a,hA,he⟩ := hS.good hu
  exact ⟨a,⟨e,A,hA,he⟩,fun hw' _ _ hR _ => T.joint_complemented _ hw' hR.good⟩

variable [CutAPI.{1}]

omit [T.Seed] [T.Slots] in
private lemma costExt {c : ℝ} (hc : 0 ≤ c) :
    ExtProp (fun x => (T.arith d w).eht x ≤ ENNReal.ofReal (len x * c)) where
  bot := by simp [Arith.eht_bot]
  join := by
    intro x y _ _ hx hy hd _ px py
    have h := len_val x y
    rw [(hd.mono hx hy).eq_bot, len_bot, zero_add] at h
    rw [h, add_mul, ENNReal.ofReal_add
      (mul_nonneg (len_nonneg _) hc) (mul_nonneg (len_nonneg _) hc)]
    exact le_add_self.trans ((Arith.eht_submod _ x y).trans (add_le_add px py))
  limit := by
    intro x hx ih
    have ht := tendsto_atTop_iSup hx
    exact (T.arith d w).lowerSemicontinuous_eht.isClosed_epigraph.mem_of_tendsto
      (ht.prodMk_nhds (ENNReal.tendsto_ofReal (((continuous_len.tendsto _).comp ht).mul_const c)))
      (.of_forall ih)

omit [CutAPI.{1}] in
private lemma via_joint_top {f : Dim T.M} {R : IMat f d} {W c : ℝ}
    (G : Set T.Color)
    (hw : B.mass ≤ w) (hW : w ≤ W)
    (hR : R.Small T.K (W-w)) (hr : R.row.ratio = f.ratio)
    (h : let x := ⨆ g : G, T.slot f W B g
         (T.arith f W).eht x ≤ ENNReal.ofReal (len x * c)) :
    let x := T.joint G w B R.row
    (T.arith d w).eht x ≤ ENNReal.ofReal (len x * c) := by
  let y := ⨆ g : G, T.slot f W B g
  have hlen : len (T.joint G w B R.row) = len y := by
    have he : y = T.joint (d := f) G W B ⊤ := by
      simp only [y, joint, T.raw_top f (hw.trans hW)]
    rw [he, T.joint_len G hw hR.good, T.joint_len G (hw.trans hW) Row.good_top,
      hr, Row.ratio_top]
  have hmap : (T.mat R W w).map y = T.joint G w B R.row := by
    unfold y
    rw [joint, Pull.map_iSup]
    exact iSup_congr fun _ => T.as_cyl hR (.of_forall fun _ => rfl) hw hW _
  dsimp only
  rw [hlen, ← hmap]
  exact (Paid.cost_map_le _ (Arith.eht_bot _) _).trans h

private lemma priced [LowerStage] {C : ℝ} (hc : 0 < C) (hf : T.FiberPrice C) :
    T.Price C where
  nonneg := hc.le
  lower p hp hw _ hhom y := LowerStage.lower T p hp hw hhom y
  paint := by
    intro F _ hF hK g d B w s hw hs S hS hb
    let G : Set T.Color := {σ | NF.restrictGal hK σ = g}
    let L := fieldLog F + Real.log (2 / B.ell)
    have hL : 0 ≤ L := add_nonneg (fieldLog_nonneg _) (Real.log_nonneg
      ((one_le_div B.ell_pos).mpr (B.ell_le.trans (by norm_num))))
    let c := B.avgNu * (w+s + C * B.h * L)
    have hc' : 0 ≤ c := mul_nonneg B.avgNu_pos.le (add_nonneg
      (add_nonneg (B.mass_nonneg.trans hw) hs) (mul_nonneg (mul_nonneg hc.le B.h_nonneg) hL))
    dsimp only
    rw [iSup_subtype', mul_assoc]
    refine T.by_piece hw hS G (T.costExt hc') ?_
    intro u hu
    refine ⟨s,hb u hu, ?_⟩
    intro hw' f R hR hr
    have hW : w ≤ w+s := le_add_of_nonneg_right hs
    apply T.via_joint_top G hw' hW (hR.mono (by linarith)) hr
    have h := hf hF hK g f (hw'.trans hW)
    dsimp only at h ⊢
    rw [iSup_subtype', mul_assoc] at h
    refine h.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left ?_ (len_nonneg _)))
    exact mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Box.band_box_le hu.2).2 hc.le) hL)) B.avgNu_pos.le

public theorem canvasStage [LowerStage] : CanvasStage where
  canvas T _ _ _ := {
    toDrawing := inferInstance
    complemented_paint := fun hw g _ h => T.complemented hw g h }
  price T _ _ _ := T.priced

end OAI.NumberTheory.BSD.RADCOM.First
