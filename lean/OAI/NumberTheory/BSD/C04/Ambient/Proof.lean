module

public import OAI.NumberTheory.BSD.C04.Ambient.Comparison
public import OAI.NumberTheory.BSD.C04.G.B.Passage
import OAI.NumberTheory.BSD.C04.Ambient.Prices

/-!
# Comparison via passage to limit flags and prices
-/

noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.BSD.C02 Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.C04

open G

open RankCircuits in
private lemma someSector : Nonempty Sector := by
  have : IsGalois ℚ (⊥ : Amb) := IsGalois.of_equiv_equiv
    (f := RingEquiv.refl ℚ) (g := (IntermediateField.botEquiv ℚ ℂ).symm.toRingEquiv)
    (RingHom.ext fun t => ((IntermediateField.botEquiv ℚ ℂ).symm.commutes t).symm)
  exact ⟨{ F := ⊥, p := ⟨2,Nat.prime_two⟩, v := Classical.ofNonempty }⟩

private lemma law_test {L L' : Type*} [RankLat L] [RankLat L'] {x : F L} {y : F L'}
    (h : ∀ t, gap x (anchor t) = gap y (anchor t)) (t) :
    len (scut x t) = len (scut y t) := by
  have e : displ 0 x = displ 0 y := strike_ext (displ_int ..) (displ_int ..) fun s => by
    rw [displ_call, displ_call]
    exact h s
  refine tendsto_nhds_unique_of_eventuallyEq (tendsto_cut_right x t).len
    (tendsto_cut_right y t).len (.of_forall fun s => ?_)
  dsimp only
  rw [← tail_displ, ← tail_displ, e]

section First

variable {I : Type} {u : Ultrafilter I} {K : I → NF} {A : ∀ i, CA (K i)} {k : I → ℝ}
variable (M : FirstModel u A k)

private lemma firstRecovers {x : ∀ i, F (A i).L} (h : RLim.FCapped u x) :
    M.Recovers x (M.r₁.flim x) := by
  have h' := M.r₁.FLim_capped h
  have e (t) : M.r.lim (fun i => cut (restr ⊤ (x i)) t) = M.r₁.lim (fun i => cut (x i) t) := by
    exact congrArg M.r.lim (funext fun i => Subtype.ext (by rw [coe_cut_restr, top_inf_eq]))
  refine ⟨⟨?_,?_⟩, h'.capped h, ?_⟩
  · intro t; rw [e]; exact h'.scut_le t
  · intro t; rw [e]; exact h'.le_cut t
  · obtain ⟨a,b,h⟩ := h
    refine ⟨a, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [h] with i hi
    have le := monotone_restr ⊤ hi.1
    rw [restr_anchor] at le
    rw [gap_of_le le, mul_zero]

end First

section Compare

variable {I N : Type} {u : Ultrafilter I} {π : I → N} {K : N → NF}
variable {A B : ∀ n, CA (K n)} {P : ∀ n, Pair (A n) (B n)}
variable {Sp : (∀ n, F (A n).L) → Prop} (hSp : TestClosed Sp)
variable {s : I → ℝ} {C : ∀ i, (B (π i)).L} {m : ℝ}
variable (M : FirstModel u (fun i => A (π i)) (fun _ => m))
variable {T : SecondModel u (fun i => B (π i)) m s C}

private def domain (hSp : TestClosed Sp) : SpecSet M.a.L where
  flag y := ∃ f, Sp f ∧ IsTest u π f ∧ M.r₁.FLim (fun i => f (π i)) y
  capped := by rintro _ ⟨_, -, h, lim⟩; exact lim.capped h
  flag_zero := ⟨_, hSp.zero, RLim.FCapped_zero _, M.r₁.FLim_zero⟩
  flag_shift := by
    rintro _ ⟨_, hf, h, lim⟩ t
    exact ⟨_, hSp.shift hf t, h.shift t, lim.shift t⟩
  flag_dil := by
    rintro _ ⟨_, hf, h, lim⟩ t
    exact ⟨_, hSp.dil hf t, h.dil t, lim.dil t⟩
  flag_sup := by
    rintro _ _ ⟨_, hf, h, lim⟩ ⟨_, hg, h', lim'⟩
    exact ⟨_, hSp.sup hf hg, h.sup h', lim.sup lim'⟩

variable {M}
variable (D : Passage u π (fun i x => dil (s i) ((P (π i)).G x)) C Sp m M.r₁ T.r)

private def flagMatch (D : Passage u π (fun i x => dil (s i) ((P (π i)).G x)) C Sp m M.r₁ T.r) :
    FlagMatch M.a.L T.a.L (domain M hSp) where
  Rel x y := ∃ f, Sp f ∧ IsTest u π f ∧ M.r₁.FLim (fun i => f (π i)) x ∧ D.S f = y
  specified _ := ⟨fun ⟨_,h,c,l⟩ => ⟨_,_,h,c,l,rfl⟩, fun ⟨_,_,h,c,l,_⟩ => ⟨_,h,c,l⟩⟩
  rel_zero := ⟨_, hSp.zero, RLim.FCapped_zero _, M.r₁.FLim_zero, D.zero⟩
  rel_shift := by
    rintro _ _ ⟨_,h,c,l,rfl⟩ t
    exact ⟨_, hSp.shift h t, c.shift t, l.shift t, D.shift_eq c t⟩
  rel_dil := by
    rintro _ _ ⟨_,h,c,l,rfl⟩ t
    exact ⟨_, hSp.dil h t, c.dil t, l.dil t, D.dil_eq c t⟩
  rel_sup := by
    rintro _ _ _ _ ⟨_,h,c,l,rfl⟩ ⟨_,h',c',l',rfl⟩
    exact ⟨_, hSp.sup h h', c.sup c', l.sup l', D.sup_eq c h c' h'⟩
  len_scut_eq := by
    rintro x _ ⟨_,h,c,l,rfl⟩ t
    rw [← l.flim_eq]
    exact law_test (D.law c h) t

private lemma secondRecovers (h : RestrictionOK u π (fun i x => dil (s i) ((P (π i)).G x)) C Sp)
    {f : ∀ n, F (A n).L} (hf : IsTest u π f) :
    T.Recovers (fun i => dil (s i) ((P (π i)).G (f (π i)))) (D.S f) := by
  refine ⟨D.lim hf, ?_, ?_⟩
  · obtain ⟨a,b,h⟩ := hf
    exact ⟨a,b,D.cap h⟩
  · obtain ⟨a,b,hf⟩ := hf
    have e := (h.below f a b hf).const_mul m
    rw [mul_zero] at e
    exact ⟨a, e.congr fun i => by rw [← mul_div_assoc, div_mul_eq_mul_div]⟩

variable [UFree u]

private lemma price
    (h : RestrictionOK u π (fun i x => dil (s i) ((P (π i)).G x)) C Sp)
    (v : Sector) :
    PriceComparison M.a T.a (flagMatch hSp D) v.weight (M.ch v) (T.ch v) where
  pos := v.weight_pos
  left := M.isCh v
  right := T.isCh v
  envelopes := by
    intro g g' w w' hg hw nw
    have nw' := hw.nonneg_iff.mpr nw
    obtain ⟨f, -, hf, limf, rfl⟩ := hg
    obtain ⟨z, -, hz, limz, rfl⟩ := hw
    obtain rfl := limf.flim_eq
    obtain rfl := limz.flim_eq
    let p n := (A n).opt (v.group (K n)) (f n) (z n)
    have hp : IsTest u π p := by
      obtain ⟨a,b,hf⟩ := hf
      obtain ⟨c,d,hz⟩ := hz
      exact ⟨_,_, ((hf.and hz).and (M.exhausts v.F)).mono fun i hi =>
        (A (π i)).cap_sector_opt v hi.2 hi.1.1 hi.1.2⟩
    refine ⟨M.r₁.flim (fun i => p (π i)), D.S p, ?_, ?_, ?_, ?_, ?_⟩
    · refine AmbientModel.envelope v (firstRecovers M hf) (firstRecovers M hz)
        nw (firstRecovers M hp) (fun i => ?_)
      simpa only [dil_one] using
        (A (π i)).solved_opt v zero_lt_one (f (π i)) (z (π i))
    · refine AmbientModel.envelope v (secondRecovers D h hf) (secondRecovers D h hz)
        nw' (secondRecovers D h hp) (fun i => ?_)
      unfold p
      rw [(P (π i)).optim]
      exact (B (π i)).solved_opt v (T.s_pos i) _ _
    · refine tendsto_nhds_unique_of_eventuallyEq (M.r₁.FLim2_capped hp).tendsto_len
        ((M.r₁.FLim2_capped hf).tendsto_len.add
          ((M.r₁.FLim2_capped hz).tendsto_len.const_mul v.weight)) ?_
      filter_upwards [M.exhausts v.F] with i hi
      unfold p
      rw [(A (π i)).len_sector_opt v hi, mul_add, mul_left_comm m v.weight]
    · have test : IsTest u π (fun n => (0 : F (A n).L)) := RLim.FCapped_zero _
      simpa only [D.zero, inf_idem, len_zero, zero_add, M.r₁.FLim_zero.flim_eq]
        using D.two test hp
    · rintro _ ⟨y,hy,cy,ly⟩
      have eq := D.law cy hy 0
      simp only [anchor_zero] at eq
      rw [← ly.flim_eq, ← eq]
      exact D.two hp cy

end Compare

public theorem comparisonFill [PassageGap] : ComparisonGap where
  compare := by
    intro I N u _ π K A B P Sp hSp s C hC h m hm M T
    have hl (i) : IsLift (fun x => dil (s i) ((P (π i)).G x)) := by
      refine ⟨?_, s i, (T.s_pos i).le, fun x y _ _ => ?_⟩
      · dsimp only; rw [(P (π i)).isoGauss.zero, dil_zero]
      · rw [dist_dil (T.s_pos i).le, (P (π i)).isoGauss.dist_eq]
    obtain ⟨D⟩ := PassageGap.obtain_passage h
      (.of_forall fun i => (P (π i)).rank_left)
      (.of_forall hl) (.of_forall hC.len_pos) hm M.r₁ T.r
    obtain ⟨v⟩ := someSector
    have hp := price hSp D h
    let e : Match M.a T.a (domain M hSp) := ⟨flagMatch hSp D, (hp v).ht_eq⟩
    refine ⟨_, ?_, e, fun v' =>
      localMatch_of_ch (M.localCh v') (T.localCh v') (hp v').ch_eq⟩
    intro f hf cf
    exact ⟨_, M.r₁.FLim2_capped cf, f, hf, cf, M.r₁.FLim_capped cf⟩

end OAI.NumberTheory.BSD.C04
