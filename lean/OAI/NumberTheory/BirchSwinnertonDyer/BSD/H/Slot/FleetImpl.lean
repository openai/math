module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Slot.Harbor.Test
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Slot.Harbor.Full
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Ops
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Functor
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Matrix ranks and assembly of S1/S2

For reflection through an injective matrix we test simultaneously at many
primes. No Smith estimate needed: the literal wires and place pins can each
be used at arbitrarily large widths.

-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Slot

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open P2 P2.Count P2.Primary Model


open H2 SharedCat _root_.CategoryTheory CategoryTheory Limits Filter Real
open scoped Classical ENNReal

variable {σ : Scale} {F : Level} {A : Plan σ F} {t : Tariff} (H : Harbor A t)
  {c d : Coords σ} {u w : ℝ}

namespace Harbor
namespace PinTest

variable (B : FreqBox)

def s (p : Nat.Primes) := B.h * logPeriod p + 1



lemma sn (p) : 0 ≤ s B p :=
  add_nonneg (mul_nonneg B.pos.le (logPeriod_pos _).le) zero_le_one

def pole (p) := s B p • Pole.atBase (.finite (ratPlace p))

lemma pin (p) : Pin F (pole B p) :=
  Pane.target_pin (.whole p) trivial (sn B p)

lemma width (p) : (pole B p).width = s B p := by simp [pole]

lemma meet (c : Coords σ) (I : Finset Nat.Primes) :
    Pin F (∑ p ∈ I, pole B p) ∧
    (⨅ p ∈ I, wirePin F c w (pole B p)) = wirePin F c w (∑ p ∈ I, pole B p) := by
  induction I using Finset.induction with
  | empty => simp [wirePin_zero,Pin.zero]
  | insert p I hp ih =>
    have h := pin (F := F) B p
    rw [Finset.sum_insert hp]
    refine ⟨h.add ih.1, ?_⟩
    rw [Finset.iInf_insert,ih.2, ← wirePin_sup _ h ih.1]
    congr 1
    refine Pole.ext fun x => ?_
    rw [Pole.sup_apply,Pole.add_apply]
    rcases x with z|z
    · by_cases hz : z.base = .finite (ratPlace p)
      · have hz' : (∑ q ∈ I, pole B q) (.inl z) = 0 := by
          rw [Pole.sum_apply]
          refine Finset.sum_eq_zero fun q hq => ?_
          rw [pole,Pole.smul_apply,Pole.atBase_inl,hz,_root_.ite_eq_right,mul_zero]
          intro e
          have ep : p = q := congrArg FPlace.p (Place.finite.inj e)
          exact hp (ep ▸ hq)
        rw [hz',add_zero]
        exact max_eq_left (h.nn _)
      · have h0 : pole B p (.inl z) = 0 := by simp [pole,Pole.atBase_inl,hz]
        rw [h0,zero_add]
        exact max_eq_right (ih.1.nn _)
    · simp [pole,Pole.sum_apply]

lemma joint (c : Coords σ) (I : Finset Nat.Primes) (hw : ∑ p ∈ I, s B p ≤ w) :
    codim (⨅ p ∈ I, wirePin F c w (pole B p)) = ∑ p ∈ I, codim (wirePin F c w (pole B p)) := by
  obtain ⟨hp,e⟩ := meet (F := F) (w := w) B c I
  have hw' : (∑ p ∈ I, pole B p).width ≤ w := by simpa [width] using hw
  rw [e,codim_wirePin _ hp hw',Pole.width_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => (codim_wirePin c (pin B p) ?_).symm
  rw [width]; exact (Finset.single_le_sum (fun q _ => sn B q) hp).trans hw

lemma one (p) (ha : B.Active p w) (Y : Subobject (wire F c w)) (g : F.G) :
    codim (Y.fmap A.gen.inc ⊔ H.ker c w B (.single F g)) ≤
      codim (Y ⊔ wirePin F c w (pole B p)) := by
  obtain ⟨v,rfl⟩ := prime_surj F p
  let D := B.digitDur v.p (s B v.p)
  have hD : 0 < D := by simp [D,FreqBox.digitDur,s]; positivity
  rw [← codim_gen H, ← mul_le_mul_iff_right₀ hD,
    ← A.codim_red v hD.le, ← A.codim_red v hD.le,A.red_fmap v hD.le, Subobject.fmap_sup]
  refine codim_anti (sup_le ?_ ?_)
  · rw [← A.red_fmap v hD.le]
    exact A.red_mono v hD.le le_sup_left
  · refine (H.digit_pin hD.le (.whole v.p) trivial (lands_tint (.whole v.p) trivial) rfl c B ha
      (sn B v.p) le_rfl).trans ?_
    refine (H.all_single hD.le c (active_width_nonneg ha) B g).trans ?_
    rw [← H.red_eq v hD.le c B ha]
    exact A.red_mono v hD.le le_sup_right

lemma many (I : Finset Nat.Primes) (hw : ∑ p ∈ I, s B p ≤ w)
    (Y : Subobject (wire F c w)) (g : F.G) :
    I.card * codim (Y.fmap A.gen.inc ⊔ H.ker c w B (.single F g)) ≤ codim Y := by
  let Z (p) := Y ⊔ wirePin F c w (pole B p)
  calc
    _ ≤ ∑ p ∈ I, codim (Z p) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun p hp => one H B p
        ((le_add_of_nonneg_right zero_le_one).trans
          ((Finset.single_le_sum (fun q _ => sn B q) hp).trans hw)) Y g
    _ = codim (⨅ p ∈ I, Z p) :=
      (codim_biInf_enlarge (joint B c I hw) (fun _ _ => le_sup_right)).symm
    _ ≤ _ := codim_anti (le_iInf₂ fun _ _ => le_sup_left)

def gap (M : Mat c c) (u w : ℝ) (g) :=
  codim (H.ker c u B (.single F g)) -
    codim (A.gen.pull (feed F u w M) (H.ker c w B (.single F g)))

variable {M : Mat c c}

lemma gap_mono (hu : 0 ≤ u) (hw : u ≤ w) (hM : Allowed σ F (w-u) M)
    {u' w' : ℝ} (hu' : u ≤ u') (e : w'-u' = w-u) (g) :
    gap H B M u w g ≤ gap H B M u' w' g := by
  have hM' := hM.mono e.ge
  have hw' : w ≤ w' := by linarith only [hu',e]
  have hw'' : u' ≤ w' := by linarith only [hw,e]
  rw [gap,← H.pull_widen c hu hu', ← H.pull_widen c (hu.trans hw) hw',
    ← pb_comp, feed_widen hM hw', ← widen_feed hu' hM',pb_comp]
  exact pull_delta _ (H.le_pull_feed (hu.trans hu') hw'' hM' B _)

lemma gap_eq (ha : B.Active two u) (hw : u ≤ w) (g) :
    gap H B M u w g = codim ((imageSubobject (feed F u w M)).fmap A.gen.inc ⊔
      H.ker c w B (.single F g)) := by
  rw [gap,H.codim_active c B ha, ← H.codim_active c B (ha.trans hw),
    Subobject.fmap_image, ← Subobject.push_top,sub_eq_iff_eq_add,add_comm]
  exact (codim_pull_add ..).symm

lemma gap_bound (hu : 0 ≤ u) (hw : u ≤ w) (hM : Allowed σ F (w-u) M) (hi : Inj σ M)
    (g) (I : Finset Nat.Primes) :
    I.card * gap H B M u w g ≤ cap F c * (w-u) := by
  obtain ⟨u',hm,_,ha⟩ := wide_exists (max u (∑ p ∈ I, s B p)) B two
  obtain ⟨hu',hw'⟩ := max_le_iff.mp hm.le
  let w' := w-u + u'
  have e : w'-u' = w-u := add_sub_cancel_right ..
  have hw'' : u' ≤ w' := le_add_of_nonneg_left (sub_nonneg.mpr hw)
  have := mono_feed (hM.mono e.ge) hi
  refine (mul_le_mul_of_nonneg_left (gap_mono H B hu hw hM hu' e g) (by positivity)).trans ?_
  rw [gap_eq H B ha hw'']
  refine (many H B I (hw'.trans hw'') _ g).trans_eq ?_
  rw [codim,size_imageSubobject,rk_of_mono,Primary.len_wire,Primary.len_wire,
    posPart_of_nonneg ((hu.trans hu').trans hw''),posPart_of_nonneg (hu.trans hu'),
    ← mul_sub,e]

lemma square (hu : 0 ≤ u) (hw : u ≤ w) (hM : Allowed σ F (w-u) M) (hi : Inj σ M) (g) :
    A.gen.pull (feed F u w M) (H.ker c w B (.single F g)) = H.ker c u B (.single F g) := by
  symm
  apply eq_of_codim (H.le_pull_feed hu hw hM B _)
  rw [← sub_nonpos]
  by_contra! h
  obtain ⟨n,hn⟩ := exists_nat_gt (cap F c * (w-u) / gap H B M u w g)
  obtain ⟨I,rfl⟩ := Infinite.exists_subset_card_eq Nat.Primes n
  exact not_lt_of_ge (gap_bound H B hu hw hM hi g I) ((div_lt_iff₀ h).mp hn)

private lemma surj_transpose {I J : Type} [Fintype I] [Fintype J] {X : Matrix J I Qbar}
    (h : Function.Injective X.mulVec) :
    Function.Surjective X.transpose.mulVec := by
  change Function.Surjective ⇑X.transpose.mulVecLin
  rw [← LinearMap.range_eq_top,Submodule.eq_top_iff_finrank_eq]
  change X.transpose.rank = _
  rw [Matrix.rank_transpose]
  exact LinearMap.finrank_range_of_inj (f := X.mulVecLin) h

private lemma pivot_left {I J : Type} [Fintype I] [Fintype J] (X : Matrix J I Qbar)
    (h : Function.Injective X.mulVec) :
    ∃ D : Matrix I J Qbar, (∀ i j, D i j = 0 ∨ D i j = 1) ∧ Function.Injective (D*X).mulVec := by
  obtain ⟨P,hP,hi⟩ := pivot _ (surj_transpose h)
  have he := surj_transpose hi
  rw [Matrix.transpose_mul,Matrix.transpose_transpose] at he
  exact ⟨P.transpose,fun i j => hP j i,
    (LinearMap.injective_iff_surjective (f := (P.transpose*X).mulVecLin)).mpr he⟩

end PinTest

lemma pull_box (hu : 0 ≤ u) (hw : u ≤ w)
    {M : Mat c d} (hM : Allowed σ F (w-u) M) (hi : Inj σ M) (B g) :
    A.gen.pull (feed F u w M) (H.ker d w B (.single F g)) = H.ker c u B (.single F g) := by
  choose! P he using fun n => PinTest.pivot_left (M n)
  have hP : Allowed σ F (w-w) P := by
    rw [sub_self]
    exact .bit (hi.mono fun n hn => (he n hn).1)
  have h := PinTest.square H B hu hw (hP.comp hM) (hi.mono fun n hn => (he n hn).2) g
  refine le_antisymm ?_ (H.le_pull_feed hu hw hM B _)
  rw [← h, ← feed_comp hM hP, pb_comp]
  exact Subobject.pull_mono _ (H.le_pull_feed (hu.trans hw) le_rfl hP B _)

def ship : Ship A where
  lenPres := H.lenPres
  ker := H.ker

abbrev world := H.ship.world

instance good : H.world.Good where
  anti_box c _ hu _ _ h g := H.anti_ker c hu h (.single F g)
  size_joint c _ hu _ s B g := H.size_joint s B g c hu
  le_pull_box hu hw _ hM B g := H.le_pull_feed hu hw hM B (.single F g)
  pull_box hu hw _ hM hi := H.pull_box hu hw hM hi

lemma cut_eq (c) (hw : 0 ≤ w) (B) (a : Tint) (ha : a.Good F) :
    H.world.cut c w (B.pole a) = H.ker c w B (.ofTint a ha) := by
  rw [H.world.cut_dye c hw B ha,(H.colors c hw B _).1,Shade.colors_ofTint]
  rfl

lemma span_pair {ι : Type} [Fintype ι] (v) {D} (hD : 0 ≤ D) (c) (hw : 0 ≤ w)
    (B : Option ι → FreqBox) (s : Option ι → Shade F)
    (sep : Independent v.p Finset.univ B s) (act : ∀ i, (B i).Active v.p w) :
    let X i := H.ker c w (B i) (s i)
    A.red v D (X none) ⊔ A.red v D (⨅ i, X (some i)) = ⊤ := by
  intro X
  have he : codim (⨅ i, A.red v D (X i)) = ∑ i, codim (A.red v D (X i)) := by
    simp_rw [X,fun i => H.red_eq v hD c _ (act i)]
    exact H.joint_univ v hD c hw B s sep act
  rw [iInf_option,Fintype.sum_option] at he
  rw [← codim_eq_zero]
  refine le_antisymm ?_ (codim_nonneg _)
  rw [← add_le_add_iff_left, codim_mod, add_zero]
  refine le_trans ?_ (codim_anti (inf_le_inf_left _
    (le_iInf fun i => A.red_mono v hD (iInf_le _ i))))
  rw [he,add_le_add_iff_left]
  simp only [A.codim_red v hD, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (codim_iInf_le _) hD

lemma span (c) (hw : 0 ≤ w) {B} {ι : Type} {s : Finset ι} {a C f}
    (v) {D} (hD : 0 ≤ D) (test : PeriodTest v.p B s a C f)
    (act : B.Active v.p w) (ok : a.Good F) :
    A.red v D (H.world.cut c w (B.pole a)) ⊔
      A.red v D (⨅ i : s, H.world.cut c w ((C i).pole (f i))) = ⊤ := by
  cases test with
  | period x C b cb eq disj pair =>
    simp_rw [fun B => H.cut_eq c hw B _ ok]
    let L (i : Option s) := i.elim B (fun j => C j)
    refine H.span_pair v hD c hw L (fun _ => .ofTint _ ok) ⟨⟨x,?_⟩,?_⟩ ?_
    · rintro (_|i) _
      · exact b
      · exact cb i i.property
    · intro i _ j _ hij
      left
      cases i <;> cases j
      · exact (hij rfl).elim
      · exact disj _ (Subtype.property _)
      · exact (disj _ (Subtype.property _)).symm
      · exact pair (Subtype.property _) (Subtype.property _)
          (fun e => hij (congrArg some (Subtype.ext e)))
    · rintro (_|i)
      · exact act
      · change (C i).h * _ ≤ _
        rw [eq i i.property]
        exact act
  | colors E unram g gs hne inj =>
    simp_rw [fun g => H.cut_eq c hw B (.single E g) ok]
    let k (i : Option s) := i.elim g (fun j => gs j)
    refine H.span_pair v hD c hw (fun _ => B) (fun i => .ofTint (.single E (k i)) ok)
      ⟨⟨_,fun _ _ => band_within ..⟩,?_⟩ (fun _ => act)
    intro i hi j hj hij
    refine Or.inr ⟨E,ok,unram,k i,k j,?_,rfl,rfl⟩
    cases i <;> cases j
    · exact (hij rfl).elim
    · exact hne _ (Subtype.property _)
    · exact (hne _ (Subtype.property _)).symm
    · rename_i i j
      exact fun e => hij (congrArg some (Subtype.ext (inj i.property j.property e)))

lemma codim_ker (c) (B : FreqBox) (ha : B.μ ≤ w) (s) :
    codim (H.ker c w B s) = s.units c * B.μ :=
  (H.colors c (B.μ_pos.le.trans ha) B s).2 ha

lemma period (c) (hc : cap F c = 1) (hw : 0 ≤ w) :
    Period t.r (Set.Iic F) w (H.world.loc c w) (H.world.cut c w) true where
  cost B a ha ok := by
    let s := Shade.ofTint a ok
    have hg := Tariff.gens_spec s.K
    have he := t.price_ofTint c w B a ok
    dsimp only at he
    rw [hc, one_mul] at he
    rw [H.cut_eq c hw B a ok, ← he]
    exact ⟨price_nonneg hg hw,
      (ENNReal.le_ofReal_iff_toReal_le (H.finite c hw B s) (price_nonneg hg hw)).mpr
        (H.cost_le c hw B s (H.codim_ker c B ha s) hg)⟩
  span test hs act ok := by
    intro v hv D hD
    cases (show v.p = _ from hv)
    rw [Finset.inf'_eq_inf,Finset.inf_eq_iInf]
    have e := H.span c hw v hD test act ok
    rw [iInf_subtype] at e
    exact top_le_iff.mpr e |>.trans' le_top
  cross a i B C unram ok band lt act := by
    intro v hv D hD hd
    have he : v.p = a.prime := hv.prime
    have actB : B.Active v.p w := by
      rw [he]
      exact (mul_le_mul_of_nonneg_right lt.le (logPeriod_pos _).le).trans act
    rw [H.cut_eq c hw C _ (a.turn_allowed ok i),H.cut_eq c hw B _ ok,
      H.red_eq v hD c B actB]
    exact (H.red_le v hD c hw C _).trans (H.cross v hD a ok hv unram c hw i B C band lt hd)
  digit a x t s ok ht lt h := by
    intro v hv D hD hd
    obtain ⟨f⟩ := Flotilla.exists_partition x ok ht
    obtain ⟨le,full⟩ := H.joint_digit ok ht lt f c h hv hD hd
    rw [H.world.cut_pin c w (a.target.isPin_pole.smul _)]
    rw [← A.red_fmap v hD] at le
    refine le.trans_eq (eq_of_codim ?_ ?_).symm
    · refine le_iInf fun i => le_trans (A.red_mono v hD ?_) (H.red_le v hD c hw _ _)
      rw [(H.colors c hw _ _).1]
      refine le_iInf₂ fun g hg => ?_
      rw [H.world.cut_anchor c w ((a.pool_isAnchor x).smul t)]
      exact iInf_le_of_le (f.box i) <| iInf_le_of_le g <| iInf_le _ (f.tile_le i hg)
    · rw [full,A.codim_red v hD]
      apply mul_le_mul_of_nonneg_left _ hD
      refine le_trans ?_ (f.units c)
      have hn := smul_nonneg ht.le (a.pool_nonneg x)
      change len (H.world.tape c w) - size (H.world.cut c w _) ≤ _
      rw [H.world.len_tape,H.world.size_cut c w hn ((a.pool_atLevel x ok).smul t),
        hc,one_mul,one_mul,one_mul,posPart_of_nonneg hw,sub_le_comm]
      exact le_posPart _

end Harbor

include H in
theorem FleetImpl.fleet : Nonempty (Fleet A t) := ⟨{
  toPane := H.toPane
  toShip := H.ship
  good := H.good
  ker_eq := fun c _ hu B s => (H.colors c hu B s).1
  finite := fun c _ => H.finite c
  cost := fun c _ B ha s =>
    H.cost_le c (B.μ_pos.le.trans ha) B s (H.codim_ker c B ha s)
  red_le := fun v _ hD c _ => H.red_le v hD c
  red_eq := fun v _ hD c _ => H.red_eq v hD c
  codim_ker := fun c _ => H.codim_ker c
  deficit := fun c _ B ha s _ hh T D hD =>
    le_trans (le_add_of_nonneg_left ENNReal.toReal_nonneg)
      (H.sharp c (B.μ_pos.le.trans ha) B s (H.codim_ker c B ha s) hh T D hD)
  period := fun c hc _ => H.period c hc
}⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Slot
