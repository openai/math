module

public import OAI.NumberTheory.BSD.RADCOM.C04.FA.Harvest.Kernels
public import OAI.NumberTheory.BSD.RADCOM.C04.Completion.Defs
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Spec.Basic
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.DepthBasic
import OAI.NumberTheory.BSD.RADCOM.Cat.Quotient.Basic

/-!
# Tape and late kernels at a matrix width
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.FA.Orchard

open Filter Sheet OAI.NumberTheory.HeckeWeil.AR
open scoped Topology

variable {V : Coh} [V.Zonal] {P : GoodSet} {E : Curve}
variable (o : Orchard V P E)
variable {X Y Z : Width} {e f : TI}
variable {A : HMat ℕ} {u v w : ℝ} {p : Nat.Primes}

/-! ## The tape -/

open Classical in
def tape (A : HMat ℕ) : V.C.Radial :=
  Radial.make (fun w => o.obj (A, w)) (fun p u v =>
    if p ∈ P ∧ u ≤ v then o.arr (A, u) (A, v) (TI.digit p (v-u))
    else (o.obj (A, u)).zero (o.obj (A, v)))

lemma rad (A) (hp : p ∈ P) (hu : u ≤ v) :
    (o.tape A).rad p u v = o.arr (A, u) (A, v) (TI.digit p (v-u)) := by
  rw [tape, Radial.rad_make, ite_eq_left ⟨hp, hu⟩]

lemma rad_bad (A) (h : ¬ (p ∈ P ∧ u ≤ v)) :
    (o.tape A).rad p u v = (o.obj (A, u)).zero (o.obj (A, v)) := by
  rw [tape, Radial.rad_make, ite_eq_right h]

lemma rad_on (ha : A.EntriesIn qRat) (p u v) :
    (o.tape A).rad p u v :ₒ o.obj (A, u) ⟶ o.obj (A, v) := by
  by_cases h : p ∈ P ∧ u ≤ v
  · rw [o.rad A h.1 h.2]; exact o.on (.radix ha h.1 h.2)
  · rw [o.rad_bad A h]; wt

lemma radial (ha : A.EntriesIn qRat) : (o.tape A).RadialLaws P where
  valid e := o.rad_on ha _ _ _
  rad_zero := o.rad_bad A
  rad_self hp u := by rw [o.rad A hp le_rfl, sub_self, map_zero]; exact o.id ha
  rad_comp p u v w hu hv := by
    by_cases hp : p ∈ P
    · rw [o.rad A hp hu, o.rad A hp hv, o.rad A hp (hu.trans hv),
        o.comp (.radix ha hp hu) (.radix ha hp hv), ← map_add, add_comm, sub_add_sub_cancel]
    · rw [o.rad_bad A (p := p) (u := v) (fun h => hp h.1), Arr.zero_comp,
        (o.rad_on ha _ _ _).src, o.rad_bad A (fun h => hp h.1)]
  rad_comm p q u v v' w he := by
    by_cases hp : p ∈ P ∧ u ≤ v
    swap
    · have hp' : ¬ (p ∈ P ∧ v' ≤ w) := fun h => hp ⟨h.1, by linarith [h.2]⟩
      rw [o.rad_bad A hp, o.rad_bad A hp', Arr.zero_comp, Arr.comp_zero,
        (o.rad_on ha _ _ _).src, (o.rad_on ha _ _ _).tgt]
    by_cases hq : q ∈ P ∧ v ≤ w
    swap
    · have hq' : ¬ (q ∈ P ∧ u ≤ v') := fun h => hq ⟨h.1, by linarith [h.2]⟩
      rw [o.rad_bad A hq, o.rad_bad A hq', Arr.zero_comp, Arr.comp_zero,
        (o.rad_on ha _ _ _).src, (o.rad_on ha _ _ _).tgt]

    obtain ⟨hp, hu⟩ := hp
    obtain ⟨hq, hv⟩ := hq
    have hu' : u ≤ v' := by linarith
    have hv' : v' ≤ w := by linarith
    rw [o.rad A hp hu, o.rad A hq hv, o.rad A hq hu', o.rad A hp hv',
      o.comp (.radix ha hp hu) (.radix ha hq hv), o.comp (.radix ha hq hu') (.radix ha hp hv'),
      he, show w - v = v' - u by linarith, add_comm]

lemma mult (ha : A.EntriesIn qRat) : (o.tape A).mult = density A := by
  change V.r (o.obj (A, 1)) = _
  rw [o.rank (X := (A, 1)) ha]
  simp [massAt]

private lemma iso_copair (h : Edge P X Z e) (k : Edge P Y Z f)
    (hi : (V.η.arr (o.arr X Z e)).im ⊔ (V.η.arr (o.arr Y Z f)).im = (o.gen Z).full)
    (hm : massAt X + massAt Y = massAt Z) :
    ((o.arr X Z e).copair (o.arr Y Z f)).Iso := by
  have hf := o.on h
  have hg := o.on k
  have hx := o.neutral h.src
  have hy := o.neutral k.src
  have hz := o.neutral h.tgt
  apply (hx.bundle.plus hy.bundle).iso (B := o.obj Z) (by wt) _ (by
    rw [Coh.d_plus, hx.eq, hy.eq, hz.eq, add_zero])
  rwₒ [Map.arr_copair]
  apply Arr.Epi.iso_of_le
  · rwₒ [Arr.Epi, Arr.im_copair, hi, Arr.tgt_copair, Map.tgt_arr, hf.tgt]
  · rwₒ [Arr.src_copair, Arr.tgt_copair, Map.src_arr, Map.src_arr, Map.tgt_arr, Ob.rk_plus,
      hf.src, hg.src, hf.tgt]
    exact ((congrArg₂ (· + ·) (o.gen_rank h.src) (o.gen_rank k.src)).trans
      (hm.trans (o.gen_rank h.tgt).symm)).le

lemma isTape (ha : A.EntriesIn qRat) : (o.tape A).IsTape P where
  toRadialLaws := o.radial ha
  neutral _ := o.neutral ha
  rank w := by rw [o.mult ha]; exact o.rank (X := (A, w)) ha
  two {p q} hp hq hn {u v} hu hv := by
    have h₁ : u ≤ u+v := by linarith
    have h₂ : v ≤ u+v := by linarith
    have he := Edge.radix ha hp h₁
    have hf := Edge.radix ha hq h₂
    have hm : massAt (A, u) + massAt (A, v) = massAt (A, u+v) := by
      simp [massAt, hu, hv, add_nonneg hu hv, mul_add]
    rw [o.rad A hp h₁, o.rad A hq h₂]
    apply o.iso_copair he hf _ hm
    apply o.cover (X := (A, 0)) _ he hf
    · exact sup_digit hn.symm (sub_nonneg.mpr h₂) (sub_nonneg.mpr h₁)
    · rw [hm]
      simp [massAt]
    · simpa using Edge.radix ha hq hu

/-! ## Local estimates -/

lemma _root_.OAI.NumberTheory.BSD.RADCOM.C04.Recovery.Verdant.codim_inf' {C : Sheet} {M : C.Ob} {ι : Type*} {x : ι → C.Cut}
    (hv : Recovery.Verdant M.full x) (q : C.Charge) (s : Finset ι) (hs : s.Nonempty) :
    q.codim M (s.inf' hs x) = ∑ i ∈ s, q.codim M (x i) := by
  have hu (i) : x i ≤ M.full := by
    obtain ⟨_, h, -⟩ := hv i
    rw [← h]
    exact le_sup_left
  induction hs using Finset.Nonempty.cons_induction with
  | singleton => simp
  | cons i s hi hs ih =>
    have e : x i ⊔ s.inf' hs x = M.full := by
      obtain ⟨j, hj⟩ := (show s.Nonempty from hs)
      obtain ⟨y, e, hy⟩ := hv i
      refine le_antisymm (sup_le (hu i) ((Finset.inf'_le _ hj).trans (hu j))) ?_
      rw [← e]
      exact sup_le_sup_left (Finset.le_inf' hs x fun k hk => hy k (ne_of_mem_of_not_mem hk hi)) _
    rw [Finset.inf'_cons hs, Finset.sum_cons, ← ih, ← q.codim_val M, e, q.codim_full, add_zero]

private abbrev testRow : QRow ℕ := QMat.unitRow 0

private lemma testPrim : testRow.Primitive := (QMat.normed_unitRow _).toPrimitive

private lemma period (hx : Live X) (hp : p ∈ P) {t}
    {ι : Type} [Fintype ι] [Nonempty ι] {B : ι → Box}
    (h : Box.Period p t B) (ha : t * logPrime p ≤ X.2) :
    V.charge.codim ((V.place p).red 1 (o.obj X))
      (Finset.univ.inf' Finset.univ_nonempty fun i => (V.place p).spec 1 (o.obj X) (o.bare X (B i)))
        = density X.1 * (t * logPrime p) := by
  have hm (i) : (B i).mass ≤ X.2 :=
    ((B i).mass_le_period p).trans (by rw [h.thick i]; exact ha)
  have hb (i) := o.shows_bare hx (hm i)
  obtain ⟨s⟩ : Nonempty (Sector ⊥ (some p)) := inferInstance
  have hv := o.verdant hx.allowed hb s zero_lt_one
    ((o.shoot_local hx testPrim hp s).mono fun _ hi j => (hi j).period h.nonneg ha h)
  rw [hv.codim_inf', ← h.sum_mass, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change V.d _ - V.charge _ = _
  rw [← o.codim_bare hx (hm i), (V.place p).d_red zero_le_one (o.neutral hx.allowed).bundle,
    ((hb i).reg.dom _).charge_spec zero_le_one, V.place_weight, mul_one, one_mul, one_mul]
  rfl
lemma factor_pos (p : Nat.Primes) (I J : Band) : 0 < factor p I J :=
  mul_pos (logPrime_pos p) (lt_min I.nuLo_pos J.nuLo_pos)

private lemma crossing (hx : Live X) (hp : p ∈ P) {d} (hd : 0 ≤ d)
    {B C} (ha : Box.Aligned p d B C) (hb : B.h * logPrime p ≤ X.2) :
    (V.place p).spec d (o.obj X) (o.bare X B) ≤
      (V.place p).spec d (o.obj X) (o.bare X C) := by
  have hm (T : Box) (h : T.h ≤ B.h) : T.mass ≤ X.2 :=
    (T.mass_le_period p).trans ((mul_le_mul_of_nonneg_right h (logPrime_pos p).le).trans hb)
  have kb := o.shows_bare hx (hm B le_rfl)
  have kc := o.shows_bare hx (hm C ha.thick)
  rcases hd.eq_or_lt with rfl|hd'
  · refine ((kb.reg.dom _).spec_le hd).trans ?_
    simp
  obtain ⟨n, hn⟩ := ha.band
  by_cases h : n = 0
  · have i : C.band = B.band := by simpa [h] using hn
    exact (kb.reg.dom _).mono hd (kc.reg.dom _) (o.bare_anti hx (hm B le_rfl) ⟨i.le, ha.thick⟩)
  let T := C.band.box (B.h - d / factor p C.band B.band)
  have hf := factor_pos p C.band B.band
  have ht : T.h ≤ B.h :=
    max_le (sub_le_self _ (div_nonneg hd hf.le)) B.h_nonneg
  have hc : C ≤ T :=
    ⟨le_rfl, le_sup_of_le_left (le_sub_comm.mpr ((div_le_iff₀' hf).mpr ha.depth))⟩

  have kt := o.shows_bare hx (hm T ht)
  refine le_trans ?_ ((kt.reg.dom _).mono hd (kc.reg.dom _) (o.bare_anti hx (hm T ht) hc))
  exact kb.spec_le kt hd' fun s =>
    (o.shoot_local hx testPrim hp s).mono fun _ hi j => (hi j).flows_bare h hn hb d hd'


lemma _root_.OAI.NumberTheory.BSD.RADCOM.C04.FA.Arena.Flows.target {L : Type*} [RankLat L] {p : Nat.Primes}
    {F} {s : Sector F (some p)} {R : Arena L} {f} {I} {t q} {y} (h : R.Flows s f I t q y)
    {d} (hd : 0 < d) (hq : 0 < q) (B : Box) (hb : B.band = I)
    (he : d = q * (t - B.h)) : R.δ p F s d y (f B) = d * len (f B) := by
  have ht : t - d/q = B.h := by
    rw [he, mul_div_cancel_left₀ _ hq.ne', sub_sub_cancel]
  simpa only [ht, ← hb, B.box_h] using h d hd

private lemma lower (hx : Live X) (hp : p ∈ P) {t} (ht : 0 ≤ t) (hu : t < X.2)
    {B : Box} (hb : B.mass ≤ X.2) :
    (V.place p).spec (B.lowDepth p t) (o.obj X) (o.image X (TI.digit p t)) ≤
      (V.place p).spec (B.lowDepth p t) (o.obj X) (o.bare X B) := by
  have k := o.shows_image hx.allowed (.digit hp ht)
  rcases (B.lowDepth_nonneg p t).eq_or_lt with e|hd
  · refine ((k.reg.dom _).spec_le e.le).trans ?_
    simp [← e]
  have hl := logPrime_pos p
  have hm := (B.lowDepth_pos p t).mp hd
  have ht' : 0 < t := (mul_nonneg B.h_nonneg hl.le).trans_lt hm

  apply k.spec_le (o.shows_bare hx hb) hd
  intro s
  filter_upwards [o.shoot_local hx testPrim hp s] with i hi j
  exact ((hi j).flows_digit B.band ht' hu).target hd (mul_pos hl B.nuLo_pos) B rfl (by
    rw [Box.lowDepth, max_eq_left (sub_nonneg.mpr hm.le)]
    field_simp)

/-! ## Late kernels -/

lemma _root_.OAI.NumberTheory.BSD.RADCOM.C04.FA.Rich.live (ha : Rich A) : ∀ᶠ w in atTop, Live (A, w) :=
  (eventually_gt_atTop _).mono fun _ h => ⟨ha, h⟩

lemma late (ha : Rich A) :
    (o.tape A).LateKernels P o.T.C (fun B w => o.bare (A, w) B) where
  tape := o.isTape ha.rat
  reg B := by
    filter_upwards [ha.live, eventually_ge_atTop B.mass] with w hw hb
    exact (o.shows_bare hw hb).reg
  codim B := by
    filter_upwards [ha.live, eventually_ge_atTop B.mass] with w hw hb
    rw [o.mult ha.rat]
    exact o.codim_bare hw hb
  bound B := by
    filter_upwards [ha.live, eventually_ge_atTop B.mass] with w hw hb
    rw [o.mult ha.rat, ← B.avgNu_mul_mass]
    refine (o.cost_bare hw hb).trans ?_
    apply le_of_eq
    simp only [boxRate, Nat.cast_zero]
    ring
  radix B := by
    filter_upwards [ha.live, eventually_ge_atTop B.mass] with w hw hb p hp v hv
    rw [o.rad A hp hv]
    exact o.bare_map (.radix ha.rat hp hv) hw hb
  mono {B _} h := by
    filter_upwards [ha.live, eventually_ge_atTop B.mass] with w hw hb
    exact o.bare_anti hw hb h
  period {p} hp {t} _ _ _ _ h := by
    filter_upwards [ha.live, eventually_ge_atTop (t * logPrime p)] with w hw ht
    rw [o.mult ha.rat]
    exact (o.period hw hp h ht).ge
  crossing {p} hp _ hd {B _} h := by
    filter_upwards [ha.live, eventually_ge_atTop (B.h * logPrime p)] with w hw hb
    exact o.crossing hw hp hd h hb
  lower B p hp s hs := by
    filter_upwards [ha.live, eventually_ge_atTop B.mass] with w hw hb
    have h := le_add_of_nonneg_right (a := w) hs
    have he := Edge.radix ha.rat hp h
    rw [o.rad A hp h, o.red_im he _ (B.lowDepth_nonneg p s), add_sub_cancel_left]
    exact o.lower (he.live hw) hp hs (lt_add_of_pos_left _ hw.pos) (hb.trans h)

end OAI.NumberTheory.BSD.RADCOM.C04.FA.Orchard
