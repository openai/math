module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Interpolates
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid.Generic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Slab
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid.Basics
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Restriction
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation
import OAI.NumberTheory.Langlands.PrimeBasic

/-!
# Regularity and rationality of kernels

* Regularity is equivalent to rational kernel at arbitrarily large widths.
* Under sharp interpolation, it suffices at any one width exceeding the mass.
  We prove this directly: recover the slot kernels on all sufficiently tiny boxes.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid

lemma rk_T {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L} (ht : t.Valid)
    {w : ℝ} (hw : 0 ≤ w) :
    rk (⊤ : (t.T w).Cut) = t.mult * w :=
  (Sb.rk_top _).trans (ht.rank hw)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

open Filter

open Arith Profile Set
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {l : t.Label G} (hl : l.Valid) (ht : t.Valid)
variable {f g : Profile G} {B C : Box L} {w : ℝ}

include ht in
lemma Interpolates.interp (i : l.Interpolates) (le : f.mass ≤ w) :
    l.Interp w f := by
  have hw := (mass_nonneg f).trans le
  rw [Interp,ht.rk_T hw, i hw,max_eq_left (sub_nonneg.mpr le)]
  ring

variable [LengthComplete R.G]
include hl ht

lemma Interp.mono (hw : 0 ≤ w) (i : l.Interp w g) (le : f ≤ g) :
    l.Interp w f := by
  have h := hl.kernel_laws ht hw
  refine le_antisymm (h.rank_le f) ?_
  have gap := h.gap_le f g
  rw [Langlands.gap,inf_eq_right.mpr (h.anti le), mass_sub_of_le le] at gap
  rw [Interp] at i
  linarith only [i,gap]

lemma Interp.ev_push (hw : 0 ≤ w) (i : l.Interp w (f ⊔ B.profile)) :
    (t.evG B w).push (l.kernel w f) = l.slotK B w f := by
  refine eq_of_le_of_rk_ge (Mor.push_le_iff.mpr (hl.kernel_le ht hw _ _)) ?_
  have gap := (t.evG B w).gap_gc (l.kernel w f) ⊥
  rw [Mor.pull_bot, ← hl.kernel_profile ht hw, Langlands.gap,Langlands.gap,inf_bot_eq,Sb.rk_bot,
    ← (hl.kernel_laws ht hw).sup] at gap
  have j := i.mono hl ht hw le_sup_left
  rw [Interp] at i j
  have h := hl.slot_laws ht B w
  have b := h.rank_fit (show B.profile (G := G) ≤ _ from le_rfl)
  rw [h.profile,Sb.rk_bot] at b
  have m := mass_sup_add_mass_inf f B.profile
  linarith only [gap,i,j,b,h.rank f, congrArg (t.mult * ·) m]

namespace Valid

/-- The kernel of a constant profile covering a full period. -/
lemma kernel_period {p} (hp : p ∈ t.uses) {x y c} (len : y - x = logPrime p)
    (hc : 0 < c) (width : w = c * logPrime p) :
    l.kernel w (slab x y c) = ⊥ := by
  have hw : 0 ≤ w := width ▸ mul_nonneg hc.le (logPrime_pos p).le
  obtain ⟨s,ps⟩ := FBand.exists_partition
    (sub_nonneg.mp (len ▸ (logPrime_pos p).le)) ht.pos
  rw [← ps.sup_slab hc,(hl.kernel_laws ht hw).finset_sup]
  simp_rw [hl.kernel_profile ht hw]
  exact ht.periodG hp hc ps len width

lemma interp_period {p} (hp : p ∈ t.uses) {x y c} (len : y - x = logPrime p)
    (hc : 0 < c) (width : w = c * logPrime p) :
    l.Interp w (slab x y c) := by
  have hw : 0 ≤ w := width ▸ mul_nonneg hc.le (logPrime_pos p).le
  rw [Interp,ht.rk_T hw,hl.kernel_period ht hp len hc width,Sb.rk_bot,sub_zero,
    mass_slab,len,max_eq_left (logPrime_pos _).le,max_eq_left hc.le,width]
  ring

lemma interp_eventually (f) : ∀ᶠ w in atTop, l.Interp w f := by
  obtain ⟨b,hb,c,hc,hf⟩ := exists_slab f
  obtain ⟨p,hp,large⟩ := ht.exists_large (b+b)
  filter_upwards [eventually_ge_atTop (c * logPrime p)] with w le
  have hw := (mul_pos hc (logPrime_pos p)).trans_le le
  have len : (logPrime p - b) - -b = logPrime p := by ring
  have ep := hl.interp_period ht hp len (div_pos hw (logPrime_pos p))
    (div_mul_cancel₀ _ (logPrime_pos p).ne').symm
  exact ep.mono hl ht hw.le (hf.trans <| slab_mono le_rfl (by linarith)
    ((le_div_iff₀ (logPrime_pos p)).mpr le) hc.le)

lemma slot_rad_push {p} (hp : p ∈ t.uses) (B) {u w} (le : u ≤ w) (f) :
    (t.radSG p B u w).push (l.slotK B u f) = l.slotK B w f := by
  rw [← hl.slot_rad_pull ht hp B le]
  exact (ht.radSG_iso hp B le).epic.push_pull _

lemma slot_rat (r : (t.S B w).Rational (l.slotK B w f)) (u) :
    (t.S B u).Rational (l.slotK B u f) := by
  obtain ⟨p,hp,_⟩ := ht.exists_large 0
  rcases le_total w u with le|le
  · rw [← hl.slot_rad_push ht hp B le]
    exact r.push _ _
  · rw [← hl.slot_rad_pull ht hp B le]
    exact r.pull _ _

lemma regular_clip (r : (t.S B w).Rational (l.slotK B w f)) :
    l.Regular (f ⊓ B.profile) := by
  intro C u
  rw [← (hl.slot_laws ht C u).clip, inf_assoc]
  rcases Box.profile_inf (G := G) B C with e|⟨D,db,dc,e⟩
  · rw [e,inf_eq_right.mpr (show (0 : Profile G) ≤ f from bot_le),
      (hl.slot_laws ht C u).zero]
    exact Bundle.rational_top _
  rw [e, ← hl.slot_res_pull ht u dc, ← hl.slot_res_push ht u db]
  exact ((hl.slot_rat ht r u).push (t.S D u) _).pull _ _

lemma regular_of_fit (fit : f ≤ B.profile)
    (r : (t.S B w).Rational (l.slotK B w f)) : l.Regular f := by
  simpa only [inf_eq_left.mpr fit] using hl.regular_clip ht r

lemma regular_zero : l.Regular 0 := by
  intro B w
  rw [(hl.slot_laws ht B w).zero]
  exact Bundle.rational_top _

lemma regular_profile (B : Box L) : l.Regular B.profile := by
  refine hl.regular_of_fit ht (B := B) (w := 0) le_rfl ?_
  rw [(hl.slot_laws ht B 0).profile]
  exact Bundle.rational_bot _

lemma regular_of_frequently
    (h : ∃ᶠ w in atTop, (t.T w).Rational (l.kernel w f)) :
    l.Regular f := by
  intro B u
  obtain ⟨w,r,hw,i⟩ := (h.and_eventually
    ((eventually_ge_atTop 0).and (hl.interp_eventually ht (f ⊔ B.profile)))).exists
  refine hl.slot_rat ht (w := w) ?_ u
  rw [← i.ev_push hl ht hw]
  exact r.push _ _

end Valid

namespace Regular

lemma kernel_rat (r : l.Regular f) (hw : 0 ≤ w) : (t.T w).Rational (l.kernel w f) := by
  refine Box.tiny_induction ht.pos zero_lt_one
    (P := fun g => (t.T w).Rational (l.kernel w g)) ?_ ?_ ?_
  · rw [(hl.kernel_laws ht hw).zero]
    exact Bundle.rational_top _
  · intro B _
    rw [hl.kernel_clip ht hw]
    exact (r B w).pull _ _
  · intro g i _ rg ri
    rw [(hl.kernel_laws ht hw).sup]
    exact rg.inf ri

lemma sup (r : l.Regular f) (s : l.Regular g) : l.Regular (f ⊔ g) := by
  intro B w
  rw [(hl.slot_laws ht B w).sup]
  exact (r B w).inf (s B w)

lemma inf (r : l.Regular f) (s : l.Regular g) : l.Regular (f ⊓ g) := by
  intro B w
  rw [(hl.slot_laws ht B w).inf]
  exact (r B w).sup (s B w)

lemma finset_sup {ι : Type*} (s : Finset ι) (f : ι → Profile G)
    (r : ∀ i ∈ s, l.Regular (f i)) : l.Regular (s.sup f) :=
  Finset.sup_induction (hl.regular_zero ht)
    (fun _ r _ r' => r.sup hl ht r') r

lemma clip (r : l.Regular f) (B : Box L) : l.Regular (f ⊓ B.profile) :=
  r.inf hl ht (hl.regular_profile ht B)

lemma congr (r : l.Regular f) (eq : f.toFun =ᵐ[TimeGroup.kappa G] g.toFun) :
    l.Regular g := by
  intro B w
  rw [← (hl.slot_laws ht B w).of_ae_eq eq]
  exact r B w

end Regular

lemma Valid.regular_slab (a b c : ℝ) : l.Regular (slab a b c) := by
  rcases lt_or_ge a b with hab|hab
  · rcases lt_or_ge 0 c with hc|hc
    · obtain ⟨s,ps⟩ := FBand.exists_partition hab.le ht.pos
      rw [← ps.sup_slab hc]
      exact Regular.finset_sup hl ht _ _ (fun _ _ => hl.regular_profile ht _)
    have ae : (slab a b c : Profile G).mass = 0 := by
      rw [mass_slab,max_eq_right hc]; simp
    exact (hl.regular_zero ht).congr hl ht ((mass_eq_zero_iff _).mp ae).symm
  have ae : (slab a b c : Profile G).mass = 0 := by
    rw [mass_slab,max_eq_right (sub_nonpos.mpr hab)]; simp
  exact (hl.regular_zero ht).congr hl ht ((mass_eq_zero_iff _).mp ae).symm

/-- With sharp interpolation, regularity can be tested by rationality of the
kernel at a single width, provided it exceeds the mass. -/
lemma Interpolates.kernel_rat_iff (i : l.Interpolates) (hw : f.mass < w) :
    (t.T w).Rational (l.kernel w f) ↔ l.Regular f := by
  have nw := (mass_nonneg f).trans hw.le
  refine ⟨fun r => ?_,fun r => r.kernel_rat hl ht nw⟩
  refine Box.tiny_induction ht.pos (sub_pos.mpr hw) (hl.regular_zero ht) ?_
    (fun _ _ _ r r' => r.sup hl ht r')
  intro B small
  have j : l.Interp w (f ⊔ B.profile) := by
    refine i.interp ht ((mass_sup_le_add ..).trans ?_)
    rw [Box.mass_profile]
    linarith only [small]
  refine hl.regular_clip ht (w := w) ?_
  rw [← j.ev_push hl ht nw]
  exact r.push _ _

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label
