module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Turn.Lock
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Volume
import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Turn.Split
import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Turn.Thin

import Mathlib.FieldTheory.Galois.Infinite

/-!
# Recovery and source laws given the locks

Choose a small-error widened box by continuity. Use locks on a
common finite test screen; after dividing the twist multiplier,
the polynomial germs belong to the widened box. Compare rates.

Then complete the literal sources signature.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Turn

open Filter MPoly Twist
open scoped Topology

open MvPolynomial

variable {μ : Type}

lemma over_factor {F : GField} {f g : Poly μ} (hf : overAt F f) (hn : f ≠ 0)
    (h : overAt F (f*g)) : overAt F g := by
  intro e
  rw [← InfiniteGalois.fixedField_fixingSubgroup F.subfield,
    IntermediateField.mem_fixedField_iff]
  intro σ hσ
  have eq (p : Poly μ) (hp : overAt F p) : map σ.toRingEquiv.toRingHom p = p := by
    ext i
    rw [coeff_map]
    exact (F.subfield.mem_fixingSubgroup_iff σ).mp hσ _ (hp i)
  have hfg := eq _ h
  rw [map_mul,eq f hf] at hfg
  exact (coeff_map ..).symm.trans (congrArg (fun f => f.coeff e) (mul_left_cancel₀ hn hfg))

lemma recovered {C : Case μ} (h : C.Unlocks) :
    ∀ᶠ B : Finset C.Gate in atTop,
      ∀ᶠ F in atTop, screen B C.p C.t F ≤ parcel C.u C.q C.twistSmall F := by
  classical
  filter_upwards [h.box,h.div,h.arch,h.fin] with B hb hd ha hf
  filter_upwards [clears C.twistSmall] with F hF
  intro z
  induction z using Germ.inductionOn with | _ f =>
  intro hz
  choose g hg using fun n => (show ∃ x, C.M n ∣ f n → f n = C.M n * x by
    by_cases h : C.M n ∣ f n
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    · exact ⟨0,fun hx => (h hx).elim⟩)
  have eq : ∀ᶠ n in C.u, f n = C.M n * g n := (hd F f hz).mono hg
  refine ⟨↑g, mem_book.mpr ⟨?_,?_,?_⟩, ?_⟩
  · refine mem_over.mpr ?_
    filter_upwards [eq,mem_over.mp (deck_over hz.1)] with n he ho
    rw [he] at ho
    exact over_factor (rope_over _ hF) (rope_ne _ _) ho
  · refine mem_bound'.mpr fun _ ε hε => ?_
    filter_upwards [eq,ha F f hz,hf F f hz ε hε] with n he ha hf x e
    by_cases hx : x.rational = noon
    · exact (ha _ he x hx e).trans (cap_mono le_rfl hε.le)
    · exact hf _ he x hx e
  · refine mem_rect.mpr ?_
    filter_upwards [eq,hb F f hz] with n he hb using hb _ he
  · exact (Germ.coe_eq.mpr eq).symm

def massBox (p : Base μ) : ℝ := breadth (lo p) (hi p) * max (Pin.width p.1) 0

variable [Finite μ]

lemma widen_cont (p : Base μ) (t : Tw μ) : Continuous (fun r => massBox (widen p t r)) := by
  let := Fintype.ofFinite μ
  simp only [massBox,breadth,lo,hi,widen,map_add,map_smul,smul_eq_mul,
    finprod_eq_prod_of_fintype]
  fun_prop

lemma narrow (p : Base μ) (t : Tw μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ l : Leak, massBox (widen p t l.r) < massBox p + ε := by
  have eq : widen p t 0 = p := by
    simp [widen,hi]
  have e := (widen_cont p t).continuousAt (x := 0)
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp e ε hε
  obtain ⟨r,hr,h'⟩ := exists_rat_btwn (lt_min hδ zero_lt_one)
  have hr1 := h'.trans_le (min_le_right ..)
  refine ⟨⟨r, by exact_mod_cast hr, by exact_mod_cast hr1.le⟩, ?_⟩
  have hr0 : dist (r : ℝ) 0 < δ := by
    rw [Real.dist_eq,sub_zero,abs_of_pos hr]
    exact h'.trans_le (min_le_left ..)
  specialize h hr0
  rw [eq,Real.dist_eq] at h
  exact (sub_lt_iff_lt_add'.mp (abs_lt.mp h).2)

variable [BookAPI]

lemma rate_parcel {u : Ultrafilter ℕ} (hu : (u : Filter ℕ) ≤ atTop)
    (p : Base μ) (t : Tw μ) :
    ∀ᶠ F in atTop, rate F (parcel u p t F) = massBox p := by
  filter_upwards [p.1.eventually_galois] with F hF
  rw [parcel, bare,rate_times hu F (twist_ne _ _) (legal_book hu)]
  exact rate_book hu hF

lemma error {C : Case μ} (h : C.Unlocks) :
    ∃ B : Finset C.Gate, ∀ᶠ F in atTop,
      gapW F (screen B C.p C.t F) (parcel C.u C.p C.t F) ≤ massBox C.q - massBox C.p := by
  classical
  obtain ⟨B,hB⟩ := (recovered h).exists
  refine ⟨B,?_⟩
  filter_upwards [to_deck C.hu C.fit, hB,rate_parcel C.hu C.p C.t,
    rate_parcel C.hu C.q C.twistSmall,
    (eventually_all_finset B).mpr (fun S _ => S.2 C.fit)] with F hd hr h1 h2 ht
  have hi : parcel C.u C.p C.t F ≤ screen B C.p C.t F :=
    le_inf hd (Finset.le_inf_iff.mpr ht)
  have hl : Legal (parcel C.u C.q C.twistSmall F) :=
    (legal_book C.hu).times C.hu _
  rw [gapW,inf_eq_right.mpr hi,h1,← h2]
  exact sub_le_sub_right (rate_mono F hl.fits hr) _

theorem reversal_of (solve : ∀ C : Case μ, C.Unlocks)
    {u : Ultrafilter ℕ} (hu : (u : Filter ℕ) ≤ atTop) (m : Pin) (a : μ → ℝ) :
    Reversal u m a := by
  intro p t hf ε hε
  obtain ⟨l,hl⟩ := narrow p t hε
  let C : Case μ := ⟨u,m,a,p,t,hu,hf,l⟩
  obtain ⟨B,hB⟩ := error (solve C)
  exact ⟨B,hB.mono fun _ h => h.trans (sub_le_iff_le_add'.mpr hl.le)⟩

theorem sources_of (solve : ∀ C : Case μ, C.Unlocks)
    {u : Ultrafilter ℕ} (hu : (u : Filter ℕ) ≤ atTop) : Sources μ u where
  reversal := reversal_of solve hu
  paid := paid hu
  add := atom_add hu
  mul := atom_mul
  scalar := scalar hu
  marker := marker hu
  edge := edge hu
  mesh := mesh hu

theorem sourcesAPI_of (solve : ∀ {μ : Type} [Finite μ] [Nonempty μ] (C : Case μ), C.Unlocks) :
    SourcesAPI where
  get hu := sources_of solve hu

end Turn
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
