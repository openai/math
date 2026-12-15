module

public import OAI.NumberTheory.Beal.NeutralSubstitution.Rule
public import OAI.NumberTheory.Beal.PrimeEstimate.ErrorTerm
public import OAI.NumberTheory.Beal.Profile.Rules
import OAI.NumberTheory.Beal.NeutralSubstitution.Gap
import OAI.NumberTheory.Beal.NeutralSubstitution.Balance

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.NeutralSubstitution

open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open Cone ProbeCalculus WindowPrice Profile Spectral
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

open scoped Topology

private lemma covered {X : Type} {A : Env X} (T : Test K A) :
    ∀ᶠ V : Finset (FinPlace K) in atTop, T.Covered V := by
  induction T using Test.induct2 with
  | zero => simp [Test.Covered]
  | tap => simp [Test.Covered]
  | win w =>
    have h : ∀ᶠ v : FinPlace K in cofinite, v.abv w.d = 1 :=
      Place.eventually_iff_fin.mp (Place.eventually_one (by exact_mod_cast w.ne))
    filter_upwards [eventually_ge_atTop (eventually_cofinite.mp h).toFinset] with V hV
    simp only [Test.Covered, Test.all_win]
    exact fun v hv => of_not_not fun hn =>
      hv (hV ((eventually_cofinite.mp h).mem_toFinset.mpr hn))
  | add x y hx hy =>
    filter_upwards [hx, hy] with V h k
    exact (Test.all_add ..).mpr ⟨h, k⟩

private lemma remove_error (c : ℝ) {x y : ℝ} (hc : 0 < c)
    (h : ∀ ε : ℝ, 0 < ε → x ≤ y + ε * c) : x ≤ y :=
  le_of_forall_pos_le_add fun _ ha => by
    simpa [div_mul_cancel₀ _ hc.ne'] using h _ (div_pos ha hc)

theorem rule [IsGalois ℚ K] [Profiles] [JetAPI K]
    (hpnt : PrimeEstimate.Result) (P : System K) (s : Input K) : Rule P s := by
  intro X J _ _ _ A Y T hY hT κ hk δ hδ hs S H hS hSH
  have ht (j) := (s.band.width_pos.trans_le (hY.1 j)).le
  -- It suffices to take the discount slightly smaller.
  have hc : Continuous (fun d => P.C.cost (T + Y.taps d)) :=
    P.C_transfer.continuous_cost fun x y t _ =>
      (Test.Mix.refl T t).add (Test.Mix.sum fun _ _ => Test.Mix.sum fun _ _ =>
        .run (le_of_eq (by ring)))
  have htt := hc.continuousWithinAt (x := s.band.width) (s := Set.Iio s.band.width)
  apply ge_of_tendsto ((htt.tendsto.sub_const _).add_const _)
  have hgood := (discr_unit.and hs).and
    (show ∀ᶠ v in cofinite, v ∉ H by simp [eventually_cofinite])
  filter_upwards [selection Y s frob S hpnt (fun v hv => of_not_not fun h => hv (hS v h))
    hk hδ hgood] with d sel
  obtain ⟨hd, C, hC, choose⟩ := sel
  let n (v : FinPlace K) := v.place.weight
  have hn : ∀ v, 0 ≤ n v := fun v => v.place.weight_pos.le
  refine remove_error _ (charge_pos n hn S H hC.le) fun ε hε => ?_
  -- Choose a covering family with period large enough for the gap estimate.
  obtain ⟨R, hR⟩ := gap Y s S hd hk P T ht hε
  obtain ⟨p, hp, m, a, fee, ⟨r⟩⟩ := choose ε hε (max R 1)
  obtain ⟨hpr, hp1⟩ := max_le_iff.mp hp
  obtain ⟨V, hV, hSV, hHV⟩ := ((covered (T + Y.star a hd hk)).and
    ((eventually_ge_atTop S).and (eventually_ge_atTop H))).exists
  -- Product formula and local comparisons.
  refine balance n hn hSH hSV hHV (w := fun v => (P.W v κ).cost (T + Y.star a hd hk))
    (wf := fun v => (P.W v κ).cost (T + Y.flagTaps (s.flag v)))
    (w0 := fun v => (P.W v κ).cost (T + Y.taps 0))
    hε hp1 (hR p hpr a) ?_ ?_ ?_ (fun v => (r.range v).1) r.cost ?_
  · apply (P.pf hk hV).trans
    rw [map_add Test.fee, mul_add, ← add_assoc]
    exact add_le_add (add_le_add (sub_le_sub (discount Y a hd hk P T hT) le_rfl) le_rfl) fee
  · exact fun v hv => flagged Y a hd hk P T hv
  · exact fun v hv => plain Y a hd hk P T (fun h => Finset.disjoint_left.mp hSH h hv)
      (fun i hi => (r.hits v i hi).1.2 hv)
  · exact fun v hv _ => cooled Y a hd hk P T hv ht hT hδ (r.range v)
      (fun i hi => ⟨(r.hits v i hi).1.1, (r.hits v i hi).2⟩)

end OAI.NumberTheory.Beal.NeutralSubstitution
