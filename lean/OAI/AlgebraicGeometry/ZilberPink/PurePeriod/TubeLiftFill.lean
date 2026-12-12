module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.SNCModelBasic
public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.TubeLiftLog
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.TubeLiftLower

/-!
# Support of monodromy

After filling in one puncture, the resulting point is interior
iff the corresponding monodromy is trivial.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MumfordTate Analytic
open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator

open Spec AG
variable {s : PureDomain} {V : PeriodQuotient s} {I : Type} [DecidableEq I] [Fintype I]

omit [DecidableEq I] in
lemma exists_deep {P : (I → ℂ) → Prop} (h : ∀ᶠ z in deep I, P z) : ∃ z, P z := by
  obtain ⟨c,h⟩ := eventually_deep_iff.mp h
  obtain ⟨z,hz⟩ := Pairing.high_nonempty (r := I) c
  exact ⟨z,h _ hz⟩

namespace SNCModel

variable (C : SNCModel V)

omit [DecidableEq I] in
lemma bounded_radius {π : (I → ℂ) → C.T} {q} (h : HolAt π q) (hm : π q ∈ range C.p) :
    ∃ R, ∀ᶠ r in 𝓝 q, ∃ d, C.p d = π r ∧ s.radius d ≤ R := by
  obtain ⟨d,ed⟩ := hm
  obtain ⟨a,ha,-,e⟩ := (C.holIsoAt d).exists_inverse
  rw [ed] at ha e
  obtain ⟨R,hR⟩ := s.radius_plot (ha.comp h)
  exact ⟨R,(hR.and (e.comp_tendsto h.continuousAt)).mono fun _ hr => ⟨_,hr.2,hr.1⟩⟩

lemma interior_of_flag_limit {α : Type*} {l : Filter α} [NeBot l] {d : α → s.D}
    {x : C.T} (hd : Tendsto (fun t => C.p (d t)) l (𝓝 x))
    {A : α → Mat s.n} {a} (hA : Tendsto A l (𝓝 a)) (hu : IsUnit a)
    (hp : s.B.Positive (push a (s.F s.o)))
    (h : ∀ᶠ t in l, s.F (d t) = push (A t) (s.F s.o)) :
    x ∈ range C.p := by
  obtain ⟨R,hR⟩ := s.radius_of_limit (d := d) hp
    (mat_mul_inv hu ▸ hA.mul (tendsto_const_nhds (x := a⁻¹)))
    (h.mono fun _ ht => by rw [← push_mul, mul_assoc, mat_inv_mul hu, mul_one, ht])
  obtain ⟨K,hK,hb⟩ := s.compact_radius R
  exact image_subset_range _ _ <|
    (hK.image C.continuous).isClosed.mem_of_tendsto hd
      (hR.mono fun _ ht => ⟨_,hb _ ht,rfl⟩)

end SNCModel

namespace TubeLift

variable (t : TubeLift V I) {C : SNCModel V}

lemma support {π : (I → ℂ) → C.T} {b : Set I}
    (hp : ∀ᶠ z in deep I, C.p (t.f z) = π (qexp z))
    (hm : ∀ᶠ q in 𝓝 0, HolAt π q ∧ (π q ∈ range C.u ↔ ∀ i ∈ b, q i ≠ 0))
    (i : I) : t.N i ≠ 0 ↔ i ∈ b := by
  obtain ⟨u,hu,hf,pos⟩ := t.extension
  obtain ⟨D,hD,low⟩ := t.lower
  let cut (p : I → ℂ) := Function.update p i 0
  have c : Tendsto (cut ∘ qexp) (deep I) (𝓝 0) :=
    tendsto_pi_nhds.mpr fun j => by
      rcases eq_or_ne j i with rfl|ne
      · simpa [cut] using tendsto_const_nhds
      · simpa [cut,ne] using tendsto_pi_nhds.mp (tendsto_qexp (r := I)) j
  obtain ⟨z,hpos,⟨hπ,mem⟩,⟨hol,unit⟩,e⟩ := exists_deep <| pos.and (c.eventually (hm.and (hu.and
    (eventually_comap.mp (hp.and (hf.and low))).eventually_nhds)))
  let q := cut (qexp z)
  have eqi : q i = 0 := Function.update_self ..
  have eqj {j : I} (ne : j ≠ i) : q j = qexp z j := Function.update_of_ne ne ..
  rw [← C.range_p] at mem
  let a (r : ℝ) : I → ℂ := Pi.single i (Complex.I * r)
  let w r := z + a r
  have im : Tendsto (fun r => (w r i).im) atTop atTop := by
    simp [w,a]
    exact tendsto_atTop_add_const_left _ _ tendsto_id
  have hw : Tendsto (fun r => qexp (w r)) atTop (𝓝 q) := by
    refine tendsto_pi_nhds.mpr fun j => ?_
    rcases eq_or_ne j i with h|ne
    · rw [h,eqi,tendsto_zero_iff_norm_tendsto_zero]
      simp only [norm_qexp]
      exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (im.const_mul_atTop (by positivity : 0 < 2*Real.pi))
    · rw [eqj ne]
      simp [w,a,ne,qexp_apply]
  have good := (hw.eventually e).mono fun r hr => hr (w r) rfl
  constructor
  · intro hn
    by_contra hi
    have interior : π q ∈ range C.p := mem.mpr (fun j hj =>
      (eqj (fun h => hi (h ▸ hj))).trans_ne (Complex.exp_ne_zero _))
    obtain ⟨R,hR⟩ := C.bounded_radius hπ interior
    obtain ⟨r,gt,⟨p,-,l⟩,d,pd,le⟩ :=
      ((im.eventually (eventually_gt_atTop (D * R^2))).and (good.and (hw.eventually hR))).exists
    obtain ⟨g,hg,rfl⟩ := (C.fiber _ _).mp (p.trans pd.symm)
    exact gt.not_ge ((l i hn _ hg).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (s.radius_nonneg _) le _) hD.le))
  · intro hi hn
    have pp := hpos q (fun j => by
      rcases eq_or_ne j i with h|ne
      · rw [h,eqi,norm_zero]; exact norm_nonneg _
      · rw [eqj ne])
    have interior : π q ∈ range C.p := C.interior_of_flag_limit
      ((hπ.continuousAt.tendsto.comp hw).congr' (good.mono fun _ h => h.1.symm))
      (tendsto_const_nhds.mul (hol.continuousAt.tendsto.comp hw))
      ((shift_unit ..).mul unit) pp
      (good.mono fun r h => h.2.1.trans (by
        have sh : shift t.N (a r) = 1 := by simp [shift,a,pencil_single,hn]
        rw [show shift t.N (w r) = _ from t.logs.shift_add .., sh, mul_one]
        rfl))
    exact (mem.mp interior i hi) eqi

end TubeLift
end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
