module
import OAI.NumberTheory.Langlands.BZ.ClassificationMore
import OAI.NumberTheory.Langlands.FiniteRS.PrimalSeries
public import OAI.NumberTheory.Langlands.FiniteRS.GCD.AnalyticShell
public import OAI.NumberTheory.Langlands.FiniteRS.GCD.Slide
public import OAI.NumberTheory.Langlands.FiniteRS.Convergence
import OAI.NumberTheory.Langlands.FiniteRS.JacquetGrowth

/-!
# Expansions of both zeta functions
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FiniteRS.GCD

open RepresentationTheory.Langlands

open _root_.MeasureTheory Filter BZ MGL

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]


variable {m d : ℕ} {ψ : AddCharacter K}
  {π : SmRep (MGL (m+d) K)} {τ : SmRep (MGL m K)}
  {W : MGL (m+d) K → ℂ} {W' : MGL m K → ℂ} {Φ : (Fin m → K) → ℂ}

private lemma bounded_shell {X} [TopologicalSpace X] {e : Side} {f : X → ℂ} {D : X → ℤ}
    (lf : IsLocallyConstant f) (ld : IsLocallyConstant D)
    (compact : ∀ i, ∃ S, IsCompact S ∧ ∀ x, f x ≠ 0 →
      (match e with | .right => D x ≤ i | .left => i ≤ D x) →
      ∃ y ∈ S, f x = f y ∧ D x = D y) :
    (∀ i, (f '' {x | D x = i}).Finite) ∧ (∀ᶠ i in tail e, ∀ x, D x = i → f x = 0) := by
  constructor
  · intro i
    obtain ⟨S,hS,h⟩ := compact i
    let := isCompact_iff_compactSpace.mp hS
    refine (((lf.comp_continuous (continuous_subtype_val (p:=(· ∈ S)))).range_finite).insert 0).subset ?_
    rintro _ ⟨x,rfl,rfl⟩
    by_cases h0 : f x = 0
    · exact .inl h0
    obtain ⟨y,hy,a,_⟩ := h x h0 (by cases e <;> exact le_rfl)
    exact .inr ⟨⟨y,hy⟩,a.symm⟩

  · obtain ⟨S,hS,h⟩ := compact 0
    obtain ⟨a,ha⟩ := (hS.image ld.continuous).bddBelow
    obtain ⟨b,hb⟩ := (hS.image ld.continuous).bddAbove
    cases e
    · filter_upwards [eventually_le_atBot 0,eventually_lt_atBot a] with i hi ha'
      rintro x rfl
      by_contra hn
      obtain ⟨y,hy,_,e⟩ := h x hn hi
      exact ha'.not_ge (ha ⟨y,hy,e.symm⟩)
    · filter_upwards [eventually_ge_atTop 0,eventually_gt_atTop b] with i hi hb'
      rintro x rfl
      by_contra hn
      obtain ⟨y,hy,_,e⟩ := h x hn hi
      exact hb'.not_ge (hb ⟨y,hy,e.symm⟩)


private lemma primal_shell (hψ : ψ ≠ 1) (t : Tests ψ π τ W W' Φ) :
    (∀ i, (primal W W' Φ 0 '' {g | dg g = i}).Finite) ∧
    ∀ᶠ i in tail .right, ∀ g, dg g = i → primal W W' Φ 0 g = 0 := by
  apply bounded_shell (t.primal_lc 0) lc_dg
  intro i
  obtain ⟨C,hC⟩ := sb_bound t.sb
  obtain ⟨S,hS,h⟩ := ul_compact hψ t.hw C i
  refine ⟨S,hS,fun g hg hi => ?_⟩
  simp only [primal,mul_ne_zero_iff] at hg
  obtain ⟨u,g,hs,rfl⟩ := h g hg.1.1.1 (fun _ => hC _ hg.1.2) hi
  exact ⟨g,hs,t.primal_inv _ u.property g, by rw [dg_mul,dg_unip u.property,zero_add]⟩

private lemma dual_shell (hψ : ψ ≠ 1) (t : Tests ψ π τ W W' Φ) :
    (∀ i, (dual W W' Φ 0 '' {p | dg p.1 = i}).Finite) ∧
    ∀ᶠ i in tail .left, ∀ p, dg p.1 = i → dual W W' Φ 0 p = 0 := by
  apply bounded_shell (t.dual_lc 0) (lc_dg.comp_continuous continuous_fst)
  intro i
  obtain ⟨C,hC⟩ := sb_bound t.sb
  obtain ⟨S,hS,h⟩ := pivot_g_compact hψ t.hw C i
  obtain ⟨T,hT,ht⟩ := pivot_support hψ t.hw C
  refine ⟨_,hS.prod hT,?_⟩
  rintro ⟨g,A⟩ hg hi
  simp only [dual,mul_ne_zero_iff] at hg
  have ha := ht g A hg.1.1.1 (hC _ hg.1.2)
  obtain ⟨u,g,hs,rfl⟩ := h g A hg.1.1.1 (hC _ hg.1.2) hi
  exact ⟨(g,A),⟨hs,ha⟩,t.dual_inv hψ _ A u.property g,
    show dg (_*g) = dg g by rw [dg_mul,dg_unip u.property,zero_add]⟩


variable [CrossingInput] {x y : Irr K}

lemma Standard.theta {n} {π : SmRep (MGL n K)} (hx : Standard π x) :
    Standard (π.pull GK.theta) x.dual :=
  hx.dual.hiso (.of_isIso (theta_diagram π).symm)

private lemma standard_temp {n} (ht : x.Tempered) (r : x.rank = n) :
    Standard (x.repAt r) x := by
  obtain ⟨σ,hσ⟩ := exists_standard x
  exact hσ.hiso ((hσ.hiso_unlinked ht.generic).trans (.repAt x r))

private lemma growth_temp {n} {π : SmRep (MGL n K)} (ht : x.Tempered) (hx : Standard π x)
    (m : ℕ) : Growth π m 0 := by
  have h := hx.hiso_unlinked ht.generic
  obtain rfl := h.rank
  have i := h.same.irred_iff.mpr x.irred
  apply growth_blocks i
  rw [(HIso.rep_rep ..).mp ((HIso.ofRep i).trans h)]
  intro s hs; rw [ht s hs, neg_zero]


variable [MeasurableSpace K] [BorelSpace K] {μ : Measure (MGL m K)}

lemma primal_far (hx : Standard π x) (hy : Standard τ y)
    (hψ : ψ ≠ 1) (hμ : IsMeasure μ) (t : Tests ψ π τ W W' Φ) :
    ∀ᶠ s in rightHalf, Value μ (primal W W' Φ) (primalZ μ W W' Φ) s := by
  obtain ⟨b,hb⟩ := growth_length hx.length m
  obtain ⟨c,hc⟩ := growth_length hy.length m
  obtain ⟨_,h⟩ := primal_continue hμ hψ hb hc
  exact (eventually_right _).mono (h t (.inl le_rfl)).2.2

lemma dual_far (hx : Standard π x) (hy : Standard τ y)
    (hψ : ψ ≠ 1) (hμ : IsMeasure μ) (t : Tests ψ π τ W W' Φ) :
    ∀ᶠ s in leftHalf, Value (dualMeasure ψ μ d) (dual W W' Φ) (dualZ ψ μ W W' Φ) s := by
  obtain ⟨b,hb⟩ := growth_length hx.theta.length m
  obtain ⟨c,hc⟩ := growth_length hy.theta.length m
  exact ((left_reflect 1).eventually (eventually_right _)).mono (dual_continue t hψ hμ hb hc).2


variable {l l' : List (Seg K)} {V : ℂ → MGL (m+d) K → ℂ} {V' : ℂ → MGL m K → ℂ}
local notation "q" => resCard K

lemma expand_primal (hx : Standard π x) (hy : Standard τ y)
    (hψ : ψ ≠ 1) (hμ : IsMeasure μ) (t : Tests ψ π τ (V 1) (V' 1) Φ)
    (v : Motion ψ l V) (v' : Motion ψ⁻¹ l' V') :
    Expansion q .right (fun z => primalZ μ (V z) (V' z) Φ) := by
  refine expansion_shell (fun z => primal (V z) (V' z) Φ) dg lc_dg ?_ ?_ ?_ ?_
    (primal_shell hψ t).2 ?_ (primal_far hx hy hψ hμ t)
  · intro z s g
    unfold primal
    rw [← nu_dg, mul_assoc _ _ (nu s g), ← nu_add]
    ring_nf
  · exact (((v.lc.comp_continuous continuous_ul).mul v'.lc).mul
      ((t.sb.lc.comp_continuous continuous_lastRow).comp (fun w (_ : ℂ) => w))).mul
      ((lc_nu _).comp (fun w (_ : ℂ) => w))
  · exact fun g => (((v.entire _).mul (v'.entire g)).mul_const _).mul_const _
  · intro z hz
    obtain ⟨a,h⟩ := v.tempered z hz
    obtain ⟨b,h'⟩ := v'.tempered z hz
    exact (primal_shell hψ ⟨h,h',t.sb⟩).1
  · intro z hz s hs
    obtain ⟨a,h⟩ := v.tempered z hz
    obtain ⟨b,h'⟩ := v'.tempered z hz
    have ta := path_tempered l hz
    have tb := path_tempered l' hz
    obtain ⟨_,hv⟩ := primal_continue hμ hψ (growth_temp ta (standard_temp ta a) m)
      (growth_temp tb (standard_temp tb b) m)
    exact (hv ⟨h,h',t.sb⟩ (.inl le_rfl)).2.2 _ (by rw [hs]; norm_num)

lemma expand_dual (hx : Standard π x) (hy : Standard τ y)
    (hψ : ψ ≠ 1) (hμ : IsMeasure μ) (t : Tests ψ π τ (V 1) (V' 1) Φ)
    (v : Motion ψ l V) (v' : Motion ψ⁻¹ l' V') :
    Expansion q .left (fun z => dualZ ψ μ (V z) (V' z) Φ) := by
  refine expansion_shell (fun z => dual (V z) (V' z) Φ) (fun p => dg p.1)
    (lc_dg.comp_continuous continuous_fst) ?_ ?_ ?_ ?_
    (dual_shell hψ t).2 ?_ (dual_far hx hy hψ hμ t)
  · intro z s p
    unfold dual
    rw [← nu_dg, mul_assoc _ _ (nu s p.1), ← nu_add]
    ring_nf
  · exact (((v.lc.comp_continuous continuous_pivot).mul
      (v'.lc.comp_continuous continuous_fst)).mul
      ((t.sb.lc.comp_continuous continuous_columnTest).comp (fun w (_ : ℂ) => w))).mul
      (((lc_nu _).comp_continuous continuous_fst).comp (fun w (_ : ℂ) => w))
  · exact fun p => (((v.entire _).mul (v'.entire p.1)).mul_const _).mul_const _
  · intro z hz
    obtain ⟨a,h⟩ := v.tempered z hz
    obtain ⟨b,h'⟩ := v'.tempered z hz
    exact (dual_shell hψ ⟨h,h',t.sb⟩).1
  · intro z hz s hs
    obtain ⟨a,h⟩ := v.tempered z hz
    obtain ⟨b,h'⟩ := v'.tempered z hz
    have ta := path_tempered l hz
    have tb := path_tempered l' hz
    exact (dual_continue ⟨h,h',t.sb⟩ hψ hμ
      (growth_temp ((Irr.tempered_dual_iff _).mpr ta) (standard_temp ta a).theta m)
      (growth_temp ((Irr.tempered_dual_iff _).mpr tb) (standard_temp tb b).theta m)).2 _
      (by rw [Complex.sub_re,hs]; norm_num)

end OAI.NumberTheory.Langlands.FiniteRS.GCD
