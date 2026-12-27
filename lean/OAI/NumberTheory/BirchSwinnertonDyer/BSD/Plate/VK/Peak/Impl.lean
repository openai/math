module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.VK.Mean
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Fubini

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Gateaux

/-!
# Peak interpolation
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.VK.Peak

open Filter Metric Module
open scoped Topology

variable {X : Type} [TopologicalSpace X]

/-- Initial interpolation, smooth and locally constant near the fiber. -/
private lemma initial (M : Stage X) {Y : Type} {x : X → Y}
    (hx : IsLocallyInjective x)
    {S : Set X} (hS : S.Finite) {c : Y} (he : ∀ z ∈ S, x z = c)
    (g : X → ℂ) :
    ∃ v : X → ℂ, M.Smooth (Room ℂ) v ∧ HasCompactSupport v ∧
      Set.EqOn v g S ∧ (∀ z, x z = c → v =ᶠ[𝓝 z] fun _ ↦ v z) := by
  induction S, hS using Set.Finite.induction_on with
  | empty =>
    exact ⟨0,M.smooth_const _,HasCompactSupport.zero,by simp, fun _ _ ↦ .rfl⟩
  | @insert p S hp _ ih =>
    have e := he p (.inl rfl)
    obtain ⟨v,hv,cv,ev,i⟩ := ih (fun z hz ↦ he z (.inr hz))
    obtain ⟨U,op,mem,inj⟩ := hx p
    obtain ⟨w,cut,sub,one⟩ := Weight.cutoff M (isCompact_singleton (x := p))
      (by simpa using op.mem_nhds mem)
    have e0 z (hz : x z = c) (ne : z ≠ p) : w.val =ᶠ[𝓝 z] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp (fun t ↦ ne (inj (sub t) mem (hz.trans e.symm)))
    replace one := one p rfl
    refine ⟨fun z ↦ v z + (w z:ℂ) * (g p - v p),
      hv.add (w.smooth.ofReal.mul (M.smooth_const _)),
      cv.add ((cut.compact.comp_left Complex.ofReal_zero).mul_right),
      ?_,?_⟩
    · rintro z (rfl|hz)
      · simp [one.self_of_nhds]
      · simp [(e0 z (he z (.inr hz)) (fun e ↦ hp (e ▸ hz))).self_of_nhds,ev hz]
    · intro z hz
      have k : ∀ᶠ y in 𝓝 z, w y = w z := by
        by_cases h : z = p
        · subst z; exact one.mono fun _ he ↦ he.trans one.self_of_nhds.symm
        · exact (e0 z hz h).mono fun _ he ↦ he.trans (e0 z hz h).self_of_nhds.symm
      filter_upwards [k,i z hz] with y hy vy
      rw [hy,vy]

private lemma gap {K : Set X} (hK : IsCompact K)
    {f : X → ℝ} (hf : Continuous f)
    {b} (h : ∀ z ∈ K, b < f z) :
    ∃ L, b < L ∧ ∀ z ∈ K, L ≤ f z := by
  rcases Set.eq_empty_or_nonempty K with rfl|ne
  · exact ⟨_,lt_add_one b,by simp⟩
  · obtain ⟨z,hz,hmin⟩ := hK.exists_isMinOn ne hf.continuousOn
    exact ⟨_,h z hz, fun _ hw ↦ hmin hw⟩

variable [T2Space X] [SecondCountableTopology X]
  {ι : Type} [Fintype ι]
  {x : X → ι → ℂ} (hx : IsLocalHomeomorph x)

private lemma hol_lift {w} (hw : Hol x w) (z) :
    ((Salon _).lift hx).HolAt (Salon ℂ) w z := by
  have h := (Salon _).localIso_lift hx z
  exact h.holAt_salon.mpr (analyticAt_iff_differentiable.mpr
    (h.symm.eventually.mono fun _ hk ↦ hw _ _ hk.hol.continuousAt hk.left))

private lemma thick_strict {w} (hw : Hol x w)
    (t : (ι → ℂ) × ℂ) (z) :
    ((Salon _).lift hx).StrictPSH (fun z ↦ thick (coords t (x z) (w z))) z := by
  let C := (Salon _).lift hx
  let y (z : X) : Option (Option ι) → ℂ :=
    fun a ↦ Option.elim a 1 (coords t (x z) (w z))
  have hx' := (Salon _).hol_lift hx z
  have hy : C.HolAt (Salon _) y z := by
    refine .pi ?_
    rintro (_|(_|i))
    · exact C.holAt_const _
    · exact (hol_lift hx hw z).sub (C.holAt_const _)
    · exact (hx'.apply i).sub (C.holAt_const _)
  have hi : Function.Injective (C.dv y z) := by
    intro u v e
    apply ((Salon _).localIso_lift hx z).toLocalIso.bijective.injective
    change C.dv x z u = C.dv x z v
    funext i
    have eq : ∀ a, C.dv y z a (some (some i)) = C.dv x z a i := by
      intro a
      rw [← hy.smooth.dv_apply, ← hx'.smooth.dv_apply]
      change C.dv (fun z ↦ x z i - t.1 i) z a = _
      rw [(hx'.apply i).smooth.dv_sub (C.smoothAt_const _),Stage.dv_const,sub_zero]
    rw [← eq, ← eq,e]
  refine ((strict_logSq hy (i := none) (Eventually.of_forall fun _ ↦ rfl) hi).sub_const
    (-2)).congr (Eventually.of_forall fun a ↦ ?_)
  simp [logSq,Fintype.sum_option,y,thick,mass,add_comm]

private lemma seed (p : Potential ((Salon _).lift hx)) (v : Volume (ι → ℂ))
    {S : Set X} (hS : S.Finite) (g : X → ℂ)
    {c} (hxS : ∀ z ∈ S, x z = c)
    {b} (hb : 0 < b)
    (hs : ∀ z ∈ S, p.φ.exp z = b)
    (hm : ∀ z, x z ≠ c → b < p.φ.exp z) :
    ∃ v₀ : X → ℂ, (∀ z ∈ S, v₀ =ᶠ[𝓝 z] fun _ ↦ g z) ∧
      ∃ A L : ℝ, (∀ z ∈ S, p.φ.exp z < L) ∧ ∀ k : ℕ, 0 < k →
        ∃ f : X → ℂ, Hol x f ∧ (∃ B, 0 ≤ B ∧ v.Bound hx p k f B) ∧
          v.Bound hx p k (f - v₀) (A / L^k) := by
  let C := (Salon _).lift hx
  obtain ⟨v₀,hv,cv,ev,i⟩ := initial C hx.isLocallyInjective hS hxS g
  let a : C.dR := ⟨fun z ↦ v₀ z • v.dz, fun z ↦ (v.holo_lift hx z).good.smul_fn (hv z)⟩
  have ta : Test a := .of_supp cv
    ((C.supp_smul_fn v₀ (fun _ ↦ v.dz)).trans Set.inter_subset_left)
  have da : C.dRBi.Both (half (ι → ℂ)) 0 a :=
    C.dR_both_iff.mpr (C.both_iff_forall.mpr (fun z ↦ v.type.smul _))
  have td := C.short_delbar.test ta
  have hd z (hz : z ∈ C.supp (C.dRDelbar a).val) : b < p.φ.exp z := by
    apply hm
    intro e
    have h : C.Holo a.val z :=
      ((v.holo_lift hx z).smul (v₀ z)).congr ((i z e).mono fun _ t ↦
        congrArg (· • v.dz) t.symm)
    exact (C.notMem_supp.mpr h.eventually_delbar) hz
  obtain ⟨L,hL,hmin⟩ := gap td p.φ.exp.smooth.continuous hd
  obtain ⟨A,hA⟩ := p.seed (fun _ ↦ rfl) ta da (hb.trans hL) hmin
  refine ⟨v₀,fun z hz ↦ (ev hz) ▸ i z (hxS z hz), A,L,
    fun z hz ↦ (hs z hz).trans_lt hL, fun k hk ↦ ?_⟩
  obtain ⟨u,du,hol,⟨B,hB,bd⟩,err⟩ := hA k hk
  let f z := v.coeff (u.val z)
  have e z : u.val z = f z • v.dz :=
    v.top (C.both_iff_forall.mp (C.dR_both_iff.mp du) z)
  refine ⟨f,fun z ψ hc eq ↦ v.hol_coeff hx hc eq (hol _),
    ⟨B,hB,u,bd,e⟩, _,err,fun z ↦ ?_⟩
  change u.val z - v₀ z • v.dz = (f z - v₀ z) • v.dz
  rw [e,sub_smul]

include hx in
private theorem build {w} (hw : Hol x w)
    (hp : IsProperMap (fun z ↦ (x z,w z)))
    (t : (ι → ℂ) × ℂ) {S} (hS : S.Finite)
    (ht : ∀ z ∈ S, (x z,w z) = t) (g : X → ℂ) :
    Nonempty (Device x w S g) := by
  obtain ⟨p,e⟩ := potential (thick_strict hx hw t)
    (fun _ ↦ one_lt_two.trans_le (thick_two _)) (exhaust t hp)
  have val z : p.φ.exp z = height (coords t (x z) (w z)) := congrArg Real.exp (e z)
  obtain ⟨A,hA,bd⟩ := poly_height t
  obtain ⟨v⟩ := exists_volume (E := ι → ℂ)
  have s := seed hx p v hS g (c := t.1) (fun z hz ↦ congrArg Prod.fst (ht z hz))
    (b := height (0 : Option ι → ℂ)) (Real.exp_pos _)
    (fun z hz ↦ by rw [val,(coords_zero ..).mpr (ht z hz)])
    (fun z hz ↦ by
      rw [val]
      exact height_min (fun eq ↦ hz (congrArg Prod.fst ((coords_zero ..).mp eq))))
  refine ⟨⟨p.φ.exp.val, fun _ ↦ Real.exp_pos _,p.φ.exp.smooth.continuous,
    ⟨A,hA,fun z ↦ (val z).trans_le (bd ..)⟩,
    v.Bound hx p,?_,s⟩⟩
  have d : half (ι → ℂ) = Fintype.card ι :=
    ((Scene.cdim_salon (0 : ι → ℂ))).trans (by simp)
  obtain ⟨c,hc,new⟩ := v.estimate hx p
  refine ⟨c,hc,?_⟩
  rintro k f B h z r ψ ⟨hr,-,eq,cp,ep⟩ diff U hU
  simpa only [eq,d] using new k f B h (x z) r ψ hr cp ep diff U hU

theorem interpolate {ι X : Type} [Fintype ι] [TopologicalSpace X]
    [T2Space X] [SecondCountableTopology X]
    (x : X → (ι → ℂ)) (w : X → ℂ) (hx : IsLocalHomeomorph x)
    (hw : ∀ z ψ, ContinuousAt ψ z → x ∘ ψ =ᶠ[𝓝 z] id → DifferentiableAt ℂ (w ∘ ψ) z)
    (hp : IsProperMap (fun p ↦ (x p, w p)))
    (t : (ι → ℂ) × ℂ) (S : Set X) (hS : S.Finite)
    (ht : ∀ p ∈ S, (x p, w p) = t) (g : X → ℂ) :
    ∃ f : X → ℂ, Set.EqOn f g S ∧
    (∀ z ψ, ContinuousAt ψ z → x ∘ ψ =ᶠ[𝓝 z] id → DifferentiableAt ℂ (f ∘ ψ) z) ∧
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧
      ∀ p r (ψ : (ι → ℂ) → X), 0 < r → r ≤ 1 → ψ (x p) = p →
        ContinuousOn ψ (ball (x p) r) → (∀ z ∈ ball (x p) r, x (ψ z) = z) →
        ∀ M : ℝ, (∀ z ∈ ball (x p) r, ‖w (ψ z)‖ ≤ M) →
        r ^ Fintype.card ι * ‖f p‖ ≤ C * (1 + ‖x p‖ + M) ^ N := by
  obtain ⟨d⟩ := build hx hw hp t hS ht g
  obtain ⟨f,hf,⟨C,N,hC,h⟩,e⟩ := finish d hx hS
  exact ⟨f,e,hf,C,N,hC,fun z r ψ h₁ h₂ h₃ h₄ h₅ ↦ h z r ψ ⟨h₁,h₂,h₃,h₄,h₅⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.VK.Peak
