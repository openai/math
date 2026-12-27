module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RR.Acyclic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RR.Bundle

/-! # Gauge-normalized evaluation of sections -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RR
open Set Filter Topology Metric RS
open scoped Classical

variable {X : Type} [MetricSpace X] [Surface X]


section

/-- Pick constants as sufficiently large. Often used by `filter_upwards`. -/
lemma ample_pos : ∀ᶠ C : ℝ in atTop, 0 < C := eventually_gt_atTop _

lemma ample_one : ∀ᶠ C : ℝ in atTop, 1 ≤ C := eventually_ge_atTop _

lemma ample_compact {Z : Type*} [TopologicalSpace Z] {s : Set Z} (hs : IsCompact s)
    {P : ℝ → Z → Prop}
    (h : ∀ z ∈ s, ∃ U ∈ 𝓝[s] z, ∀ᶠ C in atTop, ∀ y ∈ U, P C y) :
    ∀ᶠ C in atTop, ∀ z ∈ s, P C z := by
  refine hs.induction_on (by simp) (fun _ _ h h' => h'.mono fun _ hc y hy => hc y (h hy)) ?_ h
  intro _ _ hs ht
  filter_upwards [hs,ht] with _ h₁ h₂ y hy using Or.elim hy (h₁ y) (h₂ y)

structure UnitBound (C : ℝ) (z : ℂ) : Prop where
  hi : ‖z‖ ≤ C
  lo : 1 ≤ C * ‖z‖

namespace UnitBound
variable {C E : ℝ} {z w : ℂ}

lemma mono (h : UnitBound C z) (hle : C ≤ E) : UnitBound E z :=
  ⟨h.hi.trans hle, h.lo.trans (by gcongr)⟩

lemma ne (h : UnitBound C z) : z ≠ 0 := by
  rintro rfl; have := h.lo; norm_num at this

lemma inv (h : UnitBound C z) : UnitBound C z⁻¹ := by
  have hn := norm_pos_iff.mpr h.ne
  exact ⟨by rw [norm_inv, inv_le_iff_one_le_mul₀ hn]; exact h.lo,
    by rw [norm_inv, ← div_eq_mul_inv, one_le_div hn]; exact h.hi⟩

lemma of_mul (h : UnitBound C z) {M : ℝ} (h' : ‖z*w‖ ≤ M) : ‖w‖ ≤ C*M := by
  have hC : 0 ≤ C := (norm_nonneg _).trans h.hi
  calc
    _ ≤ (C*‖z‖) * ‖w‖ := le_mul_of_one_le_left (by positivity) h.lo
    _ ≤ _ := by rw [mul_assoc, ← norm_mul]; gcongr

lemma compact {Z : Type*} [TopologicalSpace Z] {s : Set Z} (hs : IsCompact s)
    {f : Z → ℂ} (hf : ContinuousOn f s) (hn : ∀ z ∈ s, f z ≠ 0) :
    ∀ᶠ C in atTop, ∀ z ∈ s, UnitBound C (f z) := by
  obtain ⟨A,hA⟩ := hs.exists_bound_of_continuousOn hf
  obtain ⟨B,hB⟩ := hs.exists_bound_of_continuousOn (hf.inv₀ hn)
  filter_upwards [eventually_ge_atTop A,eventually_ge_atTop B] with C hA' hB' z hz
  refine ⟨(hA z hz).trans hA', ?_⟩
  rw [← inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr (hn z hz)), ← norm_inv]
  exact (hB z hz).trans hB'

end UnitBound
end

variable {x : X} {n : ℤ} {f g r : X → ℂ} {D : X → ℤ}

lemma exists_frame (x : X) (n : ℤ) : ∃ r, Sharp x n r := by
  obtain ⟨c,hc,rfl⟩ := exists_chart_zero x
  have h := (c.sharp_sub hc).zpow n
  rw [mul_one] at h
  exact ⟨_,h⟩

lemma Acyclic.punct (h : Acyclic D) : ∀ᶠ y in 𝓝[≠] x, D y = 0 := by
  filter_upwards [mem_nhdsWithin_of_mem_nhds
      ((h.finite.sdiff (t:={x})).isClosed.isOpen_compl.mem_nhds (by simp : x ∈ _)),
    self_mem_nhdsWithin] with y hy hn using not_ne_iff.mp fun h => hy ⟨h,hn⟩

lemma Acyclic.near (h : Acyclic D) (hf : Depth x (D x) f) :
    ∀ᶠ y in 𝓝 x, Depth y (D y) f := by
  rw [← pure_sup_nhdsNE]; refine ⟨hf,?_⟩
  filter_upwards [h.punct,hf.mer.eventually_hol] with y hy hh using hy.symm ▸ hh.depth

lemma Acyclic.frame (h : Acyclic D) (hf : Sharp x (D x) f) :
    ∀ᶠ y in 𝓝 x, Sharp y (D y) f := by
  rw [← pure_sup_nhdsNE]; refine ⟨hf,?_⟩
  filter_upwards [h.punct,hf.depth.mer.eventually_hol,hf.eventually_ne] with y hy hh hn
    using hy.symm ▸ hh.sharp hn

lemma regular_div (hf : Depth x n f) (hr : Sharp x n r) : Depth x 0 (f/r) := by
  simpa using hf.div hr

lemma fill_ne (hf : Sharp x 0 f) : fill f x ≠ 0 :=
  mt hf.depth.depth_one_iff.mpr hf.fails

lemma ratio_ne (hf : Sharp x n f) (hr : Sharp x n r) : fill (f/r) x ≠ 0 :=
  fill_ne (by simpa using hf.div hr)

lemma fill_mul (hf : Depth x 0 f) (hg : Depth x 0 g) :
    fill (f*g) x = fill f x * fill g x :=
  (fill_congr (hf.mer.fill_eq.symm.mul hg.mer.fill_eq.symm)).trans
    (hf.fill_hol.mul hg.fill_hol).fill_eq

lemma one_frame (h : n=0) : Sharp x n 1 :=
  h.symm ▸ sharp_const one_ne_zero

/-- Gauge-normalized evaluation. -/
structure Gauge (X : Type) [MetricSpace X] [Surface X] where
  d : X → ℤ
  a : Acyclic d
  l : (X → ℂ) →ₗ[ℂ] X → ℂ
  cong {x : X} {f g : X → ℂ} : f =ᶠ[𝓝[≠] x] g → l f x = l g x
  mul {x : X} {f g : X → ℂ} : Depth x (d x) f → Depth x 0 g → l (f*g) x = l f x * fill g x
  bound {s : Set X} {r : X → ℂ} : IsCompact s → (∀ x ∈ s, Sharp x (d x) r) →
    ∀ᶠ C in atTop, ∀ x ∈ s, UnitBound C (l r x)

lemma Acyclic.gauge [CompactSpace X] (h : Acyclic D) : ∃ p : Gauge X, p.d = D := by
  choose r hr using fun x => exists_frame x (D x)
  choose s hs hc hf using fun x => exists_mem_nhds_isClosed_subset (h.frame (hr x))
  obtain ⟨t,-,ht⟩ := isCompact_univ.elim_nhds_subcover s (fun x _ => hs x)
  choose i hi hi' using fun x => mem_iUnion₂.mp (ht (mem_univ x))
  let l : (X → ℂ) →ₗ[ℂ] X → ℂ := {
    toFun f x := fill (f/r (i x)) x
    map_add' _ _ := funext fun x => by simp [div_eq_mul_inv,add_mul]
    map_smul' _ _ := funext fun x => by rw [smul_div_assoc,map_smul]; rfl }
  refine ⟨⟨D,h,l,fun e => fill_congr (e.div .rfl), ?_, ?_⟩,rfl⟩
  · intro x f g h₁ h₂
    change fill (f*g/r (i x)) x = _
    rw [mul_div_right_comm]
    exact fill_mul (regular_div h₁ (hf _ (hi' x))) h₂
  · intro K g hK hg
    have e : ∀ᶠ C in atTop, ∀ j ∈ t, ∀ x ∈ K ∩ s j, UnitBound C (fill (g/r j) x) := by
      rw [t.eventually_all]
      intro j _
      refine UnitBound.compact (hK.inter_right (hc j)) ?_
        (fun x hx => ratio_ne (hg x hx.1) (hf _ hx.2))
      exact fun x hx => (regular_div (hg x hx.1).depth (hf _ hx.2)).fill_hol.continuousAt.continuousWithinAt
    exact e.mono fun C hC x hx => hC _ (hi x) x ⟨hx,hi' x⟩

lemma gauge_exists [CompactSpace X] [ConnectedSpace X] [GoodMetric X] {u : Set X}
    (ho : IsOpen u) (hne : u.Nonempty) :
    ∃ p : Gauge X, ∀ x ∉ u, p.d x = 0 := by
  obtain ⟨_,h,hs⟩ := exists_acyclic ho hne
  obtain ⟨p,rfl⟩ := h.gauge
  exact ⟨p, fun x hx => not_ne_iff.mp fun h' => hx (hs h')⟩

namespace Gauge
variable (p : Gauge X)

lemma ne (hr : Sharp x (p.d x) r) : p.l r x ≠ 0 := by
  obtain ⟨_,h⟩ := (p.bound (s:={x}) isCompact_singleton (r:=r) (by simpa)).exists
  exact (h x rfl).ne

lemma read (hf : Depth x (p.d x) f) (hr : Sharp x (p.d x) r) :
    p.l f x = p.l r x * fill (f/r) x := by
  rw [← p.mul hr.depth (regular_div hf hr)]
  exact p.cong (hr.eventually_ne.mono fun _ hn => (mul_div_cancel₀ _ hn).symm)

lemma raw (h : p.d x = 0) (hf : Depth x 0 f) :
    p.l f x = p.l 1 x * fill f x := by
  simpa using p.mul (one_frame h).depth hf

def Reg (F : X → ℂ) (x : X) : Prop := ∃ f, Depth x (p.d x) f ∧ p.l f =ᶠ[𝓝 x] F

lemma reg (hf : Depth x (p.d x) f) : p.Reg (p.l f) x :=
  ⟨f,hf,.rfl⟩

lemma frame (hr : Sharp x (p.d x) r) (F : X → ℂ) :
    p.Reg F x ↔ HolAt ((p.l r)⁻¹ * F) x := by
  constructor
  · rintro ⟨f,hf,e⟩
    refine (regular_div hf hr).fill_hol.congr ?_
    filter_upwards [p.a.frame hr,p.a.near hf,e] with y hr hf e
    rw [Pi.mul_apply,Pi.inv_apply,← e,p.read hf hr, inv_mul_cancel_left₀ (p.ne hr)]
  · intro h
    refine ⟨_,hr.depth.mul_reg h.depth,?_⟩
    filter_upwards [p.a.frame hr,h.eventually] with y hr hy
    rw [p.mul hr.depth hy.depth,hy.fill_eq,Pi.mul_apply,Pi.inv_apply,mul_inv_cancel_left₀ (p.ne hr)]

lemma rigid (F : X → ℂ) (h : ∀ x, p.Reg F x) (x : X) : F x = 0 := by
  let f := F / (p.l 1)
  choose g hg he using h
  have e z : f =ᶠ[𝓝[≠] z] g z := by
    filter_upwards [p.a.punct,(hg z).mer.eventually_hol,
      (he z).filter_mono nhdsWithin_le_nhds] with y hd hy he
    change F y / _ = _
    rw [← he,p.raw hd hy.depth,hy.fill_eq,mul_div_cancel_left₀ _ (p.ne (one_frame hd))]
  have hz := p.a.rigid f (fun z => (hg z).congr (e z).symm) x
  rw [← (he x).eq_of_nhds,p.cong ((e x).symm.trans hz),map_zero,Pi.zero_apply]

variable [CompactSpace X]

lemma regular : RegularGauge p.Reg := by
  intro x
  obtain ⟨r,hr⟩ := exists_frame x (p.d x)
  obtain ⟨s,hs,hc,hs'⟩ := exists_mem_nhds_isClosed_subset (p.a.frame hr)
  obtain ⟨C,hC,hB⟩ := (ample_pos.and (p.bound hc.isCompact (r:=r) fun _ hx => hs' hx)).exists
  refine ⟨(p.l r)⁻¹,C,hC,?_⟩
  filter_upwards [hs] with y hy
  exact ⟨(hB y hy).inv.hi,(hB y hy).inv.lo,p.frame (hs' hy)⟩

lemma jump {s t : Set X} (h : ∀ x, s ∈ 𝓝 x ∨ t ∈ 𝓝 x) :
    ∃ C : ℝ, 0 < C ∧ ∀ f g (M : ℝ), 0 ≤ M →
      (∀ x ∈ s, Depth x (p.d x) f) →
      (∀ x ∈ t, Depth x (p.d x) g) →
      (∀ x ∈ s ∩ t, ‖p.l (f-g) x‖ ≤ M) →
      (∀ x ∈ s, ‖p.l f x‖ ≤ C*M) ∧ (∀ x ∈ t, ‖p.l g x‖ ≤ C*M) := by
  let U : Bool → Set X := fun i => if i then t else s
  have hc x : ∃ i, U i ∈ 𝓝 x := (h x).elim (fun hx => ⟨false,hx⟩) (fun hx => ⟨true,hx⟩)
  obtain ⟨C,hC,hest⟩ := p.regular.estimate hc ∅ (fun F hf _ => p.rigid F hf)
  refine ⟨1+C,by positivity,fun f g M hM hf hg he => ?_⟩
  let F x := if x ∈ s then p.l f x else p.l g x
  have ds x (hx : x ∈ s) : ‖F x - p.l f x‖ ≤ M := by simp [F,hx,hM]
  have dt x (hx : x ∈ t) : ‖F x - p.l g x‖ ≤ M := by
    by_cases hs : x ∈ s
    · simpa [F,hs] using he x ⟨hs,hx⟩
    · simp [F,hs,hM]
  have fit : RegularGauge.Fits p.Reg U F M := by
    rintro (_|_)
    · exact ⟨_,fun x hx => p.reg (hf x hx),ds⟩
    · exact ⟨_,fun x hx => p.reg (hg x hx),dt⟩
  have b {x z} (hz : ‖F x - z‖ ≤ M) : ‖z‖ ≤ (1+C)*M := by
    rw [norm_sub_rev] at hz
    rw [add_mul,one_mul]
    exact (norm_le_norm_sub_add z (F x)).trans (add_le_add hz (hest F M fit (by simp) x))
  exact ⟨fun x hx => b (ds x hx),fun x hx => b (dt x hx)⟩

end Gauge
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RR
