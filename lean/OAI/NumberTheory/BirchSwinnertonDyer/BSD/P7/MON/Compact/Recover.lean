module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Yu.Yu
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Compact.Gamma
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Compact.Joint

/-!
# Compact: Returning from the root density theorem
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology MeasureTheory
open scoped Matrix.Norms.Frobenius Matrix RealInnerProductSpace

namespace BSD.P7.MON.Compact

variable {n : Type} [Fintype n] [DecidableEq n]

open Model

variable {ι : Type*} {K L : Subgroup (G n)} {E : Submodule ℝ (V n)}
  (c : Chart K E) (d : Chart L E) {x : ι → K →ₜ* ℂ} {y : ι → L →ₜ* ℂ}

lemma Chart.displacement (hx : Function.Surjective x)
    (g : Gamma (c.tag x)) {a} (ha : a ∈ E) :
    g.val a - a ∈ c.m.spanR := by
  rw [c.detect_span hx (E.sub_mem ((Gamma.symm g).maps a ha) ha)]
  intro i r
  have e : tOf (E.smul_mem r (E.sub_mem ((Gamma.symm g).maps a ha) ha)) =
      tOf ((Gamma.symm g).maps _ (E.smul_mem r ha)) * (tOf (E.smul_mem r ha))⁻¹ := by
    apply Subtype.ext
    change tor _ = tor _ * (tor _)⁻¹
    rw [smul_sub, sub_eq_add_neg, tor_add, tor_neg, map_smul]
  rw [e, map_mul, (Gamma.symm g).tag _ (E.smul_mem r ha), ← map_mul, mul_inv_cancel, map_one]

lemma Chart.displacement_more (hx : Function.Surjective x) (g : Gamma (c.tag x))
    (f : Iso n) (fg : ∀ a ∈ c.m.spanRᗮ, f a = g.val a) :
    ∀ a ∈ E, f a - a ∈ c.m.spanR := by
  intro a ha
  rw [← sub_add_sub_cancel (f a) (g.val a) a]
  refine c.m.spanR.add_mem ?_ (c.displacement hx g ha)
  rw [← c.m.spanR.orthogonal_orthogonal]
  intro b hb
  obtain ⟨b,rfl⟩ := g.val.surjective b
  have bm := (maps_iff _ (maps_orth _ (fun _ => c.gamma_span hx g)) b).mp hb
  rw [inner_sub_right, g.val.inner_map_map, ← fg b bm, f.inner_map_map, sub_self]

def liftIso (t : Twin c.m d.m) : K ≃ₜ* L :=
  c.equiv.trans ((Joint.iso t).trans d.equiv.symm)

lemma liftIso_trace (t : Twin c.m d.m) (hp : ByPerm E t.f) (k : K) :
    Matrix.trace (liftIso c d t k).val.val = Matrix.trace k.val.val := by
  obtain ⟨p,h⟩ := hp
  rw [← d.trace_equiv]
  change Matrix.trace (d.equiv (d.equiv.symm (Joint.iso t (c.equiv k)))).val.val = _
  rw [d.equiv.apply_symm_apply, Joint.iso_trace t p h, c.trace_equiv]

lemma liftIso_torus (t : Twin c.m d.m) {a} (ha : a ∈ E) :
    liftIso c d t (c.enter (tOf ha)) = d.enter (tOf ((t.plane a).mpr ha)) := by
  change d.equiv.symm (Joint.iso t (c.equiv (c.equiv.symm _))) = d.equiv.symm _
  rw [c.equiv.apply_symm_apply]
  exact congrArg _ (Subtype.ext (Joint.iso_torus t ha))

lemma liftIso_tag (hx : Function.Surjective x) (a : c.tag x = d.tag y)
    (t : Twin c.m d.m) (mv : ∀ b ∈ E, t.f b - b ∈ c.m.spanR)
    (k : K) (i : ι) :
    y i (liftIso c d t k) = x i k := by
  obtain ⟨k,rfl⟩ := c.equiv.symm.surjective k
  obtain ⟨l,s,rfl⟩ := c.m.conjugate k
  rw [rad, map_mul, map_mul c.equiv.symm, map_inv, map_mul (liftIso c d t), map_mul (liftIso c d t),
    map_inv, char_conj, char_conj]
  change y i (liftIso c d t (c.enter s)) = x i (c.enter s)
  induction s using tor_ind'
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  rename_i b hb
  rw [liftIso_torus]
  have h := ((t.plane b).mpr hb)
  have v := E.smul_mem (1 : ℝ) (E.sub_mem h hb)
  have triv := (c.detect_span hx (E.sub_mem h hb)).mp (mv b hb) i 1
  have eq : tOf h = tOf v * tOf hb :=
    Subtype.ext (show tor _ = tor _ * tor _ by rw [← tor_add, one_smul, sub_add_cancel])
  change d.tag y i (tOf h) = c.tag x i (tOf hb)
  rw [← a, eq, map_mul, triv, one_mul]

lemma same_of_integrals
    [CompactSpace K] [CompactSpace L]
    [MeasurableSpace K] [BorelSpace K] [MeasurableSpace L] [BorelSpace L]
    (μ : Measure K) (ν : Measure L)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [Measure.IsMulLeftInvariant μ] [Measure.IsMulLeftInvariant ν]
    (law : ∀ F : Reading ι → ℂ, Continuous F →
      ∫ k, F (profile x k) ∂μ = ∫ l, F (profile y l) ∂ν) : Same x y := by
  intro F h
  rw [mean_eq μ, mean_eq ν]
  exact law F h

lemma Chart.yu (x : ι → K →ₜ* ℂ) :
    Yu.Input (Gamma (c.tag x)) (lattice E) c.m.roots where
  ne _ := nz
  reflect _ _ := mirror_root
  red α h := by rw [two_smul]; exact no_double h
  refl_mem _ := c.gamma_mirror x
  character _ := root_lat
  integral α b hr hb := by
    have eq : Yu.cart α b = ⟪b, coroot α⟫ := by
      rw [Yu.cart, coroot, real_inner_smul_right, real_inner_comm b, real_inner_self_eq_norm_sq]
      ring
    rw [eq]
    exact integral_pairing hr hb

lemma Gamma.lat (S : Tag E ι) (g : Iso n) (hg : g ∈ Gamma S) (b) (hb : b ∈ lattice E) :
    g b ∈ lattice E :=
  perm_lat g _ (Gamma.symm ⟨_,hg⟩).plane (Gamma.matches_perm ⟨_,hg⟩) hb

/-- If Γ cannot exchange BC factors of the envelope, we'll also match traces. -/
def fixedBC (x : ι → K →ₜ* ℂ) : Prop :=
  let Γ := Gamma (c.tag x)
  letI : Fintype Γ := Fintype.ofFinite Γ
  Yu.FixedBC Γ (Yu.envelope Γ c.m.roots d.m.roots)

variable [CompactSpace K] [CompactSpace L]

/-- For aligned charts, recovery with root/lattice match, tracking Γ membership. -/
theorem twin (hx : Function.Surjective x) (hy : Function.Surjective y)
    (a : c.tag x = d.tag y) (h : Same x y) :
    ∃ t : Twin c.m d.m,
      (∀ b ∈ E, t.f b - b ∈ c.m.spanR) ∧
      (fixedBC c d x ∨ ScalarOnly K ∧ ScalarOnly L → t.f ∈ Gamma (c.tag x)) := by
  let : Fintype (Gamma (c.tag x)) := Fintype.ofFinite _
  obtain ⟨f,fr,fl,⟨g,hg,fg⟩,fixed,stable⟩ :=
    Yu.recover (Gamma.lat (c.tag x)) (c.yu x)
      (S := d.m.roots) (by rw [a]; exact d.yu y)
      (span_match c d hx hy a)
      (fun _ hm _ => c.gamma_span hx ⟨_,hm⟩)
      (div_pos c.m.mass_pos d.m.mass_pos)
      (density_match c d a h)
  have mv := c.displacement_more hx ⟨_,hg⟩ f fg
  have maps (b) (hb : b ∈ E) : f b ∈ E :=
    (E.sub_mem_iff_left hb).mp (c.m.spanR_le (mv b hb))
  obtain ⟨v,hv,r⟩ := c.m.exists_regular
  refine ⟨⟨f,maps_iff f maps,fr,fl,v,hv,r⟩, mv, ?_⟩
  rintro (w|⟨sc,sd⟩)
  · exact fixed w
  · have one : Yu.lattice c.m.roots = diffLat E := c.m.spanZ_eq (c.scalar sc)
    apply stable
    · rw [one]; exact (d.m.spanZ_eq (d.scalar sd)).symm
    rw [one]
    intro z hz b hb
    exact perm_diff z _ (Gamma.symm ⟨_,hz⟩).plane (Gamma.matches_perm ⟨_,hz⟩) hb

/-- Aligned recovery (for the more precise version including torus action,
combine `twin`, `liftIso_torus`, `liftIso_tag` and `liftIso_trace`). -/
theorem lift (hx : Function.Surjective x) (hy : Function.Surjective y)
    (a : c.tag x = d.tag y) (h : Same x y) :
    ∃ e : K ≃ₜ* L, (∀ k i, y i (e k) = x i k) ∧
      (fixedBC c d x ∨ ScalarOnly K ∧ ScalarOnly L → ∀ k : K,
        Matrix.trace (e k).val.val = Matrix.trace k.val.val) := by
  obtain ⟨t,mv,tg⟩ := twin c d hx hy a h
  exact ⟨liftIso c d t, liftIso_tag c d hx a t mv,
    fun w => liftIso_trace c d t (Gamma.symm ⟨_,tg w⟩).perm⟩

theorem Same.recover [ConnectedSpace K] [ConnectedSpace L] (hK : IsU K) (hL : IsU L)
    (hx : Function.Surjective x) (hy : Function.Surjective y) (h : Same x y) :
    ∃ e : K ≃ₜ* L, ScalarOnly K → ScalarOnly L → ∀ k : K,
      Matrix.trace (e k).val.val = Matrix.trace k.val.val := by
  obtain ⟨E,c,d,a⟩ := h.align (isU_iff.mp hK) (isU_iff.mp hL)
  obtain ⟨e,-,tr⟩ := lift c d hx hy a h
  exact ⟨e, fun sc sd => tr (.inr ⟨sc,sd⟩)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Compact
