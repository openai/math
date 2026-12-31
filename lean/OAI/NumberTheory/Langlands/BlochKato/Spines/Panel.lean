module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ThinLimits
public import OAI.Analysis.Langlands.Age.Profile
public import OAI.NumberTheory.Langlands.BlochKato.Corner
public import OAI.NumberTheory.Langlands.Profile.Translate
public import OAI.NumberTheory.Langlands.PrimePhaseSpace
public import OAI.NumberTheory.Langlands.Profile.Basic
public import OAI.NumberTheory.Langlands.BlochKato.Mask
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Panels: one-period profiles
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Spines

open Set _root_.MeasureTheory TimeGroup

/-- All simple phase masks. -/
abbrev Panel (G : Type) [MeasurableSpace G] (p : Nat.Primes) :=
  Mask (inferInstance : MeasurableSpace (Phase G p))

namespace Panel

variable {G : Type} {p : Nat.Primes}

theorem isCompact_phaseClosure [TopologicalSpace G] [CompactSpace G] [T2Space G] :
    IsCompact (closure (phaseSet G p)) := by
  let L := (Multiplicative.ofAdd '' Icc 0 (logPrime p)) ×ˢ (univ : Set G)
  have hc : IsCompact L :=
    (isCompact_Icc.image (by fun_prop)).prod isCompact_univ
  refine hc.of_isClosed_subset isClosed_closure (closure_minimal ?_ hc.isClosed)
  rintro z hz
  exact ⟨⟨_, Ico_subset_Icc_self hz, rfl⟩, trivial⟩

variable [TopologicalSpace G] [MeasurableSpace G] [CompactSpace G] [T2Space G]

open Classical in
/-- Mask as a profile, using the positive part. -/
def paint (f : Panel G p) : Profile G where
  toFun z := if h : z ∈ phaseSet G p then (f ⊔ 0) ⟨z,h⟩ else 0
  isSignal := by
    refine ⟨(Mask.measurable _).dite measurable_const (measurableSet_phaseSet G p), ?_, ?_⟩
    · apply HasCompactSupport.of_support_subset_isCompact (isCompact_phaseClosure (p := p))
      exact fun z hz => subset_closure (by_contra fun h => hz (dite_eq_right h))
    · obtain ⟨c,hc,h⟩ := Mask.bounded (f ⊔ 0)
      refine ⟨c, fun z => ?_⟩
      split
      · exact (Real.norm_eq_abs _).trans_le (h _)
      · exact norm_zero.trans_le hc
  nonneg z := by dsimp only [Mask.sup_apply]; split; exact le_sup_right; exact le_rfl

theorem paint_off (f : Panel G p) {z} (h : z ∉ phaseSet G p) : paint f z = 0 := dite_eq_right h

theorem paint_coe (f : Panel G p) (w : Phase G p) :
    paint f w = f w ⊔ 0 := dite_eq_left w.property

theorem paint_apply {f : Panel G p} (hf : 0 ≤ f) (w : Phase G p) :
    paint f w = f w := (paint_coe f w).trans (sup_of_le_left (Mask.nonneg_iff.mp hf w))

theorem paint_mono : Monotone (paint (G := G) (p := p)) := by
  intro f g h z
  by_cases hz : z ∈ phaseSet G p
  · exact (paint_coe _ ⟨z,hz⟩).trans_le
      ((sup_le_sup (Mask.le_def.mp h _) le_rfl).trans_eq (paint_coe ..).symm)
  · rw [paint_off _ hz, paint_off _ hz]

@[simp] theorem paint_zero : paint (0 : Panel G p) = 0 := by
  ext z
  by_cases hz : z ∈ phaseSet G p
  · exact paint_apply le_rfl ⟨z,hz⟩
  · exact paint_off _ hz

theorem paint_add {f g : Panel G p} (hf : 0 ≤ f) (hg : 0 ≤ g) :
    paint (f+g) = paint f + paint g := by
  ext z
  by_cases hz : z ∈ phaseSet G p
  · let w : Phase G p := ⟨z,hz⟩
    change _ = paint f w + paint g w
    rw [paint_apply hf, paint_apply hg]
    exact paint_apply (add_nonneg hf hg) w
  · simp [paint_off _ hz]

theorem paint_inf (f g : Panel G p) : paint (f ⊓ g) = paint f ⊓ paint g := by
  ext z
  by_cases hz : z ∈ phaseSet G p
  · let w : Phase G p := ⟨z,hz⟩
    change paint (f ⊓ g) w = paint f w ⊓ paint g w
    rw [paint_coe, paint_coe, paint_coe, ← sup_inf_right]
    rfl
  · simp [paint_off _ hz]

theorem mass_paint [Group G] [IsTopologicalGroup G] [BorelSpace G]
    {f : Panel G p} (hf : 0 ≤ f) :
    (paint f).mass = ∫ w, f w ∂phaseMeasure G p := by
  let : MeasureSpace (TimeGroup G) := ⟨kappa G⟩
  symm
  simp_rw [← paint_apply hf]
  exact (integral_subtype (measurableSet_phaseSet G p) (paint f)).trans
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun _ => paint_off _)

end Panel
end OAI.NumberTheory.Langlands.BlochKato.Spines

namespace OAI.NumberTheory.Langlands.BlochKato.Spines

open Analysis.Langlands

open ArithmeticIntersections.Packet Set Filter TimeGroup
open scoped Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- Finite strips of the same age covering a set. -/
def Covers (S : Finset (Strip G)) (a : ℝ) (K : Set (TimeGroup G)) : Prop :=
  (∀ s ∈ S, s.age = a) ∧ ∀ z ∈ K, ∃ s ∈ S, z ∈ s.cell.set

lemma exists_cover [T2Space G] [SecondCountableTopology G]
    {a : ℝ} (ha : 0 < a) {K U : Set (TimeGroup G)}
    (hK : IsCompact K) (hU : IsOpen U) (h : K ⊆ U) :
    ∃ S, Covers S a K ∧ ∀ s ∈ S, closure s.cell.set ⊆ U := by
  classical
  choose c hc hw using fun (z : K) =>
    Cell.exists_mem (hU.mem_nhds (h z.property))
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun z => (c z).set)
    (fun _ => Cell.isOpen _) (fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩, hc _⟩)
  refine ⟨s.image (fun z => ⟨c z, a, ha⟩), ⟨?_, ?_⟩, ?_⟩
  · intro _ hy
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hy
    rfl
  · intro z hz
    obtain ⟨i, hi, hw⟩ := mem_iUnion₂.mp (hs hz)
    exact ⟨_, Finset.mem_image_of_mem _ hi, hw⟩
  · intro s hs
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
    exact hw _

variable [T2Space G] [SecondCountableTopology G]

/-- Strict contact for a profile. -/
def ContactZone {p : Nat.Primes} (φ : G) (f : Profile G)
    (s t : Set (Phase G p)) (a b : ℝ) : Prop :=
  IsCompact s ∧ IsCompact t ∧
    ∃ (n : ℤ) (V : Set (TimeGroup G)) (ε : ℝ), IsOpen V ∧ 0 < ε ∧
      MapsTo (phaseLeg φ n) (s ×ˢ t) V ∧
      ∀ z ∈ V, a + b / Age.u z + ε ≤ f z

omit [T2Space G] [SecondCountableTopology G] in
lemma zone_of_strict {B : Surface G} {p : Nat.Primes} {f : Age G}
    {s t : Set (Phase G p)} {a b : ℝ} (h : StrictPatch B p f s t a b) :
    ∃ N : ℕ, ContactZone (B.phi p) (f.trunc N).toProfile s t a b := by
  obtain ⟨hs, ht, n, U, ε, ho, he, hm, hf⟩ := h
  let pitch := fun z : TimeGroup G => |z.1.toAdd|
  have cp : Continuous pitch := by unfold pitch; fun_prop
  obtain ⟨d, hd⟩ := ((hs.prod ht).image
    (cp.comp (continuous_phaseLeg (B.phi p) n))).bddAbove
  obtain ⟨N, hN⟩ := exists_nat_gt d
  let V := U ∩ {z | pitch z < N}
  have cV : IsOpen V := ho.inter (isOpen_lt cp continuous_const)
  refine ⟨N, hs, ht, n, V, ε, cV, he, ?_, ?_⟩
  · exact fun _ hxy => ⟨hm hxy, lt_of_le_of_lt (hd ⟨_, hxy, rfl⟩) hN⟩
  intro z hz
  rw [Age.toProfile_apply (f.compact_trunc _), Age.trunc_apply,
    ite_eq_left (mem_Icc.mpr (abs_le.mp (le_of_lt hz.2)))]
  exact le_trans (hf z hz.1) le_sup_left

lemma strict_cover {φ : G} {p : Nat.Primes} {f : Profile G}
    {s t : Set (Phase G p)} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : ContactZone φ f s t a b) :
    ∃ (n : ℤ) (S T : Finset (Strip G)),
      Covers S a ((fun w => w.val * phaseStep p φ ^ n) '' s) ∧
      Covers T b (Subtype.val '' t) ∧
      ∀ x ∈ S, ∀ y ∈ T, Test f y x := by
  obtain ⟨hs, ht, n, V, ε, cV, he, hm, hf⟩ := h
  let l := fun z : TimeGroup G × TimeGroup G => z.1 * z.2⁻¹
  let g := fun w : Phase G p => w.val * phaseStep p φ ^ n
  have c₁ : IsCompact (g '' s) := hs.image (by unfold g; fun_prop)
  have c₂ : IsCompact (Subtype.val '' t) := ht.image continuous_subtype_val
  have hV : (g '' s) ×ˢ (Subtype.val '' t) ⊆ l ⁻¹' V := by
    rintro ⟨_, _⟩ ⟨⟨x,hx,rfl⟩, ⟨y,hy,rfl⟩⟩
    have hxy : (x,y) ∈ s ×ˢ t := ⟨hx,hy⟩
    exact hm hxy
  obtain ⟨_, _, h₁, h₂, i₁, i₂, i⟩ := generalized_tube_lemma c₁ c₂
    (cV.preimage (by unfold l; fun_prop)) hV
  obtain ⟨S, cs, ds⟩ := exists_cover ha c₁ h₁ i₁
  obtain ⟨T, ct, dt⟩ := exists_cover hb c₂ h₂ i₂
  refine ⟨n, S, T, cs, ct, fun _ hx _ hy v hv u hu => ?_⟩
  rw [cs.1 _ hx, ct.1 _ hy]
  have hmem : u * v⁻¹ ∈ V := i (a := (u,v)) ⟨ds _ hx hu, dt _ hy hv⟩
  let score := fun z : TimeGroup G => a + b / Age.u z
  have sc : Continuous score :=
    continuous_const.add (continuous_const.div Age.continuous_u (fun z => (Age.u_pos z).ne'))
  obtain ⟨r, hr, hr'⟩ := exists_between
    (show score (u * v⁻¹) < score (u * v⁻¹) + ε by simpa)
  refine ⟨r, hr, ?_⟩
  filter_upwards [cV.mem_nhds hmem,
    (isOpen_lt continuous_const (sc.add continuous_const)).mem_nhds hr'] with z hz hzr
  exact le_trans (le_of_lt hzr) (hf z hz)

omit [SecondCountableTopology G] in
lemma Covers.paint_le {p : Nat.Primes} {s : Set (Phase G p)} (hs : MeasurableSet s)
    {a} {g} {S} (h : Covers S a ((fun w => w.val * g) '' s)) :
    (Panel.paint (Mask.patch hs a)).right g ≤ S.sup Strip.profile := by
  let f := S.sup Strip.profile
  intro z
  rw [Profile.right_apply]
  by_cases hz : z * g⁻¹ ∈ phaseSet G p
  · let w : Phase G p := ⟨_, hz⟩
    rw [Panel.paint_coe _ w, Mask.coe_patch]
    refine sup_le ?_ (f.nonneg z)
    by_cases hw : w ∈ s
    · obtain ⟨t, ht, htz⟩ := h.2 z ⟨w, hw, by simp [w]⟩
      apply le_trans _ ((show t.profile ≤ f from Finset.le_sup (f := Strip.profile) ht) z)
      rw [t.profile_apply, indicator_of_mem htz, indicator_of_mem hw, h.1 _ ht]
    · rw [indicator_of_notMem hw]
      exact f.nonneg z
  · rw [Panel.paint_off _ hz]
    exact f.nonneg z

lemma strict_paint {φ : G} {p : Nat.Primes} {f : Profile G}
    {s t : Set (Phase G p)} (hs : MeasurableSet s) (ht : MeasurableSet t)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : ContactZone φ f s t a b) :
    ∃ (n : ℤ) (S T : Finset (Strip G)),
      (Panel.paint (Mask.patch hs a)).right (phaseStep p φ ^ n)
        ≤ S.sup Strip.profile ∧
      Panel.paint (Mask.patch ht b) ≤ T.sup Strip.profile ∧
      ∀ x ∈ S, ∀ y ∈ T, Test f y x := by
  obtain ⟨n,S,T,h₁,h₂,h₃⟩ := strict_cover ha hb h
  refine ⟨n,S,T,h₁.paint_le hs,?_,h₃⟩
  have c : Covers T b ((fun w => w.val * 1) '' t) := by simpa
  simpa using c.paint_le ht

end OAI.NumberTheory.Langlands.BlochKato.Spines
