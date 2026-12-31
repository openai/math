module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.KernelVolume
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VacuumFrame
import OAI.Analysis.AsymptoticField.SkewCorrection

open OAI.Analysis.AsymptoticField.SmoothRepresentative
open OAI.Analysis.AsymptoticField.SpatialIntegral
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.PressureLaw
open Analysis.AsymptoticField Set
open scoped FastCol Matrix Matrix.Norms.Elementwise Quick

/-! ## Payload calculus

The closure lemmas parallel the elementary ones for a single
`Source`, now with a *common* compact support across the parameter.
This is stronger than the moving support in `AsymptoticField.MovingDomain.Lading` and
allows fixed-label (e.g. temporal) integration without spoiling
support.
-/

variable [Scale]

section
variable {P : Type} {U : Set P} {Ω K : Set AsymptoticVector3}
variable {E F G : Type}
variable {f g : P × AsymptoticVector3 → E}
  {h : P × AsymptoticVector3 → F} {k : P × AsymptoticVector3 → G}

section
variable [Zero E] [Zero F] [Zero G]

theorem Packed.map (hf : Packed U Ω f) (e : ∀ p ∈ U ×ˢ Ω, f p = 0 → h p = 0) :
    Packed U Ω h := by
  obtain ⟨K, hk, sub, hp⟩ := hf
  exact ⟨K, hk, sub, fun t ht x hx ne => hp t ht x hx (mt (e _ ⟨ht, hx⟩) ne)⟩

theorem Packed.map₂ (hf : Packed U Ω f) (hh : Packed U Ω h)
    (e : ∀ p ∈ U ×ˢ Ω, f p = 0 → h p = 0 → k p = 0) : Packed U Ω k := by
  obtain ⟨K, hk, sub, hp⟩ := hf
  obtain ⟨L, hl, sub', hq⟩ := hh
  exact ⟨_, hk.union hl, union_subset sub sub', fun t ht =>
    Inside.of_zero fun x hx n => e _ ⟨ht, hx⟩
      ((hp t ht).zero_at hx (mt Or.inl n)) ((hq t ht).zero_at hx (mt Or.inr n))⟩
end

variable {P₀ : ℕ → Type} [Model P P₀] [NormedAddCommGroup P] [NormedSpace 𝓡 P]
variable {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
variable {F₀ : ℕ → Type} [Model F F₀] [NormedAddCommGroup F] [NormedSpace 𝓡 F]

namespace Payload

/-- Each slice separately, forgetting the uniformity. -/
theorem source (hf : Payload U Ω f) {t : P} (ht : t ∈ U) :
    Source Ω (fun x => f (t, x)) where
  reg := hf.reg.comp ((RegularOn.const t).prod RegularOn.id) (fun _ hx => ⟨ht, hx⟩)
  tucked := by
    obtain ⟨K, hk, sub, hp⟩ := hf.packed
    exact ⟨K, hk, sub, hp t ht⟩

theorem map (hf : Payload U Ω f) (hh : RegularOn h (U ×ˢ Ω))
    (e : ∀ p ∈ U ×ˢ Ω, f p = 0 → h p = 0) : Payload U Ω h :=
  ⟨hh, hf.packed.map e⟩

theorem zero : Payload U Ω (fun _ => (0 : E)) :=
  ⟨.const 0, ∅, kSet_empty, empty_subset _, fun _ _ => Inside.zero⟩

theorem congr (hf : Payload U Ω f) (e : EqOn g f (U ×ˢ Ω)) : Payload U Ω g :=
  hf.map (hf.reg.congr e) fun _ hp => (e hp).trans

theorem deriv (hf : Payload U Ω f) (hu : IsOpen U) (ho : IsOpen Ω) (v : P × AsymptoticVector3) :
    Payload U Ω (dirDerivWithin univ v f) := by
  refine ⟨hf.reg.cds_univ (hu.prod ho) [v], ?_⟩
  obtain ⟨K, hk, sub, hp⟩ := hf.packed
  have h : Inside (U ×ˢ Ω) (Prod.snd ⁻¹' K) f :=
    fun _ hz => hp _ hz.1 _ hz.2
  exact ⟨K, hk, sub, fun _ ht _ hx =>
    h.cd (hu.prod ho) (hk.isClosed.preimage continuous_snd) v _ ⟨ht, hx⟩⟩

theorem derivs (hf : Payload U Ω f) (hu : IsOpen U)
    (ho : IsOpen Ω) (vs : List (P × AsymptoticVector3)) :
    Payload U Ω (cds univ vs f) := by
  induction vs with
  | nil => exact hf
  | cons v _ ih => exact ih.deriv hu ho v

variable {u v : P × AsymptoticVector3 → AsymptoticVector3}

theorem dot_right (hu : Payload U Ω u) (hv : RegularOn v (U ×ˢ Ω)) :
    Payload U Ω (fun p => u p ⬝ᵥ v p) :=
  hu.map (hu.reg.dot hv) (fun _ _ h => by simp [h])

theorem dot_left (hv : Payload U Ω v) (hu : RegularOn u (U ×ˢ Ω)) :
    Payload U Ω (fun p => u p ⬝ᵥ v p) :=
  hv.map (hu.dot hv.reg) (fun _ _ h => by simp [h])

section
variable [ModelVectorSpace E E₀]

theorem neg (hf : Payload U Ω f) : Payload U Ω (fun p => -f p) :=
  hf.map hf.reg.neg (fun _ _ h => by simp [h])

theorem add (hf : Payload U Ω f) (hg : Payload U Ω g) :
    Payload U Ω (fun p => f p + g p) :=
  ⟨hf.reg.add hg.reg, hf.packed.map₂ hg.packed (fun _ _ a b => by simp [a, b])⟩

theorem sub (hf : Payload U Ω f) (hg : Payload U Ω g) :
    Payload U Ω (fun p => f p - g p) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

variable {s : P × AsymptoticVector3 → 𝓡}

theorem smul_left (hf : Payload U Ω f) (hs : RegularOn s (U ×ˢ Ω)) :
    Payload U Ω (fun p => s p • f p) :=
  hf.map (hs.smul hf.reg) (fun _ _ h => by simp [h])

theorem smul_right (hs : Payload U Ω s) (hf : RegularOn f (U ×ˢ Ω)) :
    Payload U Ω (fun p => s p • f p) :=
  hs.map (hs.reg.smul hf) (fun _ _ h => by simp [h])
end

/-! ### Zero extension and label integral -/

/-- The zero extension in label space has global uniform support. -/
theorem extend [ModelVectorSpace P P₀] [ModelVectorSpace E E₀]
    (hf : Payload U Ω f) (hu : OpenRep U) (ho : OpenRep Ω) :
    let z (p : P × AsymptoticVector3) := Ω.indicator (fun x => f (p.1, x)) p.2
    RegularOn z (U ×ˢ univ) ∧ UniformSupportOn z U := by
  intro z
  obtain ⟨K, hk, sub, hp⟩ := hf.packed
  have quiet t (ht : t ∈ U) x (hx : x ∉ K) : z (t, x) = 0 := by
    by_cases h : x ∈ Ω
    · exact (indicator_of_mem h _).trans ((hp t ht).zero_at h hx)
    · exact indicator_of_notMem h _
  constructor
  · have left : RegularOn z (U ×ˢ Ω) :=
      hf.reg.congr fun _ h => indicator_of_mem h.2 _
    have right : RegularOn z (U ×ˢ Kᶜ) :=
      (RegularOn.const 0).congr fun _ h => quiet _ h.1 _ h.2
    refine (left.union right (hu.prod ho) (hu.prod hk.cSet.openRep_compl)).mono ?_
    rintro ⟨t, x⟩ ht
    by_cases hx : x ∈ K
    · exact Or.inl ⟨ht.1, sub hx⟩
    · exact Or.inr ⟨ht.1, hx⟩
  · obtain ⟨R, hR⟩ := hk.isBounded.exists_norm_le
    exact ⟨R, fun _ ht _ hx => quiet _ ht _ (fun h => hx.not_ge (hR _ h))⟩

variable [ModelVectorSpace E E₀]

variable [ModelVectorSpace P P₀] [FiniteDimensional 𝓡 P]

theorem reg_labelIntegral (hf : Payload U Ω f) (hu : OpenRep U) (ho : OpenRep Ω) :
    RegularOn (fun t => labelIntegral Ω (fun x => f (t, x))) U := by
  obtain ⟨h, hs⟩ := hf.extend hu ho
  exact RegOn.spaceIntegral_open h hs hu.isOpen

theorem cds_labelIntegral (hf : Payload U Ω f) (hu : OpenRep U) (ho : OpenRep Ω)
    {t : P} (ht : t ∈ U) (vs : List P) :
    cds univ vs (fun u => labelIntegral Ω (fun x => f (u, x))) t =
      labelIntegral Ω (fun x => cds univ vs (fun u => f (u, x)) t) := by
  obtain ⟨h, hs⟩ := hf.extend hu ho
  refine (RegOn.cds_spaceIntegral_open h hs hu.isOpen ht vs).trans
    (congrArg spaceIntegral (funext fun x => ?_))
  by_cases hx : x ∈ Ω
  · simp only [indicator_of_mem hx]
  · simp only [indicator_of_notMem hx]
    exact cds_zero vs

end Payload

/-- Fubini. -/
theorem Payload.labelIntegral_intervalIntegral [ModelVectorSpace E E₀] {U : Set 𝓡} {f : FieldOn E}
    (hf : Payload U Ω f) (hu : OpenRep U) (ho : OpenRep Ω)
    {a b : 𝓡} (ab : uIcc a b ⊆ U) :
    labelIntegral Ω (fun x => intervalIntegral a b (fun t => f (t, x))) =
      intervalIntegral a b (fun t => labelIntegral Ω (slice f t)) := by
  obtain ⟨h, R, hs⟩ := hf.extend hu ho
  let g x t := Ω.indicator (slice f t) x
  trans spaceIntegral (fun x => intervalIntegral a b (g x))
  · refine congrArg spaceIntegral (funext fun x => ?_)
    by_cases hx : x ∈ Ω
    · exact (indicator_of_mem hx _).trans
        (intervalIntegral_congr (fun t _ => (indicator_of_mem hx (slice f t)).symm))
    · simp [g, hx]
  · exact spaceIntegral_intervalIntegral
      (h.ni.comp (NearlyInternalOn.id.snd.prod NearlyInternalOn.id.fst)
      (fun _ hp => ⟨ab hp.2, hp.1⟩)) ⟨R, fun _ ht => hs _ (ab ht)⟩

theorem labelIntegral_smul [ModelVectorSpace E E₀] {f : AsymptoticVector3 → E} (ho : OpenRep Ω)
    (hf : Source Ω f) (c : 𝓡) :
    labelIntegral Ω (fun x => c • f x) = c • labelIntegral Ω f := by
  rw [labelIntegral, labelIntegral, indicator_const_smul, spaceIntegral_smul (hf.space ho)]

end

/-!
## Volume integration across families and time

Density is constant along trajectories, so the shot volume integral
operation does not depend on time.

-/

section
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
variable {b : Board} {g : Vie} {f : FieldOn E}
variable {s : Shot} {Ω K : Set AsymptoticVector3} {t t' : 𝓡} {x : AsymptoticVector3}

/-- Operation on parameter-dependent sources, returning a time trace. -/
def Vie.volume (g : Vie) (Ω : Set AsymptoticVector3) (f : FieldOn E) (t : 𝓡) : E :=
  (g.shot t).vol Ω (slice f t)

namespace Vie.OK

variable (hg : g.OK b)
include hg

theorem reg_density : RegularOn g.density b.dom :=
  hg.regF.det

variable (hb : b.OK)
include hb

theorem density_eq (ht : t ∈ b.U) (ht' : t' ∈ b.U) (hx : x ∈ b.Ω) :
    g.density (t, x) = g.density (t', x) := by
  have eq := interval_eq_sub (f := fun _ => (0 : 𝓡)) hb hg.reg_density ht' ht hx
    (fun s hs => (hg.face (x := (s, x)) hb ⟨hb.interval.uIcc_subset ht' ht hs, hx⟩).density.eqn)
  exact sub_eq_zero.mp (by simpa [interval] using eq.symm)

/-- Volume integral between frames. -/
theorem vol_eq (ht : t ∈ b.U) (ht' : t' ∈ b.U) (u : AsymptoticVector3 → E) :
    (g.shot t).vol b.Ω u = (g.shot t').vol b.Ω u := by
  unfold Shot.vol
  refine congrArg spaceIntegral (indicator_congr fun x hx => ?_)
  exact congrArg (· • u x) (hg.density_eq hb ht ht' hx)

variable [ModelVectorSpace E E₀]

theorem vol_interval {a e : 𝓡} (ht : t ∈ b.U) (ha : a ∈ b.U) (he : e ∈ b.U)
    (hf : b.Payload f) :
    (g.shot t).vol b.Ω (interval a e f) = intervalIntegral a e (g.volume b.Ω f) := by
  have m := hb.interval.uIcc_subset ha he
  have hi := (hf.smul_left hg.reg_density).labelIntegral_intervalIntegral hb.openU hb.openΩ m
  refine (labelIntegral_congr (f := fun x => (g.shot t).density x • interval a e f x)
    (g := fun x => intervalIntegral a e (fun r => g.density (r, x) • f (r, x))) ?_).trans hi
  intro x hx
  refine (intervalIntegral_smul ((reg_column hf.reg hx).ni.mono m) (g.density (t, x))).symm.trans ?_
  exact intervalIntegral_congr (fun r hr => congrArg (· • f (r, x)) (hg.density_eq hb ht (m hr) hx))

theorem reg_volume (hf : b.Payload f) : RegularOn (g.volume b.Ω f) b.U :=
  (hf.smul_left hg.reg_density).reg_labelIntegral hb.openU hb.openΩ

open Filter Topology

/-- Take derivatives under this time-independent integral,
thus avoiding derivatives on the Jacobian. -/
theorem cds_volume (hf : b.Payload f) (ht : t ∈ b.U) (vs : List 𝓡) :
    cds univ vs (g.volume b.Ω f) t =
      g.volume b.Ω (cds univ (vs.map fun s => (s, 0)) f) t := by
  refine ((hf.smul_left hg.reg_density).cds_labelIntegral hb.openU hb.openΩ ht vs).trans ?_
  refine labelIntegral_congr (g := fun x =>
    g.density (t, x) • cds univ (vs.map fun s => (s, 0)) f (t, x)) ?_
  intro x hx
  have germ : (fun s => g.density (s, x) • f (s, x)) =ᶠ[𝓝 t]
      (fun s => g.density (t, x) • f (s, x)) :=
    mem_of_superset (hb.openU.isOpen.mem_nhds ht) fun s hs =>
      congrArg (· • f (s, x)) (hg.density_eq hb hs ht hx)
  have col := (reg_column hf.reg hx).regAt (hb.openU.isOpen.mem_nhds ht)
  have here : RegularAt f (t, x) := hf.reg.regAt (hb.isOpen.mem_nhds ⟨ht, hx⟩)
  beta_reduce
  rw [cds_congr_nhds germ, col.cdr.cds_const_smul, here.cds_left]

theorem dirDerivWithin_volume (hf : b.Payload f) (ht : t ∈ b.U) :
    dirDerivWithin univ 1 (g.volume b.Ω f) t = g.volume b.Ω (dot f) t :=
  hg.cds_volume hb hf ht [1]

end Vie.OK

variable [ModelVectorSpace E E₀]

/-- Price in terms of image radius (no Jacobian cost). -/
theorem Shot.OK.norm_vol (hs : s.OK Ω) (ho : OpenRep Ω)
    {u : AsymptoticVector3 → E} (hu : Source Ω u) {P A : ℝ} (hP : 0 ≤ P) (hA : 0 ≤ A)
    (hy : ∀ x ∈ Ω, ‖s.Y x‖ ≤ P) (h : ∀ x ∈ Ω, ‖u x‖ ≤ A) :
    ‖s.vol Ω u‖ ≤ P ^ 3 * A := by
  have zero (x) (hx : x ∉ s.Y '' Ω) : s.push Ω u x = 0 := indicator_of_notMem hx _
  rw [← hs.spaceIntegral_push ho hu]
  apply norm_spaceIntegral_le (hs.space_push ho hu).ni hP
  · intro x hx
    apply zero
    rintro ⟨y, hy', rfl⟩
    exact hx.not_ge (hy y hy')
  · intro x
    by_cases hx : x ∈ s.Y '' Ω
    · obtain ⟨y, hy', rfl⟩ := hx
      simpa [Shot.push, (hs.toIsChange ho).chartPush_apply hy'] using h y hy'
    · simpa [zero x hx] using hA

/-- Same price for all temporal derivatives. -/
theorem Vie.OK.tab_volume (hg : g.OK b) (hb : b.OK) {d : Drum} {P A : ℝ} (hP : 0 ≤ P)
    (hy : ∀ p ∈ b.slab d.span, ‖g.Y p‖ ≤ P)
    (hp : b.Packed f) (hf : Tab (d.box b) f A) :
    Tab (d.clock b.U) (g.volume b.Ω f) (P ^ 3 * A) := by
  have h : b.Payload f := ⟨hf.reg, hp⟩
  have hr := hg.reg_volume hb h
  refine Tab.of_cjet rfl hr (mul_nonneg (pow_nonneg hP _) hf.nonneg)
    (fun t ht ht' => ⟨hr.regAt (hb.openU.isOpen.mem_nhds ht), ?_⟩)
  intro vs hvs
  rw [hg.cds_volume hb h ht]
  exact (hg.shot ht).norm_vol hb.openΩ
    ((h.derivs hb.openU.isOpen hb.openΩ.isOpen _).source ht) hP hf.nonneg
    (fun _ hx => hy _ ⟨ht', hx⟩)
    (fun x hx => (hf.cjet (x := (t, x)) ⟨ht, hx⟩ ht').bound _ (fun w hw => by
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
      exact Or.inr ⟨hvs v hv, rfl⟩))

/-! ### Stored families -/

open Index
variable {ι : Type} [Index ι]

namespace Shot.OK

variable {u : ι → AsymptoticVector3 → E}

theorem varies_vol (hs : s.OK Ω) (ho : OpenRep Ω)
    (hk : KSet K) (sub : K ⊆ Ω)
    (hu : Store Ω u) (hi : ∀ i, Inside Ω K (u i)) :
    Varies (fun i => s.vol Ω (u i)) := by
  have h : Payload (tube ι) Ω (fun p => u (tick p.1) p.2) :=
    ⟨hu.joint, K, hk, sub, fun t _ => hi (tick t)⟩
  exact varies_of_tube ((h.smul_left ((hs.regDensity ho).comp RegularOn.id.snd
    (fun _ hp => hp.2))).reg_labelIntegral openRep_tube ho)

/-- Fubini with the internally finite sum. -/
theorem vol_total (hs : s.OK Ω) (ho : OpenRep Ω)
    (hk : KSet K) (sub : K ⊆ Ω)
    (hu : Store Ω u) (hi : ∀ i, Inside Ω K (u i)) :
    s.vol Ω (fun x => total (fun i => u i x)) = total (fun i => s.vol Ω (u i)) :=
  (total_commute ho.isOpen hu hi (s.vol Ω)
    (fun _ => hs.varies_vol ho hk sub)
    (fun _ _ hf hg sf sg => hs.vol_add ho ⟨hf, K, hk, sub, sf⟩ ⟨hg, K, hk, sub, sg⟩)
    (fun _ _ => s.vol_congr)).symm

end Shot.OK

/-- Tube extension reduces family regularity to ordinary `Payload` regularity. -/
theorem Vie.OK.store_volume (hg : g.OK b) (hb : b.OK)
    (hk : KSet K) (sub : K ⊆ b.Ω) {f : ι → FieldOn E}
    (hf : Store b.dom f) (hi : ∀ i, b.Holds K (f i)) :
    Store b.U (fun i => g.volume b.Ω (f i)) := by
  have h : Payload (tube ι ×ˢ b.U) b.Ω (fun p => f (tick p.1.1) (p.1.2, p.2)) :=
    ⟨hf.joint.comp (RegularOn.id.fst.fst.prod (RegularOn.id.fst.snd.prod RegularOn.id.snd))
      (fun _ hp => ⟨hp.1.1, hp.1.2, hp.2⟩),
      K, hk, sub, fun t ht => hi (tick t.1) _ ht.2⟩
  exact (h.smul_left (hg.reg_density.comp (RegularOn.id.fst.snd.prod RegularOn.id.snd)
    (fun _ hp => ⟨hp.1.2, hp.2⟩))).reg_labelIntegral
      (openRep_tube.prod hb.openU) hb.openΩ

end

/-!
## Calculus of full divergence

In particular the product rule, and gradient as full divergence of
an isotropic tensor.
Also pricing these operators under a local hypothesis
`Drum.Covers` (fixed label directions are available at the given
cost where the operand isn't zero).
-/
open Filter Topology Matrix

namespace Shot

variable {s : Shot} {Ω : Set AsymptoticVector3} {x : AsymptoticVector3}
variable {S T : AsymptoticVector3 → AsymptoticMatrix3} {f : AsymptoticVector3 → 𝓡}

theorem div_congr (s : Shot) (h : S =ᶠ[𝓝 x] T) :
    s.div S x = s.div T x := by
  unfold Shot.div
  congr 1
  refine Finset.sum_congr rfl (fun i _ => MovingDomain.dirDerivWithin_congr ?_ _)
  filter_upwards [h] with y hy
  simp only [hy]

namespace OK

variable (hs : s.OK Ω) (ho : OpenRep Ω) (hx : x ∈ Ω)
include hs ho hx

theorem div_const (A : AsymptoticMatrix3) :
    s.div (fun _ => A) x = 0 :=
  (hs.sdivAt ho hx (.const A)).symm.trans (MovingDomain.sdivAt_const A)

theorem div_add (hS : RegularAt S x) (hT : RegularAt T x) :
    s.div (fun y => S y + T y) x = s.div S x + s.div T x := by
  rw [← hs.sdivAt ho hx (hS.add hT), ← hs.sdivAt ho hx hS, ← hs.sdivAt ho hx hT,
    MovingDomain.sdivAt_add hS hT]

theorem div_sub (hS : RegularAt S x) (hT : RegularAt T x) :
    s.div (fun y => S y - T y) x = s.div S x - s.div T x := by
  rw [← hs.sdivAt ho hx (hS.sub hT), ← hs.sdivAt ho hx hS, ← hs.sdivAt ho hx hT,
    MovingDomain.sdivAt_sub hS hT]

/-- Product rule, via physical derivatives of individual entries. -/
theorem div_smul (hf : RegularAt f x) (hS : RegularAt S x) :
    s.div (fun y => f y • S y) x = f x • s.div S x + S x *ᵥ s.grad f x := by
  rw [← hs.sdivAt ho hx (hf.smul hS), ← hs.sdivAt ho hx hS, ← hs.gradAt hx]
  exact MovingDomain.sdivAt_smul hf hS

theorem div_isotropic (hf : RegularAt f x) :
    s.div (fun y => f y • 1) x = s.grad f x := by
  rw [hs.div_smul ho hx hf (.const 1), hs.div_const ho hx, smul_zero, zero_add, one_mulVec]

end OK
end Shot

namespace Vie.OK

variable {b : Board} {g : Vie} (hg : g.OK b) (hb : b.OK)
variable {S : FieldOn AsymptoticMatrix3} {p : Event} {f : FieldOn 𝓡}
include hg hb

/-- Coordinate formula with pure label derivatives; convenient for pricing. -/
theorem div_eq_sum (hp : p ∈ b.dom) (hS : RegularAt S p) :
    g.div S p = ∑ j, dirDerivWithin univ (0, asymptoticUnitVec j) S p *ᵥ (g.F p)⁻¹ j := by
  funext i
  rw [← hg.sdivY hb hp hS]
  change MovingDomain.sdivAt (MovingDomain.freeze g.Y p.1) (MovingDomain.freeze S p.1) p.2 i = _
  rw [MovingDomain.sdivAt_apply hS.freeze, Finset.sum_apply]
  simp only [MovingDomain.pdAt, MovingDomain.gradAt, mulVec, dotProduct, transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl fun k _ => ?_)
  rw [cgrad, hS.freeze.cdr.dirDerivWithin_entry i k,
    MovingDomain.dirDerivWithin_freeze hS, ← hg.frameY hp, mul_comm]
  rfl

theorem div_smul (hp : p ∈ b.dom) (hf : RegularAt f p) (hS : RegularAt S p) :
    g.div (fun q => f q • S q) p = f p • g.div S p + S p *ᵥ g.grad f p :=
  (hg.shot hp.1).div_smul hb.openΩ hp.2 hf.freeze hS.freeze

theorem div_isotropic (hp : p ∈ b.dom) (hf : RegularAt f p) :
    g.div (fun q => f q • 1) p = g.grad f p :=
  (hg.shot hp.1).div_isotropic hb.openΩ hp.2 hf.freeze

omit hb in
theorem reg_inverse : RegularOn (fun p => (g.F p)⁻¹) b.dom :=
  hg.regF.matInv fun _ hp => (hg.spot _ hp).det.ne'

theorem div : Duct b g.div := by
  refine Canal.of_local hb.isOpen continuous_snd
    (fun e => Shot.div_congr _ (MovingDomain.eventually_freeze e))
    (fun hp hf h => (hg.shot hp.1).div_add hb.openΩ hp.2 hf.freeze h.freeze) ?_ ?_
  · intro f p hp hf c
    refine (hg.sdivY hb hp ((RegularAt.const c).smul hf)).symm.trans ?_
    rw [← hg.sdivY hb hp hf]
    exact MovingDomain.sdivAt_const_smul (MovingDomain.freeze f p.1) c
  intro ι _ f hf
  refine (Store.sum ?_).congr fun i _ hp =>
    hg.div_eq_sum hb hp ((hf.slice i).regAt (hb.isOpen.mem_nhds hp))
  exact fun j _ => (hf.cd hb.isOpen (0, asymptoticUnitVec j)).joint.mulVec
    (Store.const (hg.reg_inverse.rowApply j)).joint

end Vie.OK

/-! ### Price -/

variable {g : Vie} {b : Board} {d : Drum}
variable {P R A : ℝ}

theorem Vie.Rate.invF {z : Box Event} (h : g.Rate z P) :
    Tab z (fun p => (g.F p)⁻¹) (P ^ 3) := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, pow_succ' P 2]
  exact h.inverse.smul h.F.adjugate

/-- Thin ball where needed (off locally zero points). -/
def Drum.Covers {E : Type} [Zero E] (d : Drum) (b : Board) (f : FieldOn E) (R : ℝ) : Prop :=
  ∀ p ∈ b.dom, p.1 ∈ d.span → ball R ⊆ d.thin p.2 ∨ f =ᶠ[𝓝 p] 0

variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
variable [ModelVectorSpace E E₀]

theorem Tab.axis {f : FieldOn E} (hf : Tab (d.box b) f A)
    (hb : b.OK) (hr : 0 < R) (hc : d.Covers b f R) (i : Fin 3) :
    Tab (d.box b) (dirDerivWithin univ (0, asymptoticUnitVec i) f) (R * A) := by
  have h := mul_nonneg hr.le hf.nonneg
  refine ⟨hf.reg.cds_univ hb.isOpen [(0, asymptoticUnitVec i)], h, fun p hp ht => ?_⟩
  rcases hc _ hp ht with hs | hz
  · obtain ⟨c : 𝓡, hc⟩ := exists_norm_col_eq (inv_pos.mpr hr)
    refine (hf.pass _ hp ht).charge hr le_rfl
      ⟨c, hc, Or.inl (Or.inl ⟨smul_zero _, hs ?_⟩)⟩
    show ‖c • asymptoticUnitVec i‖ ≤ _
    rw [norm_smul, hc, norm_asymptoticUnitVec, mul_one]
  exact (MixedJet.zero.mono h).congr <| hz.eventually_nhds.mono fun _ e =>
    (MovingDomain.dirDerivWithin_congr e _).trans (dirDerivWithin_const _ _)

namespace Vie.OK

variable (hg : g.OK b) (hb : b.OK)
include hg hb

variable (hi : Tab (d.box b) (fun p => (g.F p)⁻¹) P)
include hi

theorem tab_div {S : FieldOn AsymptoticMatrix3} (hS : Tab (d.box b) S A)
    (hr : 0 < R) (hc : d.Covers b S R) :
    Tab (d.box b) (g.div S) (R * A * P) := by
  have h := mul_nonneg (mul_nonneg hr.le hS.nonneg) hi.nonneg
  exact (Tab.sum h (s := Finset.univ)
    (fun i _ => (hS.axis hb hr hc i).mulVec (hi.rowApply i))).congr hb.isOpen
    fun _ hp => hg.div_eq_sum hb hp (hS.reg.regAt (hb.isOpen.mem_nhds hp))

theorem tab_grad {f : FieldOn 𝓡} (hf : Tab (d.box b) f A)
    (hr : 0 < R) (hc : d.Covers b f R) :
    Tab (d.box b) (g.grad f) (R * A * P) := by
  have h : Tab (d.box b) (fun p => f p • (1 : AsymptoticMatrix3)) A := by
    simpa using hf.smul (Tab.const (1 : AsymptoticMatrix3))
  refine (hg.tab_div hb hi h hr ?_).congr hb.isOpen fun _ hp =>
    (hg.div_isotropic hb hp (hf.reg.regAt (hb.isOpen.mem_nhds hp))).symm
  exact fun _ hp ht => (hc _ hp ht).imp_right fun e => e.mono fun _ hx =>
    (congrArg (· • (1 : AsymptoticMatrix3)) hx).trans (zero_smul ..)

end Vie.OK
end PressureFeedback.PressureLaw

end

end OAI.MathematicalPhysics.NavierStokes
