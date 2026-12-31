module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondKernelTape
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Germ
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Valid
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras

/-!
# Finite sensor transpose

A distribution killing tests of vanishing moments against finitely many smooth
densities is itself a combination of those densities. Elementary linear
algebra, tracking uniform families depending on parameters.

* `Sample`: like a parametric distribution family with smooth
  dependence (but we don't need continuity). This allows applying
  differential operators very cheaply.
* `Sensors`: finite set of smooth densities.
* `mixer`: if the family kills all tests against which every sensor
  is quiet, then it's itself represented by a smooth density, with
  bounds uniform in the family.
* `assemble`: we can glue those smooth representations from bounded
  patches (so in fact only local finiteness of sensors is needed).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Console

set_option autoImplicit false

public section
noncomputable section

open Set Filter Topology ER Veil Kernel Gauge Weak MeasureTheory
open scoped ContDiff Accelerate FastAdditive

/-! ## Pairing -/

/-- Pairing of density `f` with test tensor `φ`. -/
@[expose] def meter (f φ : TenF) := ∫ x, f x ⬝ᵥ φ x

section Meter
variable {B : Set Pt} {f g φ : TenF}

lemma dot_reg {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    {f g : E → ι → ℝ} {x k} (hf : CAt k f x) (hg : CAt k g x) :
    CAt k (fun y => f y ⬝ᵥ g y) x :=
  ContDiffAt.sum fun i _ => (contDiffAt_pi.mp hf i).mul (contDiffAt_pi.mp hg i)

lemma dot_test (hf : COn ⊤ f B) (hφ : Test B φ) :
    Test B (fun x => f x ⬝ᵥ φ x) :=
  hφ.of_vanish (fun x hx => dot_reg (hf x hx) hφ.smooth.contDiffAt)
    (fun x e => by rw [e, dotProduct_zero])

lemma meter_linear (hf : COn ⊤ f B) : TestLinear B (meter f) := by
  constructor
  · intro φ ψ hφ hψ
    simp only [meter, Pi.add_apply, dotProduct_add]
    exact integral_add (dot_test hf hφ).integrable (dot_test hf hψ).integrable
  · intro φ _ r
    simp [meter, dotProduct_smul, integral_const_mul]

lemma meter_add (hf : COn ⊤ f B) (hg : COn ⊤ g B) (hφ : Test B φ) :
    meter (f + g) φ = meter f φ + meter g φ := by
  simp only [meter, Pi.add_apply, add_dotProduct]
  exact integral_add (dot_test hf hφ).integrable (dot_test hg hφ).integrable

lemma meter_smul (r : ℝ) : meter (r • f) φ = r * meter f φ := by
  simp [meter, smul_dotProduct, integral_const_mul]

lemma meter_congr (h : EqOn f g B) (hφ : Test B φ) : meter f φ = meter g φ := by
  refine integral_congr_ae (.of_forall fun x => ?_)
  by_cases e : φ x = 0
  · simp [e]
  dsimp only
  rw [h (hφ.mem e)]

lemma meter_unique (hb : IsOpen B) (hf : COn ⊤ f B) (hg : COn ⊤ g B)
    (eq : ∀ φ, Test B φ → meter f φ = meter g φ) :
    EqOn f g B := by
  intro x hx
  funext i
  have hu {v : TenF} (h : COn ⊤ v B) : WAt (fun y => v y i) x :=
    ⟨_, hb.mem_nhds hx, valid_fixed (fun y hy => contDiffAt_pi.mp (h y hy) i)⟩
  refine WEq.fixed (f := fun y => f y i) (g := fun y => g y i)
    ⟨hu hf, hu hg, _, hb.mem_nhds hx, fun {φ} hφ => ?_⟩
  simpa [pair_fixed, probe, meter, dotProduct_smul] using
    eq _ (hφ.smul_right (φ := fun _ => Pi.single i 1) (fun _ _ => contDiffAt_const))

end Meter

/-! ## Families on test tensors -/

variable {B S : Set Pt} {V : Set Port} {A : Type} {T : A → Port → TenF → ℝ}

/-- A family of linear actions smooth with uniform bounds in port. -/
structure Sample (V : Set Port) (B : Set Pt) (T : A → Port → TenF → ℝ) : Prop where
  linear (a q) : q ∈ V → TestLinear B (T a q)
  sym {φ : TenF} : Test B φ → ∀ (a : ℋ A) q, q ∈ V → ∀ p : ℋ Port, Cv p q →
    ordinary.Sym ⊤ (fun z => T a z φ) p 1 1

namespace Sample

/-- Parametric distributions are samples. -/
lemma of_param (h : ParamAction V B T) (hv : IsOpen V) : Sample V B T := by
  refine ⟨fun a _ hq => (h.action a hq).toTestLinear, fun {φ} ht a q hq p hp => ?_⟩
  have hf := h.uniform ht
  refine Sym.of_one_cost (.of_ev ?_) fun w _ _ => ?_
  · exact (hp.eventually (hv.mem_nhds hq)).mono fun _ h => hf.smooth _ _ h
  obtain ⟨K, hK, hq, hs⟩ := exists_compact_subset hv hq
  obtain ⟨C, hb⟩ := hf.bd hK hs w
  apply Dom.of_const (C := C)
  evt [hp.ev (mem_interior_iff_mem_nhds.mp hq)] with h
  simpa using hb a p h

lemma zero : Sample V B (fun (_ : A) _ _ => 0) :=
  ⟨fun _ _ _ => ⟨fun _ _ => (zero_add 0).symm, fun _ r => (smul_zero r).symm⟩,
    fun _ _ _ _ _ _ => Sym.zero⟩

lemma sub {L} (h : Sample V B T) (h' : Sample V B L) :
    Sample V B (fun a q φ => T a q φ - L a q φ) := by
  refine ⟨?_, fun ht a q hq p hp => (h.sym ht a q hq p hp).sub (h'.sym ht a q hq p hp)⟩
  intro a q hq
  have t := h.linear a q hq
  have l := h'.linear a q hq
  exact ⟨fun hf hg => by rw [t.add hf hg, l.add hf hg, add_sub_add_comm],
    fun hf r => by rw [t.smul hf, l.smul hf, smul_sub]⟩

lemma pre {D} (h : Sample V B T) {P : TenF → TenF}
    (t : ∀ {f}, Test D f → Test B (P f))
    (add : ∀ {f g}, Test D f → Test D g → P (f+g) = P f + P g)
    (smul : ∀ {f}, Test D f → ∀ r : ℝ, P (r • f) = r • P f) :
    Sample V D (fun a q f => T a q (P f)) := by
  refine ⟨?_, fun hf => h.sym (t hf)⟩
  intro a q hq
  have m := h.linear a q hq
  exact ⟨fun hf hg => by rw [add hf hg, m.add (t hf) (t hg)],
    fun hf r => by rw [smul hf, m.smul (t hf)]⟩

lemma restrict {D} (h : Sample V B T) (hd : D ⊆ B) : Sample V D T :=
  h.pre (P := id) (fun hf => hf.mono hd) (fun _ _ => rfl) (fun _ _ => rfl)

end Sample

/-- A smooth representation (uniform bounds as both arguments vary
on compacta), with vanishing on the specified set `S`. -/
structure Response (B S : Set Pt) (V : Set Port) (T : A → Port → TenF → ℝ)
    (u : A → Port → TenF) : Prop where
  sym (a : ℋ A) (z) : z ∈ V ×ˢ B → ∀ y : ℋ (Port × Pt), Cv y z →
    ordinary.Sym ⊤ (Function.uncurry (u a)) y 1 1
  van (a q) : q ∈ V → ∀ x ∈ B ∩ S, u a q x = 0
  output (a q) : q ∈ V → ∀ φ, Test B φ → T a q φ = meter (u a q) φ

variable {u : A → Port → TenF}

theorem Response.uniform (h : Response B S V T u) :
    UniformOn (V ×ˢ B) (fun a => Function.uncurry (u a)) :=
  uniform_cv h.sym

theorem Response.smooth (h : Response B S V T u) (a) {q} (hq : q ∈ V) :
    COn ⊤ (u a q) B := fun x hx =>
  (h.uniform.smooth a (q, x) ⟨hq, hx⟩).comp _ (contDiffAt_const.prodMk contDiffAt_id)

/-! ## Sensor synthesis -/

variable {l : Set TenF}

/-- The sensors in `l` all read zero on `φ`. -/
@[expose] def Quiet (l : Set TenF) (φ : TenF) := ∀ f ∈ l, meter f φ = 0

/-- Finitely many smooth sensors on `B`, each vanishing on a set `S`. -/
structure Sensors (B S : Set Pt) (l : Set TenF) : Prop where
  finite : l.Finite
  smooth (f) : f ∈ l → COn ⊤ f B
  van (f) : f ∈ l → ∀ x ∈ B ∩ S, f x = 0

theorem Sensors.sub {l' : Set TenF} (h : Sensors B S l) (hl : l' ⊆ l) :
    Sensors B S l' :=
  ⟨h.finite.subset hl, fun f hf => h.smooth f (hl hf), fun f hf => h.van f (hl hf)⟩

/-- Pick a tensor θ to clear the sensor f by subtracting
`meter f φ • θ`, without disturbing already-quiet sensors. -/
private lemma clear_sensor (hl : Sensors B S l) {f} (hf : COn ⊤ f B) :
    ∃ θ, Test B θ ∧ ∀ φ, Test B φ → Quiet l φ →
      Quiet (insert f l) (φ - meter f φ • θ) := by
  by_cases h : ∀ φ, Test B φ → Quiet l φ → meter f φ = 0
  · exact ⟨_, Test.zero, fun φ hφ hz =>
      by simpa [Quiet] using And.intro (h φ hφ hz) hz⟩
  push Not at h
  obtain ⟨ψ, hψ, zψ, nψ⟩ := h
  have hθ := hψ.const_smul (meter f ψ)⁻¹
  refine ⟨_, hθ, fun φ hφ hz g hg => ?_⟩
  have mg := meter_linear (show COn ⊤ g B from
    hg.elim (fun e => e.symm ▸ hf) (hl.smooth g))
  rw [mg.sub hφ (hθ.const_smul _), mg.smul hθ, mg.smul hψ]
  rcases hg with rfl | hg
  · simp [nψ]
  · simp [hz g hg, zψ g hg]

/-- If a sample responds only through finitely many sensors, it
is represented by a smooth density. -/
theorem mixer (hs : Sensors B S l) (ht : Sample V B T)
    (hz : ∀ a q, q ∈ V → ∀ φ, Test B φ → Quiet l φ → T a q φ = 0) :
    ∃ u, Response B S V T u := by
  induction l, hs.finite using Set.Finite.induction_on generalizing T with
  | empty =>
    refine ⟨0, fun _ _ _ _ _ => Sym.const Dom.zero, fun _ _ _ _ _ => rfl, ?_⟩
    intro a q hq φ hφ
    simp [hz a q hq φ hφ (by simp [Quiet]), meter]
  | @insert f l _ _ ih =>
    have hl := hs.sub (subset_insert f l)
    have hf := hs.smooth f (mem_insert _ _)
    have mf := meter_linear hf

    -- Eliminate sensor f from consideration and get the trimmed response.
    obtain ⟨θ, hθ, hclear⟩ := clear_sensor hl hf
    let trim := fun φ => φ - meter f φ • θ
    have t {φ} (hφ : Test B φ) : Test B (trim φ) :=
      hφ.sub (hθ.const_smul _)
    let T' := fun a q φ => T a q (trim φ)
    have ht' : Sample V B T' := by
      refine ht.pre t (fun hφ hχ => ?_) (fun hφ r => ?_)
      · unfold trim
        rw [mf.add hφ hχ, add_smul, add_sub_add_comm]
      · unfold trim
        rw [mf.smul hφ, smul_assoc, smul_sub]
    obtain ⟨u, hu⟩ := ih hl ht' (fun a q hq φ hφ zφ =>
      hz a q hq _ (t hφ) (hclear φ hφ zφ))

    -- Add back a multiple of f. Its coefficient is just T sampled at θ.
    refine ⟨fun a q => u a q + T a q θ • f, ?_, ?_, ?_⟩
    · intro a z hz y cy
      refine (hu.sym a z hz y cy).add ?_
      have hs := (ht.sym hθ a _ hz.1 _ cy.fst_nhds).comp
        (CvJet.fixed contDiffAt_fst cy).sym.drift.fits_one
      simpa only [one_mul] using! hs.smul
        (CvJet.fixed ((hf _ hz.2).comp z contDiffAt_snd) cy).sym
    · intro a q hq x hx
      simp [hu.van a q hq x hx, hs.van f (mem_insert _ _) x hx]
    · intro a q hq φ hφ
      have hr : COn ⊤ (T a q θ • f) B := fun x hx => contDiffAt_const.smul (hf x hx)
      rw [meter_add (hu.smooth a hq) hr hφ, meter_smul, ← hu.output a q hq φ hφ]
      unfold T' trim
      have m := ht.linear a q hq
      rw [m.sub hφ (hθ.const_smul _), m.smul hθ, smul_eq_mul]
      ring

/-! ## Uniqueness and gluing -/

theorem Response.unique {C : Set Pt} (hu : Response B S V T u)
    {v} (hw : Response C S V T v) (hb : IsOpen B) (hc : IsOpen C)
    (a) {q} (hq : q ∈ V) :
    EqOn (u a q) (v a q) (B ∩ C) :=
  meter_unique (hb.inter hc) (fun x hx => hu.smooth a hq x hx.1)
    (fun x hx => hw.smooth a hq x hx.2)
    (fun φ hφ => (hu.output a q hq φ (hφ.mono inter_subset_left)).symm.trans
      (hw.output a q hq φ (hφ.mono inter_subset_right)))

/-- It suffices to get smooth representations on bounded open patches. -/
theorem assemble (hb : IsOpen B) (hv : IsOpen V)
    (hl : ∀ C ⊆ B, IsOpen C → Bornology.IsBounded C → ∃ u, Response C S V T u) :
    ∃ w, Response B S V T w := by
  let C (r : ℝ) := B ∩ Metric.ball 0 r
  have hc r : IsOpen (C r) := hb.inter Metric.isOpen_ball
  choose u hu using fun r => hl (C r) inter_subset_left (hc r)
    (Metric.isBounded_ball.subset inter_subset_right)
  let R (x : Pt) := ‖x‖ + 1
  have mem {x} (hx : x ∈ B) : x ∈ C (R x) := ⟨hx, by simp [Metric.mem_ball, R]⟩
  let w := fun a q x => u (R x) a q x
  have e r a {q} (hq : q ∈ V) : EqOn (u r a q) (w a q) (C r) :=
    fun _ hx => (hu r).unique (hu _) (hc _) (hc _) a hq ⟨hx, mem hx.1⟩
  refine ⟨w, ?_, ?_, ?_⟩
  · intro a z hz y cy
    have h : z ∈ V ×ˢ C (R z.2) := ⟨hz.1, mem hz.2⟩
    refine ((hu _).sym a z h y cy).congr ?_
    have ho := hv.prod (hc (R z.2))
    evt [cy.eventually (ho.mem_nhds h)] with hy
    exact mem_of_superset (ho.mem_nhds hy) fun _ hh => (e _ _ hh.1 hh.2).symm
  · exact fun a q hq x hx => (hu _).van a q hq x ⟨mem hx.1, hx.2⟩
  · intro a q hq φ hφ
    obtain ⟨r, hr⟩ := hφ.compact.isBounded.subset_ball 0
    have hp : Test (C r) φ := { hφ with supp := subset_inter hφ.supp hr }
    exact ((hu r).output a q hq φ hp).trans (meter_congr (e _ _ hq) hp)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Console
