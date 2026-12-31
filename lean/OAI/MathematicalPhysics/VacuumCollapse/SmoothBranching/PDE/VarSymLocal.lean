module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.VarSymAPI

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodize
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Mollify

/-!
# Variable symmetrizer: localized perturbation theorem

For a first-order system as in `VarSym.API`, we perturb a solution
through a neighborhood of an arbitrary compact set. This avoids
ad hoc globalizations for geometrically irregular domains.

The main result is `VarSymSystem.local_solve`. We rescale,
cut off the system, extend the fields periodically and appeal to
`VarSymAPI.solve`.

The new residual need only converge to the old one locally on a
neighborhood of the compactum, even though we will solve on a full
slab. When extending, we can always match the residual of the extended
reference solution in the limit; to preserve smoothness, this extension
uses mollification. No uniqueness or finite propagation is used here:
the new solution might depend on such choices away from the compactum.

This is an ingredient for, e.g., stability of quiet compactifications
(Ak1), where we will solve through a neighborhood first and only then
choose the precise region for constraint propagation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE

set_option autoImplicit false

noncomputable section
open Set Filter
open scoped Topology ContDiff

open SmoothBranching.Extensions
open scoped FastInstances FastInstances.Normed

/-! ## Convergence through neighborhoods -/

variable {X Y Z ι : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {l : Filter ι} {flag : Prop} {k : ℕ}

private lemma finite_order : (k : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

public section
/-- Local convergence through a neighborhood; optionally, uniform
smoothness in the family (not required of the limit). -/
structure StrongAt (flag : Prop) (k : ℕ) (l : Filter ι)
    (f : ι → X → Y) (f₀ : X → Y) (x : X) : Prop where
  conv : ∀ᶠ y in 𝓝 x, TendsCAt k l f f₀ y
  smooth : flag → ∀ᶠ z in l ×ˢ 𝓝 x, ContDiffAt ℝ ∞ (f z.1) z.2

namespace StrongAt
variable {f : ι → X → Y} {f₀ : X → Y} {x : X}

lemma tends (h : StrongAt flag k l f f₀ x) : TendsCAt k l f f₀ x :=
  h.conv.self_of_nhds

lemma cd (h : StrongAt flag k l f f₀ x) : ContDiffAt ℝ k f₀ x :=
  h.tends.contDiffAt

lemma reg (h : StrongAt flag k l f f₀ x) :
    ∀ᶠ z in l ×ˢ 𝓝 x, ContDiffAt ℝ k (f z.1) z.2 :=
  h.tends.eventually_contDiffAt le_rfl (by simp)

lemma of_le (h : StrongAt flag k l f f₀ x) {m} (hm : m ≤ k) :
    StrongAt flag m l f f₀ x :=
  ⟨h.conv.mono (fun _ t => t.of_le (by exact_mod_cast hm)), h.smooth⟩

private lemma openProd {X : Type} [TopologicalSpace X] {x : X} {P : ι × X → Prop}
    (h : ∀ᶠ z in l ×ˢ 𝓝 x, P z) : ∀ᶠ y in 𝓝 x, ∀ᶠ z in l ×ˢ 𝓝 y, P z := by
  obtain ⟨A, a, B, b, e⟩ := eventually_prod_iff.mp h
  exact (eventually_eventually_nhds.mpr b).mono fun _ b =>
    eventually_prod_iff.mpr ⟨A, a, B, b, e⟩

lemma congr (h : StrongAt flag k l f f₀ x) {g g₀}
    (a : ∀ᶠ z in l ×ˢ 𝓝 x, f z.1 z.2 = g z.1 z.2)
    (b : f₀ =ᶠ[𝓝 x] g₀) : StrongAt flag k l g g₀ x := by
  constructor
  · filter_upwards [h.conv, openProd a, b.eventuallyEq_nhds] with y t a b using t.congr a b
  · intro s
    filter_upwards [h.smooth s, a.eventually_snd] with z d a
    exact d.congr_of_eventuallyEq (a.mono fun _ => Eq.symm)

lemma congr_limit (h : StrongAt flag k l f f₀ x) {g₀} (b : f₀ =ᶠ[𝓝 x] g₀) :
    StrongAt flag k l f g₀ x :=
  h.congr (Eventually.of_forall fun _ => rfl) b

lemma fixed (d : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f₀ y) :
    StrongAt flag k l (fun _ => f₀) f₀ x :=
  ⟨d.mono (fun _ cd => (cd.of_le finite_order).tendsCAt), fun _ => tendsto_snd.eventually d⟩

lemma andThen (h : StrongAt flag k l f f₀ x) {g : ι → Y → Z} {g₀}
    (a : StrongAt flag k l g g₀ (f₀ x)) :
    StrongAt flag k l (fun i y => g i (f i y)) (fun y => g₀ (f₀ y)) x := by
  constructor
  · filter_upwards [h.conv, h.cd.continuousAt.eventually a.conv] with y t u using t.andThen u
  · intro s
    filter_upwards [h.smooth s, (tendsto_fst.prodMk h.tends.tendsto).eventually (a.smooth s)]
      with z df dg using dg.comp _ df

lemma post (h : StrongAt flag k l f f₀ x) {g : Y → Z} (d : ContDiff ℝ ∞ g) :
    StrongAt flag k l (fun i y => g (f i y)) (fun y => g (f₀ y)) x :=
  h.andThen (fixed (Eventually.of_forall fun _ => d.contDiffAt))

lemma pre {g : Z → X} {z} (h : StrongAt flag k l f f₀ (g z))
    (d : ContDiff ℝ ∞ g) :
    StrongAt flag k l (fun i y => f i (g y)) (fun y => f₀ (g y)) z :=
  (fixed (Eventually.of_forall fun _ => d.contDiffAt)).andThen h

lemma prodMk (h : StrongAt flag k l f f₀ x) {g : ι → X → Z} {g₀}
    (a : StrongAt flag k l g g₀ x) :
    StrongAt flag k l (fun i y => (f i y, g i y)) (fun y => (f₀ y, g₀ y)) x :=
  ⟨(h.conv.and a.conv).mono (fun _ t => t.1.prodMk t.2),
    fun s => ((h.smooth s).and (a.smooth s)).mono (fun _ t => t.1.prodMk t.2)⟩

end StrongAt
end

/-! ## Periodic extension ingredients -/

namespace LocalProof

variable {K : Set X}

section
variable [FiniteDimensional ℝ X]

lemma cutoff (hK : IsCompact K) {U} (hU : U ∈ 𝓝ˢ K) :
    ∃ a : X → ℝ, ContDiff ℝ ∞ a ∧ (∀ x, a x ∈ Icc 0 1) ∧
      (∀ x ∈ K, ∀ᶠ y in 𝓝 x, a y = 1) ∧
      (∀ x, x ∈ U ∨ ∀ᶠ y in 𝓝 x, a y = 0) := by
  have hd : Disjoint K (interior U)ᶜ := disjoint_compl_right_iff_subset.mpr
    (fun _ hx => mem_interior_iff_mem_nhds.mpr (nhds_le_nhdsSet hx hU))
  obtain ⟨a, d, b, o, z⟩ := exists_contDiff_cutoff_of_isClosed hK.isClosed
    isOpen_interior.isClosed_compl hd
  refine ⟨a, d, b, mem_nhdsSet_iff_forall.mp o, fun x => or_iff_not_imp_left.mpr fun hx => ?_⟩
  exact nhds_le_nhdsSet (show x ∈ (interior U)ᶜ from fun h => hx (interior_subset h)) z

lemma extend_ref {f : X → Y} (hK : IsCompact K)
    (d : ∀ x ∈ K, ContDiffAt ℝ k f x) :
    ∃ g, ContDiff ℝ k g ∧ ∀ x ∈ K, g =ᶠ[𝓝 x] f := by
  have h : {x | ContDiffAt ℝ k f x} ∈ 𝓝ˢ K :=
    mem_nhdsSet_iff_forall.mpr fun x hx => (d x hx).eventually (by simp)
  obtain ⟨a, cd, _, one, z⟩ := cutoff hK h
  refine ⟨fun x => a x • f x, contDiff_iff_contDiffAt.mpr (fun x => ?_), ?_⟩
  · rcases z x with good|zero
    · exact (cd.of_le finite_order).contDiffAt.smul good
    · apply (contDiffAt_const (c := 0)).congr_of_eventuallyEq
      filter_upwards [zero] with y hy using by simp [hy]
  · intro x hx
    filter_upwards [one x hx] with y hy using by simp [hy]

end

/-- A periodic map locally identity on K. -/
structure Wrap (K : Set X) (lat : Freq → X) where
  τ : X → X
  cd : ContDiff ℝ ∞ τ
  per : ∀ x n, τ (x + lat n) = τ x
  near : ∀ x ∈ K, τ =ᶠ[𝓝 x] id

variable {lat : Freq → X}

lemma Wrap.extend_ref [FiniteDimensional ℝ X] (w : Wrap K lat) {f : X → Y}
    (hK : IsCompact K) (d : ∀ x ∈ K, ContDiffAt ℝ k f x) :
    ∃ g, ContDiff ℝ k g ∧ (∀ x n, g (x + lat n) = g x) ∧
      ∀ x ∈ K, g =ᶠ[𝓝 x] f := by
  obtain ⟨g, cd, e⟩ := LocalProof.extend_ref hK d
  exact ⟨g ∘ w.τ, cd.comp (w.cd.of_le finite_order), fun x n => congrArg g (w.per x n),
    fun x hx => (((w.near x hx).fun_comp g).trans (e x hx))⟩

/-- Availability of smoothing scale along filter. -/
def CanSmooth (l : Filter ι) := ∃ r : ι → ℕ, Tendsto r l atTop

lemma smoother [FiniteDimensional ℝ X] [CompleteSpace Y] (hl : CanSmooth l)
    {f : X → Y} (d : ContDiff ℝ k f) :
    ∃ g, (∀ i, ContDiff ℝ ∞ (g i)) ∧ TendsCOn k l g f univ ∧
      ∀ i v, Function.Periodic f v → Function.Periodic (g i) v := by
  obtain ⟨r, t⟩ := hl
  obtain ⟨g, s, h, p⟩ := smoothApprox (n := k) d
  exact ⟨g ∘ r, fun i => s (r i), fun x hx => (h x hx).reindex t, fun i => p (r i)⟩

end LocalProof

/-- Smoothly approximate a limit field through K (e.g., a freely chosen parameter). -/
public lemma exists_strong_smooth [FiniteDimensional ℝ X] [CompleteSpace Y]
    (hl : ∃ r : ι → ℕ, Tendsto r l atTop)
    {K : Set X} (hK : IsCompact K) {f : X → Y} (d : ∀ x ∈ K, ContDiffAt ℝ k f x) :
    ∃ g, ∀ x ∈ K, StrongAt flag k l g f x := by
  obtain ⟨f', d, e⟩ := LocalProof.extend_ref hK d
  obtain ⟨g, s, t, _⟩ := LocalProof.smoother hl d
  refine ⟨g, fun x hx => StrongAt.congr_limit ?_ (e x hx)⟩
  exact ⟨Eventually.of_forall (fun y => t y trivial),
    fun _ => Eventually.of_forall (fun z => (s z.1).contDiffAt)⟩

namespace LocalProof
variable {K : Set X} {lat : Freq → X}

/-- Extend a deviation tending to zero near K to the whole space. -/
lemma Wrap.extend_zero [FiniteDimensional ℝ X] (w : Wrap K lat)
    (hK : IsCompact K) {f : ι → X → Y}
    (hf : ∀ x ∈ K, StrongAt flag k l f (fun _ => 0) x) :
    ∃ g, TendsCOn k l g (fun _ => 0) univ ∧ (∀ i x n, g i (x + lat n) = g i x) ∧
      (∀ x ∈ K, ∀ᶠ y in 𝓝 x, ∀ i, g i y = f i y) ∧
      ∀ᶠ i in l, flag → ContDiff ℝ ∞ (g i) := by
  have h : ∀ᶠ z in l ×ˢ 𝓝ˢ K, flag → ContDiffAt ℝ ∞ (f z.1) z.2 := by
    by_cases s : flag
    · exact hK.mem_prod_nhdsSet_of_forall (fun x hx =>
        ((hf x hx).smooth s).mono fun _ h _ => h)
    · exact Eventually.of_forall fun _ hs => (s hs).elim
  obtain ⟨A, ha, U, hu, d⟩ := eventually_prod_iff.mp h
  have hv : {x | TendsCAt k l f (fun _ => 0) x} ∈ 𝓝ˢ K :=
    mem_nhdsSet_iff_forall.mpr fun x hx => (hf x hx).conv
  obtain ⟨a, cd, _, one, z⟩ := cutoff hK (inter_mem hu hv)
  let g i x := a x • f i x
  have conv x : TendsCAt k l g (fun _ => 0) x := by
    rcases z x with good|zero
    · simpa using (cd.of_le finite_order).contDiffAt.tendsCAt.smul good.2
    · refine tendsCAt_fixed.congr ?_ .rfl
      filter_upwards [tendsto_snd.eventually zero] with z hz using by simp [g, hz]
  refine ⟨fun i x => g i (w.τ x), fun x _ =>
    (w.cd.of_le finite_order).contDiffAt.tendsCAt.andThen (conv _),
    fun i x n => congrArg (g i) (w.per x n), ?_, ?_⟩
  · intro x hx
    filter_upwards [one x hx, w.near x hx] with y hy e i using by simp [g, e, hy]
  · filter_upwards [ha] with i hi s
    refine ContDiff.comp (g := g i) (contDiff_iff_contDiffAt.mpr fun x => ?_) w.cd
    rcases z x with good|zero
    · exact cd.contDiffAt.smul (d hi good.1 s)
    · apply (contDiffAt_const (c := 0)).congr_of_eventuallyEq
      filter_upwards [zero] with y hy using by simp [g, hy]

/-- Extend the family with prescribed limit `f₀`. To keep the smooth
alternative available even if that limit is rough outside K, mollify
the limit and then correct near K. -/
lemma Wrap.extend [FiniteDimensional ℝ X] [CompleteSpace Y] (w : Wrap K lat)
    (hK : IsCompact K) (hl : CanSmooth l)
    {f : ι → X → Y} {f₀ : X → Y} (d : ContDiff ℝ k f₀)
    (p : ∀ x n, f₀ (x + lat n) = f₀ x)
    (h : ∀ x ∈ K, StrongAt flag k l f f₀ x) :
    ∃ g, TendsCOn k l g f₀ univ ∧ (∀ i x n, g i (x + lat n) = g i x) ∧
      (∀ x ∈ K, ∀ᶠ y in 𝓝 x, ∀ i, g i y = f i y) ∧
      ∀ᶠ i in l, flag → ContDiff ℝ ∞ (g i) := by
  obtain ⟨s, d, t, p'⟩ := smoother hl d
  have hz x (hx : x ∈ K) :
      StrongAt flag k l (fun i y => f i y - s i y) (fun _ => 0) x :=
    ⟨(h x hx).conv.mono fun y c => by simpa using c.sub (t y trivial),
      fun a => ((h x hx).smooth a).mono fun z cd => cd.sub (d z.1).contDiffAt⟩
  obtain ⟨z, tz, pz, ez, sz⟩ := w.extend_zero hK hz
  exact ⟨fun i x => z i x + s i x,
    fun x hx => by simpa using (tz x hx).add (t x hx),
    fun i x n => by dsimp; rw [pz, p' i _ (fun y => p y n) x],
    fun x hx => (ez x hx).mono fun y hy i => by dsimp; rw [hy, sub_add_cancel],
    sz.mono fun i h a => (h a).add (d i)⟩

end LocalProof

/-! ## Extend system to full state space -/

variable {P E : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace LocalProof

lemma cd_cut {U : Set X} (ho : IsOpen U) {f : X → Y} (d : ContDiffOn ℝ ∞ f U)
    {a : X → ℝ} (cd : ContDiff ℝ ∞ a)
    (h : ∀ x, x ∈ U ∨ ∀ᶠ y in 𝓝 x, a y = 0) :
    ContDiff ℝ ∞ (fun x => a x • f x) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  rcases h x with hx|z
  · exact cd.contDiffAt.smul (d.contDiffAt (ho.mem_nhds hx))
  · apply (contDiffAt_const (c := 0)).congr_of_eventuallyEq
    filter_upwards [z] with y hy using by simp [hy]

def mix (a : ℝ) (B C : Y) := a • B + (1 - a) • C
lemma mix_zero (B C : Y) : mix 0 B C = C := by simp [mix]
lemma mix_one (B C : Y) : mix 1 B C = B := by simp [mix]

lemma cd_mix {a : X → ℝ} (cd : ContDiff ℝ ∞ a)
    {f : X → Y} (d : ContDiff ℝ ∞ (fun x => a x • f x)) (c : Y) :
    ContDiff ℝ ∞ (fun x => mix (a x) (f x) c) :=
  d.add ((contDiff_const.sub cd).smul contDiff_const)

lemma mix_eval (a : ℝ) (B C : E →L[ℝ] E →L[ℝ] ℝ) (v w : E) :
    mix a B C v w = a * B v w + (1-a) * C v w := rfl

lemma energy {B C : E →L[ℝ] E →L[ℝ] ℝ} (hC : IsEnergy C)
    {a : ℝ} (ha : a ∈ Icc 0 1) (hB : a ≠ 0 → IsEnergy B) :
    IsEnergy (mix a B C) := by
  rcases ha.1.eq_or_lt with e|pos
  · rwa [← e, mix_zero]
  have en := hB pos.ne'
  constructor
  · intro v w
    rw [mix_eval, mix_eval, en.1 v w, hC.1 v w]
  · intro v hv
    exact add_pos_of_pos_of_nonneg (mul_pos pos (en.2 v hv))
      (mul_nonneg (sub_nonneg.mpr ha.2) (hC.nonneg v))

end LocalProof

open LocalProof in
/-- A variable-energy system can be cut off away from a compact subset
of its domain. Blend the energy, use a narrower cutoff for A. -/
public lemma VarSymSystem.globalize [FiniteDimensional ℝ P] [FiniteDimensional ℝ E]
    (S : VarSymSystem P E)
    {K : Set (P × E)} (hK : IsCompact K) (hd : K ⊆ S.dom) :
    ∃ T : VarSymSystem P E, T.dom = univ ∧ ∀ x ∈ K, ∀ᶠ y in 𝓝 x,
      (∀ i, T.A i y = S.A i y) ∧ T.F y = S.F y ∧ T.B y = S.B y := by
  have u : S.dom ∈ 𝓝ˢ K := mem_nhdsSet_iff_forall.mpr fun _ hx => S.open_dom.mem_nhds (hd hx)
  obtain ⟨b, cb, hb, oneb, zb⟩ := cutoff hK u
  obtain ⟨a, ca, _, onea, za⟩ := cutoff hK
    (inter_mem u (mem_nhdsSet_iff_forall.mpr oneb))
  obtain ⟨C, en⟩ := exists_isEnergy (E := E)
  let T : VarSymSystem P E := {
    dom := univ
    A := fun i x => a x • S.A i x
    F := fun x => b x • S.F x
    B := fun x => mix (b x) (S.B x) C
    open_dom := isOpen_univ
    smooth_A := fun i =>
      (cd_cut S.open_dom (S.smooth_A i) ca (fun x => (za x).imp_left And.left)).contDiffOn
    smooth_F := (cd_cut S.open_dom S.smooth_F cb zb).contDiffOn
    smooth_B := (cd_mix cb (cd_cut S.open_dom S.smooth_B cb zb) C).contDiffOn
    energy := fun x _ => LocalProof.energy en (hb x) (fun hx =>
      S.energy _ ((zb x).resolve_right fun z => hx z.self_of_nhds))
    sym := fun i x _ v w => by
      rcases za x with ⟨hx, h⟩|z
      · simp [show b x = 1 from h, mix_one, S.sym i x hx v w]
      · simp [z.self_of_nhds] }
  refine ⟨T, rfl, fun x hx => ?_⟩
  filter_upwards [onea x hx, oneb x hx] with y ea eb
  simp [T, ea, eb, mix_one]

/-! ## Statement types -/

namespace VarSymSystem

/-- Input for localized solution perturbation.

`p₀, u₀` are reference parameter and state.
`p, d, g` are new parameter field, initial data at time `τ`, and
desired residual. All converge through neighborhoods of the indicated
compact sets. `flag` calls for additional uniform smoothness of the
new inputs (not the limit) and hence of the output. -/
public structure LocalInputs (S : VarSymSystem P E)
    (flag : Prop) (k : ℕ) (l : Filter ι) (K : Set (V 4)) (τ : ℝ)
    (p₀ : V 4 → P) (u₀ : V 4 → E)
    (p : ι → V 4 → P) (d : ι → V 3 → E) (g : ι → V 4 → E) : Prop where
  compact : IsCompact K
  dom : ∀ x ∈ K, (p₀ x, u₀ x) ∈ S.dom
  cd : ∀ x ∈ K, ContDiffAt ℝ (k+11 : ℕ) u₀ x
  param : ∀ x ∈ K, StrongAt flag (k+10) l p p₀ x
  data : ∀ x, tx τ x ∈ K → StrongAt flag (k+10) l d (slice u₀ τ) x
  force : ∀ x ∈ K, StrongAt flag (k+10) l g (S.resid p₀ u₀) x

public structure LocalOutput (S : VarSymSystem P E)
    (flag : Prop) (k : ℕ) (l : Filter ι) (K : Set (V 4)) (τ : ℝ)
    (u₀ : V 4 → E)
    (p : ι → V 4 → P) (d : ι → V 3 → E) (g : ι → V 4 → E)
    (u : ι → V 4 → E) : Prop where
  conv : ∀ x ∈ K, StrongAt flag k l u u₀ x
  solves : ∀ x ∈ K, ∀ᶠ z in l ×ˢ 𝓝 x, (p z.1 z.2, u z.1 z.2) ∈ S.dom ∧
    S.resid (p z.1) (u z.1) z.2 = g z.1 z.2
  data : ∀ x, tx τ x ∈ K → ∀ᶠ z in l ×ˢ 𝓝 x, u z.1 (tx τ z.2) = d z.1 z.2

end VarSymSystem

namespace LocalProof
open VarSymSystem

variable {S : VarSymSystem P E}
  {K : Set (V 4)} {τ : ℝ}
  {p₀ : V 4 → P} {u₀ : V 4 → E}
  {p : ι → V 4 → P} {d : ι → V 3 → E} {g : ι → V 4 → E}

/-! ## Apply periodic theorem -/

lemma resid_congr (S : VarSymSystem P E) {p' u' x}
    (hp : p' x = p₀ x) (hu : u' =ᶠ[𝓝 x] u₀) :
    S.resid p' u' x = S.resid p₀ u₀ x := by
  simp only [resid, pd, hu.fderiv_eq, hp, hu.self_of_nhds]

lemma cd_resid (all : S.dom = univ)
    (dp : ContDiff ℝ k p₀) (du : ContDiff ℝ (k+1 : ℕ) u₀) :
    ContDiff ℝ k (S.resid p₀ u₀) := by
  have f : ContDiff ℝ k S.F :=
    contDiffOn_univ.mp (all ▸ S.smooth_F.of_le finite_order)
  have a i : ContDiff ℝ k (S.A i) :=
    contDiffOn_univ.mp (all ▸ (S.smooth_A i).of_le finite_order)
  have pair := dp.prodMk (du.of_le (by exact_mod_cast k.le_succ))
  have d i : ContDiff ℝ k (pd i u₀) := du.pd i (by simp)
  unfold resid
  exact ((d _).sub (ContDiff.sum (fun i _ => ((a i).comp pair).clm_apply (d _)))).sub (f.comp pair)

lemma per_resid (S : VarSymSystem P E) (hp : PerOn univ p₀) (hu : PerOn univ u₀) :
    PerOn univ (S.resid p₀ u₀) := by
  have pair := hp.prodMk hu
  have d i := hu.pd isOpen_univ i
  unfold resid
  exact ((d _).sub (PerOn.sum (fun i _ => pair.comp₂ (d _) (fun z x => S.A i z x)))).sub
    (pair.comp S.F)

lemma compact_slice (h : IsCompact K) : IsCompact (tx τ ⁻¹' K) :=
  (h.image continuous_id.sp).of_isClosed_subset
    (h.isClosed.preimage (continuous_const.tx continuous_id))
    fun x hx => ⟨tx τ x, hx, sp_tx ..⟩

def Wrap.slice (w : Wrap K latt4) (t : ℝ) : Wrap (tx t ⁻¹' K) latt where
  τ x := sp (w.τ (tx t x))
  cd := (w.cd.comp (contDiff_const.tx contDiff_id)).sp
  per x n := by rw [tx_add_latt, w.per]
  near x hx := by
    filter_upwards [((continuous_const.tx continuous_id).tendsto x).eventually (w.near _ hx)]
      with y e
    simpa using congrArg sp e

lemma slab_cover (hK : IsCompact K) (τ : ℝ) :
    ∃ a b, τ ∈ Ioo a b ∧ K ⊆ slab (Ioo a b) := by
  have h := (hK.image (continuous_apply 0)).insert τ
  obtain ⟨l, hl⟩ := h.bddBelow
  obtain ⟨r, hr⟩ := h.bddAbove
  obtain ⟨a, ha⟩ := exists_lt l
  obtain ⟨b, hb⟩ := exists_gt r
  have sub : insert τ ((fun x => x 0) '' K) ⊆ Ioo a b :=
    fun _ hx => ⟨ha.trans_le (hl hx), hb.trans_le' (hr hx)⟩
  exact ⟨_, _, sub (mem_insert ..), fun x hx => sub (.inr ⟨x, hx, rfl⟩)⟩

lemma asPer {Y : Type} {f : V 4 → Y} (h : ∀ x n, f (x + latt4 n) = f x) :
    PerOn univ f := PerOn.mk fun x _ => h x

section
variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ E] [VarSymAPI]

lemma wrapped (hk : 6 ≤ k) (hl : CanSmooth l)
    (w : Wrap K latt4) (all : S.dom = univ)
    (h : S.LocalInputs flag k l K τ p₀ u₀ p d g) :
    ∃ u, S.LocalOutput flag k l K τ u₀ p d g u := by
  -- reference fields
  obtain ⟨P', dP, perP, eP⟩ := w.extend_ref h.compact (fun x hx => (h.param x hx).cd)
  obtain ⟨U, dU, perU, eU⟩ := w.extend_ref h.compact h.cd
  have cd : ContDiff ℝ (k+10 : ℕ) U := dU.of_le (by exact_mod_cast (k+10).le_succ)
  -- perturbations
  obtain ⟨p', tp, pp, ep, sp'⟩ := w.extend h.compact hl dP perP
    (fun x hx => (h.param x hx).congr_limit (eP x hx).symm)
  obtain ⟨d', td, pd, ed, sd⟩ := (w.slice τ).extend (compact_slice h.compact) hl
    (f₀ := slice U τ)
    (cd.comp (contDiff_const.tx contDiff_id)) (asPer perU τ trivial)
    (fun x hx => (h.data x hx).congr_limit ((eU _ hx).symm.comp_tendsto
      ((continuous_const.tx continuous_id).tendsto x)))
  obtain ⟨g', tg, pg, eg, sg⟩ := w.extend h.compact hl (cd_resid all dP dU)
    (fun _ n => (per_resid S (asPer perP) (asPer perU)).add_latt4
      (show _ ∈ slab univ from trivial) n)
    (fun x hx => (h.force x hx).congr_limit (by
      filter_upwards [eP x hx, (eU x hx).eventuallyEq_nhds] with y ep eu
      exact (resid_congr S ep eu).symm))
  -- apply the periodic theorem
  obtain ⟨a, b, ht, sub⟩ := slab_cover h.compact τ
  rw [Nat.cast_add, Nat.cast_ofNat] at cd tp td tg
  obtain ⟨u, tu, hu⟩ := VarSymAPI.solve S hk isOpen_univ (subset_univ _) ht
    (asPer perP) (asPer perU) cd.contDiffOn (fun _ _ => by rw [all]; trivial)
    (fun _ _ => tp _ trivial) td (fun _ _ => tg _ trivial)
    (Eventually.of_forall fun i => ⟨asPer (pp i), pd i, asPer (pg i)⟩)
  have near x (hx : x ∈ K) : ∀ᶠ y in 𝓝 x, y ∈ slab (Ioo a b) :=
    (isOpen_slab isOpen_Ioo).mem_nhds (sub hx)
  refine ⟨u, ?_, ?_, ?_⟩
  · intro x hx
    refine StrongAt.congr_limit ⟨(near x hx).mono fun _ hy => tu _ hy, ?_⟩ (eU x hx)
    intro f
    filter_upwards [tendsto_fst.eventually (hu.and (sp'.and (sd.and sg))),
      tendsto_snd.eventually (near x hx)] with z ⟨h, p, d, g⟩ hz
    exact (h.2.2.2.2.2 (p f).contDiffOn (d f) (g f).contDiffOn).contDiffAt
      ((isOpen_slab isOpen_Ioo).mem_nhds hz)
  · intro x hx
    filter_upwards [tendsto_snd.eventually (near x hx), tendsto_fst.eventually hu,
      tendsto_snd.eventually (ep x hx), tendsto_snd.eventually (eg x hx)] with z hz h pe ge
    rw [all]
    exact ⟨trivial, (resid_congr S (pe z.1).symm .rfl).trans
      ((h.2.2.2.2.1 hz).trans (ge z.1))⟩
  · intro x hx
    filter_upwards [tendsto_fst.eventually hu, tendsto_snd.eventually (ed x hx)]
      with z h de
    exact (congrFun h.2.2.2.1 z.2).trans (de z.1)

end

lemma overlap {T : VarSymSystem P E} {x}
    (a : ∀ i, T.A i (p₀ x, u₀ x) = S.A i (p₀ x, u₀ x))
    (f : T.F (p₀ x, u₀ x) = S.F (p₀ x, u₀ x)) :
    S.resid p₀ u₀ x = T.resid p₀ u₀ x := by simp only [resid, a, f]

lemma small [FiniteDimensional ℝ P] [FiniteDimensional ℝ E] [VarSymAPI]
    (hk : 6 ≤ k) (hl : CanSmooth l) (w : Wrap K latt4)
    (h : S.LocalInputs flag k l K τ p₀ u₀ p d g) :
    ∃ u, S.LocalOutput flag k l K τ u₀ p d g u := by
  have c x hx := (h.param x hx).cd.continuousAt.prodMk (h.cd x hx).continuousAt
  obtain ⟨T, all, e⟩ := S.globalize
    (h.compact.image_of_continuousOn (fun x hx => (c x hx).continuousWithinAt))
    (image_subset_iff.mpr h.dom)
  have in' : T.LocalInputs flag k l K τ p₀ u₀ p d g :=
    ⟨h.compact, fun _ _ => by rw [all]; trivial, h.cd, h.param, h.data,
      fun x hx => (h.force x hx).congr_limit (by
        filter_upwards [(c x hx).eventually (e _ ⟨x, hx, rfl⟩)] with y ey
        exact overlap ey.1 ey.2.1)⟩
  obtain ⟨u, out⟩ := wrapped hk hl w all in'
  refine ⟨u, out.conv, ?_, out.data⟩
  intro x hx
  have t := (h.param x hx).tends.tendsto.prodMk_nhds (out.conv x hx).tends.tendsto
  filter_upwards [t.eventually (S.open_dom.mem_nhds (h.dom x hx)),
    t.eventually (e _ ⟨x, hx, rfl⟩), out.solves x hx] with z dom ez eqn
  exact ⟨dom, (overlap ez.1 ez.2.1).trans eqn.2⟩

/-! ## Scaling -/

def scale (S : VarSymSystem P E) (r : ℝ) : VarSymSystem P E :=
  { S with
    F := fun z => r • S.F z
    smooth_F := contDiffOn_const.smul S.smooth_F }

def dilate (r : ℝ) (v : X → Y) : X → Y := fun x => v (r • x)

omit [NormedAddCommGroup Y] [NormedSpace ℝ Y] in
lemma compose {r : ℝ} (hr : r ≠ 0) (v : X → Y) :
    dilate r (dilate r⁻¹ v) = v :=
  funext fun x => congrArg v (inv_smul_smul₀ hr x)

lemma scale_resid (S : VarSymSystem P E) (r : ℝ)
    (v : V 4 → P) (u : V 4 → E) (x) :
    (scale S r).resid (dilate r v) (dilate r u) x = r • S.resid v u (r • x) := by
  unfold dilate
  simp only [resid, pd, scale, fderiv_comp_smul, smul_apply,
    map_smul, smul_sub, Finset.smul_sum]

lemma cd_hom (r : ℝ) {n : ℕ∞ω} : ContDiff ℝ n (fun x : X => r • x) :=
  contDiff_const.smul contDiff_id

lemma reduce [FiniteDimensional ℝ P] [FiniteDimensional ℝ E] [VarSymAPI]
    (hk : 6 ≤ k) (hl : CanSmooth l)
    (h : S.LocalInputs flag k l K τ p₀ u₀ p d g)
    {r : ℝ} (hr : r ≠ 0) (w : Wrap ((fun x => r⁻¹ • x) '' K) latt4) :
    ∃ u, S.LocalOutput flag k l K τ u₀ p d g u := by
  let B := (fun x => r⁻¹ • x) '' K
  let t := r⁻¹ * τ
  have eq (x : V 3) : r • tx t x = tx τ (r • x) := by
    rw [← tx_smul, mul_inv_cancel_left₀ hr]
  have mem {x} (hx : x ∈ B) : r • x ∈ K := by
    obtain ⟨y, hy, rfl⟩ := hx
    simpa only [smul_inv_smul₀ hr] using hy
  have compact : IsCompact B := h.compact.image ((cd_hom (n := 0) _).continuous)
  have i : (scale S r).LocalInputs flag k l B t (dilate r p₀) (dilate r u₀)
      (fun j => dilate r (p j)) (fun j => dilate r (d j))
      (fun j x => r • g j (r • x)) := by
    refine ⟨compact, fun _ hx => h.dom _ (mem hx), fun x hx =>
      (h.cd _ (mem hx)).comp x (cd_hom r).contDiffAt,
      fun _ hx => (h.param _ (mem hx)).pre (cd_hom r), ?_, ?_⟩
    · intro x hx
      exact ((h.data _ (eq x ▸ mem hx)).pre (cd_hom r)).congr_limit
        (Eventually.of_forall fun y => congrArg u₀ (eq y).symm)
    · intro x hx
      exact (((h.force _ (mem hx)).pre (cd_hom r)).post (cd_hom r)).congr_limit
        (Eventually.of_forall fun _ => (scale_resid S r _ _ _).symm)
  obtain ⟨v, out⟩ := small hk hl w i
  let u j := dilate r⁻¹ (v j)
  have pull {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (x : Z) :
      Tendsto (fun z => (z.1, r⁻¹ • z.2)) (l ×ˢ 𝓝 x) (l ×ˢ 𝓝 (r⁻¹ • x)) :=
    tendsto_fst.prodMk (((continuous_const.smul continuous_id).tendsto x).comp tendsto_snd)
  refine ⟨u, ?_, ?_, ?_⟩
  · intro x hx
    exact ((out.conv _ ⟨x, hx, rfl⟩).pre (cd_hom r⁻¹)).congr_limit
      (Eventually.of_forall fun y => congrArg u₀ (smul_inv_smul₀ hr y))
  · intro x hx
    filter_upwards [(pull x).eventually (out.solves _ ⟨x, hx, rfl⟩)] with z hz
    have e := scale_resid S r (p z.1) (u z.1) (r⁻¹ • z.2)
    rw [show dilate r (u z.1) = v z.1 from compose hr _, hz.2, smul_inv_smul₀ hr] at e
    exact ⟨by simpa [scale, dilate, u, smul_inv_smul₀ hr] using hz.1,
      by simpa [inv_smul_smul₀ hr] using congrArg (r⁻¹ • ·) e.symm⟩
  · intro x hx
    filter_upwards [(pull x).eventually (out.data _ ⟨tx τ x, hx, (tx_smul ..).symm⟩)] with z hz
    change v z.1 (tx (r⁻¹ * τ) (r⁻¹ • z.2)) = d z.1 (r • r⁻¹ • z.2) at hz
    rw [tx_smul, smul_inv_smul₀ hr] at hz
    exact hz

end LocalProof

/-- Through any compactum, perturb solutions and parameters of the system
with prescribed nearby residual and data (only through a neighborhood of
the slice intersection). A smoothing index along the filter is assumed
(typically `l = atTop` on ℕ). -/
public theorem VarSymSystem.local_solve
    [VarSymAPI] [FiniteDimensional ℝ P] [FiniteDimensional ℝ E]
    (S : VarSymSystem P E) (hk : 6 ≤ k)
    (hl : ∃ r : ι → ℕ, Tendsto r l atTop)
    {K τ p₀ u₀ p d g}
    (h : S.LocalInputs flag k l K τ p₀ u₀ p d g) :
    ∃ u, S.LocalOutput flag k l K τ u₀ p d g u := by
  obtain ⟨C, c⟩ := h.compact.exists_bound_of_continuousOn continuousOn_id
  let r := 4 * (|C| + 1)
  have hr : 0 < r := by positivity
  obtain ⟨f, per, cd, _, e⟩ := exists_contDiff_periodic_local_id_ball4
    0 (r := 1/4) (by norm_num) zero_lt_one (by norm_num)
  refine LocalProof.reduce hk hl h hr.ne'
    ⟨f, cd, fun _ n => per.add_latt4 (show _ ∈ slab univ from trivial) n, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  refine e.eventuallyEq_of_mem (Metric.closedBall_mem_nhds_of_mem ?_)
  rw [Metric.mem_ball, dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hr.le,
    inv_mul_lt_iff₀ hr]
  have b : ‖x‖ ≤ |C| := (c x hx).trans (le_abs_self C)
  dsimp [r]
  linarith only [b]

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE
