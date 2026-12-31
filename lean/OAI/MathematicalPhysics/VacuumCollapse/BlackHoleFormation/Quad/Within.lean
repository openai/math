module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Quad.Field
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Quad.Tame

/-!
# Extending secants up to the boundary

For fields with estimates only on a set D, we ask for auxiliary extension
fields whose ordinary secant limits exist through every point of D.
When D has unique derivative, the defect of such an extension is a genuine
regular field and its derivatives on D do not depend on the extension.

`ConvergesOn`: such extensions with specified limit and defect.
`CompactOn`: same, existential.
This allows deriving compactness of composite fields and derivatives while
keeping track of extensions only where necessary (e.g., to apply uniqueness
for a limiting PDE). All operations including differentiation may use the
original fields.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Quad

set_option autoImplicit false
noncomputable section
public section

open SmoothBranching.Ultra Filter
open scoped Topology ContDiff

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

@[expose] def ConvergesOn (θ : Quad) (D : Set E) (k : ℕ)
    (f : Hy (Four → E → F)) (u d : E → F) : Prop :=
  ∃ g : Hy (Four → E → F), ∀ x ∈ D, θ.HasDefectAt k g u d x ∧
    ∀ a, ∀ᶠ p in uf ×ˢ 𝓝 x, p.2 ∈ D →
      @f p.1 a p.2 = @g p.1 a p.2 ∧ ContDiffAt ℝ k (@f p.1 a) p.2

@[expose] def CompactOn (θ : Quad) (D : Set E) (k : ℕ)
    (f : Hy (Four → E → F)) := ∃ u d, θ.ConvergesOn D k f u d

variable {θ : Quad} {D : Set E} {k j : ℕ}
  {f : Hy (Four → E → F)} {u d : E → F} {x : E}

namespace ConvergesOn
open SmoothBranching.Extensions

variable (h : θ.ConvergesOn D k f u d)
include h

lemma cd (hx : x ∈ D) : ContDiffAt ℝ k u x :=
  (h.choose_spec x hx).1.cd

lemma cd_defect (hx : x ∈ D) : ContDiffAt ℝ k d x :=
  (h.choose_spec x hx).1.cd_defect

/-- Restriction along a map locally landing in D. -/
lemma slice {S : G → E} {z} (hs : ContDiffAt ℝ k S z)
    (hD : ∀ᶠ y in 𝓝 z, S y ∈ D) :
    θ.HasDefectAt k (fun a => f a ∘ S) (u ∘ S) (d ∘ S) z := by
  obtain ⟨_, hg⟩ := h
  obtain ⟨h₁, h₂⟩ := hg _ hD.self_of_nhds
  refine (h₁.pre hs).congr fun a y hy => ?_
  have t := tendsto_id.prodMk (hs.continuousAt.tendsto.comp hy.tendsto)
  filter_upwards [t.eventually (h₂ a), hy.tendsto.eventually hD] with _ h hD
  exact (h hD).1.symm

private lemma point (hx : x ∈ D) :
    θ.HasDefectAt k (fun a (_ : ℝ) => f a x) (fun _ => u x) (fun _ => d x) 0 :=
  h.slice (S := fun _ => x) contDiffAt_const (.of_forall fun _ => hx)

lemma near (hx : x ∈ D) (a) : Near (𝓝 (u x)) (f a x) := (h.point hx).near a
lemma loose (hx : x ∈ D) : θ.Loose (fun a => f a x) := (h.point hx).loose
lemma limit_eq (hx : x ∈ D) : limit (fun a => f a x) = u x := (h.point hx).limit_eq
lemma delta_eq (hx : x ∈ D) : θ.delta (fun a => f a x) = d x := (h.point hx).delta_eq
lemma smooth_iff (hx : x ∈ D) : θ.Smooth (fun a => f a x) ↔ d x = 0 := (h.point hx).smooth_iff

lemma of_le (hj : j ≤ k) : θ.ConvergesOn D j f u d := by
  obtain ⟨g, hg⟩ := h
  refine ⟨g, fun x hx => ⟨(hg x hx).1.of_le hj, fun a => ?_⟩⟩
  filter_upwards [(hg x hx).2 a] with _ h hy
  exact ⟨(h hy).1, (h hy).2.of_le (Nat.cast_le.mpr hj)⟩

lemma prodMk {f' : Hy (Four → E → G)} {u' d'}
    (h' : θ.ConvergesOn D k f' u' d') :
    θ.ConvergesOn D k (fun a y => (f a y, f' a y))
      (fun y => (u y, u' y)) (fun y => (d y, d' y)) := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨g', hg'⟩ := h'
  refine ⟨_, fun x hx => ⟨(hg x hx).1.prodMk (hg' x hx).1, fun a => ?_⟩⟩
  filter_upwards [(hg x hx).2 a, (hg' x hx).2 a] with _ h h' hy
  exact ⟨Prod.ext (h hy).1 (h' hy).1, (h hy).2.prodMk (h' hy).2⟩

lemma post [CompleteSpace G] {S : F → G}
    (hs : ∀ x ∈ D, ContDiffAt ℝ ∞ S (u x)) :
    θ.ConvergesOn D k (fun a y => S (f a y)) (fun y => S (u y))
      (fun y => fderiv ℝ S (u y) (d y)) := by
  obtain ⟨g, hg⟩ := h
  have fin (j : ℕ) : (j : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  refine ⟨_, fun x hx => ⟨(hg x hx).1.post (hs x hx) (by simp), fun a => ?_⟩⟩
  filter_upwards [(hg x hx).2 a, ((hg x hx).1.base a).tendsto.eventually
    (((hs x hx).of_le (fin k)).eventually (by simp))] with _ h cd hy
  rw [← (h hy).1] at cd
  exact ⟨congrArg S (h hy).1, cd.comp _ (h hy).2⟩

omit h in
lemma deriv_eq {x} {f g : E → F} (hud : UniqueDiffOn ℝ D)
    (hx : x ∈ D) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (e : f =ᶠ[𝓝[D] x] g) : fderiv ℝ f x = fderiv ℝ g x := by
  rw [← fderivWithin_eq_fderiv (hud x hx) hf, ← fderivWithin_eq_fderiv (hud x hx) hg]
  exact e.fderivWithin_eq (e.self_of_nhdsWithin hx)

lemma fderiv_right (hud : UniqueDiffOn ℝ D) (hj : j + 1 ≤ k) :
    θ.ConvergesOn D j (fun a => fderiv ℝ (f a)) (fderiv ℝ u) (fderiv ℝ d) := by
  obtain ⟨g, hg⟩ := h
  refine ⟨_, fun x hx => ⟨(hg x hx).1.fderiv_right hj, fun a => ?_⟩⟩
  filter_upwards [((hg x hx).2 a).eventually_snd,
    ((hg x hx).1.base a).eventually_contDiffAt le_rfl (by simp)] with _ h cd hy
  have cf := (h.self_of_nhds hy).2
  have kpos : (k : ℕ∞ω) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  refine ⟨deriv_eq hud hy (cf.differentiableAt kpos) (cd.differentiableAt kpos) ?_,
    cf.fderiv_right (by exact_mod_cast hj)⟩
  exact eventually_nhdsWithin_iff.mpr (h.mono fun _ h hy => (h hy).1)

lemma defect_deriv_zero {S : Set E} (hud : UniqueDiffOn ℝ S)
    (hs : S ⊆ D) (hk : 1 ≤ k) (hc : θ.Calm S f) (hx : x ∈ S) :
    fderiv ℝ d x = 0 := by
  have eq : Set.EqOn d (fun _ => 0) S := fun x hx => (h.smooth_iff (hs hx)).mp (hc x hx)
  have cd := (h.cd_defect (hs hx)).differentiableAt (by exact_mod_cast (by omega : k ≠ 0))
  exact (deriv_eq hud hx cd (differentiableAt_const _) eq.eventuallyEq_nhdsWithin).trans
    (fderiv_const_apply ..)

omit h in
lemma id : θ.ConvergesOn D k (fun _ (x : E) => x) (fun x => x) (fun _ => 0) :=
  ⟨_, fun _ _ => ⟨HasDefectAt.fixed contDiffAt_id,
    fun _ => .of_forall fun _ _ => ⟨rfl, contDiffAt_id⟩⟩⟩

end ConvergesOn

namespace CompactOn

lemma id : θ.CompactOn D k (fun _ (x : E) => x) :=
  ⟨_, _, ConvergesOn.id⟩

variable (h : θ.CompactOn D k f)
include h

lemma loose (hx : x ∈ D) : θ.Loose (fun a => f a x) := by
  obtain ⟨_, _, h⟩ := h
  exact h.loose hx

lemma of_le (hj : j ≤ k) : θ.CompactOn D j f := by
  obtain ⟨_, _, h⟩ := h
  exact ⟨_, _, h.of_le hj⟩

lemma prodMk {f' : Hy (Four → E → G)} (h' : θ.CompactOn D k f') :
    θ.CompactOn D k (fun a y => (f a y, f' a y)) := by
  obtain ⟨_, _, h⟩ := h
  obtain ⟨_, _, h'⟩ := h'
  exact ⟨_, _, h.prodMk h'⟩

lemma post [CompleteSpace G] {S : F → G}
    (hs : ∀ x ∈ D, ContDiffAt ℝ ∞ S (limit (fun a => f a x))) :
    θ.CompactOn D k (fun a y => S (f a y)) := by
  obtain ⟨_, _, h⟩ := h
  exact ⟨_, _, h.post fun x hx => h.limit_eq hx ▸ hs x hx⟩

lemma fiber [CompleteSpace G] {S : E × F → G}
    (hs : ∀ x ∈ D, ContDiffAt ℝ ∞ S (x, limit (fun a => f a x))) :
    θ.CompactOn D k (fun a y => S (y, f a y)) :=
  (id.prodMk h).post fun x hx => by
    have eq := limit_eq_of_near (q := fun a => (x, f a x))
      ((Near.const x).prodMk ((h.loose hx).near _))
    exact eq ▸ hs x hx

lemma fderiv_right (hud : UniqueDiffOn ℝ D) (hj : j + 1 ≤ k) :
    θ.CompactOn D j (fun a => fderiv ℝ (f a)) := by
  obtain ⟨_, _, h⟩ := h
  exact ⟨_, _, h.fderiv_right hud hj⟩

lemma deriv_calm (hud : UniqueDiffOn ℝ D) (hk : 1 ≤ k) (hc : θ.Calm D f) :
    θ.Calm D (fun a => fderiv ℝ (f a)) := by
  obtain ⟨_, _, h⟩ := h
  exact fun _ hx => ((h.fderiv_right (j := 0) hud hk).smooth_iff hx).mpr
    (h.defect_deriv_zero hud Set.Subset.rfl hk hc hx)

lemma congr {f' : Hy (Four → E → F)}
    (h' : ∀ a, Ev (∀ x, x ∈ D → f a x = f' a x ∧ ContDiffAt ℝ k (f' a) x)) :
    θ.CompactOn D k f' := by
  obtain ⟨_, _, _, hg⟩ := h
  refine ⟨_, _, _, fun x hx => ⟨(hg x hx).1, fun a => ?_⟩⟩
  filter_upwards [(hg x hx).2 a, tendsto_fst.eventually (h' a)] with _ h he hy
  exact ⟨(he _ hy).1.symm.trans (h hy).1, (he _ hy).2⟩

end CompactOn

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Quad
