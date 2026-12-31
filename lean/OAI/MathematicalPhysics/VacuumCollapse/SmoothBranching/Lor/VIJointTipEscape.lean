module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSpaceIso

/-!
# Non-accumulation in continuous conformal extensions

Cf. § "The singular tip under conformal embeddings", "Visible collapse
and hidden smooth continuations".
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Matrix
open scoped ContDiff Topology Matrix.Norms.Elementwise

variable {M N P : Mfd 4}

/-- Time-orientation-preserving C¹ conformal embedding. As with `IsoEmb`,
the open image and C¹ regularity of the inverse follow. -/
structure ConEmb (g : Lor M) (h : Lor N) (U : Set M) (W : Set N) (f : M → N) : Prop where
  isOpen : IsOpen U
  mapsTo : MapsTo f U W
  cd : CdOn M N 1 f U
  cone : ∀ x ∈ U, ∃ r > 0, (h.cone (f x)).pull (jac M N f x) = (g.cone x).scale r
  det : ∀ x ∈ U, (jac M N f x).det ≠ 0
  injOn : InjOn f U

/-- No point can be adjoined, even conformally. I.e., even in a continuous
Lorentzian spacetime, no accumulation point at the end `l`.
Cf. `Tip.Escapes` for isometric embeddings only. -/
def ConEscape (g : Lor M) (U : Set M) (l : Filter M) : Prop :=
  ∀ ⦃N : Mfd 4⦄ ⦃h : Lor N⦄ ⦃W : Set N⦄ ⦃f : M → N⦄,
    g.ConEmb h U W f → IsOpen W → h.GoodOn W →
    ∀ x ∈ W, Disjoint (map f l) (𝓝 x)

variable {g : Lor M} {h : Lor N} {k : Lor P}
  {U : Set M} {W : Set N} {Y : Set P} {f : M → N} {a : N → P}

lemma IsoEmb.conEmb {r : ℕ∞ω} (hf : g.IsoEmb h r U W f) : g.ConEmb h U W f where
  isOpen := hf.isOpen
  mapsTo := hf.mapsTo
  cd := hf.cd.of_le le_add_self
  cone x hx := ⟨1, one_pos, by rw [hf.cone x hx, Cone.scale_one]⟩
  det := hf.det
  injOn := hf.injOn

namespace ConEmb

lemma iso (hf : g.ConEmb h U W f) : (h.pullback M f).IsoEmb h 0 U W f :=
  ⟨localIso_pullback hf.isOpen hf.mapsTo (by rw [zero_add]; exact hf.cd) hf.det, hf.injOn⟩

lemma comp (ha : h.ConEmb k W Y a) (hf : g.ConEmb h U W f) :
    g.ConEmb k U Y (a ∘ f) := by
  have hj x (hx : x ∈ U) := jac_comp _ (ha.iso.cdAt_one (hf.mapsTo hx)) (hf.iso.cdAt_one hx)
  refine ⟨hf.isOpen, ha.mapsTo.comp hf.mapsTo, ha.cd.comp hf.cd hf.mapsTo, ?_, ?_,
    ha.injOn.comp hf.injOn hf.mapsTo⟩
  · intro x hx
    obtain ⟨r, rp, re⟩ := hf.cone _ hx
    obtain ⟨s, sp, se⟩ := ha.cone _ (hf.mapsTo hx)
    exact ⟨_, mul_pos sp rp, by
      rw [Function.comp_apply, hj x hx, Cone.pull_mul, se, Cone.pull_scale, re, Cone.scale_scale]⟩
  · intro x hx
    rw [hj x hx, det_mul]
    exact mul_ne_zero (ha.det _ (hf.mapsTo hx)) (hf.det _ hx)

lemma mono (hf : g.ConEmb h U W f) {U' W'}
    (o : IsOpen U') (s : U' ⊆ U) (h' : MapsTo f U' W') :
    g.ConEmb h U' W' f :=
  ⟨o, h', hf.cd.mono s, fun _ hx => hf.cone _ (s hx), fun _ hx => hf.det _ (s hx),
    hf.injOn.mono s⟩

lemma restrict (hf : g.ConEmb h U W f) {U'} (o : IsOpen U') (s : U' ⊆ U) :
    g.ConEmb h U' W f :=
  hf.mono o s (hf.mapsTo.mono_left s)

/-- Rescale on target. -/
lemma rescale (hf : g.ConEmb h U W f) {h' : Lor N}
    (he : ∀ x ∈ W, ∃ r > 0, h'.cone x = (h.cone x).scale r) :
    g.ConEmb h' U W f :=
  { hf with
    cone := fun x hx => by
      obtain ⟨r, rp, re⟩ := hf.cone _ hx
      obtain ⟨s, sp, se⟩ := he _ (hf.mapsTo hx)
      exact ⟨_, mul_pos sp rp, by rw [se, Cone.pull_scale, re, Cone.scale_scale]⟩ }

lemma inverse (hf : g.ConEmb h U W f) {s : N → M} (hi : LeftInvOn s f U) :
    h.ConEmb g (f '' U) U s :=
  (hf.iso.inverse hi).conEmb.rescale (fun x hx => by
    obtain ⟨r, rp, re⟩ : ∃ r > 0, (h.pullback M f).cone x = _ := hf.cone x hx
    exact ⟨_, inv_pos.mpr rp, by rw [re, Cone.scale_scale, inv_mul_cancel₀ rp.ne', Cone.scale_one]⟩)

end ConEmb

variable {l : Filter M}

lemma ConEscape.map (hE : g.ConEscape U l) (hf : g.ConEmb h U W f) :
    h.ConEscape W (map f l) := by
  intro _ _ _ _ ha o k
  rw [Filter.map_map]
  exact hE (ha.comp hf) o k

lemma ConEscape.mono (hE : g.ConEscape U l) {l' : Filter M} (hle : l' ≤ l) :
    g.ConEscape U l' :=
  fun _ _ _ _ hf o k _ hx => (hE hf o k _ hx).mono_left (map_mono hle)

lemma ConEscape.scale (hE : g.ConEscape U l) {r : ℝ} (hr : 0 < r) :
    (g.scale r).ConEscape U l :=
  fun _ _ _ _ hf => hE {
    hf with
    cone := fun x hx => by
      obtain ⟨s, sp, se⟩ := hf.cone x hx
      exact ⟨_, mul_pos sp hr, se.trans (Cone.scale_scale ..)⟩ }

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor
