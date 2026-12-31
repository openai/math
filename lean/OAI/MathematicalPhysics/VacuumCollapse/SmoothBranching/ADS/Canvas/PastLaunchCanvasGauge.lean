module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Canvas.PastLaunchCanvas
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt

/-!
# Gauge changes for launch charts

All in AdS units. Compact metric transport by pullback followed by a
conformal change (to keep the same defining function convention).

* `Gauge.Good f p`: pointwise tests including the ratio of defining functions
  (no equality of metrics assumed). Smoothness in a neighborhood. The
  defining function identity is only asked at the point, and we use the
  tests through the **closed** ball without conditions on negative extensions.
* `Gauge.Small b A f U`: ultra version; `Good` throughout `U` with map
  and scale close to id and 1 through all fixed orders (size A up to budget b).
* `Gauge.API` (contract): pullback operations and inversion including estimates.
  In particular inversion works on full closed tubes just giving up some
  length from each end (more than the budgeted displacement). Thus we can
  push forward with an equally regular gauge; no inverse-extension assumptions
  are needed as input, even at the circular edges.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Canvas

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Filter Set Ultra
open scoped ContDiff Matrix Matrix.Norms.Elementwise Real Topology
open scoped FastInstances FastInstances.Elementwise

/-- The tube of half-length `L`. -/
def tube (L : ℝ) : Set (V 4) :=
  {p | rad (sp p) ≤ π / 2 ∧ |p 0| ≤ L}

/-- Data of a gauge change. -/
structure Gauge where
  map : V 4 → V 4
  scale : V 4 → ℝ
deriving Inhabited

namespace Gauge

/-- Action on compact metrics. -/
def act (f : Gauge) (g : V 4 → Mat 4 4) (p : V 4) : Mat 4 4 :=
  f.scale p ^ 2 • Coord.pullback f.map g p

/-- Agreement as germs. -/
def Agree (f f' : Gauge) (p : V 4) : Prop :=
  f.map =ᶠ[𝓝 p] f'.map ∧ f.scale =ᶠ[𝓝 p] f'.scale

def ident : Gauge := ⟨id, fun _ => 1⟩

def comp (g f : Gauge) : Gauge where
  map := g.map ∘ f.map
  scale := fun p => f.scale p * g.scale (f.map p)

/-- Regularity and pointwise tests at a point within the closed ball. -/
structure Good (f : Gauge) (p : V 4) : Prop where
  source : rad (sp p) ≤ π / 2
  target : rad (sp (f.map p)) ≤ π / 2
  near_map : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ f.map q
  near_scale : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ f.scale q
  det : (jacmat f.map p).det ≠ 0
  pos : 0 < f.scale p
  factor_eq : factor 1 p = f.scale p * factor 1 (f.map p)

/-- Inverse on `T` when going back to `S`. (The image of `S` need not
be contained in `T`.) -/
structure InverseOn (f i : Gauge) (S T : Set (V 4)) : Prop where
  mapsTo : MapsTo i.map T S
  right : ∀ p ∈ T, Agree (f.comp i) ident p
  left : ∀ p ∈ S, f.map p ∈ T → Agree (i.comp f) ident p

/-- Jet control of a near-identity gauge. -/
structure Small (b : Budget) (A : Hy ℝ) (f : Hy Gauge) (S : Hy (Set (V 4))) : Prop where
  tiny : A ≺[b] 1
  good : Ev (∀ p ∈ S, Good f p)
  map {p : Hy (V 4)} : Ev (p ∈ S) → AllJetAt b A (f.map - id) p
  scale {p : Hy (V 4)} : Ev (p ∈ S) → AllJetAt b A (fun q => f.scale q - 1) p

/-! ## Elementary -/

@[simp] lemma comp_map (g f : Gauge) : (g.comp f).map = g.map ∘ f.map := rfl

lemma comp_scale (g f : Gauge) (p : V 4) :
    (g.comp f).scale p = f.scale p * g.scale (f.map p) := rfl

lemma comp_assoc (h g f : Gauge) : (h.comp g).comp f = h.comp (g.comp f) := by
  simp only [comp, Function.comp_assoc, mul_assoc, Function.comp_apply]

@[simp] lemma comp_ident (f : Gauge) : f.comp ident = f := by
  simp [comp, ident]

@[simp] lemma ident_comp (f : Gauge) : ident.comp f = f := by
  simp [comp, ident]

lemma Agree.refl (f : Gauge) (p : V 4) : Agree f f p := ⟨.rfl, .rfl⟩

lemma Agree.symm {f g : Gauge} {p : V 4} (h : Agree f g p) :
    Agree g f p := ⟨h.1.symm, h.2.symm⟩

lemma Agree.trans {f g i : Gauge} {p : V 4} (h : Agree f g p) (h' : Agree g i p) :
    Agree f i p := ⟨h.1.trans h'.1, h.2.trans h'.2⟩

lemma Good.cd_map {f : Gauge} {p : V 4} (h : Good f p) :
    ContDiffAt ℝ ∞ f.map p := h.near_map.self_of_nhds

lemma Good.cd_scale {f : Gauge} {p : V 4} (h : Good f p) :
    ContDiffAt ℝ ∞ f.scale p := h.near_scale.self_of_nhds

private lemma interior_iff_factor_pos {p : V 4} (hp : rad (sp p) ≤ π / 2) :
    rad (sp p) < π / 2 ↔ 0 < factor 1 p := by
  rcases hp.lt_or_eq with h | h
  · exact iff_of_true h (factor_pos one_pos (by rwa [one_mul]))
  · rw [factor_eq_zero (by rwa [one_mul]), h, lt_self_iff_false, lt_self_iff_false]

lemma Good.interior_iff {f : Gauge} {p : V 4} (h : Good f p) :
    rad (sp p) < π / 2 ↔ rad (sp (f.map p)) < π / 2 := by
  rw [interior_iff_factor_pos h.source, interior_iff_factor_pos h.target, h.factor_eq,
    mul_pos_iff_of_pos_left h.pos]

lemma Good.wall_iff {f : Gauge} {p : V 4} (h : Good f p) :
    rad (sp p) = π / 2 ↔ rad (sp (f.map p)) = π / 2 := by
  apply not_iff_not.mp
  simpa only [lt_iff_le_and_ne, h.source, h.target, true_and] using h.interior_iff

lemma Small.subset {b : Budget} {A : Hy ℝ} {f : Hy Gauge} {S T : Hy (Set (V 4))}
    (h : Small b A f S) (hT : Ev (T ⊆ S)) :
    Small b A f T where
  tiny := h.tiny
  good := by
    filter_upwards [h.good, hT] with _ hf hs
    exact fun p hp => hf p (hs hp)
  map hp := h.map (by filter_upwards [hp, hT] with _ hp hs; exact hs hp)
  scale hp := h.scale (by filter_upwards [hp, hT] with _ hp hs; exact hs hp)

/-! ## Contract -/

class API : Prop where
  good_comp {f g : Gauge} {p : V 4} (hf : Good f p) (hg : Good g (f.map p)) :
    Good (g.comp f) p
  good_ident {p : V 4} (hp : rad (sp p) ≤ π / 2) : Good ident p
  agree_act {f i : Gauge} {p : V 4} (h : Agree f i p) (g : V 4 → Mat 4 4) :
    f.act g =ᶠ[𝓝 p] i.act g
  ident_act (g : V 4 → Mat 4 4) : ident.act g = g
  comp_act {f i : Gauge} {p : V 4} (hf : Good f p) (hi : Good i (f.map p))
    (g : V 4 → Mat 4 4) :
    (i.comp f).act g =ᶠ[𝓝 p] f.act (i.act g)
  phys_act {f : Gauge} {p : V 4} (hf : Good f p) (g : V 4 → Mat 4 4) :
    phys 1 (f.act g) p = Coord.pullback f.map (phys 1 g) p

  -- Cauchy-region transport; asking that the new slice is still spacelike
  basic_act {f : Gauge} {p : V 4} {k : ℕ∞ω} {g : V 4 → Mat 4 4}
    (hf : Good f p) (hg : Basic 1 k g (f.map p))
    (hs : Sliced (f.act g p)) :
    Basic 1 k (f.act g) p
  ricci_act {f : Gauge} {p : V 4} {k : ℕ∞ω} {g : V 4 → Mat 4 4}
    (hf : ∀ᶠ q in 𝓝 p, Good f q) (hp : rad (sp p) < π / 2)
    (hg : Basic 1 k g (f.map p)) :
    Coord.ricci (phys 1 (f.act g)) p =
      Coord.pullback f.map (Coord.ricci (phys 1 g)) p
  solution_act {f : Gauge} {p : V 4} {k : ℕ∞ω} {g : V 4 → Mat 4 4}
    (hf : Good f p) (hn : rad (sp p) < π / 2 → ∀ᶠ q in 𝓝 p, Good f q)
    (hg : Solution 1 k g (f.map p)) (hs : Sliced (f.act g p)) :
    Solution 1 k (f.act g) p

  -- preserves fixed tangential metric up to scale if fixing the wall
  induces_act {f : Gauge} {p : V 4} {g : V 4 → Mat 4 4} {c : ℝ}
    (hf : Good f p) (hp : rad (sp p) = π / 2)
    (hid : ∀ᶠ q in 𝓝 p, rad (sp q) = π / 2 → f.map q = q)
    (hi : Induces p (g p) c) :
    Induces p (f.act g p) (f.scale p ^ 2 * c)

  -- global bijection (only C¹ smallness is needed)
  bijOn {f : Gauge}
    (h : ∀ p ∈ ball 1, Good f p)
    (hmap : ∀ p ∈ ball 1, ‖f.map p - p‖ ≤ 1)
    (hder : ∀ p ∈ ball 1,
      ‖fderiv ℝ (f.map - id) p‖ ≤ 1 / 2) :
    BijOn f.map (ball 1) (ball 1)

  small_intro {b : Budget} {A : Hy ℝ} {f : Hy Gauge} {S : Hy (Set (V 4))}
    (ht : A ≺[b] 1)
    (hc : Ev (∀ p ∈ S, rad (sp p) ≤ π / 2 ∧
      (∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ f.map q ∧ ContDiffAt ℝ ∞ f.scale q)
      ∧ factor 1 p = f.scale p * factor 1 (f.map p)))
    (hm : ∀ p : Hy (V 4), Ev (p ∈ S) →
      AllJetAt b A (f.map - id) p)
    (hs : ∀ p : Hy (V 4), Ev (p ∈ S) →
      AllJetAt b A (fun q => f.scale q - 1) p) :
    Small b A f S
  small_comp {b : Budget} {A : Hy ℝ} {f i : Hy Gauge} {S T : Hy (Set (V 4))}
    (hf : Small b A f S) (hi : Small b A i T)
    (hm : Ev (MapsTo f.map S T)) :
    Small b A (i.comp f) S
  small_mapsTo {b : Budget} {A L K : Hy ℝ} {f : Hy Gauge}
    (hf : Small b A f (tube L))
    (h : Ev (L < K)) (hgap : A ≺[b] K - L) :
    Ev (MapsTo f.map (tube L) (tube K))
  small_injOn {b : Budget} {A L : Hy ℝ} {f : Hy Gauge}
    (hf : Small b A f (tube L)) :
    Ev (InjOn f.map (tube L))
  small_inverse {b : Budget} {A L K : Hy ℝ} {f : Hy Gauge}
    (hf : Small b A f (tube L))
    (h : Ev (0 ≤ K ∧ K < L)) (hgap : A ≺[b] L - K) :
    ∃ i : Hy Gauge, Small b A i (tube K) ∧ Ev (InverseOn f i (tube L) (tube K))

  -- compact metric estimates
  jet_act {b : Budget} {A : Hy ℝ} {f : Hy Gauge} {g : Hy (V 4 → Mat 4 4)}
    {p : Hy (V 4)}
    (hf : AllJetAt b 1 (f.map - id) p)
    (hs : AllJetAt b 1 f.scale p)
    (hg : AllJetAt b A g (f.map p)) :
    AllJetAt b A (f.act g) p
  jet_act_sub {b : Budget} {A : Hy ℝ} {f : Hy Gauge} {g : Hy (V 4 → Mat 4 4)}
    {p : Hy (V 4)}
    (ht : A ≲[b] 1)
    (hf : AllJetAt b A (f.map - id) p)
    (hs : AllJetAt b A (fun q => f.scale q - 1) p)
    (hg : ∀ q : Hy (V 4), Ev (q ∈ segment ℝ p (f.map p)) → AllJetAt b 1 g q) :
    AllJetAt b A (f.act g - g) p

end Gauge

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Canvas
