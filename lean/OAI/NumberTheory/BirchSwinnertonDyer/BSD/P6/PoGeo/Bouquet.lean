module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Spell
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rzn.Eligible
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Choir
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Calyx
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rzn.Hom
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.PlumeOps

/-!
# Bouquet argument

We deduce the period orbit statement for realizations, given
* geometric packets (for enough objects, i.e. up to Piece and twist);
* the arithmetic `POendGoal`.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo
open Plate Module Filter
open scoped TensorProduct Topology

open Ad.Door Common.TruncPath ExtQ

variable {V W : Type} [AddCommGroup V] [AddCommGroup W] [Module ℚ V] [Module ℚ W]
variable {X : Rzn V} {Y : Rzn W}

/-- The bouquet conclusions at one realization. -/
structure Bloom (X : Rzn V) : Prop where
  /-- Cusp hits with shifts. -/
  bubble : ∃ n F G, Chord n X.leaf F G ∧ F ≤ X.F ∧ G ≤ X.F
  /-- Exact line flag. -/
  calyx : ∀ z ∈ X.D, z ≠ 0 → ∃ b L t a, ∃ r : Program L t a (X.leaf.twist b),
    ∀ᶠ τ in high, r.near τ 0 = ⊤ ∧ r.near τ 1 = ℂ ∙ z

lemma Ripe.bloom (h : Ripe X) : Bloom X :=
  ⟨h.chord, fun _ ↦ h.calyx⟩

lemma Bloom.piece (hx : Bloom X) (hy : Y.Piece X) : Bloom Y := by
  obtain ⟨A,f,g,hf,hg,inj,surj⟩ := hy
  let p := (hf.leaf.reverse inj).thenPipe hg.leaf.pipe
  have hp : p.hits ⊤ = ⊤ :=
    p.full_iff.mp ((hf.leaf.reverse_full inj).thenPipe (hg.leaf.pipe_full surj))
  have eq S : p.hits S = (S.comap (f.baseChange ℂ)).map (g.baseChange ℂ) := by
    simp [p, Pipe.hits_thenPipe, Leaf.Hom.hits_reverse, Leaf.Hom.hits_pipe]
  constructor
  · obtain ⟨n,F,G,h,hF,hG⟩ := hx.bubble
    have := X.finite
    have upper (T : Scroll V) (hT : T ≤ X.F) : p.hits ∘ T ≤ Y.F := by
      intro i
      simp only [Function.comp_apply, eq]
      rintro _ ⟨x,hx,rfl⟩
      exact hg.mh.f _ ((hf.mem_F inj i x).mp (hT _ hx))
    exact ⟨n,_,_,h.through (p.full_iff.mpr hp), upper F hF, upper G hG⟩
  · intro z hz hz0
    obtain ⟨u,hu,rfl⟩ := hg.surj_D surj hz
    have inj' := (BC.injective_bc ℂ).mpr inj
    have h0 : f.baseChange ℂ u ≠ 0 := by
      intro he
      rw [(map_eq_zero_iff _ inj').mp he,map_zero] at hz0
      exact hz0 rfl
    obtain ⟨b,_,_,_,r,hr⟩ := hx.calyx _ (hf.d hu) h0
    refine ⟨b,_,_,_,r.thenPipe (p.twist b),?_⟩
    filter_upwards [hr] with τ hr
    simp only [Program.near_thenPipe, Pipe.hits_twist, hr.1, hr.2]
    have : ℂ ∙ f.baseChange ℂ u = (ℂ ∙ u).map (f.baseChange ℂ) := by
      rw [Submodule.map_span, Set.image_singleton]
    exact ⟨hp, by rw [eq, this, Submodule.comap_map_eq_of_injective inj',
      Submodule.map_span, Set.image_singleton]⟩

lemma kernel_twist (Y : Leaf V) (b : ℤ) (e P) :
    (Y.twist b).Kernel e P ↔ Y.Kernel e P := by
  simp [Leaf.Kernel, Leaf.twist, zpow_ne_zero _ (cycl₂_ne_zero _)]

lemma twist_leaf (X : Rzn V) (b : ℤ) : (X.twist b).leaf = X.leaf.twist b := rfl

lemma Bloom.orbit (hx : Bloom X) (h : POendGoal) : X.OrbitRule := by
  obtain ⟨n,F,G,hB,_⟩ := hx.bubble
  obtain ⟨_,_,_,r,rfl⟩ := hB.left.call.present
  intro e
  obtain ⟨K,hK⟩ := h.rational X r (- (n:ℤ)) hB.left.top e
  refine ⟨K,hK, ?_⟩
  intro v hv he
  by_cases h0 : v = 0
  · simp [h0]
  obtain ⟨b,hb⟩ := hx.calyx v hv h0
  rw [← twist_leaf] at hb
  obtain ⟨_,_,_,s,hs⟩ := hb
  exact h.propagate (X.twist b) s v hs e K (by rwa [twist_leaf,kernel_twist]) he

lemma orbit_untwist {b : ℤ} (hx : (X.twist b).OrbitRule) : X.OrbitRule := by
  intro e
  obtain ⟨K,hK,h⟩ := hx e
  refine ⟨K, (kernel_twist X.leaf b e K).mp hK, ?_⟩
  intro v hv he
  have h0 := zpow_ne_zero b Rzn.tpi_ne_zero
  apply (Submodule.smul_mem_iff _ (inv_ne_zero h0)).mp
  exact h _ (by rwa [Rzn.twist_D, smul_inv_smul₀ h0]) (by rw [map_smul,he,smul_zero])

lemma Bloom.line (hx : Bloom X) (h : POendGoal) : X.LineRule := by
  obtain ⟨_,_,_,hB,hF,_⟩ := hx.bubble
  intro x stable
  obtain ⟨i,_,hi,e⟩ := hB.left.line h rfl x stable
  exact ⟨i,hF i hi,e⟩

lemma line_untwist {b : ℤ} (hx : (X.twist b).LineRule) : X.LineRule := by
  intro x stable
  obtain ⟨i, hi, h⟩ := hx x (stable.mono fun _ hx ↦ Submodule.smul_mem _ _ hx)
  refine ⟨i+b, hi, ?_⟩
  filter_upwards [h] with g hg
  apply smul_right_injective _ (zpow_ne_zero b (cycl₂_ne_zero g))
  dsimp only
  rw [smul_smul, ← zpow_add₀ (cycl₂_ne_zero g), show b + -(i+b) = -i by omega]
  exact hg

lemma POendGoal.toric (h : POendGoal) : ToricRule := by
  intro L t a ι _ _ S hS b p hp
  have hloc := h.marker (Leaf.tate b) rfl ((Program.single S hS Quill.id).thenPipe p)
    (by rw [Program.far_thenPipe, Program.far_single]; exact hp.1)
    (by rw [Program.far_thenPipe, Program.far_single]; exact hp.2)
  apply cycl₂_zpow_eq_one
  filter_upwards [hloc] with g hg
  have := congrArg (aug ℚ_[2]) (LinearMap.congr_fun hg (emb ℚ_[2] 1))
  simpa [Leaf.tate] using this

/-- Joint inputs available from the arithmetic and geometric sides. -/
structure Workshop : Prop where
  rule : POendGoal
  packets : ToricRule →
    ∀ {V : Type} [AddCommGroup V] [Module ℚ V] (X : Rzn V), X.Eligible →
      ∃ (b : ℤ) (Y : Rzn.Obj), (X.twist b).Piece Y.X ∧ Ripe Y.X

lemma Workshop.bloom (w : Workshop) (hx : X.Eligible) : ∃ b, Bloom (X.twist b) := by
  obtain ⟨b,Y,hp,hy⟩ := w.packets w.rule.toric X hx
  exact ⟨b,hy.bloom.piece hp⟩

theorem bouquet (w : Workshop) : Rzn.PeriodOrbit := by
  intro _ _ _ X hx
  obtain ⟨_,hb⟩ := w.bloom hx
  exact ⟨orbit_untwist (hb.orbit w.rule), line_untwist (hb.line w.rule)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo
