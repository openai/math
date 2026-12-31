module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.PreserveBasics
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorNormalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPush
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoPath
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGlobalAPI
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.EH.Cross

/-!
# Continuing generators across slices

For exterior preservation. Visibility is a past set, and every visible point reaches
one on or beyond the data slice. Consequently any horizon point before the data
slice can be joined along the horizon to a point on or beyond the slice. Thus to
test completeness it is enough to have complete generators from points in the
closed future of the slice.

No regularity of the horizon is needed. We also spell out the no-corner argument
by which completeness through each point implies completeness for every generator.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false
section
namespace Joint
open SmoothBranching

open SmoothBranching.Lor SmoothBranching.Cau.Plus Set Filter Topology

variable {M : Mfd 4} {g : Lor M} {U E : Set M}

/-- Continue *any* generator segment through a point with a complete generator. -/
public theorem Generates.continue_segment [GeoAPI] [NormalAPI]
    (rg : g.Regular 2 U) (ach : ∀ x ∈ E, ∀ y ∈ E, ¬ g.Chron U x y)
    {p : Tangent M} (hp : Light g p) {t : ℝ} (ht : 0 < t) (hl : g.Lives U p t)
    (hm : MapsTo (g.pos U p) (Icc 0 t) E)
    (gen : Generates g U E (g.pos U p t)) :
    Ici 0 ⊆ g.life U p ∧ MapsTo (g.pos U p) (Ici 0) E := by
  obtain ⟨q, eq, hq, l, m⟩ := gen
  have x : p.base ∈ E := g.pos_zero U p ▸ hm (left_mem_Icc.mpr ht.le)
  have one : (1 : ℝ) ∈ Ici 0 := mem_Ici.mpr zero_le_one
  have same := rg.no_corner ht one_pos hp.1 hq.1 hl (l one) eq.symm (ach _ x _ (m one))
  obtain ⟨a, ha, ea⟩ := same.exists_pos_right (hl.flow_vec_ne_zero rg hp.2.2) hq.2.2
  have vel : g.flow U p t = a • q := Tangent.ext eq.symm ea
  suffices h : ∀ s ≥ 0, g.Lives U p s ∧ g.pos U p s ∈ E from
    ⟨fun s hs => (h s hs).1, fun s hs => (h s hs).2⟩
  intro s hs
  rcases le_total s t with h | h
  · exact ⟨(g.life_ordConnected U p).out (rg.lives_zero hl.base_mem) hl ⟨hs, h⟩, hm ⟨hs, h⟩⟩
  obtain ⟨u, hu, rfl⟩ := exists_nonneg_add_of_le h
  have hau : a * u ∈ Ici 0 := mul_nonneg ha.le hu
  have ls : g.Lives U q (a * u) := l hau
  have lu : g.Lives U (g.flow U p t) u := vel.symm ▸ rg.lives_smul.mpr ls
  refine ⟨hl.add rg lu, ?_⟩
  rw [Lor.pos, hl.flow_add rg lu, vel, ls.flow_smul rg]
  exact m hau

private theorem all_generators [PathTheory] [LimitAPI] [GeoAPI] [PushAPI] [NormalAPI]
    (rg : g.Regular 2 U) {S : Set M} (cs : g.Cauchy U S)
    {V : Set M} (ho : IsOpen V) (hp : g.PastSet U V)
    (later : V ⊆ g.past U (g.future U S ∩ V)) :
    let H := frontier V ∩ U
    (∀ x ∈ g.future U S ∩ H, Generates g U H x) → Generators g U H := by
  rw [ho.frontier_eq]
  intro H gen
  have push := (rg.of_le (show 1 ≤ _ by decide)).pushUp
  have step {x y} (h : g.Chron U x y) (hy : y ∈ closure V) : x ∈ V := by
    obtain ⟨_, hz, c⟩ := ((mem_closure_iff_frequently.mp hy).and_eventually
      (h.eventually_right rg.toGoodOn rg.isOpen)).exists
    exact hp (c.causal rg.toGoodOn) hz
  have ach : ∀ x ∈ H, ∀ y ∈ H, ¬ g.Chron U x y :=
    fun _ hx _ hy c => hx.1.2 (step c hy.1.1)
  have pc : g.PastSet U (closure V) :=
    fun _ _ c hy => mem_closure_iff_frequently.mpr <|
      (rg.frequent_chron (rg.isOpen.mem_nhds c.left_mem)).2.mono
        (fun _ h => step (push.left h c) hy)

  -- The past of the closed target is already closed. Otherwise its missing
  -- boundary carries an endless ray, which would have to enter the target.
  let T := g.future U S ∩ closure V
  have ct : closure T ∩ U ⊆ T := by
    unfold T
    rw [cs.future_eq_diff rg.toGoodOn rg.isOpen]
    rintro x ⟨h, hx⟩
    exact ⟨⟨hx, closure_minimal (fun _ h => h.1.2)
        (rg.isOpen_chronPast rg.isOpen).isClosed_compl h⟩,
      closure_minimal inter_subset_right isClosed_closure h⟩
  have sub : closure (g.past U T) ⊆ closure V :=
    closure_minimal (by rintro _ ⟨_, hy, c⟩; exact pc c hy.2) isClosed_closure
  have rel : closure (g.past U T) ∩ U ⊆ g.past U T := by
    rintro x ⟨hx, hu⟩
    by_contra hn
    obtain ⟨q, hq, -, misses⟩ := Physical.EH.ray rg.toGoodOn rg.isOpen.isLocallyClosed
      ct rfl hu ⟨hx, hn⟩
    obtain ⟨l, hl, eq⟩ := hq.extend rg.toGoodOn rg.isOpen
    obtain ⟨s, hs⟩ := cs.meets hl
    let t := max s 0
    have ht : t ∈ Ici (0 : ℝ) := le_max_right s 0
    apply (misses ht).2
    exact ⟨_, ⟨⟨_, hs, eq ht ▸ hl.causal (le_max_left ..)⟩, sub (misses ht).1⟩,
      .refl (hq.mapsTo ht)⟩
  have later' : V ⊆ g.past U T := by
    intro x hx
    obtain ⟨y, hy, c⟩ := later hx
    exact ⟨y, ⟨hy.1, subset_closure hy.2⟩, c⟩

  -- Reach T and use the generator there.
  intro x hx
  obtain ⟨y, ⟨hy', hy⟩, c⟩ := rel ⟨closure_mono later' hx.1.1, hx.2⟩
  have h : y ∈ H := ⟨⟨hy, fun a => hx.1.2 (hp c a)⟩, c.right_mem⟩
  have gy := gen y ⟨hy', h⟩
  by_cases e : x = y
  · exact e.symm ▸ gy
  obtain ⟨v, n, cv, b, l, f⟩ := rg.exists_null c (ach _ hx _ h) e
  let p : Tangent M := ⟨x, v⟩
  change g.pos U p 1 = y at f
  have light : Light g p := ⟨cv, b, n⟩
  refine ⟨p, rfl, light, Generates.continue_segment rg ach light one_pos l ?_ (f.symm ▸ gy)⟩
  intro t ht
  have l₀ : g.Lives U p 0 := rg.lives_zero hx.2
  have lt := (g.life_ordConnected U p).out l₀ l ht
  have a := rg.causal_pos light.1 l₀ lt ht.1
  rw [g.pos_zero] at a
  exact ⟨⟨pc (rg.causal_pos light.1 lt l ht.2) (f.symm ▸ hy), fun z => hx.1.2 (hp a z)⟩,
    a.right_mem⟩

public theorem generators_provider [PathTheory] [LimitAPI] [GeoAPI] [PushAPI] [NormalAPI] :
    GeneratorsAPI where
  all h _ _ := all_generators (h.toRegular.of_le (by decide)) h.cauchy

end Joint
end

public section
namespace Assembly.Joint
attribute [scoped instance] BlackHoleFormation.Joint.generators_provider
end Assembly.Joint

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
