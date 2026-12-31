module

public import OAI.NumberTheory.Langlands.AG.GD.TileGeometry
import OAI.NumberTheory.Langlands.AG.Immersion

/-!
# Uniformity for tiles
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG.GD

open Set Function Filter _root_.CategoryTheory Space TopologicalSpace

variable {k : Type} [Field k] {X Y : Space k} {G : GD X} {H : GD Y}

variable {ι : Type*} {l : Filter ι}

lemma uniform_noetherian {α : Type*} [TopologicalSpace α] [NoetherianSpace α] [QuasiSober α]
    (P : ι → α → Prop)
    (h : ∀ x : α, ∃ T, IsClosed T ∧ x ∉ T ∧ ∀ᶠ i in l, ∀ y ∈ closure {x} \ T, P i y) :
    ∀ᶠ i in l, ∀ x, P i x := by
  suffices ∀ s : Closeds α, ∀ᶠ i in l, ∀ x ∈ s, P i x from
    (this ⊤).mono fun _ hi x => hi x (mem_univ x)
  intro s
  induction s using (wellFounded_lt (α := Closeds α)).induction with
  | h s ih =>
    have step {T : Set α} (hc : IsClosed T) (hlt : ¬(s : Set α) ⊆ T) :
        ∀ᶠ i in l, ∀ x ∈ (s : Set α) ∩ T, P i x :=
      ih ⟨_, s.isClosed.inter hc⟩ ⟨inter_subset_left, fun hle => hlt
        (subset_trans (show (s : Set α) ⊆ _ from hle) inter_subset_right)⟩
    rcases (s : Set α).eq_empty_or_nonempty with hs|hs
    · exact Eventually.of_forall fun _ x hx => (notMem_empty x (hs.subset hx)).elim
    by_cases hi : IsPreirreducible (s : Set α)
    · have hir : IsIrreducible (s : Set α) := ⟨hs, hi⟩
      let x := hir.genericPoint
      have hg : IsGenericPoint x (s : Set α) := hir.isGenericPoint_genericPoint s.isClosed
      obtain ⟨T, hc, hx, he⟩ := h x
      rw [hg.def] at he
      filter_upwards [he, step hc (fun hle => hx (hle hg.mem))] with i he ht y hy
      by_cases h : y ∈ T
      · exact ht _ ⟨hy, h⟩
      exact he _ ⟨hy, h⟩
    · rw [isPreirreducible_iff_isClosed_union_isClosed] at hi
      push Not at hi
      obtain ⟨A, B, ha, hb, hu, hna, hnb⟩ := hi
      filter_upwards [step ha hna, step hb hnb] with i ha hb y hy
      exact (hu hy).elim (fun h => ha _ ⟨hy, h⟩) (fun h => hb _ ⟨hy, h⟩)

variable [ChartDimAPI k] [AmpleAPI]

lemma tile_uniform (hb : G.TileBase)
    (r : ι → EPicR G) (hr : ∀ i, RealCoeff.Rational (r i))
    (h : ∀ {Y : Space k} {H : GD Y} {f : Y ⟶ X} (F : Map H G f),
      F.Cart → Charted Y → ClosedImm f → ∀ y, H.PrincipalPoint y →
        ∃ U, IsOpen U ∧ y ∈ U ∧ ∀ᶠ i in l, H.Patch (EPicR.pull F (r i)) U) :
    ∀ᶠ i in l, G.Tile (r i) := by
  let P (i : ι) (x : X.Pt) :=
    ∀ {Y : Space k} {H : GD Y} {f : Y ⟶ X} (F : Map H G f),
      F.Cart → Charted Y → ClosedImm f → ∀ y, H.PrincipalPoint y → ptMap f y = x →
        ∃ U, y ∈ U ∧ H.Patch (EPicR.pull F (r i)) U
  have := hb.obj.noetherian
  have := hb.obj.quasiSober
  refine (uniform_noetherian P ?_).mono fun i hp => ⟨hr i,
    fun F hc hy hf y hpy => hp _ F hc hy hf y hpy rfl⟩
  intro x
  obtain ⟨u, eu, hpu⟩ := hb.hull_point x
  have hl := G.isClosed_hull {x}
  have hs := G.stable_hull {x}
  have cl := hb.obj.red_closed hl
  have ch := hb.obj.red hl.isLocallyClosed
  obtain ⟨U, ho, hu, he⟩ := h _ (hb.cart_red hs hl.isLocallyClosed) ch cl u hpu
  refine ⟨_, cl.universallyClosed.isClosedMap _ ho.isClosed_compl, ?_, ?_⟩
  · rintro ⟨v, hv, ev⟩
    exact hv ((cl.pt.injective (ev.trans eu.symm)).symm ▸ hu)
  · filter_upwards [he] with i hi z hz
    intro Y H f F hc hy hf y hp ey
    subst z
    obtain ⟨g, e, D, hd, eD⟩ := hb.red_factor hs hl hc hy hp
      (closure_minimal G.subset_hull hl hz.1)
    rw [← eD, EPicR.pull_comp]
    have hg : Immersion g := Immersion.of_comp (by rw [e]; exact hf.immersion) cl.immersion.separated
    refine ⟨_, ?_, hi.imm ch hd hg⟩
    by_contra hn
    exact hz.2 ⟨ptMap g y, hn, by rw [← ptMap_comp, e]⟩

end OAI.NumberTheory.Langlands.AG.GD
