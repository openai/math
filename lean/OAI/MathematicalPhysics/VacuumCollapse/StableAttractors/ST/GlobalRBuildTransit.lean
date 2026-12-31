module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalBoundary
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoEnd
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoGluePiece
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalCalculus
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalMapping
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalCompact
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoGlueRelative

/-!
# Pieces in series

Tools to treat a pair of relatively closed pieces joined on
a spacelike seam, with one-way crossing. For building the physical
regions of V R2.

* `Peel`: one-way crossing, from left to right.
* `Ascent`: clocks or monotone functions along causal paths.
* `Run`: causal paths with no endpoint in the given direction
  (typically `botOf` or `topOf`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST

set_option autoImplicit false
public section
noncomputable section

open Set Filter Topology

/-- The local condition `shut` in the left piece implies `forward`
in the union by last entry to the left piece. We get `shut` by
maximization of a left strict clock on the overlap (`Ascent.cut`). -/
structure Peel (S : ST) (L R : Set S) : Prop where
  left : RelClosed S.pts L
  right : RelClosed S.pts R
  shut : ∀ ⦃p q⦄, p ∈ R → S.LeIn L p q → q ∈ R

/-- Use P = True if a strict clock is wanted, False otherwise. -/
structure Ascent (S : ST) (P : Prop) (D : Set S) (f : S → ℝ) : Prop where
  cont : ContinuousOn f D
  cmp : ∀ ⦃p q⦄, S.LeIn D p q → f p ≤ f q ∧ (P → f p = f q → p = q)

variable {S T : ST} {L R D : Set S} {p q : S} {I : Set ℝ} {x : ℝ → S}
  {f g : S → ℝ} {P : Prop}

namespace Peel

variable (h : S.Peel L R)
include h

private theorem crossing (hp : p ∈ S.pts) (he : p ∈ closure ((L ∪ R) \ L))
    (hl : p ∈ closure L) : p ∈ L ∧ p ∈ R :=
  have sub : (L ∪ R) \ L ⊆ R := fun _ h => h.1.resolve_left h.2
  ⟨h.left.of_closure hp hl, h.right.of_closure hp (closure_mono sub he)⟩

theorem forward (hp : p ∈ R) (hpq : S.LeIn (L ∪ R) p q) : q ∈ R := by
  rcases hpq.right_mem with hl | hr
  · obtain ⟨x, hx, hm, rfl, rfl⟩ := hpq
    by_cases m : MapsTo x (Icc 0 1) L
    · exact h.shut hp ⟨x, hx, m, rfl, rfl⟩
    obtain ⟨t, ht, he, hl, leg⟩ := last_entry hx.cont hm hl m
    obtain ⟨hl, hr⟩ := h.crossing (hx.maps ht) he hl
    refine h.shut hr (hx.leIn ht.2 (Icc_subset_Icc ht.1 le_rfl) ?_)
    intro u hu
    rcases hu.1.eq_or_lt with rfl | htu
    · exact hl
    · exact leg ⟨htu, hu.2⟩
  · exact hr

theorem path_right (hp : p ∈ R) (hpq : S.LeIn (L ∪ R) p q) : S.LeIn R p q :=
  hpq.shrink fun _ hl _ => h.forward hp hl

theorem path_left (hq : q ∉ R) (hpq : S.LeIn (L ∪ R) p q) : S.LeIn L p q :=
  hpq.shrink fun _ _ hr => hr.left_mem.resolve_right (fun hp => hq (h.forward hp hr))

theorem split (hpq : S.LeIn (L ∪ R) p q) :
    S.LeIn L p q ∨ S.LeIn R p q ∨ ∃ r, S.LeIn L p r ∧ S.LeIn R r q := by
  rcases hpq.left_mem with hl | hr
  · obtain ⟨x, hx, hm, rfl, rfl⟩ := hpq
    by_cases m : MapsTo x (Icc 0 1) L
    · exact .inl ⟨x, hx, m, rfl, rfl⟩
    obtain ⟨t, ht, he, hl, leg⟩ := first_exit hx.cont hm hl m
    obtain ⟨hl, hr⟩ := h.crossing (hx.maps ht) he hl
    have sub := Icc_subset_Icc ht.1 (le_refl (1 : ℝ))
    refine .inr (.inr ⟨_, hx.leIn ht.1 (Icc_subset_Icc le_rfl ht.2) ?_,
      h.path_right hr (hx.leIn ht.2 sub fun _ hu => hm (sub hu))⟩)
    intro u hu
    rcases hu.2.eq_or_lt with rfl | hut
    · exact hl
    · exact leg ⟨hu.1, hut⟩
  · exact .inr (.inl (h.path_right hr hpq))

theorem future_tail (hx : S.Causal x I) (hi : I.OrdConnected) (hm : MapsTo x I (L ∪ R)) :
    (∀ᶠ t in topOf I, x t ∈ L) ∨ ∀ᶠ t in topOf I, x t ∈ R := by
  by_cases m : MapsTo x I L
  · exact .inl (by filter_upwards [self_mem_topOf] with t using @m t)
  obtain ⟨t, ht, hn⟩ : ∃ t ∈ I, x t ∉ L := by simpa [MapsTo] using m
  right
  filter_upwards [self_mem_topOf, eventually_ge_topOf ht] with u hu htu
  have sub := hi.out ht hu
  exact h.forward ((hm ht).resolve_left hn) (hx.leIn htu sub fun _ hv => hm (sub hv))

theorem past_tail (hx : S.Causal x I) (hi : I.OrdConnected) (hm : MapsTo x I (L ∪ R)) :
    (∀ᶠ t in botOf I, x t ∈ L) ∨ ∀ᶠ t in botOf I, x t ∈ R := by
  by_cases m : MapsTo x I R
  · exact .inr (by filter_upwards [self_mem_botOf] with t using @m t)
  obtain ⟨t, ht, hn⟩ : ∃ t ∈ I, x t ∉ R := by simpa [MapsTo] using m
  left
  filter_upwards [self_mem_botOf, eventually_le_botOf ht] with u hu hut
  have sub := hi.out hu ht
  exact (h.path_left hn (hx.leIn hut sub fun _ hv => hm (sub hv))).left_mem

end Peel

namespace Ascent

theorem congr (hf : S.Ascent P D f) (he : EqOn g f D) : S.Ascent P D g :=
  ⟨hf.cont.congr he, fun p q l => by rw [he l.left_mem, he l.right_mem]; exact hf.cmp l⟩

theorem strong (hf : S.Ascent True S.pts f) (hs : S.Regular 1) (hl : S.LC) : S.Strong :=
  strong_of_time hs hl hf.cont fun _ _ l ne =>
    lt_of_le_of_ne (hf.cmp l).1 (fun e => ne ((hf.cmp l).2 trivial e))

theorem of_tempo (hs : S.Regular 1) (hc : ContinuousOn f S.pts)
    (ht : ∀ p ∈ S.pts, S.TempoAt f p) : S.Ascent True S.pts f :=
  ⟨hc, fun _ _ l => ⟨l.tempo ht, fun _ e => by_contra fun ne => (l.strict hs ht ne).ne e⟩⟩

private theorem cont' (hf : S.Ascent P D f) (hc : RelClosed S.pts D) (hp : p ∈ S.pts) :
    ContinuousWithinAt f D p := by
  rcases eq_or_ne (𝓝[D] p) ⊥ with h | h
  · rw [ContinuousWithinAt, h]; exact tendsto_bot
  · exact hf.cont p (hc.of_closure hp (mem_closure_iff_nhdsWithin_neBot.mpr ⟨h⟩))

theorem union (h : S.Peel L R) (hl : S.Ascent P L f) (hr : S.Ascent P R f) :
    S.Ascent P (L ∪ R) f where
  cont _ hp :=
    have pt := (h.left.union h.right).mem hp
    continuousWithinAt_union.mpr ⟨hl.cont' h.left pt, hr.cont' h.right pt⟩
  cmp _ _ l := by
    rcases h.split l with m | m | ⟨r, a, b⟩
    · exact hl.cmp m
    · exact hr.cmp m
    · obtain ⟨a₁, a₂⟩ := hl.cmp a
      obtain ⟨b₁, b₂⟩ := hr.cmp b
      exact ⟨a₁.trans b₁, fun h e =>
        (a₂ h (a₁.antisymm (b₁.trans e.ge))).trans (b₂ h (b₁.antisymm (e.ge.trans a₁)))⟩

/-- Paste clocks across a peel interface. -/
theorem paste (h : S.Peel L R) (hl : S.Ascent P L f) (hr : S.Ascent P R g)
    (he : EqOn f g (L ∩ R)) :
    ∃ u, S.Ascent P (L ∪ R) u ∧ EqOn u f L ∧ EqOn u g R := by
  classical
  let u (p : S) := if p ∈ L then f p else g p
  have e : EqOn u f L := fun _ hp => ite_eq_left hp
  have e' : EqOn u g R := by
    intro p hp
    by_cases h : p ∈ L
    · exact (e h).trans (he ⟨h, hp⟩)
    · exact ite_eq_right h
  exact ⟨u, union h (hl.congr e) (hr.congr e'), e, e'⟩

theorem image (hf : S.Ascent P S.pts f) {i : S → T} (hi : S.IsoEmb T i)
    (hs : S.Regular 1) (ht : T.Regular 1) :
    ∃ g, T.Ascent P (i '' S.pts) g ∧ ∀ p ∈ S.pts, g (i p) = f p := by
  let g := Function.extend (fun p : S.pts => i p) (fun p => f p) (fun _ => 0)
  have inj : Function.Injective (fun p : S.pts => i p) :=
    fun p q e => Subtype.ext (hi.emb.inj p.property q.property e)
  have e (p : S) (hp : p ∈ S.pts) : g (i p) = f p := inj.extend_apply _ _ ⟨p, hp⟩
  refine ⟨g, ⟨?_, ?_⟩, e⟩
  · rintro _ ⟨p, hp, rfl⟩
    rw [ContinuousWithinAt, ← hi.emb.relEmbedding.map_nhdsWithin hp, e p hp, tendsto_map'_iff]
    apply (hf.cont p hp).congr'
    filter_upwards [self_mem_nhdsWithin] with q hq using (e q hq).symm
  · intro p q l
    obtain ⟨p, hp, rfl⟩ := l.left_mem
    obtain ⟨q, hq, rfl⟩ := l.right_mem
    have l' := ((hi.coneEmb hs ht).leIn hs ht Subset.rfl hp hq).mp l
    rw [e _ hp, e _ hq]
    exact ⟨(hf.cmp l').1, fun h eq => congrArg i ((hf.cmp l').2 h eq)⟩

variable {i : S → T} {R : Set T}

theorem cut (hf : S.Ascent True S.pts f) (hs : S.Regular 1) (ht : T.Regular 1)
    (hi : S.ClosedPiece T 40 i) (hr : RelClosed T.pts R) {a : ℝ}
    (hb : ∀ x ∈ S.pts, f x ≤ a)
    (he : ∀ x ∈ S.pts, i x ∈ R → f x = a) :
    T.Peel (i '' S.pts) R := by
  refine ⟨hi.relClosed, hr, ?_⟩
  intro x y hr l
  obtain ⟨x, hx, rfl⟩ := l.left_mem
  obtain ⟨y, hy, rfl⟩ := l.right_mem
  have m := ((hi.coneEmb hs ht).leIn hs ht Subset.rfl hx hy).mp l
  obtain ⟨le, eq⟩ := hf.cmp m
  rwa [← eq trivial (le.antisymm ((hb y hy).trans_eq (he x hx hr).symm))]

theorem attach {P : Prop} {g : T → ℝ} (hf : S.Ascent P S.pts f)
    (hs : S.Regular 1) (ht : T.Regular 1)
    (hi : S.ClosedPiece T 40 i) (hp : T.Peel (i '' S.pts) R)
    (hg : T.Ascent P R g) (he : ∀ x ∈ S.pts, i x ∈ R → f x = g (i x)) :
    ∃ u, T.Ascent P (i '' S.pts ∪ R) u ∧ (∀ x ∈ S.pts, u (i x) = f x) ∧ EqOn u g R := by
  obtain ⟨w, hw, e⟩ := hf.image hi.toIsoEmb hs ht
  obtain ⟨u, hu, el, er⟩ := paste hp hw hg (by
    rintro _ ⟨⟨x, hx, rfl⟩, hr⟩
    exact (e _ hx).trans (he _ hx hr))
  exact ⟨u, hu, fun _ hx => (el ⟨_, hx, rfl⟩).trans (e _ hx), er⟩

theorem const {D : Set S} (b : ℝ) :
    S.Ascent False D (fun _ => b) :=
  ⟨continuousOn_const, fun _ _ _ => ⟨le_rfl, False.elim⟩⟩

theorem clip {D : Set S} (hf : S.Ascent False D f) (b : ℝ) :
    S.Ascent False D (fun x => min b (f x)) :=
  ⟨continuousOn_const.inf hf.cont,
    fun _ _ l => ⟨min_le_min le_rfl (hf.cmp l).1, False.elim⟩⟩

theorem offset (hf : S.Ascent True S.pts f) (b : ℝ) :
    S.Ascent True S.pts (fun x => f x + b) where
  cont := hf.cont.add continuousOn_const
  cmp _ _ l :=
    let ⟨le, eq⟩ := hf.cmp l
    ⟨by gcongr, fun h e => eq h (add_right_cancel e)⟩

end Ascent

/-! ## Paths in a piece -/

structure Run (S : ST) (x : ℝ → S) (I : Set ℝ) (l : Filter ℝ) : Prop where
  causal : S.Causal x I
  ord : I.OrdConnected
  ne : I.Nonempty
  noEnd : ¬ S.Ends x l

variable {i : S → T} {y : ℝ → T} {l : Filter ℝ}

theorem IsoEmb.ends (hi : S.IsoEmb T i) (hm : ∀ᶠ t in l, x t ∈ S.pts)
    (e : i ∘ x =ᶠ[l] y) (h : S.Ends x l) : T.Ends y l := by
  obtain ⟨p, hp, h⟩ := h
  exact ⟨i p, hi.emb.maps hp, ((hi.emb.cont p hp).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨h, hm⟩)).congr' e⟩

namespace Run

theorem lift (hy : T.Run y I l) (hl : I ∈ l) (hi : S.IsoEmb T i)
    (hs : S.Regular 1) (ht : T.Regular 1) (hm : MapsTo y I (i '' S.pts)) :
    ∃ x, S.Run x I l ∧ EqOn (i ∘ x) y I := by
  obtain ⟨x, hx, e⟩ := (hi.coneEmb hs ht).lift hs ht hy.causal hy.ne hm
  refine ⟨x, ⟨hx, hy.ord, hy.ne, fun h => hy.noEnd (hi.ends ?_ ?_ h)⟩, e⟩
  · filter_upwards [hl] using @hx.maps
  · filter_upwards [hl] using @e

theorem shrink_top {P : ℝ → Prop} (hx : S.Run x I (topOf I)) (hp : ∀ᶠ t in topOf I, P t) :
    ∃ J ⊆ I, S.Run x J (topOf J) ∧ topOf J = topOf I ∧ ∀ t ∈ J, P t := by
  obtain ⟨t, ht, h⟩ := (eventually_topOf hx.ne).mp hp
  have e := topOf_inter_Ici ht
  exact ⟨_, inter_subset_left, ⟨hx.causal.mono inter_subset_left, hx.ord.inter ordConnected_Ici,
    ⟨t, ht, le_refl t⟩, e.symm ▸ hx.noEnd⟩, e, fun u hu => h u hu.1 hu.2⟩

theorem avoids_top (hx : S.Run x I (topOf I)) (hs : S.Strong) {K}
    (hk : K ⊆ S.pts) (hc : IsCompact K) :
    ∀ᶠ t in topOf I, x t ∉ K := by
  by_contra h
  exact hx.noEnd (hs.ends_top hx.causal hx.ord self_mem_topOf
    (fun _ => eventually_ge_topOf) hk hc h)

theorem shrink_bot {P : ℝ → Prop} (hx : S.Run x I (botOf I)) (hp : ∀ᶠ t in botOf I, P t) :
    ∃ J ⊆ I, S.Run x J (botOf J) ∧ botOf J = botOf I ∧ ∀ t ∈ J, P t := by
  obtain ⟨t, ht, h⟩ := (eventually_botOf hx.ne).mp hp
  have e := botOf_inter_Iic ht
  exact ⟨_, inter_subset_left, ⟨hx.causal.mono inter_subset_left, hx.ord.inter ordConnected_Iic,
    ⟨t, ht, le_refl t⟩, e.symm ▸ hx.noEnd⟩, e, fun u hu => h u hu.1 hu.2⟩

theorem avoids_bot (hx : S.Run x I (botOf I)) (hs : S.Strong) {K}
    (hk : K ⊆ S.pts) (hc : IsCompact K) :
    ∀ᶠ t in botOf I, x t ∉ K := by
  by_contra h
  exact hx.noEnd (hs.ends_bot hx.causal hx.ord self_mem_botOf
    (fun _ => eventually_le_botOf) hk hc h)

end Run

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST
