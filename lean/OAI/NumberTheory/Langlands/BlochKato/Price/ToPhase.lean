module

public import OAI.NumberTheory.Langlands.BlochKato.Price.PhaseAPI
public import OAI.NumberTheory.Langlands.BlochKato.Price.InflateAPI
import OAI.NumberTheory.Langlands.BlochKato.Price.Attach
import OAI.NumberTheory.Langlands.BlochKato.Price.Ultra.Limit.Embedding
import OAI.NumberTheory.Langlands.BlochKato.Price.Room.Successive
import OAI.NumberTheory.Langlands.BlochKato.Price.Compact
import OAI.NumberTheory.Langlands.BlochKato.Price.Limit
import OAI.NumberTheory.Langlands.BlochKato.Price.ProfileProof

/-!
# Phase realization by successive extensions

Derive the phase API; also coherent domination.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price

open Filter
open scoped Classical

attribute [local instance] profileAPI ultraAPI

lemma directed_patches {I : Type} (s : Set I) :
    IsDirectedOrder {p : Finset I // Active s p} := by
  constructor
  intro p q
  have u : Active s (p.1 ∪ q.1) :=
    ⟨p.2.1.mono Finset.subset_union_left, by
      rw [Finset.coe_union]; exact Set.union_subset p.2.2 q.2.2⟩
  exact ⟨⟨_, u⟩, Finset.subset_union_left, Finset.subset_union_right⟩

lemma nonempty_patches {I : Type} {s : Set I} (ne : s.Nonempty) :
    Nonempty {p : Finset I // Active s p} :=
  ⟨⟨{ne.choose}, by simp, by simpa using ne.choose_spec⟩⟩

variable {k I : Type} [NormedField k] [IsUltrametricDist k]
  {s : Set I} {φ : Profile k I}
variable [HomeAPI] [GlueAPI]

theorem Room.make_perfect (C : Room k s) (ne : s.Nonempty) :
    ∃ D : Room k s, D.Perfect ∧ C.Embeds D := by
  let goal (p : {p : Finset I // Active s p}) (D : Room k s) :=
    (D.profile.cut p.1).Phase p.1 ∧
    ∀ t : Test k I, t.On p.1 → t.Q ≠ 0 → D.Attains t p.1
  have step (p : {p : Finset I // Active s p}) (D : Room k s) :
      ∃ E : Room k s, D.Embeds E ∧ ∀ F : Room k s, E.Embeds F → goal p F := by
    obtain ⟨φ, h, le⟩ := HomeAPI.home D p.2
    obtain ⟨A, eq⟩ := h.realized
    obtain ⟨B, -, e, rich⟩ := A.enrich p.2.1
    subst φ
    rw [e] at h le
    obtain ⟨E, l, r⟩ := attach_common (D := B) p.2.2 p.2.1 h.realized le le_rfl
    refine ⟨E, l, fun F f => ?_⟩
    have m := r.trans f
    have eq := h.fixed p.2 F m.profile
    refine ⟨eq ▸ h, fun t ht hq => ProfileAPI.attains m.choose ht (rich ht hq) ?_⟩
    rw [← eq, Profile.cut_of ht]
  obtain ⟨D, emb, solved⟩ := successive ne C Embeds Embeds.refl Embeds.trans
    (fun h => ⟨h.choose⟩)
    (fun _ _ _ L _ => L.embeds) goal
    (fun p D _ => step p D)
  exact ⟨D, ⟨⟨ne, D.profile_cut, fun hp => (solved ⟨_, hp⟩).1⟩,
    fun hp => (solved ⟨_, hp⟩).2 _⟩, emb⟩

/-- Given a room realizing a phase space, attach prescribed rooms
one at a time; the phases remain locked. -/
theorem Room.ship {D : Room k s} (h : D.profile.Space s)
    {J : Type} {t : J → Set I} (C : ∀ j, Room k (t j))
    (ne : ∀ j, (t j).Nonempty) (sub : ∀ j, t j ⊆ s)
    (le : ∀ j, (C j).profile ≤ D.profile) :
    ∃ E : Room k s, D.Embeds E ∧ ∀ j, (C j).Embeds E := by
  refine successive h.nonempty D Embeds Embeds.refl Embeds.trans
    (fun e => ⟨e.choose⟩) (fun _ _ _ L _ => L.embeds)
    (fun j => Embeds (C j)) ?_
  intro j A emb
  have eq : A.profile = D.profile := by
    simpa [A.profile_cut] using h.fixed subset_rfl A emb.profile
  have m : A.Match (C j) := by
    intro p hp
    exact ⟨_, h.phase ⟨hp.1, hp.2.trans Set.inter_subset_left⟩, by rw [eq],
      Profile.cut_mono (le j) p⟩
  have joint : ∃ E : Room k (s ∪ t j), A.Embeds E ∧ (C j).Embeds E := by
    obtain ⟨E, l, r, -⟩ := GlueAPI.glue
      (by rw [Set.inter_eq_self_of_subset_right (sub j)]; exact ne j) m
    exact ⟨E, l, r⟩
  rw [Set.union_eq_self_of_subset_right (sub j)] at joint
  obtain ⟨E, l, r⟩ := joint
  exact ⟨E, l, fun _ => r.trans⟩

variable [InflateAPI]

namespace Profile

public theorem coherent (ne : s.Nonempty)
    (h : ∀ p, Active s p → (φ.cut p).Realized p) :
    ∃ F : Room k s, F.Perfect ∧ φ.cut s ≤ F.profile := by
  let P := {p : Finset I // Active s p}
  choose C eq using fun p : P => h _ p.2
  -- Embed all the factors on any given patch
  have step (p : P) : ∃ D : Room k s, ∀ q : P, q ≤ p → (C q).Embeds D := by
    obtain ⟨ψ, phase, le⟩ := HomeAPI.home (C p) ⟨p.2.1, subset_rfl⟩
    obtain ⟨R, rfl⟩ := phase.realized
    rw [Room.profile_cut] at le
    obtain ⟨E, -, f⟩ := Room.ship (phase.isSpace p.2.1)
      (fun q : Set.Iic p => C q.1) (fun q => q.1.2.1) (fun q => q.2) (by
        intro q
        refine le_trans ?_ le
        rw [eq q.1, ← cut_cut_of φ (show (↑q.1.1 : Set I) ⊆ ↑p.1 from q.2), ← eq p]
        exact cut_le (C p).profile_nonneg _)
    obtain ⟨D, g⟩ := InflateAPI.inflate E p.2.1 p.2.2
    exact ⟨D, fun q hq => (f ⟨q, hq⟩).trans g⟩
  -- Thus embed them all together
  have : IsDirectedOrder P := directed_patches s
  have : Nonempty P := nonempty_patches ne
  choose D emb using step
  let U : Ultrafilter P := Ultrafilter.of atTop
  have high (q : P) : ∀ᶠ p in U, (C q).Embeds (D p) :=
    Ultrafilter.of_le atTop ((eventually_ge_atTop q).mono fun p => emb p q)
  obtain ⟨E, ⟨L⟩⟩ := UltraAPI.limit ne U D (by
    intro a ha b hb
    let q : P := ⟨{a, b}, by simp, by simp [Set.insert_subset_iff, ha, hb]⟩
    exact ⟨_, (high q).mono fun _ e => (e.choose.width subset_rfl).le⟩)
  -- Now perfect; the phase will dominate the coherent family
  obtain ⟨F, perf, f⟩ := E.make_perfect ne
  refine ⟨F, perf, ?_⟩
  rw [← F.profile_cut]
  refine cut_le_cut ne fun p hp => ?_
  rw [← (eq ⟨p, hp⟩ : (C _).profile = φ.cut p)]
  exact le_cut (C _).profile_cut (((L.embeds (high _)).trans f).profile)

theorem Space.perfect (h : φ.Space s) :
    ∃ C : Room k s, C.Perfect ∧ C.profile = φ := by
  obtain ⟨C, p, le⟩ := coherent h.nonempty (fun _ hp => (h.phase hp).realized)
  rw [h.cut] at le
  exact ⟨C, p, (h.eq p.space le).symm⟩

theorem Space.toPhase (h : φ.Space s) : φ.Phase s := by
  obtain ⟨C, -, eq⟩ := h.perfect
  refine ⟨⟨C, eq⟩, ?_⟩
  rintro _ ⟨R, rfl⟩ le
  rw [← R.profile_cut, h.fixed subset_rfl R le]

theorem Space.simultaneous_attach (h : φ.Space s)
    {J : Type} {t : J → Set I} (C : ∀ j, Room k (t j))
    (ne : ∀ j, (t j).Nonempty) (sub : ∀ j, t j ⊆ s)
    (le : ∀ j, (C j).profile ≤ φ) :
    ∃ D : Room k s, D.profile = φ ∧ ∀ j, (C j).Embeds D := by
  obtain ⟨R, rfl⟩ := h.toPhase.realized
  obtain ⟨D, emb, e⟩ := Room.ship h C ne sub le
  exact ⟨D, (h.toPhase.eq ⟨D, rfl⟩ emb.profile).symm, e⟩

end Profile

public theorem derivePhase : PhaseAPI where
  phase_iff _ := ⟨fun h => h.isSpace ‹_›, fun h => h.toPhase⟩
  perfect := Room.make_perfect
  realize h := h.perfect
  simultaneous h := h.simultaneous_attach
  amalgamate := by
    intro k I _ _ s t C D h h' ov eq
    -- glue the rooms
    have common := (h.face Set.inter_subset_left ov).toPhase.realized
    obtain ⟨R, l, r, w⟩ := GlueAPI.glue ov
      (Room.Match.of_common (C := C) (D := D) common le_rfl eq.ge)
    -- now upgrade
    obtain ⟨E, perf, u⟩ := R.make_perfect (h.nonempty.mono Set.subset_union_left)
    refine ⟨E, perf.space,
      h.fixed Set.subset_union_left E (l.trans u).profile,
      h'.fixed Set.subset_union_right E (r.trans u).profile, ?_⟩
    rintro p q rfl rfl
    rw [u.choose.width (by simp)]
    exact w p q rfl rfl

end OAI.NumberTheory.Langlands.BlochKato.Price
