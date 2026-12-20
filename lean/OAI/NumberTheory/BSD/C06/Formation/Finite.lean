module

public import OAI.NumberTheory.BSD.C06.Formation.Ideal
public import OAI.NumberTheory.BSD.C06.Frame.Symmetrize
import OAI.NumberTheory.BSD.C06.Poly.Change
import OAI.NumberTheory.BSD.AG.Widths.Rename

/-! # Formation: finite blocks -/

noncomputable section

namespace OAI.NumberTheory.BSD.C06.Frame.FormationProof

open RankCircuits.EC (Geo)
open ShaFiniteness ShaFiniteness.Stage
open Pattern
open Filter

variable {E : Geo} {R : RankStage} {A : R.C.Obj}
variable {u v : Pattern Unit} {r : ℝ}

@[expose] public def Rich (E : Geo) (R : RankStage) (r : ℝ) (u : Pattern Unit) : Prop :=
  ∃ (A : R.C.Obj) (m : Model E R u.scope A), Ideal r u 1 m.euler

def Shape (c : Color) (n : ℕ) (u : Pattern Unit) : Prop :=
  (∀ e ∈ u.bare, e.a.color = c) ∧ n ≤ (u.pool c).card

lemma diagVal_bare (u : Pattern Unit) (x : Axis → ℝ) :
    diagVal u x = ∏ e ∈ u.bare, (x e.a + x e.b) := by
  rw [bare, Finset.prod_image u.edge_inj]; rfl

lemma start (h : Input E R) : ∃ r, r < 1 ∧ ∀ c n, ∃ u, Shape c n u ∧ Rich E R r u := by
  obtain ⟨δ, hδ, h⟩ := h
  refine ⟨1 - δ, sub_lt_self _ hδ, fun c n => ?_⟩
  obtain ⟨s, card, cols, d, mod⟩ := h c n
  let u := ofSet s d
  have bare : u.bare = s := bare_ofSet ..
  have pool : u.pool c = s := by rw [Pattern.pool, bare]; exact Finset.filter_true_of_mem cols
  refine ⟨u, ⟨by rw [bare]; exact cols, by rw [pool]; exact card⟩, ?_⟩
  have us : u.scope = s.biUnion Edge.scope := scope_ofSet ..
  rw [← us] at mod
  obtain ⟨F, lin, pd, diag, score⟩ := mod
  refine ⟨_, ⟨F, u.allDiv, pd, lin, .refl _⟩, ?_⟩
  change Ideal _ _ _ F.volEuler
  refine ⟨fun x => by rw [one_mul, diagVal_bare, bare, diag], ?_⟩
  intro a b ha hb ne _
  rw [bare] at ha hb
  have hp := score a ha b hb ne
  exact ⟨hp.1, fun hc => by rw [one_mul]; exact hp.2 ((cols a ha).symm.trans hc)⟩

variable [Maker]

public lemma Ideal.vol {s : ℝ} {m : Model E R u.scope A}
    (h : Ideal r u s m.euler) : A.vol = s :=
  (Maker.default_val m).symm.trans h.dflt_val

public lemma Ideal.diagonal {s : ℝ} {m : Model E R u.scope A}
    (h : Ideal r u s m.euler) : Tape.Diagonal u m :=
  fun x => by rw [h.vol]; exact h.diag x

public lemma Ideal.position {s : ℝ} {m : Model E R v.scope A} {f : Axis → Axis}
    (h : Ideal r v s m.euler) (hf : Renames u.scope f) (le : u.rename f ≤ v) :
    ∃ p : Model E R u.scope A,
      Ideal r u s p.euler ∧
      ∀ e : Edge, e.scope ⊆ u.scope → p.profile e = m.profile (e.rename f) := by
  obtain ⟨p, _, sp, fit⟩ := Maker.place m h.diagonal hf le
  refine ⟨p, h.place hf le (fun W _ => ?_), fit⟩
  rw [← EP.shift_apply, sp, EP.pre_star hf.realSubst hf.star_realSubst, EP.shift_apply]

public lemma Rich.scale (h : Rich E R r u) (c : ℝ) (hc : 0 < c) :
    ∃ (A : R.C.Obj) (m : Model E R u.scope A), Ideal r u c m.euler := by
  obtain ⟨_, m, hm⟩ := h
  obtain ⟨B, p, _, hp⟩ := Maker.scale m c hc
  exact ⟨B, p, by rw [hp]; simpa only [mul_one] using hm.scale hc.le⟩

lemma Rich.rename (h : Rich E R r u) {f : Axis → Axis} (hf : Renames u.scope f) :
    Rich E R r (u.rename f) := by
  obtain ⟨A, m, hm⟩ := h
  obtain ⟨p, hp, _⟩ := hm.position (by rw [scope_rename hf]; exact hf.inv) (rename_inv hf).le
  exact ⟨A, p, hp⟩

omit [Maker] in
lemma Shape.rename {c n} (h : Shape c n u) {f : Axis → Axis} (hf : Renames u.scope f) :
    Shape c n (u.rename f) := by
  refine ⟨?_, by rw [card_pool_rename hf]; exact h.2⟩
  rw [bare_rename hf]
  intro e he
  obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
  exact (Edge.rename_color (hf.mono (bare_scope he'))).trans (h.1 e' he')

lemma Rich.union (h : Rich E R r u) (k : Rich E R r v)
    (d : Disjoint u.scope v.scope)
    (apart : ∀ a ∈ u.bare, ∀ b ∈ v.bare, a.a.color ≠ b.a.color) :
    Rich E R r (u ∪ v) := by
  obtain ⟨_, m, hm⟩ := h
  obtain ⟨_, n, hn⟩ := k
  obtain ⟨p, _, sp⟩ := Maker.pair m n hm.diagonal hn.diagonal d
  exact ⟨_, p, hm.union hn d apart sp⟩

public lemma blocks (h : Input E R) :
    ∃ r, r < 1 ∧ ∀ n : ℕ, ∃ u, Rich E R r u ∧ ∀ c, n ≤ (u.pool c).card := by
  obtain ⟨r, hr, h⟩ := start h
  refine ⟨r, hr, fun n => ?_⟩
  obtain ⟨u, su, hu⟩ := h .E n
  obtain ⟨v, sv, hv⟩ := h .M n
  obtain ⟨f, hf, d⟩ := exists_fresh_rename u.scope v.scope
  rw [← scope_rename hf] at d
  have su' := su.rename hf
  refine ⟨_, (hu.rename hf).union hv d (fun a ha b hb => by rw [su'.1 a ha, sv.1 b hb]; simp), ?_⟩
  intro c
  cases c
  · exact su'.2.trans (Finset.card_le_card (pool_mono (le_union_left d) _))
  · exact sv.2.trans (Finset.card_le_card (pool_mono (le_union_right d) _))

end OAI.NumberTheory.BSD.C06.Frame.FormationProof
