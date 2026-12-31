module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Hall
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Chrono

/-!
# Moving a predicate through a tempo band

At a stage of a mission, there is a fastest terminal card `a`. We'll
transport kernel initialization from the deck `{a}` to any eligible
deck, then similarly the initialization at a smaller rate to any other
deck.

The method is to adjoin a full palette card using a hybrid of the
deck's last tempo and the fastest one. This works even if some lanes
don't see the full palette.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo

open LatticeModifications Supply Travel
open scoped Classical

variable {I : Type} {U : UFrame I} {S : Theme I}
variable {β : TempoBand U} {F G : Face} {A : S.Patch}

variable {d e : Deck U} {m n : S.Records}

private theorem addCard (h : Hall β F G d) {b : Card U}
    (fresh : b.name ∉ d.image Card.name)
    (sh : b.shape = F) (time : β.time b.tempo)
    (edges : ∀ c ∈ d, (b ≤ c ∨ c ≤ b) ∧ b.tempo.design.hi ≤ c.tempo.regime.lo ∧
      c.tempo.design.hi ≤ b.tempo.regime.lo) :
    Hall β F G (insert b d) where
  nonempty := Finset.insert_nonempty ..
  all c hc := (Finset.mem_insert.mp hc).elim (by rintro rfl; exact time) (h.all c)
  covers c hc := by
    rcases Finset.mem_insert.mp hc with rfl|hc
    · rw [sh]; exact h.toUnder.covered h.covers
    · exact h.covers c hc
  sub c hc := (Finset.mem_insert.mp hc).elim (by rintro rfl; rw [sh]) (h.sub c)
  shape c hc := by
    rcases Finset.mem_insert.mp hc with rfl|hc
    · obtain ⟨k,hk⟩ := h.nonempty
      rw [sh]
      exact (h.shape k hk).mono (h.sub k hk)
    · exact h.shape c hc
  valid := {
    tempo := fun c hc => (Finset.mem_insert.mp hc).elim (by rintro rfl; exact β.valid time)
      (h.valid.tempo c)
    names := by
      intro x hx0 y hy e
      rcases Finset.mem_insert.mp hx0 with rfl|hx <;> rcases Finset.mem_insert.mp hy with rfl|hy
      · rfl
      · exact False.elim (fresh (e.symm ▸ Finset.mem_image_of_mem _ hy))
      · exact False.elim (fresh (e ▸ Finset.mem_image_of_mem _ hx))
      · exact h.valid.names hx hy e
    sep := by
      intro x hx0 y hy
      rcases Finset.mem_insert.mp hx0 with rfl|hx <;> rcases Finset.mem_insert.mp hy with rfl|hy
      · exact (β.valid time).separated
      · exact (edges _ hy).2.1
      · exact (edges _ hx).2.2
      · exact h.valid.sep _ hx _ hy
    chain := by
      intro x hx0 y hy
      rcases Finset.mem_insert.mp hx0 with rfl|hx <;> rcases Finset.mem_insert.mp hy with rfl|hy
      · exact Or.inl le_rfl
      · exact (edges _ hy).1
      · exact (edges _ hx).1.symm
      · exact h.valid.chain _ hx _ hy
  }

private theorem relay {a : Card U} (sh : a.shape = F)
    (f : Hall β F G ({a} : Deck U)) (h : Hall β F G d)
    (endAt : ∀ c ∈ d, c.tempo ≤ a.tempo) :
    ∃ b : Card U, b ∉ d ∧ b ≠ a ∧
      Hall β F G (insert b d) ∧ Hall β F G (insert b {a}) := by
  obtain ⟨N,hn⟩ := Infinite.exists_notMem_finset (insert a.name (d.image Card.name))
  have last := h.valid.last_mem h.nonempty
  let b : Card U := ⟨hybrid d.last.tempo a.tempo,F,N⟩
  have fresh : b.name ∉ d.image Card.name := fun e ↦ hn (Finset.mem_insert_of_mem e)
  have diff : b.name ≠ a.name := fun e ↦ hn (Finset.mem_insert.mpr (.inl e))
  have ft := f.all _ (Finset.mem_singleton_self a)
  have le := endAt _ last
  have time : β.time b.tempo := β.mix (h.all _ last) ft le
  refine ⟨b, fun e => fresh (Finset.mem_image_of_mem _ e),
    ne_of_apply_ne Card.name diff, addCard h fresh rfl time ?_,
    addCard f (by simpa using diff) rfl time ?_⟩
  · intro c hc
    refine ⟨.inr ⟨⟨(h.valid.le_last hc).1.1, (endAt c hc).2⟩, h.sub _ hc⟩,
      h.valid.sep _ last _ hc, le_trans (h.valid.tempo _ hc).separated ?_⟩
    exact Tick.lo_le (endAt c hc).2
  · intro c hc
    rcases Finset.mem_singleton.mp hc with rfl
    refine ⟨.inl ⟨⟨le.1,le_rfl⟩, ?_⟩, (β.valid time).separated, (β.valid ft).separated⟩
    rw [sh]

variable [Theme.GrowLaw]

/-- Can deploy at each deck in scope, and the verdict propagates through
inclusions preserving old plans. -/
structure Uniform (β : TempoBand U) (F G : Face) (A : S.Patch)
    (P : Deck U → S.Records → Prop) : Prop where
  can {d : _} : Hall β F G d → Agenda.Can A.agenda d
  step {d e : _} {m n : _} : Here β F G A d m → Here β F G A e n →
    d ⊆ e → Theme.Agree d m n → (P d m ↔ P e n)

variable {P : Deck U → S.Records → Prop}

private lemma alongside (p : Uniform β F G A P)
    (hm : Here β F G A d m) (hn : Here β F G A e n)
    (apart : Disjoint d e) {r} (h : Hall β F G r) (i : d ⊆ r) (j : e ⊆ r) :
    P d m ↔ P e n := by
  have cal := Theme.GrowLaw.extend h.valid h.nonempty (p.can h) {(d,m),(e,n)}
  obtain ⟨k,ok,ag⟩ := cal
    (by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro _ (rfl|rfl)
      · exact ⟨i,hm.nonempty,hm.ok.toOK⟩
      · exact ⟨j,hn.nonempty,hn.ok.toOK⟩)
    (by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro _ (rfl|rfl) _ (rfl|rfl) ⟨z,hz⟩
      · exact (Theme.agree_equivalence _).refl _
      · exact False.elim ((Finset.disjoint_iff_ne.mp apart)
          _ (Finset.mem_inter.mp hz).1 _ (Finset.mem_inter.mp hz).2 rfl)
      · exact False.elim ((Finset.disjoint_iff_ne.mp apart)
          _ (Finset.mem_inter.mp hz).2 _ (Finset.mem_inter.mp hz).1 rfl)
      · exact (Theme.agree_equivalence _).refl _)
  exact (p.step hm (show Here β F G A r k from ⟨h,ok⟩) i (ag (d,m) (by simp))).trans
      (p.step hn (show Here β F G A r k from ⟨h,ok⟩) j (ag (e,n) (by simp))).symm

theorem Uniform.iff (p : Uniform β F G A P)
    (h : Here β F G A d m) {a : Card U} (sh : a.shape = F)
    (f : Here β F G A {a} n) (fast : ∀ t, β.time t → t ≤ a.tempo) :
    P d m ↔ P {a} n := by
  obtain ⟨b,fresh,diff,left,right⟩ := relay sh f.toHall h.toHall
    fun _ hc => fast _ (h.all _ hc)
  have sub : ({b} : Deck U) ⊆ insert b d := by simp
  have hb : Hall β F G {b} :=
    ⟨left.toOver.subset sub (by simp), fun c hc => left.covers c (sub hc)⟩
  obtain ⟨k,ok,_⟩ := Theme.GrowLaw.extend hb.valid hb.nonempty (p.can hb) ∅
    (by simp) (by simp)
  have hk : Here β F G A {b} k := ⟨hb,ok⟩
  exact (alongside p h hk (by simpa using fresh) left (Finset.subset_insert ..) sub).trans
    (alongside p hk f (by simpa using diff) right (by simp) (Finset.subset_insert ..))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo
