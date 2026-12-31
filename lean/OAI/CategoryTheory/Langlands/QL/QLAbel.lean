module

public import OAI.NumberTheory.Langlands.AFBasic

/-! Cokernel lemmas used by quotient loss calculus. -/

public section

namespace OAI.CategoryTheory.Langlands.QL

open NumberTheory.Langlands

open scoped Ac

variable {C : Ac} [Abel C]
variable {X Y Z : C}

/-- Generic cokernel short exact sequence. -/
theorem shortQuot (g : Mor X Y) (U : Sb X) (V : Sb Y) (h : g.pull V = U) :
    ∃ (f : Mor U.quot V.quot) (k : Mor V.quot (g.range ⊔ V).quot), ShortExactA f k := by
  subst U
  have hg : g.Sends (g.pull V) V := Mor.sends_iff_pull.mpr le_rfl
  refine ⟨hg.onQuot, Sb.quotOfLE le_sup_right, ?_, ?_, Sb.quotOfLE_epic _⟩
  · rw [Mor.monic_iff]
    intro x
    obtain ⟨x, rfl⟩ := (g.pull V).proj_epic x
    rw [hg.proj_onQuot_apply, Sb.proj_eq_zero, Sb.proj_eq_zero]
    exact id
  intro y
  constructor
  · obtain ⟨y, rfl⟩ := V.proj_epic y
    rw [← Mor.seq_apply, Sb.proj_quotOfLE, Sb.proj_eq_zero]
    rintro ⟨_, ⟨x,rfl⟩, z,hz,rfl⟩
    refine ⟨(g.pull V).proj x, ?_⟩
    rw [hg.proj_onQuot_apply, Mor.map_add, Sb.proj_eq_zero.mpr hz, add_zero]
  · rintro ⟨x,rfl⟩
    obtain ⟨x,rfl⟩ := (g.pull V).proj_epic x
    rw [hg.proj_onQuot_apply, ← Mor.seq_apply, Sb.proj_quotOfLE, Sb.proj_eq_zero]
    exact (le_sup_left (a := g.range)) ⟨x, rfl⟩

theorem shortComposite (f : Mor X Y) (g : Mor Y Z)
    (U : Sb Y) (V : Sb Z) (h : g.pull V = U) :
    ∃ (i : Mor (f.range ⊔ U).quot ((f ≫ₐ g).range ⊔ V).quot)
      (p : Mor ((f ≫ₐ g).range ⊔ V).quot (g.range ⊔ V).quot), ShortExactA i p := by
  have hr : (f ≫ₐ g).range ≤ g.range := by
    rw [Mor.range_seq, ← Mor.push_top g]
    exact g.push_mono le_top
  rw [show g.range ⊔ V = g.range ⊔ ((f ≫ₐ g).range ⊔ V) by
    rw [← sup_assoc, sup_eq_left.mpr hr]]
  exact
    shortQuot g (f.range ⊔ U) ((f ≫ₐ g).range ⊔ V)
      (by rw [Mor.range_seq, Mor.pull_sup_push, h])

theorem bipIso (S : Sb X) (T : Sb Y) :
    Nonempty (IsoA (S.prod T).quot (bip S.quot T.quot)) :=
  ⟨(S.prod T).proj_epic.iso (bip.epic_map S.proj_epic T.proj_epic)
    (by simp [bip.ker_map])⟩

variable {D : Ac} [Abel D] {F : AF C D}

theorem mapIso (h : F.RightExact) (f : Mor X Y) (V : Sb Y) :
    Nonempty (IsoA ((F.map f).range ⊔ F.sub V).quot (F (f.range ⊔ V).quot)) := by
  rw [← h.sub_range, ← h.sub_sup]
  exact ⟨(h.quotComp_isIso _).iso⟩
end OAI.CategoryTheory.Langlands.QL
