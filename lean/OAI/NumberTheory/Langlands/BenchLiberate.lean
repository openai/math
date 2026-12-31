module

public import Mathlib.Data.Fintype.Basic
public import OAI.NumberTheory.Langlands.LatticeModifications.BenchDefs
public import OAI.NumberTheory.Langlands.StorageLiberate
public import OAI.NumberTheory.Langlands.Active.ActiveMore
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Liberating arrows

Exposing a spectator via an active isomorphism. This operation is trivial
on passive arrows. By using a handle one can do it so as to liberate all
arrows supported on one tiny region.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

namespace Active

variable {N C : Ac} [Tensor N] {F : AF N C} (A : Active F)
variable {X Y Z E : N} (u : IsoA (F (tUnit N)) (F E))

theorem openR_wl (X : N) (g : Mor (F Y) (F Z)) :
    A.openR u (A.wl X g) ≫ₐ F.map (tAssoc X Z E).hom =
    F.map (tAssoc X Y E).hom ≫ₐ A.wl X (A.openR u g) := by
  rw [openR_eq, openR_eq, Mor.seq_assoc, Mor.seq_assoc, A.wl_assoc,
    raₐ% A.w_assoc, raₐ% A.wl_assoc, ← A.wl_seq, ← A.wl_seq]

end Active

namespace LatticeModifications.Bench

variable (B : Bench)

/-- Find an active isomorphism supported in t and a given bank, which
liberates t, by composing an isomorphism with a swap handle. -/
theorem liberate {t b : B.S.Region} (ht : B.S.Tiny t) (hb : B.S.Bank b) :
    ∃ (E : B.N) (u : IsoA (B.F (tUnit B.N)) (B.F E)), B.rank E = 1 ∧
      B.s.Supports (t ⊔ b) u.hom ∧ B.s.Liberates t u := by
  obtain ⟨E, hE, g, hg⟩ := B.handles t ht
  obtain ⟨e⟩ := B.iso (B.rank_unit.trans hE.symm)
  obtain ⟨u, hu⟩ := hg.liberate e ht hb
  exact ⟨E, u, hE, hu⟩

/-- Every finite family of arrows may simultaneously be made passive by
exposing a spectator. -/
def HasSpread : Prop :=
  ∀ {ι : Type} [Fintype ι] {X Y : ι → B.N} (f : ∀ i, B.Arr (X i) (Y i)) {b : B.S.Region},
    B.S.Bank b → (∀ i, B.s.Supports b (f i)) →
    ∃ (E : B.N) (u : IsoA (B.F (tUnit B.N)) (B.F E)), B.rank E = 1 ∧
      B.s.Supports b u.hom ∧ ∀ i, ∃ g, B.F.map g = B.A.openR u (f i)

variable {B}

theorem HasSpread.one (h : B.HasSpread) {X Y : B.N} {f : B.Arr X Y} {b}
    (hb : B.S.Bank b) (hf : B.s.Supports b f) :
    ∃ (E : B.N) (u : IsoA (B.F (tUnit B.N)) (B.F E)), B.rank E = 1 ∧
      B.s.Supports b u.hom ∧ ∃ g, B.F.map g = B.A.openR u f := by
  obtain ⟨E, u, hE, hu, he⟩ := h (ι := Unit) (X := fun _ => X) (Y := fun _ => Y)
    (fun _ => f) hb (fun _ => hf)
  exact ⟨E, u, hE, hu, he ()⟩

theorem HasSpread.two (h : B.HasSpread) {X Y Z W : B.N} {f : B.Arr X Y} {g : B.Arr Z W} {b}
    (hb : B.S.Bank b) (hf : B.s.Supports b f) (hg : B.s.Supports b g) :
    ∃ (E : B.N) (u : IsoA (B.F (tUnit B.N)) (B.F E)), B.rank E = 1 ∧
      B.s.Supports b u.hom ∧ (∃ f', B.F.map f' = B.A.openR u f) ∧
        (∃ g', B.F.map g' = B.A.openR u g) := by
  let k : ∀ i : Bool, B.Arr (if i then X else Z) (if i then Y else W)
    | true => f
    | false => g
  obtain ⟨E, u, hE, hu, he⟩ := h k hb (by rintro (_|_); exact hg; exact hf)
  exact ⟨E, u, hE, hu, he true, he false⟩

theorem Maximal.hasSpread (hB : B.Maximal) : B.HasSpread := by
  classical
  intro ι _ X Y f b hb hf
  have hb' (s : Finset ι) : ∃ t, B.S.Tiny t ∧ t ≤ b ∧ ∀ i ∈ s, B.s.Supports t (f i) := by
    induction s using Finset.induction with
    | empty => exact ⟨_, B.S.tiny_bot, bot_le, by simp⟩
    | @insert i s _ ih =>
      obtain ⟨t, ht, htb, hs⟩ := ih
      obtain ⟨r, hr, hrb, hi⟩ := (hf i).shrink
      refine ⟨t ⊔ r, ht.sup hr, sup_le htb hrb, fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact hi.mono le_sup_right
      · exact (hs _ hj).mono le_sup_left
  obtain ⟨t, ht, htb, hf'⟩ := hb' Finset.univ
  obtain ⟨E, u, hE, hu, hl⟩ := B.liberate ht hb
  refine ⟨E, u, hE, hu.mono (sup_le htb le_rfl), fun i => ?_⟩
  exact hB _ (hl (hf' i (Finset.mem_univ _)))

variable {H : Heart} (e : B.Eye H) {X Y E : B.N}

theorem Eye.map_addIso (u : IsoA (B.F (tUnit B.N)) (B.F E)) (X : B.N) :
    e.view.iso (B.A.addIso u X) = e.active.addIso (e.view.iso u) X := by
  apply IsoA.ext
  change e.map (B.F.map (tRUnit X).inv ≫ₐ B.A.wl X u.hom) = _
  rw [e.map_seq, e.map_passive, e.map_wl]
  rfl

theorem Eye.map_openR (u : IsoA (B.F (tUnit B.N)) (B.F E)) (f : B.Arr X Y) :
    e.map (B.A.openR u f) = e.active.openR (e.view.iso u) (e.map f) := by
  rw [Active.openR_eq, Active.openR_eq, e.map_seq, e.map_seq, e.map_wr, e.map_wl, e.map_wl]
  rfl

end LatticeModifications.Bench
end OAI.NumberTheory.Langlands
