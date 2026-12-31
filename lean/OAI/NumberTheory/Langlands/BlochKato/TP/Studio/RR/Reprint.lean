module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Snapshot
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Copy

/-!
Lifting a dip across twins.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR


/-- A separated module. -/
structure Chest (E : Point) where
  A : Type
  [add : AddCommGroup A]
  [modl : Module E.R A]
  [sep : Clear E A]

attribute [instance] Chest.add Chest.modl Chest.sep

open Pebble

variable {E : Point} {A F : Type} [AddCommGroup A] [Module E.R A]
  [AddCommGroup F] [Module E.R F] [Clear E A] [Clear E F]
variable {P : Type} [AddCommGroup P] [Fuel P] [Lattice P] [Banks P]
  [IsOrderedAddMonoid P] [Flowing P]
  {t : Weight} {e : Chair} {B C D S T : Box P} {k : ℕ}
  {W : Box P → Pebble E A} {f : A →ₗ[E.R] F}
  {u : Weight} {V : Box P → Pebble E A} {a b : ℝ} {test : P → P → Prop}

omit [Banks P] in
theorem Low.lower (h : Low t e D) (le : B ≤ D) : Low t e B :=
  fun k hk => (h k hk).trans (debt_anti _ _ (le k))

theorem Dip.reprint (g : Dip t W u V e test a b)
    {V' : Box P → Pebble E F} (tw : Twin V V') :
    ∃ (c : Chest E) (j : F →ₗ[E.R] c.A) (W' : Box P → Pebble E c.A),
      Twin (Sum.elim W V) (Sum.elim W' (fun B => send j (V' B))) ∧
      ∀ B, Set.InjOn j (V' B).sub := by
  let I := {D : Box P // Low t e D}
  let s : Spool I E A := ⟨fun D => cavity W e D.1, fun _ _ => cavity_mono⟩
  let r : Spool I E F := ⟨fun D => film V' e test D.1, fun _ _ => film_mono⟩
  let w := Sum.elim W V
  let get := Sum.elim (id : Box P → Box P) (id : Box P → Box P)
  have incl (i) : w i ≤ W (get i) := by
    cases i
    · exact le_rfl
    · exact g.sub _
  have cd (i j : I) : ∃ k, k ≤ i ∧ k ≤ j :=
    ⟨⟨i.1 ⊓ j.1,i.2.lower inf_le_left⟩,show i.1 ⊓ j.1 ≤ i.1 from inf_le_left,
      show i.1 ⊓ j.1 ≤ j.1 from inf_le_right⟩
  have aux : ∃ w' : Box P ⊕ Box P → Pebble E r.Track, Twin w w' ∧
      ∀ i B, w i = V B → w' i = send r.scan (V' B) := by
    refine copy cd s r w tw (fun i => g.negative i.2) ?_ ?_ ?_
    · intro p; obtain ⟨T,l⟩ := (p.finite.image get).bddAbove
      exact ⟨Sum.inl T, fun i hi => (incl i).trans (g.rwW.mono (l ⟨_,hi,rfl⟩))⟩
    · intro i
      obtain ⟨D,m⟩ := get_mild2 t e (get i)
      exact ⟨⟨D,m.low⟩,(g.rwW.cavity_inj m).mono (sub_le.mpr (incl i))⟩
    · rintro D (B|B)
      · obtain ⟨C,m⟩ := get_mild2 t e B
        obtain ⟨x,y,h,eq⟩ := g.portrait (V' := V')
          (m.lower (show C ⊓ D.1 ≤ C from inf_le_left))
        refine ⟨x,y,h,?_⟩
        change send (cavity W e D.1).proj x = send (cavity W e D.1).proj (W B)
        rw [← Lens.send_further (cavity_mono (show C ⊓ D.1 ≤ D.1 from inf_le_right)),
          eq,Lens.send_further]
      · exact ⟨_,_,Match.atom B,rfl⟩
  obtain ⟨w',h,v⟩ := aux
  let W' := w' ∘ Sum.inl
  have out : Twin w (Sum.elim W' (fun B => send r.scan (V' B))) := by
    have eq : Sum.elim W' (fun B => send r.scan (V' B)) = w' := by
      funext i
      cases i with
      | inl => rfl
      | inr B => exact (v (.inr B) B rfl).symm
    rwa [eq]
  have inj (B) : Set.InjOn r.scan (V' B).sub := by
    rw [← send_rk_eq]
    exact (out (.gen (.inr B))).symm.trans (tw (.gen B))
  exact ⟨⟨r.Track⟩,r.scan,W',out,inj⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR
