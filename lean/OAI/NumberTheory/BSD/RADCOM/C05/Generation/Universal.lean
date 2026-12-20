module
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Freeze
public import OAI.NumberTheory.BSD.RADCOM.C05.Post.Face

@[expose] public section

namespace OAI.NumberTheory.BSD.RADCOM.WallRep

open Sheet Sheet.Arr
open scoped Classical

variable {C : Sheet}

def KillsFace (V : WallRep C ℤ) (D : WallDom) (F : Face) : Prop :=
  ∀ ⦃p⦄, p ∈ F → V.Kills D p

structure Universal (V : WallRep C ℤ) (D : WallDom) (F : Face)
    (W : WallRep C ℤ) (f : HMat ℕ → C.Arr) : Prop extends V.Hom D W f where
  laws : W.Laws D
  kills : W.KillsFace D F
  lift {Z g} : Laws Z D → Z.KillsFace D F →
    V.Hom D Z g → ∃ i, W.Hom D Z i ∧ ∀ ⦃A⦄, D.Valid A → i A ⊚ f A = g A
  uniq {Z i j} : Laws Z D → Z.KillsFace D F →
    W.Hom D Z i → W.Hom D Z j →
    (∀ ⦃A⦄, D.Valid A → i A ⊚ f A = j A ⊚ f A) →
    (∀ ⦃A⦄, D.Valid A → i A = j A)

variable {V W Z : WallRep C ℤ} {D : WallDom} {F G : Face}

theorem KillsFace.refines (h : V.KillsFace D G)
    (dc : D.Closed) (l : V.Laws D)
    (f : D.IsFace F) (g : D.IsFace G) (r : G.Refines F) :
    V.KillsFace D F := by
  intro p hp
  obtain ⟨q, hq, hv, hj, ht⟩ := r hp
  exact (h hq).mono dc l (g.step hq) (f.step hp) ⟨hv, hj⟩ ht

theorem KillsFace.subset (h : V.KillsFace D G) (v : F ⊆ G) :
    V.KillsFace D F :=
  fun _ hp => h (v hp)

theorem KillsFace.shift {B} (h : V.KillsFace D F) (s : D.Shift D B) :
    (V.shift B).KillsFace D F :=
  fun _ hp => (h hp).shift s

namespace Universal

variable {f g i : HMat ℕ → C.Arr}

theorem congr (h : V.Universal D F W f) (dc : D.Closed)
    (e : ∀ ⦃A⦄, D.Valid A → f A = g A) :
    V.Universal D F W g where
  toHom := h.toHom.congr dc e
  laws := h.laws
  kills := h.kills
  lift l k m := by
    obtain ⟨i, hi, eq⟩ := h.lift l k m
    exact ⟨i, hi, fun _ a => by rw [← e a, eq a]⟩
  uniq l k hi hj eq := h.uniq l k hi hj (fun _ a => by rw [e a]; exact eq a)

theorem empty (l : V.Laws D) :
    V.Universal D ∅ V (fun A => (V.X A).id) where
  toHom := .id l.typed
  laws := l
  kills := by simp [KillsFace]
  lift _ _ m := ⟨_, m, fun _ a => comp_id (m.on a).src⟩
  uniq _ _ i j hi := fun _ a => by
    simpa only [comp_id (i.on a).src, comp_id (j.on a).src] using hi a

theorem insert [WallFreezeTheory] {p}
    (h : V.Universal D F W f) (dc : D.Closed) (hp : D.Step p)
    (z : W.Freeze D p Z g) (l : Z.Laws D) (k : Z.KillsFace D F) :
    V.Universal D (insert p F) Z (fun A => g A ⊚ f A) where
  toHom := h.toHom.trans z.toHom
  laws := l
  kills := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl|hq
    · exact z.kills
    · exact k hq
  lift lx kx m := by
    obtain ⟨_, i, hi⟩ := h.lift lx (kx.subset (Finset.subset_insert ..)) m
    obtain ⟨_, j, hj⟩ := z.lift dc hp h.laws l lx (kx (Finset.mem_insert_self ..)) i
    exact ⟨_, j, fun _ a => by rw [← comp_assoc, hj a, hi a]⟩
  uniq lx kx i j eq := z.uniq dc hp h.laws l lx (kx (Finset.mem_insert_self ..)) i j
    (h.uniq lx (kx.subset (Finset.subset_insert ..))
      (z.toHom.trans i) (z.toHom.trans j)
      (fun _ a => by rw [comp_assoc, comp_assoc]; exact eq a))

private theorem retract {j} (h : V.Universal D F W f)
    (hi : W.Hom D Z i) (hj : Z.Hom D W j)
    (ei : ∀ ⦃A⦄, D.Valid A → i A ⊚ f A = g A)
    (ej : ∀ ⦃A⦄, D.Valid A → j A ⊚ g A = f A) :
    ∀ ⦃A⦄, D.Valid A → j A ⊚ i A = (W.X A).id :=
  h.uniq h.laws h.kills (hi.trans hj) (.id h.laws.typed)
    (fun _ a => by rw [comp_assoc, ei a, ej a, id_comp (h.on a).tgt])

theorem compare (h : V.Universal D F W f) (k : V.Universal D F Z g) :
    ∃ i, W.Iso D Z i ∧ ∀ ⦃A⦄, D.Valid A → i A ⊚ f A = g A := by
  obtain ⟨_, hi, ei⟩ := h.lift k.laws k.kills k.toHom
  obtain ⟨_, hj, ej⟩ := k.lift h.laws h.kills h.toHom
  exact ⟨_, ⟨hi, fun a => ⟨
    mono_of_left_inv ((hi.on a).src.symm ▸ h.retract hi hj ei ej a),
    epi_of_right_inv ((hi.on a).tgt.symm ▸ k.retract hj hi ej ei a)⟩⟩, ei⟩

/-- Any factor automatically respects markers when the triangle does. -/
theorem intertwine {T : Tower} {m n o : MarkMap T C}
    (h : V.Universal D F W f) {P} (pc : D.MarkClosed P)
    (hz : Z.Laws D) (kz : Z.KillsFace D F)
    (nw : W.MarkLaws D P n) (oz : Z.MarkLaws D P o)
    (fn : m.Intertwine D P n f) (go : m.Intertwine D P o g)
    (hi : W.Hom D Z i)
    (e : ∀ ⦃A⦄, D.Valid A → i A ⊚ f A = g A) :
    n.Intertwine D P o i := by
  intro A H t a u v
  rw [add_comm A H]
  have s := pc.shift u
  exact h.uniq (hz.shift s) (kz.shift s)
    ((nw.markHom u v).trans (hi.shift s)) (hi.trans (oz.markHom u v))
    (fun {B} b => by
      rw [add_comm H B, comp_assoc, ← fn b u v, ← comp_assoc,
        e (pc.valid b u), go b u v, comp_assoc, e b]) a

end Universal
end OAI.NumberTheory.BSD.RADCOM.WallRep
