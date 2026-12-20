module

public import OAI.NumberTheory.EllipticRank.ANG.Algebra

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open Wind
variable {ι : Type} [Fintype ι] {E : Studio ι}
variable {A B D : Type}

variable {m : ℕ} [NeZero m]
variable {k l j : Sector ι}
variable {x y z : E.Ω → ZMod m}

open Set

lemma side_strict {f : Face ι} (ne : f ≠ 0) (low : k.carrier ⊆ side f)
    {p : Mom ι} (m : p ∈ interior k.cone) : f p < 0 := by
  have h : k.cone ⊆ f ⁻¹' Iic 0 := fun _ => side_cone low
  have t := interior_mono h m
  rw [interior_half ne] at t
  exact t

/-- Cellwise comparison. -/
def Facing (k l : Sector ι) : Prop :=
  k ≤ l ∨ Disjoint (interior k.cone) l.cone

private def Fixed (k : Sector ι) (f : Face ι) : Prop :=
  k.carrier ⊆ side f ∨ (f ≠ 0 ∧ k.carrier ⊆ side (-f))

private lemma Fixed.down {f : Face ι} (m : Fixed k f) (e : l ≤ k) : Fixed l f := by
  rcases m with a|⟨n,a⟩
  · exact .inl fun _ u => a (e u)
  · exact .inr ⟨n,fun _ u => a (e u)⟩

private lemma facing (m : ∀ f ∈ l.faces, Fixed k f) : Facing k l := by
  by_cases d : Disjoint (interior k.cone) l.cone
  · exact .inr d
  rw [Set.not_disjoint_iff] at d
  obtain ⟨p,i,j⟩ := d
  refine .inl fun _ u => Sector.mem_iff_faces.mpr fun f fm => ?_
  rcases m f fm with a|⟨n,a⟩
  · exact a u
  · have t := side_strict (neg_ne_zero.mpr n) a i
    rw [neg_apply,neg_lt_zero] at t
    exact (t.not_ge (Sector.facets_le j f fm)).elim

private lemma refine_rec (P : (E.Ω → ZMod m) → Prop)
    (add : ∀ x y z, Colorful x → Colorful y → Colorful z →
      Agree x (y+z) → P y → P z → P x)
    (L : List (Face ι)) (t : Typed k x)
    (cell : ∀ j ≤ k, (∀ f ∈ L, Fixed j f) → ∀ y, Typed j y → P y) : P x := by
  induction L generalizing k x with
  | nil => exact cell _ le_rfl (by simp) x t
  | cons f L ih =>
    have step (j) (le : j ≤ k) (m : Fixed j f) (y) (s : Typed j y) : P y :=
      ih s fun i u c => cell i (u.trans le)
        (List.forall_mem_cons.mpr ⟨m.down u,c⟩)
    cases slice k f with
    | all h => exact step _ le_rfl (.inl h) _ t
    | none n h => exact step _ le_rfl (.inr ⟨n,h⟩) _ t
    | split s =>
      exact add x _ _ t.color (s.left_typed t).color (s.right_typed t).color
        (s.agree t) (step _ s.l_le (.inl s.low) _ (s.left_typed t))
        (step _ s.r_le (.inr ⟨s.ne,s.high⟩) _ (s.right_typed t))

/-- Sector induction principle. Prove a predicate additive modulo
transparency on cells refining the chosen sector family. -/
lemma Typed.refine (t : Typed k x)
    {I : Type} (l : I → Sector ι) (S : Finset I)
    (P : (E.Ω → ZMod m) → Prop)
    (add : ∀ x y z, Colorful x → Colorful y → Colorful z →
      Agree x (y+z) → P y → P z → P x)
    (cell : ∀ j ≤ k, (∀ i ∈ S, Facing j (l i)) → ∀ y, Typed j y → P y) : P x :=
  refine_rec P add (S.toList.flatMap (fun i => (l i).faces.toList)) t fun j le m =>
    cell j le fun i mi => facing fun f mf => m f (List.mem_flatMap.mpr
      ⟨i,by simpa,by simpa⟩)

lemma slope_disjoint (d : Disjoint (interior k.cone) (interior l.cone)) :
    Disjoint (interior (k : Set (Slope ι))) (interior (l : Set (Slope ι))) :=
  Set.disjoint_left.mpr fun _ m n =>
    Set.disjoint_left.mp d ((Sector.dir_mem_interior_cone _).mpr m)
      ((Sector.dir_mem_interior_cone _).mpr n)

end OAI.NumberTheory.EllipticRank.ANG
