module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Stone.StoneLimit
public import OAI.NumberTheory.Langlands.BlochKato.TP.Zip

/-!
# Compact left-continuous chains and triangles

At the endpoint diagonal the triangle tests still hold.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace Point

variable {M : Type} [AddCommGroup M]

structure Coast (E : Point) [Module E.R M] (X : ℝ → AddSubgroup M) : Prop where
  stone : E.Stone M
  compact (t : ℝ) : E.Compact (X t : Set M)
  anti : Antitone X
  close {x t} (h : ∀ ε : ℝ, 0 < ε → x ∈ X (t - ε)) : x ∈ X t

variable {E : Point} [Module E.R M]
variable {X Y : ℝ → AddSubgroup M} {i j t : ℝ}

theorem Coast.split (h : E.Coast X) (k : E.Coast Y)
    (ht : i+j ≤ t) :
    tri X Y t ≤ X i ⊔ Y j := by
  rcases le_total j 0 with hj|hj
  · exact tri_le_right.trans ((k.anti hj).trans le_sup_right)
  intro x hx
  refine h.stone.sup_limit (fun ε => X (i - ε.val)) (fun _ => Y j)
    (fun _ _ he => h.anti (sub_le_sub le_rfl he)) monotone_const
    (fun _ => h.compact _) (fun _ => k.compact _)
    (fun hm => h.close (fun ε he => hm ⟨ε,he⟩)) (fun hm => hm ⟨1,one_pos (α := ℝ)⟩) ?_
  intro ε
  rcases le_total i ε.val with he|he
  · exact AddSubgroup.mem_sup_left (h.anti (sub_nonpos.mpr he) ((mem_tri.mp hx).1))
  · exact (mem_tri.mp hx).2.2 _ _ (sub_nonneg.mpr he) hj
      (lt_of_lt_of_le (by linarith [show 0 < ε.val from ε.prop]) ht)

theorem Coast.triangle (h : E.Coast X) (k : E.Coast Y) : E.Coast (tri X Y) where
  stone := h.stone
  anti := antitone_tri X Y
  close hm := tri_closed (by
    intro u hu
    simpa only [sub_sub_cancel] using hm _ (sub_pos.mpr hu))
  compact t := by
    change E.Compact {x | x ∈ tri X Y t}
    simp only [mem_tri, Set.ofPred_and, Set.ofPred_forall]
    have hs := h.stone
    refine hs.inter (h.compact _) (hs.inter (k.compact _) ?_)
    refine hs.iInter fun i => hs.iInter fun j => hs.iInter fun _ => hs.iInter fun _ =>
      hs.iInter fun _ => ?_
    have hp := hs.compact_prod hs (h.compact i) (k.compact j)
    have he : {x | x ∈ X i ⊔ Y j} =
        (fun p => p.1 + p.2) '' ((X i : Set M) ×ˢ (Y j : Set M)) := by
      ext
      simp only [Set.mem_ofPred, AddSubgroup.mem_sup, Set.mem_image,
        Prod.exists, Set.mem_prod, SetLike.mem_coe]
      constructor
      · rintro ⟨x,hx,y,hy,hxy⟩; exact ⟨x,y,⟨hx,hy⟩,hxy⟩
      · rintro ⟨x,y,⟨hx,hy⟩,hxy⟩; exact ⟨x,hx,y,hy,hxy⟩
    rw [he]
    exact hp.image equivar_add

end Point
end OAI.NumberTheory.Langlands.BlochKato.TP
