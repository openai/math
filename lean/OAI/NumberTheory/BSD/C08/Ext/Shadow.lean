module

public import OAI.NumberTheory.BSD.C08.Pose.Add
import OAI.NumberTheory.BSD.C08.Pose.Price
import OAI.NumberTheory.BSD.Cat.Neutral.Semistable
import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.More
public import OAI.NumberTheory.BSD.C08.Replace.Bridge

@[expose] public section

open OAI.NumberTheory.ShaFiniteness Stage Obj Filter Topology OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.AC.Bundle.Pose

variable {A : AC}

/-- An interval presented by clear endpoints. -/
structure IsClear {C X : A.Bundle} (P : C.Pose X) : Prop where
  lo : C.Clear P.lo
  hi : C.Clear P.hi

namespace IsClear
variable {C X : A.Bundle} {P : C.Pose X}

theorem deg (h : P.IsClear) (U : X.Cut) :
    C.deg (P.pre U) = X.deg U := by
  rw [P.deg_pre, h.lo.2, zero_add]

theorem neutral (h : P.IsClear) : X.Neutral := by
  constructor
  · have e : X.deg ⊤ = 0 := (h.deg ⊤).symm.trans h.hi.2
    simpa using e
  · intro U
    rw [← h.deg]
    simpa using h.lo.1.2 (P.pre U)

theorem pre (h : P.IsClear) (U : X.Cut) :
    C.Clear (P.pre U) ↔ X.Clear U := by
  simp only [Clear, h.deg]
  exact and_congr (iff_of_true h.lo.1 h.neutral) Iff.rfl

theorem full (h : X.Neutral) : (Pose.full X).IsClear where
  lo := by simpa using h.clear_bot
  hi := by simpa using h.clear_top

theorem prod {D Y : A.Bundle} {Q : D.Pose Y}
    (h : P.IsClear) (g : Q.IsClear) : (P.prod Q).IsClear where
  lo := by rw [prod_lo]; exact h.lo.prod g.lo
  hi := by rw [prod_hi]; exact h.hi.prod g.hi

theorem part (h : P.IsClear) {U : C.Cut} (c : C.Clear U) : X.Clear (P.part U) := by
  rw [← h.pre, pre_part]
  exact h.hi.inf (h.lo.sup c)

end IsClear

variable {I : Type} (u : Filter I)
variable {C X X' : I → A.Bundle}
variable (P : ∀ i, (C i).Pose (X i)) (P' : ∀ i, (C i).Pose (X' i))

/-- `P'` is a clear approximation to `P`. Nearness is stated along
the identity **from** the clear approximation. -/
structure Shadow : Prop where
  clear (i) : (P' i).IsClear
  near : Obj.Pose.Near u (fun i => (P' i).fiber) (fun i => (P i).fiber)
    (fun i => (C i).fiber.id)

/-- `U'` is a corresponding approximate cut (compared as ambient preimages). -/
structure ShadowCut (U : ∀ i, (X i).Cut) (U' : ∀ i, (X' i).Cut) : Prop where
  clear (i) : (C i).Clear ((P' i).pre (U' i))
  close : Obj.Pose.Close u (fun i => (P' i).fiber) (fun i => (P i).fiber)
    (fun i => (C i).fiber.id) U' U

variable {u P P'}

theorem Shadow.bot (h : Shadow u P P') :
    ShadowCut u P P' (fun _ => ⊥) (fun _ => ⊥) :=
  ⟨fun i => (h.clear i).lo, h.near.bot⟩

theorem Shadow.top (h : Shadow u P P') :
    ShadowCut u P P' (fun _ => ⊤) (fun _ => ⊤) :=
  ⟨fun i => (h.clear i).hi, h.near.top⟩

theorem ShadowCut.dist {U U'} (h : ShadowCut u P P' U U') :
    Tendsto (fun i => dist ((P' i).pre (U' i)) ((P i).pre (U i))) u (𝓝 0) := by
  have k := (Obj.Pose.close_id_iff ..).mp h.close
  exact k

theorem Shadow.lo (h : Shadow u P P') :
    Tendsto (fun i => dist (P' i).lo (P i).lo) u (𝓝 0) :=
  h.bot.dist

theorem Shadow.hi (h : Shadow u P P') :
    Tendsto (fun i => dist (P' i).hi (P i).hi) u (𝓝 0) :=
  h.top.dist

theorem ShadowCut.in_interval {U U'} (h : ShadowCut u P P' U U')
    (s : Shadow u P P') (i) : (X' i).Clear (U' i) :=
  ((s.clear i).pre _).mp (h.clear i)

/-- A cut with approximately clear preimage admits a corresponding shadow cut. -/
theorem Shadow.part (h : Shadow u P P') {U : ∀ i, (X i).Cut}
    {T : ∀ i, (C i).Cut} (c : ∀ i, (C i).Clear (T i))
    (d : Tendsto (fun i => dist ((P i).pre (U i)) (T i)) u (𝓝 0)) :
    ShadowCut u P P' U (fun i => (P' i).part (T i)) where
  clear i := ((h.clear i).pre _).mpr ((h.clear i).part (c i))
  close := by
    refine (Obj.Pose.close_id_iff ..).mpr ?_
    have e := h.hi.add (h.lo.add d)
    rw [add_zero, add_zero] at e
    refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) e
    let t := (P i).pre (U i)
    have eq : t = (P i).hi ⊓ ((P i).lo ⊔ t) := by
      rw [← pre_part, show (P i).part t = U i from part_pre ..]
    change dist ((P' i).pre _) t ≤ _
    rw [pre_part]
    nth_rw 1 [eq]
    refine (dist_inf_le ..).trans (add_le_add le_rfl ?_)
    rw [dist_comm ((P i).pre (U i)) (T i)]
    exact dist_sup_le ..

variable {D Y Y' : I → A.Bundle}
variable {Q : ∀ i, (D i).Pose (Y i)} {Q' : ∀ i, (D i).Pose (Y' i)}

theorem Shadow.prod (h : Shadow u P P') (g : Shadow u Q Q') :
    Shadow u (fun i => (P i).prod (Q i)) (fun i => (P' i).prod (Q' i)) where
  clear i := (h.clear i).prod (g.clear i)
  near := h.near.prod g.near

theorem ShadowCut.prod {U U' V V'}
    (h : ShadowCut u P P' U U') (g : ShadowCut u Q Q' V V') :
    ShadowCut u (fun i => (P i).prod (Q i)) (fun i => (P' i).prod (Q' i))
      (fun i => (U i).prod (V i)) (fun i => (U' i).prod (V' i)) where
  clear i := by rw [pre_prod]; exact (h.clear i).prod (g.clear i)
  close := by
    have e := h.close.prod g.close
    exact e

end OAI.NumberTheory.BSD.AC.Bundle.Pose
