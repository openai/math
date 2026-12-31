module

public import OAI.Geometry.PlaneColoring.Skeleton.OrbitTurn
import Mathlib.Data.Set.Finite.Lattice

/-!
# Infinite orbit

Nonzero amplitudes propagate along skeleton edges. Turns can reach a requested
target color, or even a requested spoke at a center, so crossing can transfer
the amplitude. Any nonzero amplitude at a center thus reaches the entire
infinite component. In particular, there cannot be a finite family of clear
voices containing such an amplitude and closed under turns and crossings.
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.PlaneColoring.Skeleton

open Function Voices Voices.Side
open scoped Classical

variable (S : Skeleton)

/-- A subset of clear voices closed under transports. -/
structure Family (t : ℚ) where
  X : Set (Signal S.Port)
  clear {x} : x ∈ X → S.board.Clear t x
  r : X.MapsTo S.board.R X
  l : X.MapsTo S.board.L X
  a : X.MapsTo (S.board.A t) X

namespace Family

variable {S : Skeleton} {t : ℚ} (F : S.Family t) {p : S.Port} {v w : S.V}

def Seen (v : S.V) : Prop :=
  ∃ x ∈ F.X, ∃ p, x.f p ≠ 0 ∧ p.base = v

def Spoke (v w : S.V) : Prop :=
  ∃ x ∈ F.X, ∃ p, x.f p ≠ 0 ∧ p.base = v ∧ p.slot = w

lemma finite_seen (hf : F.X.Finite) : Set.Finite {v | F.Seen v} := by
  have h := hf.biUnion (fun _ hx => (F.clear hx).finite.image Port.base)
  apply h.subset
  rintro v ⟨x,hx,p,hp,he⟩
  exact Set.mem_iUnion₂.mpr ⟨x,hx,p,hp,he⟩

lemma across {x} (hx : x ∈ F.X) (hp : x.f p ≠ 0) (hw : S.Adj p.base w)
    (he : S.color w = x.g.link 0) (hpw : S.Points p w) :
    F.Seen w := by
  obtain ⟨q,hl,rfl⟩ := S.exists_link (S.active_ok (F.clear hx) hp) hw he hpw
  refine ⟨_,F.a hx,q,?_,rfl⟩
  rwa [← (F.clear hx).agree (S.link_test hl)]

lemma from_normal (hv : F.Seen v) (hw : S.Adj v w) (hn : ¬S.Center v) :
    F.Seen w := by
  obtain ⟨x,hx,p,hp,rfl⟩ := hv
  have hpo := S.active_ok (F.clear hx) hp
  have hnw : S.color w ≠ x.g.base := hpo.base ▸ (S.adj_color hw).symm
  obtain ⟨i,hi⟩ := x.g.exists_link hnw
  let y := S.board.R^[i.val] x
  obtain ⟨σ,hb,hσ⟩ := S.iterate_perm i.val x.g
  have hfix : σ p = p :=
    Port.ext (hb p) (by rw [(σ p).self ((hb p).symm ▸ hn), hb, p.self hn])
  have hyp : y.f p ≠ 0 := by rw [← hfix, hσ x rfl]; exact hp
  refine F.across (F.r.iterate _ hx) hyp hw ?_ (fun h => (hn h).elim)
  rw [S.iterate_g, Gate.R_iterate, Gate.shift_link, add_zero]
  simpa using hi.symm

lemma spoke_turn (hc : S.Center v) (h : F.Spoke v w) :
    F.Spoke v (S.turn v w) := by
  obtain ⟨x,hx,p,hp,rfl,rfl⟩ := h
  have hpo := S.active_ok (F.clear hx) hp
  have h₀ := hpo.slot hc
  have ha := p.adj hc
  have hh := S.active_coherent (F.clear hx) hp
  rcases S.next_options hc hpo.base hh ha h₀ with h₁|h₁
  · refine ⟨_, F.r hx, S.rot x.g p, ?_, rfl, ?_⟩
    · exact (S.board.R_rot x p).symm ▸ hp
    · rw [S.rot_slot, ← h₀, ← h₁]
      exact S.motion_next ha
  · refine ⟨_, F.l hx, (S.rot x.g.L).symm p, ?_, rfl, ?_⟩
    · exact (S.board.L_rot x p).symm ▸ hp
    · change (S.motion p.base (x.g.link 4) (x.g.link 0)).symm p.slot = _
      rw [← h₀, ← h₁, Equiv.symm_apply_eq]
      exact (S.motion_prev hc ha).symm

lemma center_reaches (hc : S.Center v) (hv : F.Seen v) (hw : S.Adj v w) :
    F.Spoke v w := by
  obtain ⟨x,hx,p,hp,rfl⟩ := hv
  obtain ⟨n,hn⟩ := S.turn_trans hc (p.adj hc) hw
  rw [← hn]
  clear hn
  induction n with
  | zero => exact ⟨x,hx,p,hp,rfl,rfl⟩
  | succ n ih => rw [iterate_succ_apply']; exact F.spoke_turn hc ih

lemma propagate (hv : F.Seen v) (hw : S.Adj v w) : F.Seen w := by
  by_cases hc : S.Center v
  · obtain ⟨x,hx,p,hp,rfl,rfl⟩ := F.center_reaches hc hv hw
    exact F.across hx hp hw ((S.active_ok (F.clear hx) hp).slot hc) (fun _ => rfl)
  · exact F.from_normal hv hw hc

lemma infinite (hc : S.Center v) (hv : F.Seen v) : F.X.Infinite := by
  intro hf
  apply S.infinite hc
  apply (F.finite_seen hf).subset
  intro w h
  change Relation.ReflTransGen S.Adj v w at h
  induction h with
  | refl => exact hv
  | tail _ ha ih => exact F.propagate ih ha

end Family

end OAI.Geometry.PlaneColoring.Skeleton
