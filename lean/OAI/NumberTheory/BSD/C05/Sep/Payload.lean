module

public import OAI.NumberTheory.BSD.C05.Sep.Gate
import OAI.NumberTheory.BSD.C02.Fence.Mesh
import OAI.NumberTheory.ShaFiniteness.Flags.LevelsTopology
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Delivering the payload as a flag

Unpack one request in a good full stage, choosing the resolution
arbitrarily fine. This gives a simple flag with bounds on the normalized
L² gate displacements.
-/

public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj

namespace OAI.NumberTheory.BSD.Sep

open BSD.C02 (Slot)
open Fintype (card)

variable {C : Stage} [C.Full]

lemma embed_copies (I : Type) [Fintype I] (X : C.Obj) :
    Embed (card I) (fun U : X.Cut => Cut.pi (fun _ : I => U)) where
  nonneg := Nat.cast_nonneg _
  top := Cut.pi_top
  mono _ _ h _ hu i := h (hu i)
  len_eq _ := by simp [Cut.len_pi]
  inf _ _ := by ext; simp [forall_and]

lemma copies_eq_push (I : Type) [Finite I] {X : C.Obj} (x : X.Flt) :
    Flt.copies I x = pushF (fun U => Cut.pi (fun _ => U)) x := by
  cases nonempty_fintype I
  apply cut_ext
  intro t
  rw [Flt.cut_copies]
  exact ((embed_copies I X).toPush.cut_push (X := X.Flt) (Y := (C.copies I X).Flt) _ _).symm

variable [C.Rational]

private theorem disp_eq {D : Slot} (g : Gate D) (s : Schedule) (p : Levels)
    (jump : ∀ i, p.jump i = 2 * s.K / p.n)
    {X : C.Obj} {U : Fin p.n → (C.copies D X).Cut} (hU : Antitone U) :
    g.disp s U = g.δ (p.flagF U) := by
  let Y := C.copies D X
  let Z := C.copies g.k Y
  let V : Fin p.n → Z.Cut := fun i => Cut.pi (fun _ => U i)
  have emb := embed_copies g.k Y
  have rep : Flt.copies g.k (p.flagF U) = p.flagF V :=
    (copies_eq_push ..).trans (emb.toPush.push_flag (X := Y.Flt) (Y := Z.Flt) hU)
  have hV : Antitone V := emb.mono.comp_antitone hU
  let W : Fin p.n → Z.Cut := fun i => (g.act X).map (V i)
  have emb' := (g.iso X).embed_map
  have map : (g.iso X).mapF (p.flagF V) = p.flagF W :=
    emb'.toPush.push_flag (X := Z.Flt) (Y := Z.Flt) hV
  have hW : Antitone W := emb'.mono.comp_antitone hV
  have len_eq (i) : len (V i) = len (W i) :=
    ((emb'.len_eq _).trans (one_mul _)).symm
  have hd : 0 ≤ 2 * s.K / p.n := by have := s.pos; positivity
  dsimp only [Gate.disp, Gate.δ]
  rw [rep, map, p.dist_flag_of_jump_eq (X := Z.Flt) hd jump hV hW len_eq,
    Real.sqrt_div' _ (by positivity), ← mul_div_assoc]

theorem Good.payload {s : Schedule} (h : Good C s) (r : Request) (hr : s.Allows r) :
    ∃ (X : C.Obj) (x : (C.copies r.D X).Flt),
      X.vol = 1 ∧ Simple x ∧ InCap (-s.K) s.K x ∧
      1 / (2 * s.K) ≤ (Gate.swap r.D).δ x ∧
      ∀ i, (r.gate i).δ x ≤ s.K * (2 * r.ε + (r.gate i).err) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max (8 * s.K ^ 2) (4 / r.ε))
  have hn' : (0 : ℝ) < n := by cash
  let p := Levels.uniform n (-s.K) (2 * s.K / n) (by cash [s.pos])
  have plo : p.lo = -s.K := Levels.uniform_lo ..
  have phi : p.hi = s.K := (Levels.uniform_hi ..).trans (by cash)
  have jump : ∀ i, p.jump i = 2 * s.K / p.n := Levels.uniform_jump _ _ _ _
  obtain ⟨X, U, hX, hU, low, up⟩ := h r hr n (Nat.cast_pos.mp hn')
  have hs := p.supports_flag (X := (C.copies r.D X).Flt) U
  refine ⟨X, p.flagF U, hX, hs.simple, ?_, ?_, ?_⟩
  · simpa only [plo, phi] using hs.cap
  · rw [← disp_eq _ s p jump hU]
    change _ ≤ (Gate.swap r.D).disp s (n := n) U
    cash only [low, s.pos, hn]
  · intro i
    rw [← disp_eq _ s p jump hU]
    exact (up i).trans (by cash only [s.pos, r.ε_pos, hn])

end OAI.NumberTheory.BSD.Sep
