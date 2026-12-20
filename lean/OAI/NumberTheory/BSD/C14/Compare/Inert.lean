module

public import OAI.NumberTheory.BSD.C14.Compare.Sensor
public import OAI.NumberTheory.BSD.C14.Compare.Probe
public import OAI.NumberTheory.BSD.C14.Tape.Paint
public import OAI.NumberTheory.BSD.C04.Slot.API
public import OAI.NumberTheory.BSD.C04.LocalEval.Defs
public import OAI.NumberTheory.BSD.Cat.Neutral.Closure
import OAI.NumberTheory.BSD.C14.Dual.Tensor
import OAI.NumberTheory.BSD.C09.Rect

/-!
# Natural probes from loom readings

Sensor readings also pass along tensor extension by a neutral spectator.
They thus give natural probes by painting.
-/

@[expose] public section

noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen

namespace OAI.NumberTheory.BSD.C14.Loom
open Compare AC.BarePlace

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes}
  {V : PlaceEnv A pr} {p r : pr} {X : Loom V p r}
  [A.Ambient] [A.Ntensor] [EvalGap] [TapeResults]

/-! ## Sensor extension -/

section
variable (ok : X.OK) {N : A.Bundle} (hN : N.Neutral) (hn : 0 < N.rank)
  {f : X.Flags} (hf : X.GoodFlag f)
include ok

omit [A.Ambient] [A.Ntensor] [TapeResults] [EvalGap] in
private lemma transports_tensor (N : A.Bundle) :
    Transports (X.tensor N) X (fun _ U => U ⊗ᵈ ⊤) where
  bot _ := DCut.bot_tens _
  mono _ := (cylinder_embed _ N).mono
  rad _ _ _ _ _ := (trad_tensor ..).symm
  eval B w U := by rw [out, out, ok.read_tensor, eval_tensor]

include hN hn hf

private theorem extend_dial (s : Spot) (t : ℝ) :
    cut ((X.tensor N).reflect (X.extend N f) s) t = cut (X.reflect f s) t ⊗ᵈ ⊤ := by
  have ox := ok.tensor hN hn
  have hg := GoodFlag.extend ok hN hn hf
  let F' : F ((X.obj s.pos) ⊗ᵦ N).DCut :=
    pushF (· ⊗ᵈ ⊤) (X.reflect f s)
  have hF u : cut F' u = cut (X.reflect f s) u ⊗ᵈ ⊤ :=
    (cylinder_embed _ N).toPush.cut_push _ _
  suffices F' = (X.tensor N).reflect (X.extend N f) s by rw [← this, hF]
  apply eq_of_len_eq
  · rw [le_iff_cut]
    intro u
    rw [hF]
    refine (transports_tensor ok N).dial ox ok hg hf ?_ s u
    intro c w
    rw [← X.extend_raise, GoodFlag.early_extend ok hN hn (hf.raise c)]
  · have l : len F' = N.rank * len (X.reflect f s) :=
      (cylinder_embed _ N).toGrade.len_push _
    rw [l, hf.len_reflect ok, hg.len_reflect ox, X.mean_extend N hn]
    change _ = (X.obj s.pos ⊗ᵦ N).rank * _
    rw [AC.Bundle.rank_tens]
    ring

omit hf [A.Ambient] [EvalGap] [TapeResults] in
private theorem tensor_tail (d : ℝ) {w : ℝ} (U : (X.tape w).DCut) :
    (X.tensor N).wire.tail d (U ⊗ᵈ ⊤) = X.wire.tail d U ⊗ᵈ ⊤ := by
  by_cases hd : 0 ≤ d ∧ d ≤ w
  · have h := (transports_tensor ok N).transfer
    have ox := ok.tensor hN hn
    symm
    apply eq_of_len_eq (h.tail_le U d)
    have ha := sub_le_self w hd.1
    rw [DCut.len_tens, ok.wire_ok.len_tail ha hd.2 (sub_add_cancel ..),
      ox.wire_ok.len_tail ha hd.2 (sub_add_cancel ..), ← h.pref,
      DCut.len_tens, DCut.len_tens, sub_mul]
  · simp only [Wire.tail, dite_eq_right hd, DCut.bot_tens]

theorem GoodFlag.extend_sense (s : Sensor) :
    (X.tensor N).sense (X.extend N f) s = X.sense f s ⊗ᵈ ⊤ := by
  cases s with
  | input B t => exact X.cut_extend N f B t
  | start w => exact GoodFlag.early_extend ok hN hn hf w
  | tail w d =>
    rw [sense, GoodFlag.early_extend ok hN hn hf]
    exact tensor_tail ok hN hn _ _
  | dial s t => exact extend_dial ok hN hn hf s t

end

/-! ## Probes via paint -/

namespace Sector
variable {ι κ : Type}

def probe (S : X.Sector ι κ) (s : Sensor) : Probe (X.obj s.pos) κ :=
  fun N x => (X.tensor N).sense (S.paint N x) s

def ink (S : X.Sector ι κ) (B : Box) : Rule (X.slot B 0) κ :=
  fun N x => S.paint N x B

def mirror (S : X.Sector ι κ) (s : Spot) : Rule (X.obj s.pos) κ :=
  fun N x => (X.tensor N).reflect (S.paint N x) s

namespace OK

variable [Fintype ι] [Fintype κ] {S : X.Sector ι κ}
  (ok : X.OK) (hs : S.OK) {N M : A.Bundle}
include ok hs

variable [SlotAPI]

omit [TapeResults] in
theorem fit_paint {x} (hx : Fit N x) :
    (X.tensor N).GoodFlag (S.paint N x) :=
  Sector.OK.good_paint ok hs hx.neutral hx.pos hx.simple hx.clear

private theorem probe_pass (s : Sensor) {x y} (hx : Fit N x) (hy : Fit M y)
    (j : N ⟶ᵦ M) (pass : ∀ k t, j.fiber.dmap (cut (y k) t) ≤ cut (x k) t) :
    ((X.obj s.pos).fiber.id ⊗ₕ j.fiber).dmap (S.probe s M y) ≤ S.probe s N x := by
  refine dmap_sense (ok.tensor hx.neutral hx.pos) (ok.tensor hy.neutral hy.pos)
    (X.id.rten j) (hs.fit_paint ok hx) (hs.fit_paint ok hy) ?_ s
  intro B t
  change ((X.slot B 0).fiber.id ⊗ₕ j.fiber).dmap _ ≤ _
  rw [hs.cut_paint ok, hs.cut_paint ok, Hom.dmap_iSup]
  refine iSup_mono fun i => (Hom.dmap_tens_le ..).trans ?_
  rw [Hom.id_dmap]
  exact DCut.tens_mono le_rfl (pass _ _)

private theorem probe_extend (s : Sensor) {x y} (hx : Fit N x) (hy : Fit (N ⊗ᵦ M) y)
    (hM : M.Neutral) (hm : 0 < M.rank)
    (ext : ∀ k t, cut (y k) t = cut (x k) t ⊗ᵈ ⊤) :
    ((X.obj s.pos).fiber.assoc N.fiber M.fiber).hom.dmap (S.probe s (N ⊗ᵦ M) y) =
      S.probe s N x ⊗ᵈ ⊤ := by
  have ox := ok.tensor hx.neutral hx.pos
  have oy := ok.tensor hy.neutral hy.pos
  have fx := hs.fit_paint ok hx
  refine Eq.trans ?_ (fx.extend_sense ox hM hm s)
  refine iso_sense (ox.tensor hM hm) oy
    (GoodFlag.extend ox hM hm fx) (hs.fit_paint ok hy)
    (X.rAssoc N M) ?_ s
  intro B t
  change ((X.slot B 0).fiber.assoc N.fiber M.fiber).hom.dmap _ = _
  rw [cut_extend, hs.cut_paint ok, hs.cut_paint ok, Hom.dmap_iSup]
  refine Eq.trans ?_ ((grid (X.slot B 0 ⊗ᵦ N) M).box_iSup_left _ ⊤).symm
  refine iSup_congr fun i => ?_
  rw [ext, dmap_assoc_tens, grid_box]

theorem probe_law (s : Sensor) : (S.probe s).Law where
  pass := probe_pass ok hs s
  extend := probe_extend ok hs s

theorem ink_law (B : Box) : (S.ink B).Law where
  probe t := hs.probe_law ok (.input B t)
  shift _ c := congrFun (hs.paint_shift ok _ _ c) B

theorem mirror_law (s : Spot) : (S.mirror s).Law where
  probe t := hs.probe_law ok (.dial s t)
  shift hx c := by
    rw [mirror, hs.paint_shift ok, (hs.fit_paint ok hx).reflect_raise
      (ok.tensor hx.neutral hx.pos)]
    rfl

end OK
end Sector
end OAI.NumberTheory.BSD.C14.Loom
