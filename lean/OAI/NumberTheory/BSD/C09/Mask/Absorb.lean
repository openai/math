module
public import OAI.NumberTheory.BSD.C09.Mask.Upgrade
public import OAI.NumberTheory.BSD.C09.Mask.Probe
public import OAI.NumberTheory.BSD.Cat.Neutral.ClosureN
public import OAI.NumberTheory.BSD.C09.Vol.ArenaAPI
import OAI.NumberTheory.BSD.C03.TensorMaps
import OAI.NumberTheory.BSD.Prob.Degree.Neutral
import OAI.NumberTheory.BSD.C03.Strict
import OAI.NumberTheory.BSD.C09.Rect
import OAI.NumberTheory.BSD.Cat.Grid.RectStage

/-!
# Absorbing post-amplifications

Tensor neutral rank-one bundle onto all tapes. Group all the leaf-side
extra factors into the spectator to apply the basic pressure rule
(tested against standard, unamplified leaves). Silks transfer as well.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD

open HeckeWeil.AR ShaFiniteness Stage Obj

variable {A : AC}

namespace AC.Bundle.Iso

lemma pressureBetween_cut {X Y : A.Bundle} (e : X ≅ᵦ Y)
    (a b : X.Cut) (t : ℝ) (p : Penalty X.Cut) :
    Y.D.pressureBetween (e.fiber.cut a) (e.fiber.cut b) t (p.push e.fiber.cut) =
    X.D.pressureBetween a b t p := by
  have hr x : Y.D.reg (e.fiber.cut x) ↔ X.D.reg x := e.good_map x
  have hd x : (Y.D.penalize (p.push e.fiber.cut)).d (e.fiber.cut x) =
      (X.D.penalize p).d x := by
    by_cases h : X.D.reg x
    · have hprice : Y.D.d (e.fiber.cut x) = X.D.d x := e.price_map x
      rw [Y.D.d_penalize ((hr x).mpr h), X.D.d_penalize h, hprice]
      simp only [Penalty.cost, Penalty.push_sum, Obj.Iso.gap_cut]
    · exact ((Y.D.penalize _).d_eq_zero ((hr x).not.mpr h)).trans
        ((X.D.penalize _).d_eq_zero h).symm
  unfold Degree.pressureBetween Degree.callBetween
  apply congrArg
  ext z
  rw [Set.mem_image, e.fiber.cut.surjective.exists, Set.mem_image]
  simp only [Set.mem_ofPred_eq, Degree.reg_penalize, hr, hd, OrderIso.le_iff_le,
    Obj.Iso.len_cut]

end AC.Bundle.Iso

namespace C09.Mask

section

variable {C : Stage} [C.Tensor]
  {X Y : C.Obj} (Z : C.Obj)

/-- Pad both tapes, in two steps. -/
def pad (x : (X ⊗ₒ Y).Cut) : ((X ⊗ₒ Z) ⊗ₒ Y ⊗ₒ Z).Cut :=
  padL Z (padR Z x)

lemma pad_cross (x : X.Cut) (y : Y.Cut) :
    pad Z (x.cross y) = (x ⊗ₛ ⊤).cross (y ⊗ₛ ⊤) := by
  rw [pad, padR_cross, padL_cross]

lemma pad_tens (x : X.Cut) (y : Y.Cut) :
    pad Z (x ⊗ₛ y) = (x ⊗ₛ ⊤) ⊗ₛ y ⊗ₛ ⊤ := by
  simp only [pad, padL, padR, map_assoc_tens, map_braid_tens]

variable [C.TensorFlat]

lemma pad_iInf [C.Full] [C.TensorVol] {ι : Sort*} (f : ι → (X ⊗ₒ Y).Cut) :
    pad Z (⨅ i, f i) = ⨅ i, pad Z (f i) := by
  simp only [pad, padR_iInf, padL_iInf]

lemma pad_inf (a b : (X ⊗ₒ Y).Cut) : pad Z (a ⊓ b) = pad Z a ⊓ pad Z b := by
  simp only [pad, padL, padR, Cut.inf_tens, iso_inf]

lemma pad_mono : Monotone (pad Z (X:=X) (Y:=Y)) :=
  fun _ _ h => inf_eq_left.mp (by rw [← pad_inf, inf_eq_left.mpr h])

end

variable [A.Tensor] {G : PhaseGroup} {T : Kernel A G}
variable {Q : A.Bundle} {r : ℝ} {ι : Type} [Finite ι]

structure Absorb (a : Arena (padded T Q r) ι) where
  R : A.Bundle
  neutral : R.Neutral
  rank : R.rank = 1
  e : a.X ≅ᵦ (Arena.std T a.w).X ⊗ᵦ R
  cyl (i : ι) (x : (T.tape (a.w i)).Cut) :
    e.fiber.hom.map (a.cyl i (x ⊗ₛ ⊤)) = (Arena.std T a.w).cyl i x ⊗ₛ ⊤

def Absorbs (T : Kernel A G) (Q : A.Bundle) (r : ℝ) : Prop :=
  ∀ {ι : Type} [Finite ι] (a : Arena (padded T Q r) ι), Nonempty (Absorb a)

namespace Absorb

variable {a : Arena (padded T Q r) ι} (f : Absorb a)

lemma K (i : ι) (p : Profile G) :
    f.e.fiber.hom.map (a.K i p) = (Arena.std T a.w).K i p ⊗ₛ ⊤ :=
  f.cyl i _

lemma slots (p : ι → Profile G) :
    f.e.fiber.hom.map (a.slots p) = (Arena.std T a.w).slots p ⊗ₛ ⊤ := by
  simp only [Arena.slots, iso_iInf, f.K, tens_left_iInf]

lemma sec (P : PGraph G ι) :
    f.e.fiber.hom.map (a.sec P) = (Arena.std T a.w).sec P ⊗ₛ ⊤ := by
  simp only [Arena.sec, Arena.diag, iso_iInf, Hom.map_sup, f.K, tens_left_iInf, Cut.sup_tens]

lemma opp (P : PGraph G ι) (p : ι → Profile G) :
    f.e.fiber.hom.map (a.opp P p) = (Arena.std T a.w).opp P p ⊗ₛ ⊤ := by
  rw [Arena.opp, iso_inf, f.sec, f.slots, Arena.opp, Cut.inf_tens]

lemma len_eq (x : a.X.Cut) (y : (Arena.std T a.w).X.Cut)
    (h : f.e.fiber.hom.map x = y ⊗ₛ ⊤) : len x = len y := by
  have hr : len (⊤ : f.R.Cut) = 1 := f.rank
  rw [← iso_len f.e.fiber, h, Cut.len_tens, hr, mul_one]

end Absorb

lemma Absorbs.volume (ha : Absorbs T Q r) {κ : Type} [Fintype κ]
    (P : PGraph G κ) (k : κ → ℝ) :
    (padded T Q r).volume P k = T.volume P k := by
  obtain ⟨f⟩ := ha (Arena.std _ (P.width k))
  exact f.len_eq _ _ (f.sec _)

lemma padded_diag (w v : ℝ) (p : Profile G) :
    (padded T Q r).diag w (padded T Q r) v p =
      pad Q.fiber (T.diag w T v p) := by
  unfold Kernel.diag
  rw [pad_iInf]
  refine iInf_congr fun _ => ?_
  rw [pad_iInf]
  refine iInf_congr fun _ => ?_
  rw [pad_iInf]
  exact iInf_congr fun _ => (pad_cross ..).symm

def Absorbs.silks [A.Ntensor] (ha : Absorbs T Q r)
    (hn : Q.Neutral) (hr : Q.rank = 1)
    (hc : (padded T Q r).cost = T.cost) (s : Silks T) :
    Silks (padded T Q r) where
  K' w p := s.K' w p ⊗ₛ ⊤
  clear w p := (s.clear w p).tens hn.clear_top
  len_K' w p := by
    have h : len (⊤ : Q.Cut) = 1 := hr
    rw [Cut.len_tens, s.len_K', h, mul_one]
  K'_zero _ := by rw [s.K'_zero, Cut.top_tens_top]
  K'_sup _ _ _ := by rw [s.K'_sup, Cut.inf_tens]
  diag w v p hp := by
    rw [hc] at hp
    rw [padded_diag, s.diag w v p hp]
    simp only [pad_iInf, pad_cross]
  add hp h w v U V := by
    rw [hc] at hp
    rw [padded_diag, ← pad_tens, ← pad_cross, ← pad_inf]
    exact pad_mono _ (s.add hp h ..)
  delete a P p q hP hp hq := by
    obtain ⟨f⟩ := ha a
    rw [hc] at hP hp hq
    rw [ha.volume]
    refine (f.len_eq _ _ ?_).trans (s.delete (Arena.std T a.w) P p q hP hp hq)
    rw [iso_inf, f.opp, iso_iInf, Cut.inf_tens, tens_left_iInf]
    exact congrArg _ (iInf_congr fun i => f.cyl i _)

namespace Absorb

variable {a : Arena (padded T Q r) ι} (f : Absorb a)

private def side (B : A.Bundle) :
    a.X ⊗ᵦ B ≅ᵦ (Arena.std T a.w).X ⊗ᵦ f.R ⊗ᵦ B :=
  (f.e.tens (.refl B)).trans (AC.Bundle.assoc ..)

private lemma side_eq (B : A.Bundle) (x : a.X.Cut) (y : (Arena.std T a.w).X.Cut)
    (h : f.e.fiber.hom.map x = y ⊗ₛ ⊤) :
    (f.side B).fiber.hom.map (x ⊗ₛ ⊤) = y ⊗ₛ ⊤ := by
  rw [side, AC.Bundle.Iso.trans_fiber, AC.Bundle.assoc_fiber,
    AC.Bundle.Iso.tens_fiber, Iso.trans_hom, Hom.comp_map, iso_tens, h, iso_top,
    map_assoc_tens, Cut.top_tens_top]

private lemma target (B : A.Bundle) (p : ι → Profile G) (M : (a.X ⊗ᵦ B).Cut) :
    (f.side B).fiber.cut (a.target B p M) =
      (Arena.std T a.w).target (f.R ⊗ᵦ B) p ((f.side B).fiber.cut M) := by
  rw [Arena.target, Arena.target, map_inf]
  exact congrArg _ (f.side_eq B _ _ (f.slots p))

end Absorb

def arenaTest (a : Arena T ι) (B : A.Bundle)
    (p : ι → Profile G) (M : (a.X ⊗ᵦ B).Cut) (P : Tags (a.X ⊗ᵦ B).Cut) :
    Test T (a.X ⊗ᵦ B) ι :=
  ⟨⟨fun i H => a.K i H ⊗ₛ ⊤⟩, p, M, P⟩

namespace Dye

def Rule (d : Dye T) (a : Arena T ι) : Prop :=
  ∀ (B : A.Bundle) (w : ℝ) (p : ι → Profile G)
    (M : (a.X ⊗ᵦ B).Cut) (P : Tags (a.X ⊗ᵦ B).Cut),
    B.Neutral → (∀ i, T.cost.Regular (p i)) →
    (a.X ⊗ᵦ B).Clear M → (∀ x ∈ P, (a.X ⊗ᵦ B).Clear x.2) → P.Apart →
    d.read w (arenaTest a B p M P) =
      (a.X ⊗ᵦ B).D.pressureBetween ⊥ (a.target B p M) w P.penalty

structure Done (d : Dye T) : Prop where
  neutral : d.Q.Neutral
  rank : d.Q.rank = 1
  pattern (w) : Pattern (d.m w)
  clear (w q) : (T.tape w ⊗ᵦ d.Q).Clear (d.m w q)
  rule {κ : Type} [Finite κ] (w : κ → ℝ) : d.Rule (Arena.std T w)

variable {d : Dye T}

variable [A.Ntensor] [ArenaAPI]

lemma Done.length (h : d.Done) (w : ℝ) (q : Portion) :
    len (d.m w q) = max (w - q.len) 0 := by
  let a := Arena.std T (fun _ : Empty => 0)
  let X := a.X ⊗ᵦ A.unit
  have hn : X.Neutral :=
    (AC.Bundle.Neutral.tensor (B:=fun _ => T.tape 0) (fun i => Empty.elim i)).tens A.neutral_unit
  have hr : X.rank = 1 := by unfold X; rw [AC.Bundle.rank_tens, a.rank_eq]; simp
  have ht : HeckeWeil.AR.total X.Cut = 1 := hr
  have hD : X.D.Neutral :=
    X.D.neutral_iff_call_put.mpr (X.semistable_iff_slopes.mp hn)
  let p : Empty → Profile G := fun _ => 0
  have htarget : a.target A.unit p ⊤ = ⊤ := by
    rw [Arena.target, Arena.slots, iInf_of_empty, Cut.top_tens_top, top_inf_eq]
  calc len (d.m w q)
      _ = d.read w (arenaTest a A.unit p ⊤ [(q,⊥)]) :=
        (d.read_single hr w q _ p).symm
      _ = X.D.pressureBetween ⊥ (a.target A.unit p ⊤) w (Tags.penalty [(q,⊥)]) :=
        h.rule _ _ _ _ _ _ A.neutral_unit (fun i => i.elim) hn.clear_top
          (by simpa using hn.clear_bot)
          (by simp [Tags.apart_cons])
      _ = _ := by
        rw [htarget, Degree.pressureBetween_bot_top,
          Tags.penalty_cons, Tags.penalty_nil, Degree.pressure_add,
          Degree.penalize_bot _ q.len.coe_nonneg,
          Degree.pressure_shift, Degree.pressure_zero, hD.call, neg_neg,
          ht, mul_one, add_comm, ← sub_eq_add_neg]

def Done.tickets (h : d.Done) (r : ℝ) : Tickets (padded T d.Q r) where
  mask := d.m
  clear := h.clear
  length := h.length
  inside w := (h.pattern w).inside
  glue w := (h.pattern w).glue
  empty w := (h.pattern w).empty

lemma Done.pressure (h : d.Done) (ha : Absorbs T d.Q r)
    (hc : (padded T d.Q r).cost = T.cost) : (h.tickets r).Pressure := by
  intro κ _ a B w p M P hB hp hM hP hap
  rw [hc] at hp
  obtain ⟨f⟩ := ha a
  let e := f.side B
  let B' := f.R ⊗ᵦ B
  let b := Arena.std T a.w
  let M' := e.fiber.cut M
  let P' := P.on e.fiber.cut
  have hn := hM.neutral.iso e
  have hP' : ∀ x ∈ P', (b.X ⊗ᵦ B').Clear x.2 := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := (Tags.mem_on ..).mp hx
    exact (hP y hy).map e.hom hn
  calc _
    _ = d.read w (arenaTest b B' p M' P') :=
      probe_iso_left (fun i H => a.K i H ⊗ₛ ⊤) p M (d.K w) (d.m w) P e.fiber
        (fun i H => f.side_eq B _ _ (f.K i H))
    _ = _ := by
      rw [h.rule _ B' w p M' P' (f.neutral.tens hB) hp (hM.map e.hom hn) hP' (hap.on _),
          ← e.pressureBetween_cut, map_bot, f.target]
      unfold P'; rw [Tags.penalty_on]

end Dye
end C09.Mask
end OAI.NumberTheory.BSD
