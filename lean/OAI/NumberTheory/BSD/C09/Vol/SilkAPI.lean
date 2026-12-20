module

public import OAI.NumberTheory.BSD.C09.Vol.VolumeAPI
public import OAI.NumberTheory.BSD.C09.Mask.Silks

/-! # Sections and silk slots -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C09
open HeckeWeil.AR

namespace Arena

variable {A : AC} [A.Tensor] {G : PhaseGroup} {T : Kernel A G}
  {ι : Type} [Finite ι] (a : Arena T ι)

/-- Silk version of a kernel condition. -/
def K' (s : Silks T) (i : ι) (p : Profile G) : a.X.Cut :=
  a.cyl i (s.K' (a.w i) p)

/-- Silk slots. -/
def slots' (s : Silks T) (c : ι → Profile G) : a.X.Cut :=
  ⨅ i, a.K' s i (c i)

/-- Section with ordinary + silk slots. -/
def oppSilk (s : Silks T) (P : PGraph G ι) (p c : ι → Profile G) : a.X.Cut :=
  a.opp P p ⊓ a.slots' s c

end Arena

class SilkAPI : Prop where
  diag_eq_silk {A : AC} [A.Tensor] [A.Ambient] {G : PhaseGroup}
      {T : Kernel A G} [T.Sound] {ι : Type} [Finite ι] (a : Arena T ι)
      (s : Silks T) {i j : ι} (h : i ≠ j) {p : Profile G}
      (hp : T.cost.Regular p) :
      a.diag i j p = ⨅ F, ⨅ H, ⨅ (_ : p.Rect F H), a.K' s i F ⊔ a.K' s j H
  diag_inc_silk {A : AC} [A.Tensor] [A.Ambient] {G : PhaseGroup}
      {T : Kernel A G} [T.Sound] {ι : Type} [Finite ι] (a : Arena T ι)
      (s : Silks T) {i j : ι} (h : i ≠ j) {p F H : Profile G}
      (hp : T.cost.Regular p) (hr : p.Rect F H) (u v : Profile G) :
      a.diag i j p ⊓ (a.K' s i u ⊓ a.K' s j v) ≤
       a.K' s i (u + F) ⊔ a.K' s j (v + H)
  clear_slot' {A : AC} [A.Tensor] [A.Ambient] {G : PhaseGroup}
      {T : Kernel A G} [T.Sound] {ι : Type} [Finite ι] (a : Arena T ι)
      (s : Silks T) (i p) : a.X.Clear (a.K' s i p)
  clear_slots' {A : AC} [A.Tensor] [A.Ambient] {G : PhaseGroup}
      {T : Kernel A G} [T.Sound] {ι : Type} [Finite ι] (a : Arena T ι)
      (s : Silks T) (c) : a.X.Clear (a.slots' s c)
  good_oppSilk {A : AC} [A.Tensor] [A.Ambient] {G : PhaseGroup}
      {T : Kernel A G} [T.Sound] {ι : Type} [Finite ι] (a : Arena T ι)
      (s : Silks T) (P : PGraph G ι) {p : ι → Profile G}
      (hp : ∀ i, T.cost.Regular (p i)) (c) :
      a.X.Good (a.oppSilk s P p c)

  len_oppSilk {A : AC} [A.Tensor] [A.Ambient] {G : PhaseGroup}
      {T : Kernel A G} [T.Sound] {ι : Type} [Fintype ι] (a : Arena T ι)
      (s : Silks T) {P : PGraph G ι} {p c : ι → Profile G} (hP : P.Regular T.cost)
      (hp : ∀ i, T.cost.Regular (p i)) (hc : ∀ i, T.cost.Regular (c i)) :
      len (a.oppSilk s P p c) =
       T.volume P (fun i => P.eff a.w i - (p i).mass - (c i).mass)
  call_oppSilk_tr {A : AC} [A.Tensor] [A.Ambient] {G : PhaseGroup}
      {T : Kernel A G} [T.Sound] {ι : Type} [Fintype ι] (a : Arena T ι)
      (s : Silks T) {P : PGraph G ι} {p c : ι → Profile G}
      (hP : P.Regular T.cost)
      (hp : ∀ i, T.cost.Regular (p i)) (hc : ∀ i, T.cost.Regular (c i))
      (x : ℝ) (z : Z G) :
      a.X.D.callOn (a.oppSilk s P (fun i => (p i).tr z) c) (-(x * z.freq)) =
       z.freq * T.volume (P.aug (fun i => star (p i)))
         (Sum.elim (fun i => P.eff a.w i - (p i).mass - (c i).mass)
           (fun _ => x - ∑ i, (p i).comass))

end OAI.NumberTheory.BSD.C09

namespace OAI.NumberTheory.BSD.C09.Arena

export BSD.C09.SilkAPI (diag_eq_silk diag_inc_silk clear_slot' clear_slots' good_oppSilk len_oppSilk call_oppSilk_tr)

end OAI.NumberTheory.BSD.C09.Arena

namespace OAI.NumberTheory.BSD.C09.Arena
open HeckeWeil.AR

variable [SilkAPI] {A : AC} [A.Tensor] [A.Ambient] {G : PhaseGroup}
  {T : Kernel A G} [T.Sound] {ι : Type} [Fintype ι] (a : Arena T ι)

theorem call_oppSilk (s : Silks T) {P : PGraph G ι} {p c : ι → Profile G}
    (hP : P.Regular T.cost)
    (hp : ∀ i, T.cost.Regular (p i)) (hc : ∀ i, T.cost.Regular (c i))
    (x : ℝ) :
    a.X.D.callOn (a.oppSilk s P p c) (-x) =
      T.volume (P.aug (fun i => star (p i)))
        (Sum.elim (fun i => P.eff a.w i - (p i).mass - (c i).mass)
          (fun _ => x - ∑ i, (p i).comass)) := by
  simpa using a.call_oppSilk_tr s hP hp hc x 1

end OAI.NumberTheory.BSD.C09.Arena
