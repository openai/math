module

public import OAI.NumberTheory.BSD.C09.Vol.Section
public import OAI.NumberTheory.BSD.C09.Vol.Sound
public import OAI.NumberTheory.BSD.C08.Diag.Def
public import OAI.NumberTheory.BSD.C03.Slope.Conv

public section
noncomputable section
namespace OAI.NumberTheory.BSD.C09
open Filter Topology

class SectionAPI : Prop where
  cost_good {A : AC} [A.Tensor] [A.Ambient] {G : PhaseGroup}
      (T : Kernel A G) [T.Sound]
      : T.cost.Good
  good_K {A : AC} [A.Tensor] [A.Ambient] {G : PhaseGroup}
      (T : Kernel A G) [T.Sound]
      (w : ℝ) {p : Profile G} (hp : T.cost.Regular p) :
      (T.tape w).Good (T.K w p)
  price_K {A : AC} [A.Tensor] [A.Ambient] {G : PhaseGroup}
      (T : Kernel A G) [T.Sound]
      (w : ℝ) {p : Profile G} (hp : T.cost.Regular p) :
      (T.tape w).price (T.K w p) = -T.cost.h p w

  neutral {A : AC} [A.Tensor] [A.Ambient] {G : PhaseGroup}
      {T : Kernel A G} [T.Sound] {ι : Type} [Finite ι] (a : Arena T ι)
      : a.X.Neutral
  good_cyl {A : AC} [A.Tensor] [A.Ambient] {G : PhaseGroup}
      {T : Kernel A G} [T.Sound] {ι : Type} [Finite ι] (a : Arena T ι)
      (i : ι) {U} (h : (T.tape (a.w i)).Good U) :
      a.X.Good (a.cyl i U)
  clear_cyl {A : AC} [A.Tensor] [A.Ambient] {G : PhaseGroup}
      {T : Kernel A G} [T.Sound] {ι : Type} [Finite ι] (a : Arena T ι)
      (i : ι) {U} (h : (T.tape (a.w i)).Clear U) :
      a.X.Clear (a.cyl i U)
  good_slot {A : AC} [A.Tensor] [A.Ambient] {G : PhaseGroup}
      {T : Kernel A G} [T.Sound] {ι : Type} [Finite ι] (a : Arena T ι)
      (i : ι) {p : Profile G} (hp : T.cost.Regular p) :
      a.X.Good (a.K i p)
  clear_diag {A : AC} [A.Tensor] [A.Ambient] {G : PhaseGroup}
      {T : Kernel A G} [T.Sound] {ι : Type} [Finite ι] (a : Arena T ι)
      {i j : ι} (h : i ≠ j) (p : Profile G) :
      a.X.Clear (a.diag i j p)
  diag_inc {A : AC} [A.Tensor] [A.Ambient] {G : PhaseGroup}
      {T : Kernel A G} [T.Sound] {ι : Type} [Finite ι] (a : Arena T ι)
      {i j : ι} (h : i ≠ j) {p F H : Profile G}
      (hr : p.Rect F H) (u v : Profile G) :
      a.diag i j p ⊓ (a.K i u ⊓ a.K j v) ≤ a.K i (u + F) ⊔ a.K j (v + H)
  clear_sec {A : AC} [A.Tensor] [A.Ambient] {G : PhaseGroup}
      {T : Kernel A G} [T.Sound] {ι : Type} [Finite ι] (a : Arena T ι)
      (P : PGraph G ι) : a.X.Clear (a.sec P)
  good_slots {A : AC} [A.Tensor] [A.Ambient] {G : PhaseGroup}
      {T : Kernel A G} [T.Sound] {ι : Type} [Finite ι] (a : Arena T ι)
      {p : ι → Profile G} (hp : ∀ i, T.cost.Regular (p i)) :
      a.X.Good (a.slots p)
  good_opp {A : AC} [A.Tensor] [A.Ambient] {G : PhaseGroup}
      {T : Kernel A G} [T.Sound] {ι : Type} [Finite ι] (a : Arena T ι)
      (P : PGraph G ι) {p : ι → Profile G} (hp : ∀ i, T.cost.Regular (p i)) :
      a.X.Good (a.opp P p)
  tendsto_sec {A : AC} [A.Tensor] [A.Ambient] {G : PhaseGroup}
      {T : Kernel A G} [T.Sound] {ι : Type} [Finite ι] (a : Arena T ι)
      {P : ℕ → PGraph G ι} {Q : PGraph G ι}
      (hl : ∀ n i j, (P n i j).Lsc) (hq : ∀ i j, (Q i j).Lsc)
      (hm : ∀ i j, Monotone (fun n => P n i j))
      (ht : ∀ i j z, Tendsto (fun n => P n i j z) atTop (𝓝 (Q i j z))) :
      Tendsto (fun n => a.sec (P n)) atTop (𝓝 (a.sec Q))

end OAI.NumberTheory.BSD.C09

namespace OAI.NumberTheory.BSD.Kernel

export BSD.C09.SectionAPI (cost_good good_K price_K)

end OAI.NumberTheory.BSD.Kernel

namespace OAI.NumberTheory.BSD.C09.Arena

export BSD.C09.SectionAPI (neutral good_cyl clear_cyl good_slot clear_diag diag_inc clear_sec good_slots good_opp tendsto_sec)

end OAI.NumberTheory.BSD.C09.Arena
