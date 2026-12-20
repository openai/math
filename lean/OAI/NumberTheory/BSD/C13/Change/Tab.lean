module

public import OAI.NumberTheory.BSD.C13.Turn
public import OAI.NumberTheory.BSD.C07.Pair.Horiz
public import OAI.NumberTheory.BSD.C07.Pair.Plus.Statistic
public import OAI.NumberTheory.BSD.C14.Box.PointDefs
public import OAI.NumberTheory.BSD.Central.Point.Good
public import OAI.NumberTheory.BSD.C04.Packet.Relabel

@[expose] public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.HeckeWeil.AR
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen

namespace OAI.NumberTheory.BSD
open C07

namespace C13

variable {L : Type*} [ValLat L] [BoundedOrder L] {ι G : Type*}

/-- A system of commuting panels at a fixed width. -/
def Paneled (c : ℝ) (p : ι → G → ℝ → L) : Prop :=
  ∃ Q : ι → Panel L G, (∀ i, (Q i).width = c) ∧ (∀ i, (Q i).pkt = p i) ∧
    Pairwise fun i j => (Q i).Comm (Q j)

variable {c : ℝ} {p : ι → G → ℝ → L}

def Paneled.panel (h : Paneled c p) (i : ι) : Panel L G where
  width := c
  pos := by obtain ⟨Q,w,_⟩ := h; rw [← w i]; exact (Q i).pos
  pkt := p i
  mono := by obtain ⟨Q,_,e,_⟩ := h; rw [← e i]; exact (Q i).mono
  law := by obtain ⟨Q,w,e,_⟩ := h; rw [← e i, ← w i]; exact (Q i).law

theorem Paneled.comm (h : Paneled c p) {i j : ι} (ne : i ≠ j) :
    (h.panel i).Comm (h.panel j) := by
  obtain ⟨Q,w,e,g⟩ := id h
  have he : Q = h.panel := funext fun i => Panel.ext (w i) (e i)
  rw [← he]
  exact g ne

variable {X : Case} {S : ArithSys} (F : BSD.Mixed.Bank X S) (dir : Fin X.a)
    {d : ℕ} (z : Fin d ↪ ℕ) (t : Fin d → ℚ)

structure TabLaw (c : ℚ) : Prop where
  rank : (F.turn dir z t c).rank = (c : ℝ)^d
  rank_raw : (F.turn dir z t c).rank = (horizObj S.coord (fun _ : Fin d => c)).rank
  neutral : (F.turn dir z t c).Neutral
  panels (P : S.A.Point) (hP : P.Good (S.goodEnv X.E).place) :
    Paneled (c : ℝ) (fun i g r => P.dspec (F.turn dir z t c) (F.tab dir z t c i g r))
  dgood (i : Fin d) (g : Dyad) (k : ℚ) :
    (F.turn dir z t c).DGood (F.tab dir z t c i g k)
  stat {τ : Type} (σ : Fin d → Dyad) (tag : τ → Fin d → Dyad)
    (K : S.A.Bundle) (k : τ → K.DCut) (v : ℝ) :
    len (statistic (F.tab dir z t c) (fun j => σ + tag j) k v) =
    len (statistic
      (fun i (g : Dyad) => horizPkt S.coord X.E (fun _ => c) i g)
      tag k v)
  zero :
    ∃ (K : S.A.Bundle)
      (e : F.turn dir z 0 c ≅ᵦ horizObj S.coord (fun _ : Fin d => c) ⊗ᵦ K),
      K.Neutral ∧ K.rank = 1 ∧ ∀ i (g : Dyad) r,
        e.fiber.hom.dmap (horizPkt S.coord X.E (fun _ => c) i g r ⊗ᵈ ⊤) = F.tab dir z 0 c i g r

class TabAPI : Prop where
  run {X : Case} {S : ArithSys} (F : BSD.Mixed.Bank X S) (dir : Fin X.a)
      {d : ℕ} (z : Fin d ↪ ℕ) (t : Fin d → ℚ) {c : ℚ} (hc : 0 < c) :
    TabLaw F dir z t c

end C13

namespace Mixed.Bank

open C13

variable [TabAPI]
variable {X : Case} {S : ArithSys} (F : Bank X S) (dir : Fin X.a)
    {d : ℕ} (z : Fin d ↪ ℕ) (t : Fin d → ℚ)
    {c : ℚ} (hc : 0 < c)

include hc

theorem rank_turn : (F.turn dir z t c).rank = (c : ℝ)^d :=
  (TabAPI.run F dir z t hc).rank

theorem rank_turn_raw :
    (F.turn dir z t c).rank = (horizObj S.coord (fun _ : Fin d => c)).rank :=
  (TabAPI.run F dir z t hc).rank_raw

theorem neutral_turn : (F.turn dir z t c).Neutral :=
  (TabAPI.run F dir z t hc).neutral

theorem tab_dgood (i : Fin d) (g : Dyad) (k : ℚ) :
    (F.turn dir z t c).DGood (F.tab dir z t c i g k) :=
  (TabAPI.run F dir z t hc).dgood i g k

theorem zero_iso :
    ∃ (K : S.A.Bundle)
      (e : F.turn dir z 0 c ≅ᵦ horizObj S.coord (fun _ : Fin d => c) ⊗ᵦ K),
      K.Neutral ∧ K.rank = 1 ∧ ∀ i (g : Dyad) r,
        e.fiber.hom.dmap (horizPkt S.coord X.E (fun _ => c) i g r ⊗ᵈ ⊤) = F.tab dir z 0 c i g r :=
  (TabAPI.run F dir z 0 hc).zero

theorem stat_tab {τ : Type} (σ : Fin d → Dyad) (tag : τ → Fin d → Dyad)
    (K : S.A.Bundle) (k : τ → K.DCut) (v : ℝ) :
    len (statistic (F.tab dir z t c) (fun j => σ + tag j) k v) =
    len (statistic
      (fun i (g : Dyad) => horizPkt S.coord X.E (fun _ => c) i g)
      tag k v) :=
  (TabAPI.run F dir z t hc).stat σ tag K k v

variable (P : S.A.Point) (hP : P.Good (S.goodEnv X.E).place)

def tab_panel (i : Fin d) : Panel (P.obj (F.turn dir z t c)).DCut Dyad :=
  ((TabAPI.run F dir z t hc).panels P hP).panel i

@[simp] theorem tab_panel_width (i : Fin d) :
    (F.tab_panel dir z t hc P hP i).width = c := rfl

@[simp] theorem tab_panel_pkt (i : Fin d) (g : Dyad) (r : ℝ) :
    (F.tab_panel dir z t hc P hP i).pkt g r =
      P.dspec (F.turn dir z t c) (F.tab dir z t c i g r) := rfl

theorem tab_panel_comm {i j : Fin d} (ne : i ≠ j) :
    (F.tab_panel dir z t hc P hP i).Comm (F.tab_panel dir z t hc P hP j) :=
  ((TabAPI.run F dir z t hc).panels P hP).comm ne

end Mixed.Bank
end OAI.NumberTheory.BSD
