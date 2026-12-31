module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Aisle
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.FINBench

/-!
# The theater and FIN

* Interface bench.
* Assumption `Cue`: every edge postal and movement paid.
* Trails for edges.
* Raising for the vertex reading.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology ENNReal Classical
open TP
open Studio Scale
open scoped DC
open Twist
open Local Fabric

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc

open ENV

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {p : ℕ} [Fact p.Prime]

variable {s : Theater K p}
  {I : Type} [Fintype I] [DecidableEq I] {S : Shader p I}
  {x y z : ℕ}
open Gazette

open FIN CMP

variable (b : Band s S) (J : Finset ℕ) (B : Board) (D : NNReal)

abbrev Band.bench : Bench s.A p I := ⟨⟨J,s.D,B,D⟩,b.staff⟩


local notation "Q" => b.bench J B D
local notation "room" x:arg r:arg => b.hall x r B.C
local notation "dawn" x:arg => -drip K x (FIN.Route.day (FIN.Bench.toRoute Q))
local notation "night" x:arg => -drip K x (FIN.Route.cold (FIN.Bench.toRoute Q))

structure Cue : Prop where
  nn : 0 ≤ B.a
  low : B.a ≤ B.C
  high : B.C ≤ B.B
  card (e : FIN.Edge J) : Postcard (B.ribbon K e)
  move (e : FIN.Edge J) : ∃ l h r,
    b.coat.Price s.D e.x e.y (B.ribbon K e) B.B B.C B.C B.C l h r
      (fare K e.x e.y (Q).cold (Q).cold)

abbrev playOut (i : ↥J) := (Q).restore i (Q).cold
abbrev screen (i : ↥J) := ((Q).vx i).up (Q).day_le_cold

abbrev seats (i : ↥J) := s.g.desk s.T (room i B.a) (night i)
abbrev guests (i : ↥J) := s.g.desk s.T (room i B.C) (night i)
abbrev late (i : ↥J) := s.g.desk s.T (room i B.C) (dawn i)

theorem coldFare (x) : s.g.Fare x (night x) := ⟨_,_,drip_cold ..⟩

namespace Concert

variable {b J B D} {ρ : AbsGal ℚ →* Matrix I I ℤ_[p]}
  {v : s.g.Medium I} {t : s.g.Medium MonoT}
  (h : Concert b ρ v t) (c : Cue b J B D)
include h

theorem shift (x : ℕ) {a c a' c'} (step : S.Step a c a' c')
    {q} (fare : s.g.Fare x q) (σ : s.g.Issue s.T I) :
    ∀ᶠ ω in s.T.env,
      (((b.staff.raise x a c a' c').op (height p (s.T.idx ω))).map (add_zero q).le).H 1
        (s.T.rep (s.g.desk s.T (b.hall x a c) q σ) ω) =
      s.T.rep (s.g.desk s.T (b.hall x a' c') q σ) ω := by
  let f : Cable (s.g.floorX (b.hall x a c) ∅ q)
      (s.g.floorX (b.hall x a' c') ∅ q) :=
    fun n => ((b.staff.raise x a c a' c').op (height p n)).map (add_zero q).le
  exact advance h.pin (h.toPlays.lit ..) (h.toPlays.lit ..)
    (silent_empty (h.toPlays.lit ..)) fare fare (f := f)
    (Eventually.of_forall fun _ => (h.toPlays.raise_view x step _).trail _) σ

include c in
theorem finale (i : ↥J) (σ : s.g.Issue s.T I) :
    ∀ᶠ ω in s.T.env,
      ((playOut b J B D i).slot.f (height p (s.T.idx ω))).H 1
        (s.T.rep (seats b J B D i σ) ω) = s.T.rep (guests b J B D i σ) ω := by
  have step : S.Step B.a B.C B.C B.C := ⟨fun _ => c.low,fun _ => le_rfl⟩
  exact h.shift i step (coldFare b J B D i) σ

theorem exiting_any (r : ℝ) (i : ↥J) {d : Holes} (le : d ≤ (Q).cold)
    (fare : s.g.Fare i (-drip K i d)) (σ : s.g.Issue s.T I) :
    ∀ᶠ ω in s.T.env,
      ((((Q).socket i r ∅).up le).slot.f (height p (s.T.idx ω))).H 1
        (s.T.rep (s.g.desk s.T (room i r) (night i) σ) ω) =
      s.T.rep (s.g.desk s.T (room i r) (-drip K i d) σ) ω := by
  let f : Cable (s.g.floorX (room i r) ∅ (night i))
      (s.g.floorX (room i r) ∅ (-drip K i d)) :=
    fun n => (((Q).socket i r ∅).up le).slot.f (height p n)
  exact advance h.pin (h.toPlays.lit ..) (h.toPlays.lit ..)
    (silent_empty (h.toPlays.lit ..)) (coldFare b J B D i) fare (f := f)
    (Eventually.of_forall fun _ => Trail.up _ _ _ (((Q).socket i r ∅).anti le)) σ

theorem exiting (i : ↥J) (σ : s.g.Issue s.T I) :
    ∀ᶠ ω in s.T.env,
      ((screen b J B D i).slot.f (height p (s.T.idx ω))).H 1
        (s.T.rep (guests b J B D i σ) ω) = s.T.rep (late b J B D i σ) ω := by
  have day : s.g.Fare i (dawn i) := ⟨_,_,drip_day _ _ h.arch _⟩
  exact h.exiting_any B.C i (Q).day_le_cold day σ

theorem vanished (i : ↥J) (σ : s.g.Issue s.T I) (hz : z ∉ J)
    (a : ℝ) (hσ : ∀ j, s.g.Faint s.T t i z ∅ (σ i j)) :
    s.g.desk s.T (room i a) (night i) σ = 0 := by
  have hp : Balcony (K := K) i z ∅ := ⟨ne_of_mem_of_not_mem i.property hz,.inl rfl⟩
  have seat := h.seat hp a B.C
  obtain ⟨_,_,e⟩ := coldFare b J B D i
  rw [e, desk_line, issue, LinearMap.comp_apply, pack_eq, map_sum]
  exact Finset.sum_eq_zero fun j _ => seat.2 _ (hσ j) j _ _

theorem jump {a r} (hab : a ≤ r) (x k m) :
    Trail (room x a) (room x r) (((Q).jump x a r k (Q).cold).slot.f m) (Ghost.id hush _ _) := by
  have view := (h.toPlays.raise_view x ⟨fun _ => hab,fun _ => le_refl B.C⟩ m).cut
    (empty_subset k)
  rw [Ghost.cut_id] at view
  exact view.trail (add_zero _).le

include c
variable (e : FIN.Edge J)

theorem east (m) :
    Trail (room e.x B.a) (room e.x B.B) (((Q).east e (Q).cold).slot.f m)
      (Ghost.id hush _ _) := by
  rw [← Ghost.id_comp (Ghost.id ..)]
  exact (h.jump (D := D) (J := J) (B := B) c.high e.x (B.rim K e) m).comp
    (h.jump (D := D) (J := J) c.low e.x (B.rim K e) m)

theorem west :
    ∀ᶠ n in uf.f, Trail (room e.y B.a) (room e.x B.B)
      (((Q).west e (Q).cold (Q).cold).slot.f (height p n))
      (s.g.voice v e.x e.y (B.ribbon K e) n) := by
  obtain ⟨_,_,_,pr⟩ := c.move e
  filter_upwards [h.move pr (c.card e) (fare_le ..)] with n hn
  rw [← Ghost.comp_id (s.g.voice ..)]
  exact hn.comp (h.jump (D := D) (J := J) (B := B) c.low e.y (B.rim K e) _)

end Concert

end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc
