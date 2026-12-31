module

public import OAI.NumberTheory.Langlands.BlochKato.SW.Bin

/-!
# Mount the hall
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open _root_.MeasureTheory Filter
open scoped Classical Topology
open Test

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n : ℕ} {B : Movie K n 1} {R A : Type} {d : Knobs B} (g : Layout d.input R A)

abbrev Places := (Σ r : R, (edges g r)) ⊕ (A × g.primes)

def foot (gear : Gear B) (a : A) (p : B.C.split) : Seat where
  patch := .axis (bit (g.axis a).side) p
  low := bit (g.axis a).side
  arc := {0}
  τ _ := ((g.axis a).temp p).τ
  σ := gear.den p / Real.sqrt ((g.axis a).temp p).W

def mount (D : Deck) (ρ : ℝ → ℝ) (gear : Gear B) : Hall B (Places g) where
  toDeck := D
  seat
    | .inl ⟨r,x⟩ => bin g ρ r x
    | .inr (a,p) => foot g gear a p
  gear := gear
  t := g.s.t
  cap := d.input.C
  tax := d.input.kernel g.s.Δ g.s.φ

def manifest (D ρ gear) : Manifest g (mount g D ρ gear) where
  tag
    | .inl ⟨r,_⟩ => .inl r
    | .inr (a,p) => .inr (a,p)

namespace Mount

variable {g} (h : g.Good) {gear : Gear B} (v : gear.Valid)
include h

lemma finite [Finite R] [Finite A] : Finite (Places g) := by
  have fin (r) : Finite (edges g r) := (Grid.finite h r).to_subtype
  unfold Places; infer_instance

variable {ρ : ℝ → ℝ} {D : Deck}

lemma grid (gear) (s) : GridSeat ρ g.s.Δ ((mount g D ρ gear).seat s) := by
  rcases s with ⟨r,x⟩|⟨a,p⟩
  · exact Grid.grid h x.prop ρ
  · simp [GridSeat,mount,foot]

include v

lemma axis (a) {p} (hp : p ∈ g.primes) : AxisSeat g gear a p (foot g gear a p) where
  mem := hp
  patch := rfl
  temp := by
    have d0 : (0:ℝ) < gear.den p := by exact_mod_cast v.pos _
    have w := (h.axis a p hp).2
    simp [Seat.temp,Seat.weight,Seat.glow,foot,Gear.m,
      d0.ne', Real.sq_sqrt w.le]

lemma nice (e : D.primes = shown g) (a) {p} (hp : p ∈ g.primes) :
    (foot g gear a p).Nice D where
  mem := by simp [foot,e,hp]
  axis := by simp [foot]
  short := ⟨0,0,by norm_num, by simp [foot]⟩
  span := by simpa [foot] using D.span_nonneg
  measurable := measurableSet_singleton _
  continuous := continuous_const
  cap _ := ⟨(h.axis a p hp).1.1.le,(h.axis a p hp).1.2⟩
  pos := div_pos (by exact_mod_cast v.pos _) (Real.sqrt_pos.mpr (h.axis a p hp).2)

lemma valid (tp : Taper g.s.Δ g.s.φ ρ) (sw : B.SW) (i : d.input.Good)
    (e : D.primes = shown g)
    (bound : ∀ r, ∀ x ∈ edges g r, |x*g.s.X| + g.s.Δ ≤ D.span) :
    (manifest g D ρ gear).Valid where
  movie := sw
  input := i
  layout := h
  hall := {
    seat := by
      rintro (⟨r,x⟩|⟨a,p⟩)
      · exact Grid.nice h tp x.prop (bound r _ x.prop)
      · exact nice h v e a p.prop
    gear := v
    split := by change ∀ _ ∈ D.primes, _; rw [e]; exact shown_split _
    pos := h.scale.t_pos
    cap := i.C_pos.le
    tax := (i.kernel_pos _ _).le
  }
  primes := e
  t := rfl
  cap := rfl
  tax := rfl
  band := by
    rintro r (⟨s,x⟩|⟨a,p⟩) eq <;> cases eq
    exact Grid.band h tp gear x.prop
  axis := by
    rintro a p (⟨s,x⟩|⟨b,q⟩) eq <;> cases eq
    exact axis h v _ q.prop
  cover := by
    intro r y hy
    obtain ⟨x,⟨hx,inArc⟩,u⟩ := Grid.cover h (ρ:=ρ) hy
    refine ⟨.inl ⟨r,⟨x,hx⟩⟩,⟨rfl,inArc⟩,?_⟩
    rintro (⟨s,z,hz⟩|⟨a,p⟩) ⟨eq,a⟩ <;> cases eq
    obtain rfl := u z ⟨hz,a⟩
    rfl
  assign a p hp := by
    refine ⟨.inr (a,⟨p,hp⟩),rfl,?_⟩
    rintro (⟨s,x⟩|⟨b,q,hq⟩) eq <;> cases eq
    rfl

lemma exists_deck [Finite R] (tp : Taper g.s.Δ g.s.φ ρ) (sw : B.SW)
    (i : d.input.Good) : ∃ D, (manifest g D ρ gear).Valid := by
  have fin (r) : Finite (edges g r) := (Grid.finite h r).to_subtype
  let f : (Σ r : R, edges g r) → ℝ := fun x => |x.2.val * g.s.X| + g.s.Δ
  obtain ⟨s,b⟩ := (Set.finite_range f).bddAbove
  exact ⟨⟨max s 0,le_max_right ..,shown g⟩,valid h v tp sw i rfl
    (fun r x hx => (b (Set.mem_range_self (f:=f) ⟨r,⟨x,hx⟩⟩)).trans (le_max_left ..))⟩

end Mount

end OAI.NumberTheory.Langlands.BlochKato.SW
