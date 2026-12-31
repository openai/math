module

public import OAI.NumberTheory.Langlands.BlochKato.SW.Toggle

/-!
# Visit choice and active phases

Choice of beam directing each seat, necessarily the visiting one when
there is one. Two-lane origins of seat temperatures. Bases of the
swept head.

Active criterion for a ticket. Oriented depth limit at a badge.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open _root_.MeasureTheory Filter Cal _root_.Matrix
open scoped Classical Topology ComplexOrder Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n : ℕ} {B : Movie K n 1} {T : Type} {H : Hall B T} {W : Wave B} {p : Nat.Primes} {w : W.Dot p}

namespace Hall

variable (H W)

/-- A seat director, fixed deterministically from the finite touch table. -/
def director (z : W.Ω p) (s : T) : Beam :=
  let f (v : H.beams p → Bool) :=
    if h : ∃ b, v b = true then h.choose.val else Beam.h
  f (fun b => decide (Touch W (H.seat s) b z.1 z.2))

def mark (z : W.Ω p) (s : T) := W.label (H.director W z s) z.1 z.2

def merit (z : W.Ω p) (s : T) (b : Beam) :=
  (H.seat s).depth (patch p b) (W.pull b z.1 z.2)

def source (z : W.Ω p) : Track T → Tilt.Origin
| none => { beam := none, temp := 0 }
| some c =>
  let b := H.director W z c.1
  { beam := some b, temp := H.merit W z c.1 b }

def depth (z : W.Ω p) (s : T) (x : ℝ) :=
  let b := H.director W z s
  W.contact b z.1 z.2 x * H.merit W z s b

namespace Sound
variable {H W} (h : H.Sound)
include h

lemma directs {z : W.Ω p} {s b}
    (hz : Touch W (H.seat s) b z.1 z.2) :
    H.director W z s = b := by
  unfold director; dsimp only
  split
  · rename_i e
    exact (h.seat s).touch_unique (of_decide_eq_true e.choose_spec) hz
  · rename_i e
    exact (e ⟨⟨b,(h.seat s).touch_mem hz⟩, decide_eq_true hz⟩).elim

omit h in
lemma director_mem (z : W.Ω p) (s) :
    H.director W z s ∈ H.beams p := by
  unfold director; dsimp only; split
  · exact Subtype.property _
  · simp [Deck.beams]

lemma merit_off {z : W.Ω p} {s b}
    (e : H.director W z s ≠ b) : H.merit W z s b = 0 :=
  Seat.depth_off (mt (h.directs (z:=z)) e)

lemma source_temp (z : W.Ω p) (i) : 0 ≤ (H.source W z i).temp := by
  cases i
  · exact le_rfl
  · exact (h.seat _).nonneg ..

lemma crisp_dir (s i) :
    Crisp (fun z : W.Ray p i => H.director W ⟨i,z⟩ s) := by
  have k : Crisp (fun z : W.Ray p i =>
      fun b : H.beams p => decide (Touch W (H.seat s) b i z)) := by
    apply Crisp.pi; intro b
    simpa using (Crisp.const true).ite (Crisp.const false)
      ((h.seat s).touch_meas W (p:=p) b i)
  exact k.comp (fun v => if e : ∃ b, v b = true then e.choose.val else Beam.h)

lemma calm_depth (s x) :
    Calm (fun i (z : W.Ray p i) => H.depth W ⟨i,z⟩ s x) := by
  exact (Calm.sum (x:=fun b i (z : W.Ray p i) =>
      W.contact b i z x * H.merit W ⟨i,z⟩ s b)
    (H.beams p) (fun b _ => (W.calm_contact p b x).mul
      (W.calm_beam _ ((h.seat s).tight W).calm _))).congr fun i z =>
        Finset.sum_eq_single_of_mem _ (director_mem ..)
          (fun _ _ e => by rw [h.merit_off (Ne.symm e),mul_zero])

variable [Fintype T]

lemma crisp_mark (i) :
    Crisp (Y:=T → B.C.A (W.k i)) (fun z : W.Ray p i => H.mark W ⟨i,z⟩) :=
  Crisp.pi fun s => (h.crisp_dir s i).bind (fun b => W.crisp_label b i)

lemma base (z : W.Ω p) (g) (b) :
    Tone.ofParts (H.sweep (H.mark W z) g).parts
      (fun i => (H.source W z i).coeff b) =
      H.sound (patch p b) (W.pull b z.1 z.2) := by
  rw [← h.tone_sweep (H.mark W z) g _ _ (fun s hs =>
    by rw [mark,h.directs hs]), Head.tone]
  congr; funext i
  cases i with
  | none => simp [source,Tilt.Origin.coeff,Head.temps]
  | some c =>
    simp only [source,Tilt.Origin.coeff,Option.some.injEq]
    split
    · subst b; rfl
    · exact (h.merit_off (by assumption)).symm

end Sound
end Hall

namespace Badge.Present
variable {b : Badge H} (v : b.Present w) (s : H.Sound)
include v s

lemma directs : ∀ᶠ z in w.f, H.director W z b.index = b.beam :=
  v.life.mono fun _ => s.directs

lemma mark : ∀ᶠ z in w.f, H.mark W z b.index = W.label b.beam z.1 z.2 :=
  (v.directs s).mono fun z e => by rw [Hall.mark,e]

lemma depth_limit (f : Fork) (x) :
    Tendsto (fun z => f.wrap (H.depth W z b.index) x) w.f
      (𝓝 (b.factor f x * b.τ)) := by
  rw [factor,Seat.factor,mul_assoc]
  refine ((v.wrap f x).mul (v.depth s)).congr' ((v.directs s).mono fun z e => ?_)
  simp only [Fork.wrap, Hall.depth,e,← mul_assoc]
  rfl

end Badge.Present

namespace Ticket

variable {P : Type} (k : Ticket H W p P)

def reach (y : ℝ) := Real.exp (if k.f.low then -y else y)

lemma continuous_reach : Continuous k.reach := by
  unfold reach
  cases k.f.low <;> simp
  all_goals fun_prop

def active (i) : Set (W.Ray p i) :=
  {z | Touch W (k.b k.a).seat (k.b k.a).beam i z} ∩
  {z | Touch W (k.b k.c).seat (k.b k.c).beam i z} ∩
  {z | k.f.y < k.reach (W.pitch (k.b k.a).beam i z)}

lemma measurable_active (s : H.Sound) (i) : MeasurableSet (k.active i) :=
  (((s.seat _).touch_meas ..).inter ((s.seat _).touch_meas ..)).inter
    (measurableSet_lt measurable_const
      (k.continuous_reach.measurable.comp ((W.calm_pitch ..).meas i).measurable))

def cable (j : P) : Cable T := ((k.b j).index,false)
def lane (j : P) : Track T := some (k.cable j)

namespace Valid
variable [NeZero n] {k} {L : Leak H W} (v : k.Valid L w)
include v

lemma cables : Function.Injective k.cable := fun _ _ e =>
  v.injective (congrArg Prod.fst e)

lemma lanes : Function.Injective k.lane :=
  fun _ _ e => v.cables (Option.some.inj e)

lemma active : ∀ᶠ z in w.f, z.2 ∈ k.active z.1 := by
  have t := (k.continuous_reach.tendsto _).comp (v.present k.a).pitch
  exact ((v.present k.a).life.and (v.present k.c).life).and
    (t.eventually (lt_mem_nhds v.relay.room))

lemma linear (s : H.Sound) {z : W.Ω p} (hz : z.2 ∈ k.active z.1)
    (b) (hb : (H.source W z (k.lane k.a)).beam = some b ∨
      (H.source W z (k.lane k.c)).beam = some b) :
    k.f.Linear (W.contact b z.1 z.2) := by
  simp only [lane, Hall.source, cable, Option.some.injEq] at hb
  rw [s.directs hz.1.1,s.directs hz.1.2] at hb
  rcases hb with rfl|rfl
  · rw [Wave.contact,(v.present _).atPatch,v.relay.rel]
    exact k.f.rel_linear hz.2
  · rw [Wave.contact,(v.present _).atPatch,v.relay.axis]; exact k.f.axis_linear ..

end Valid
end Ticket

end OAI.NumberTheory.Langlands.BlochKato.SW
