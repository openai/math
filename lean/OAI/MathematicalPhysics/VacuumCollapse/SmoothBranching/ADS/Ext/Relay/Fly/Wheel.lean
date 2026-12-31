module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Shelf
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Strip

/-!
# The glider connectors: threading a station with strips

Basic parameters used for marking the arcs and building their optical
cores; cf. `Glide.Strip` (especially on quantization), ADS rgeo.

This file: specify the tile and tilt; derive the equations on the
relevant launches (even somewhat beyond where we'll use the ray).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc Geod DSL Strip T.Glide

variable [Request] [Design]

/-- Marking data shared by all the legs. Depends on the crop exactly
to truncate entire strips in the different crops. -/
structure Wheel (A : Type) where
  tape : Crop → Tape A
  ink : Year.Color → Ink A

namespace Wheel

section
variable {A : Type} [Field A] [LinearOrder A]
variable (k : Wheel A) (b : Ann A) (p : Table A) (r : Crop) (j : Year.Color)

def tilt (x : A) := (k.ink j).tilt (k.tape r) (shade j) x (slope b x)

/-- Speed modulation. -/
def gain (x : A) := k.tilt b r j x * (k.ink j).axial / p.axial x

/-- Optical strips. -/
def fringe : Fringe A where
  tile l := (k.ink j).axial * l 0 + (k.ink j).tick (k.tape r) (shade j) (level b l) * l 1
  base l := -(k.ink j).lag (k.tape r) (shade j) (level b l) * l 1
  tilt l := k.tilt b r j (level b l)
  focus := 0
  bias := 0

end

section
variable [Block] [Zoom] (h : Hall K) (w : D.Dial K)

def cutoff (r : Crop) : K := max (0.9965 * w.a) (limit h w r)
def endcut : K := tip h - 46.5 * w.Δ

/-- Trim only by endcuts. -/
structure Shelves (k : Wheel K) : Prop where
  good (r) : (k.tape r).Good
  width (r) : (k.tape r).width = w.Δ ^ 6
  low (r) : (k.tape r).low = cutoff h w r
  high (r) : (k.tape r).high = endcut h w
  step (r) : (k.tape r).step = K.smoothTransition
  post (r s) : (k.tape r).post = (k.tape s).post
  duty (r s) (i c) : (k.tape r).post i c → (k.tape r).duty i c →
    cutoff h w s < c → (k.tape s).duty i c

/-- The equations on post c; shim the launch covector with
a tile and a time term. -/
structure Jets (b : Ann K) (p : Table K) (k : Wheel K)
    (r : Crop) (j : Year.Color) (x c : K) : Prop where
  tick : (k.ink j).tick (k.tape r) (shade j) x = (k.ink j).time c
  lag : (k.ink j).lag (k.tape r) (shade j) x = (k.ink j).slip c
  phase :
    (k.gain b p r j x * p.axial x) • ![1, -slope b x, 0] =
      ![0, -(k.ink j).slip c, 0] + k.tilt b r j x • ![(k.ink j).axial, (k.ink j).time c, 0]

end

section
open scoped KArith
variable [Zoom] {b : Ann K} {p : Table K} {k : Wheel K} {r : Crop} {j : Year.Color}
variable {f : K}

theorem jets (q : (k.ink j).Ready (k.tape r) (shade j) f (slope b))
    {x c} (h : (k.tape r).Guard 46 (shade j) x c) (ne : p.axial x ≠ 0) :
    Jets b p k r j x c := by
  obtain ⟨t,s,d⟩ := q.field h
  refine ⟨t,s,?_⟩
  rw [gain, div_mul_cancel₀ _ ne, ← d]
  unfold tilt
  ext i; fin_cases i <;> simp
  karith

theorem tilt_close (q : (k.ink j).Ready (k.tape r) (shade j) f (slope b))
    (x : K) : |k.tilt b r j x - 1| ≤ 1/1000 :=
  q.tilt_close x

omit [Request] [Design] in
private theorem amp {z a y : K} (hp : a ≠ 0)
    (s : |z/a - 1| ≤ 0.001) (t : |y/a - 1| ≤ 0.001)
    {b : K} (h : |b-1| ≤ 1/1000) :
    b * y / z ∈ Set.Icc 0.99 1.01 := by
  rw [← div_div_div_cancel_right₀ hp, mul_div_assoc]
  have s := abs_le.mp s
  have t := abs_le.mp t
  have h := abs_le.mp h
  have p : 0 < z/a := by karith [s.1]
  have yl : 0 ≤ y / a - 0.999 := by karith [t.1]
  have yu : 0 ≤ 1.001 - y / a := by karith [t.2]
  have bp : 0 ≤ b := by karith [h.1]
  exact ⟨(le_div_iff₀ p).mpr (by karith [s.2,h.1,bp*yl]),
    (div_le_iff₀ p).mpr (by karith [s.1,h.2,bp*yu])⟩

theorem gain_mem (q : (k.ink j).Ready (k.tape r) (shade j) f (slope b))
    (x : K) (ne : p.axial 0 ≠ 0) (s : |p.axial x / p.axial 0 - 1| ≤ 0.001)
    (t : |(k.ink j).axial / p.axial 0 - 1| ≤ 0.001) :
    k.gain b p r j x ∈ Set.Icc 0.99 1.01 :=
  amp ne s t (tilt_close q x)

/-- On a strip the phase coordinates are linear in the Killing
labels. -/
def grid (k : Wheel K) (j : Year.Color) (c : K) (l : Launch K) :=
  (k.ink j).axial * l 0 + (k.ink j).time c * l 1

namespace Jets

variable {c : K} {l : Launch K}

theorem tile (g : Jets b p k r j (level b l) c) :
    (k.fringe b r j).tile l = k.grid j c l := by
  change _ + (k.ink j).tick _ _ _ * _ = _
  rw [g.tick]; rfl

theorem base (g : Jets b p k r j (level b l) c) :
    (k.fringe b r j).base l = -(k.ink j).slip c * l 1 := by
  change -(k.ink j).lag _ _ _ * _ = _
  rw [g.lag]

end Jets

theorem grid_add (k : Wheel K) (j : Year.Color) (c : K) (l d : Launch K) :
    k.grid j c (l+d) = k.grid j c l + k.grid j c d := by
  simp only [grid, Pi.add_apply]
  karith

/-- Strips priced for the two periodicities. -/
def tileStep (τ : K) := τ / (2*K.pi)
def baseStep (ratio : K) := (ratio * (2*K.pi))⁻¹

structure Periodic (k : Wheel K) (j : Year.Color) (c τ ratio : K) : Prop where
  tile (d) : Turn (d 0) → Turn (d 1) → IntK (k.grid j c d / τ)
  base {u} : Turn u → IntK (ratio * ((k.ink j).slip c * u))

theorem periodic {τ ratio a : K} {ω : K → K}
    (q : (k.ink j).Quantized (k.tape r) (shade j)
      (tileStep τ) (baseStep ratio) f a ω)
    {c : K} (hc : (k.tape r).post (shade j) c) (hd : (k.tape r).duty (shade j) c) :
    Periodic k j c τ ratio := by
  have ne : 2*K.pi ≠ 0 := ne_of_gt (by karith [K.pi_pos])
  constructor
  · intro d h0 h1
    have key {u z : K} (hz : IntK (z/tileStep τ)) (hu : Turn u) : IntK (z*u/τ) := by
      rw [show z*u/τ = z/tileStep τ * (u/(2*K.pi)) from by
        rw [tileStep, div_div_eq_mul_div, ← mul_div_assoc, eq_div_iff ne]
        karith]
      exact hz.mul hu
    rw [grid, add_div]
    exact (key q.axial.int h0).add (key (q.time hc hd).int h1)
  · intro u hu
    rw [show ∀ z, ratio * (z*u) = z/baseStep ratio * (u/(2*K.pi)) from fun z => by
      rw [baseStep, div_inv_eq_mul, ← mul_div_assoc, eq_div_iff ne]
      karith]
    exact (q.slip hc hd).int.mul hu

end

/-! ## Building wheels -/

/-- The real construction. Inputs e, l, u set widths and cutoffs.
Signal d is the relative zone gap; w and v are quantization steps,
a the target axial coefficient; ω the depth slope function. -/
def raw (e : ℝ) (l : Crop → ℝ) (u d : ℝ) (w v a : Year.Color → ℝ) (ω : ℝ → ℝ) :
    Wheel ℝ where
  tape r := Tape.real e (l r) u
  ink j := Ink.make (w j) (v j) d (a j) ω

variable [Block] [Zoom] (h : Hall K) (b : D.Dial K)

/-- Align with a raw construction. -/
def read (r : Hy (Wheel ℝ)) : Wheel K where
  tape s := Tape.lift (b.Δ ^ 6) (cutoff h b s) (endcut h b) (r.tape s)
  ink j := Ink.lift (r.tape .full).toPalette (r.ink j) (shade j)

variable {h b}

/-- Tape modeling judgment, for downstream users. -/
structure Tapes (k : Wheel K) (r : Hy (Wheel ℝ)) : Prop where
  spec (s) : ∃ e l u, Tape.Link e l u (r.tape s) ∧
    k.tape s = Tape.lift e l u (r.tape s)

/-- Also modeling of the inks. -/
structure ReadsInk (k : Wheel K) (j : Year.Color) (r : Hy (Wheel ℝ)) : Prop
    extends Tapes k r where
  ink (s) : (k.ink j).Link (k.tape s) (shade j) (r.ink j) (r.tape s).toPalette

theorem make {j : Year.Color}
    {E : Hy ℝ} {L : Hy (Crop → ℝ)} {U D : Hy ℝ} {W V A : Hy (Year.Color → ℝ)}
    {Ω : Hy (ℝ → ℝ)} {w v d a : K} {ω : K → K}
    (he : 0 < b.Δ ^ 6) (hs : 100*b.Δ ^ 6 < 1) (hc : ∀ r, 0 < cutoff h b r)
    (hw : 0 < w) (hv : 0 < v)
    (re : Reads (b.Δ ^ 6) E) (rl : ∀ r, Reads (cutoff h b r) (L r))
    (ru : Reads (endcut h b) U) (rd : Reads d D) (rw : Reads w (W j)) (rv : Reads v (V j))
    (ra : Reads a (A j)) (rω : Models ω Ω) :
    let R : Hy (Wheel ℝ) := raw E L U D W V A Ω
    let k := read h b R
    k.Shelves h b ∧ k.ReadsInk j R ∧
      ∀ s, (k.ink j).Quantized (k.tape s) (shade j) w v d a ω := by
  intro R k
  have tape s : Tape.Link (b.Δ ^ 6) (cutoff h b s) (endcut h b) (R.tape s) :=
    Tape.Link.of_real re (rl s) ru he hs (hc s)
  have ink s := Ink.quantize (shade j) rw rv rd ra hw hv (tape s)
    (rω.mono (Set.subset_univ _))
  refine ⟨?_, ⟨⟨fun s => ⟨_,_,_,tape s,rfl⟩⟩, fun s => (ink s).2⟩,
    fun s => (ink s).1⟩
  refine ⟨fun s => (tape s).lift_good, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun _ _ => rfl, ?_⟩
  intro s t i c post duty cut
  let C : Hy ℝ := pick (R.tape s).toPalette i c
  have rc : Reads c C := (pick_spec post).1
  change Ev (C ∈ Set.Icc (L s) U) at duty
  exact (duty.and ((rl t).ev_lt rc cut)).mono fun h => ⟨h.2.le,h.1.2⟩
end Wheel

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly
