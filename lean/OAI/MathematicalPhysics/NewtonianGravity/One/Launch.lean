module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Early
import OAI.MathematicalPhysics.NewtonianGravity.One.UTrop

/-!
# Launching free flight (Paper I SD)

Here we provide the interface between free flight (SD) and
persistence (SE). `Flight` is a property of arcs that will hold under
a genericity condition. In any interval of positive duration there is
a time at which we can launch free flight, if the sites meet certain
conditions. These include:
* sibling pair already well separated; their displacement fits
  their velocity times a scale τ very well;
* the outsiders would **miss** (stay far apart) on straight motion;
* cross edges still far; scale τ bounded in terms of interval length.
We ask that **all** sites keep apart. (Hence nearly free motion;
here we formulate this via separation and tightness estimates at
an endpoint.)

In particular, we can enter from a sibling opening as in SB provided
again that the outsiders would miss: see `Flight.opening`. We use
the cutting window of SB to reach launch conditions.
-/

@[expose] public section
noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.One

abbrev Site.C : Site Bool := Site.out false
abbrev Site.D : Site Bool := Site.out true

open Ul
open scoped Gauge

namespace SD
open Site
open Set

abbrev K [World] := Ul ℝ

abbrev Vertex := Site Bool

abbrev Edge := Bool × Bool

def Edge.src (i : Edge) : Vertex := .inl i.1
def Edge.dst (i : Edge) : Vertex := .inr i.2

lemma Edge.ne (i : Edge) : i.src ≠ i.dst := nofun

/-- Check a symmetric predicate on pairs of vertices. -/
lemma pairs (P : Vertex → Vertex → Prop)
    (sym : ∀ i j, P i j → P j i) (ab : P A B) (cd : P C D)
    (other : ∀ i : Edge, P i.src i.dst) :
    ∀ i j, i ≠ j → P i j := by
  rintro (a|a) (b|b) h
  · cases a <;> cases b
    · exact (h rfl).elim
    · exact ab
    · exact sym _ _ ab
    · exact (h rfl).elim
  · exact other (a, b)
  · exact sym _ _ (other (b, a))
  · cases a <;> cases b
    · exact (h rfl).elim
    · exact cd
    · exact sym _ _ cd
    · exact (h rfl).elim

variable [World] {ι : Type} {d : ℕ} {m : Mass ι}

def disp (s : Sites m Bool) (q : Ul (Config ι d)) (i : Edge) := s.uedge i.src i.dst q

/-- Outsider edge is of scale L in straight extrapolation. -/
def Miss (g : Gauge K) (L : K) (x v : Ul (V d)) (H : K) : Prop :=
  ∀ t ∈ Icc 0 H, un (x + t • v) ≍⟦g⟧ L

/-- Launch at clock time τ (not necessarily exact), for duration H.
The shortest cross displacement is of order τ; still large compared
to τ times the speed on that edge. -/
structure Launch (g : Gauge K) (L : K) (s : Sites m Bool)
    (q v : Ul (Config ι d)) (τ H : K) : Prop where
  pos : 0 < τ
  large : 1 ≺⟦g⟧ τ
  nonneg : 0 ≤ H
  horizon : H ≼⟦g⟧ L
  miss : Miss g L (s.uedge C D q) (s.uedge C D v) H
  speed : un (s.uY v) ≍⟦g⟧ 1
  align : un (s.uY q - τ • s.uY v) ≼⟦g⟧ 1
  vel (i) : un (s.upos i v) ≼⟦g⟧ 1
  binary : un (s.ux q) ≼⟦g⟧ 1
  lower (i) : τ ≼⟦g⟧ un (disp s q i)
  bound (i) : un (disp s q i) ≼⟦g⟧ L
  near : ∃ i, un (disp s q i) ≼⟦g⟧ τ
  early (i) : τ * un (disp s v i) ≺₀ un (disp s q i)

/-- End state conclusion of free flight.

We ask for an ordinary bound on binary size (relative to sibling velocity).
-/
structure Safe (g : Gauge K) (s : Sites m Bool)
    (q v q' : Ul (Config ι d)) : Prop where
  far : ∀ i j, Site.root i ≠ Site.root j → 1 ≺⟦g⟧ un (s.uedge i j q')
  gap : un (s.uY q) ≼₀ un (s.uY q')
  bin : un (s.ux q') ≼₀ 1 / un (s.uY v) ^ 2

section
variable [Fintype ι]

/-- At time a, we may launch at any scale up to u. -/
def Ready (g : Gauge K) (L : K) (T : UArc m d) (a u : K) : Prop :=
  ∀ ⦃s : Sites m Bool⦄ ⦃τ b⦄, b ∈ T.I → τ ≼⟦g⟧ u →
    Launch g L s (T.q a) (T.v a) τ (b - a) →
    Safe g s (T.q a) (T.v a) (T.q b)

/-- In any interval of positive duration there is a point where a launch can be tried at
scale up to the duration of that interval. -/
def Flight (g : Gauge K) (L : K) (T : UArc m d) : Prop :=
  ∀ ⦃x y⦄, x < y → Icc x y ⊆ T.I →
    ∃ a ∈ Icc x y, Ready g L T a (y - x)

end

/-! ## Application to openings -/

variable {g : Gauge K} {L : K} {s : Sites m Bool} {q : Ul (Config ι d)}

lemma Miss.init {x v : Ul (V d)} {H} (h : Miss g L x v H) (hh : 0 ≤ H) :
    un x ≍⟦g⟧ L := by
  simpa only [zero_smul, add_zero] using h 0 ⟨le_rfl, hh⟩

lemma Miss.suffix {x v x' v' : Ul (V d)} {H u}
    (h : Miss g L x v H) (hh : H ≼⟦g⟧ L) (hu : 0 ≤ u)
    (pos : un (x' - x - u • v) ≺⟦g⟧ L)
    (vel : un (v' - v) ≺⟦g⟧ 1) :
    Miss g L x' v' (H - u) := by
  intro t ht
  have pred := h (t + u) ⟨add_nonneg ht.1 hu, le_sub_iff_add_le.mp ht.2⟩
  vtrop [pos, vel, pred, ht.1, ht.2, hu, hh] via [t • (v' - v)]

/-- The shortest exterior separation has a representative cross edge. -/
private lemma near (cd : L ≼⟦g⟧ un (s.uedge C D q))
    (bound : ∀ i, un (disp s q i) ≼⟦g⟧ L) :
    ∃ i, un (disp s q i) ≼⟦g⟧ s.gap q := by
  obtain ⟨i, j, hne, e⟩ := s.gap_eq q
  rw [e]
  refine pairs (fun i j => Site.root i ≠ Site.root j →
      ∃ k, un (disp s q k) ≼⟦g⟧ un (s.uedge i j q))
    ?_ (fun f => (f rfl).elim) (fun _ => ⟨_, (bound default).trans cd⟩)
    (fun i _ => ⟨i, .refl ..⟩) i j (mt (congrArg _) hne) hne
  intro i j h hn
  rw [s.uedge_swap q i j, un_neg]
  exact h hn.symm

variable [Fintype ι] {T : UArc m d} {a b c : K}

private lemma early_safe (h : SB.Early s g T a b) :
    Safe g s (T.q a) (T.v a) (T.q b) where
  far _ _ hn := by trop [h.start.far hn, h.persists hn]
  gap := by trop [h.separation.1, h.dt]
  bin := by trop [h.binary, h.start.speed]

private lemma early_launch (h : SB.Early s g T a c)
    (hd : c - a ≍⟦g⟧ s.gap (T.q a)) (cb : c ≤ b)
    (cap : b - a ≼⟦g⟧ L) (hr : T.R a ≼⟦g⟧ L)
    (miss : Miss g L (s.uedge C D (T.q a)) (s.uedge C D (T.v a)) (b - a)) :
    ∃ τ, τ ≍⟦g⟧ s.gap (T.q a) ∧ Launch g L s (T.q c) (T.v c) τ (b - c) := by
  have dur := sub_le_sub_right cb a
  have large : 1 ≺⟦g⟧ L := by trop [hd, cap, dur, h.dt, h.start.large]
  have bound (i) : un (disp s (T.q a) i) ≼⟦g⟧ L := by
    utrop <disp> [s.uedge_bound i.src i.dst (T.q a), T.R_asymp a, hr]
  have lower (i : Edge) : s.gap (T.q a) ≼₀ un (disp s (T.q a) i) :=
    s.gap_bound _ (i := i.src) (j := i.dst) nofun
  have same (i : Edge) : un (disp s (T.q c) i) ≍₀ un (disp s (T.q a) i) :=
    h.persists (i := i.src) (j := i.dst) nofun
  have k := h.cut hd
  have scale : s.uclock (T.q c) (T.v c) ≍⟦g⟧ s.gap (T.q a) := by trop [k.clock, hd]
  rw [← sub_sub_sub_cancel_right b c a]
  refine ⟨_, scale, {
    pos := k.clock_pos
    large := h.start.large.trans_le scale.2
    nonneg := sub_nonneg.mpr dur
    horizon := by trop [cap, h.dt, dur]
    miss := ?_
    speed := k.speed
    align := k.align
    vel := k.vel
    binary := k.binary
    lower := fun i => by trop [lower i, same i, scale]
    bound := fun i => by trop [bound i, same i]
    near := ?_
    early := ?_ }⟩
  · apply miss.suffix cap h.dt
    · vtrop <Sites.uedge, C, D> [h.out_line false, h.out_line true, large]
    · vtrop <Sites.uedge, C, D> [h.out_vel false, h.out_vel true]
  · obtain ⟨i, hi⟩ := near (miss.init (h.dt.trans dur)).2 bound
    exact ⟨i, by trop [same i, hi, scale]⟩
  · intro i
    utrop <disp, Sites.uedge> [lower i, same i, k.small i.src, k.small i.dst]

/-- From an opening with the outsiders headed for a miss on
straight extrapolation, we get free flight. -/
lemma Flight.opening (f : Flight g L T) (energy : T.energy ≺⟦g⟧ 1)
    (ha : a ∈ T.I) (hb : b ∈ T.I) (hab : a ≤ b)
    (hd : b - a ≼⟦g⟧ L) (hr : T.R a ≼⟦g⟧ L)
    (ho : s.Opening g (T.q a) (T.v a))
    (miss : Miss g L (s.uedge C D (T.q a)) (s.uedge C D (T.v a)) (b - a)) :
    Safe g s (T.q a) (T.v a) (T.q b) := by
  rcases SB.window T ha hb hab ho (by trop [energy, ho.speed])
    with e | ⟨x, y, lt, le, sub, dur, early⟩
  · exact early_safe e
  obtain ⟨c, hc, ready⟩ := f lt sub
  obtain ⟨e, dl⟩ := early c hc
  obtain ⟨τ, scale, start⟩ := early_launch e dl (hc.2.trans le) hd hr miss
  have h := ready hb (by trop [scale, dur]) start
  have hs : un (s.uY (T.v a)) ≍₀ un (s.uY (T.v c)) := by
    vtrop <Sites.uY, Sites.uedge> [e.vel A, e.vel B]
  exact ⟨h.far, (early_safe e).gap.trans h.gap, by trop [h.bin, hs]⟩

end SD
end OAI.MathematicalPhysics.NewtonianGravity.One
