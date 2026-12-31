module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.BLinkChief
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BScoreRender

/-!
# Rendering a pen

Recipe in actual real data for a device. Specifically:

* the pilot operations needed by a score,
* and writing the seeds (without decorations).

The snapshot renderer is to work uniformly over all good snapshots
whose data the real input represents, simultaneously over scales.
It takes no key as input; any cut scales must come from the data.

The recipe acts pointwise in the snapshots, including if the snapshots
are assembled into a rig. This is part of realization of the exterior
WKB scheme (ADS bchirp, breact and return to actual fields).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc

/-- Real device for pen operations. -/
structure DeviceR (s : Staff) where
  hard : ℝ → ℝ → ScoreR.Pipe (Fin 23)
  mask : ℝ → ScoreR.Pipe (Fin 1)
  tile : ScoreR.Pipe (Fin 1)
  write : ℝ → ℝ → Drum ℂ → Ink ℝ ℂ → Nib s → (Bool → ℕ) → MPR (Fin 23)

variable {s : Staff} {σ : Type} {t : Tune}

/-- Compatibility for a given snapshot and its device operations. -/
structure Device.Runs [Zoom] (p : Snap s K) (g : Device s) (r : Hy (DeviceR s)) : Prop where
  hard (Ω) {ct cm : K} {t' m' : Hy ℝ} :
    Reads ct t' → Reads cm m' → (g.hard ct cm).Runs Ω (r.hard t' m')
  mask (Ω) {ct : K} {t' : Hy ℝ} :
    Reads ct t' → (g.mask ct).Runs Ω (r.mask t')
  tile (Ω) : g.tile.Runs Ω r.tile
  write {ct cm : K} {t' m' : Hy ℝ} {d : Drum KC} {d' : Hy (Drum ℂ)}
      {q : Ink K KC} {q' : Hy (Ink ℝ ℂ)} {n : Nib s} {j : Bool → ℕ} :
    Reads ct t' → Reads cm m' → d.Renders d' → q.Renders q' →
    p.Periodic q → n.Takes j →
    Models (g.write ct cm 0 d q n j) (r.write t' m' d' q' n j)

/-- A real recipe. -/
abbrev Render := ∀ s : Staff, Snap s ℝ → DeviceR s

structure Render.Valid [Chief] (T : Render) : Prop where
  runs [Zoom] {s : Staff} {k : Key} {p : Snap s K} {x : Hy (Snap s ℝ)} :
    p.Ready k → p.Renders x → (p.device k).Runs p (T s x)

class RenderTheory [Chief] : Prop where
  exists_valid : ∃ T : Render, T.Valid

/-! ## Rendering seeds -/

namespace DeviceR

variable (r : DeviceR s)

def pipe (a : t.Seat .pen) : (i : Fin 3) → ClocksR t.key → ScoreR.Pipe (t.key (a.note i))
  | 0, θ => r.hard (θ a.tile 0) (θ a.mask 0)
  | 1, θ => r.mask (θ a.tile 0)
  | 2, _ => r.tile

open Classical in
def emit (ct cm : ℝ) (d : Drum ℂ) (q : Ink ℝ ℂ)
    (stamp : Coin s.size → σ) (m : MI σ) : MPR (Fin 23) :=
  ∑ n : Nib s, if n.On stamp m then r.write ct cm d q n (n.counts stamp m) else 0

variable (a : t.Seat .pen) (d : Drum ℂ) (q : ClocksR t.key → Ink ℝ ℂ)
  (stamp : Coin s.size → σ)

def hardSeed : Series σ (GMR t.key) :=
  ⟨fun m z =>
    let θ := z.1
    r.emit (θ a.tile 0) (θ a.mask 0) d (q θ) stamp m (θ a.hard, z.2)⟩

def seed (i : Fin 3) : Series σ (GMR t.key) :=
  if i = 0 then r.hardSeed a d q stamp else 0

end DeviceR

namespace Device.Runs

variable [Zoom] {p : Snap s K} {g : Device s} {r : Hy (DeviceR s)}

theorem pilot (hr : g.Runs p r) (Ω) (a : t.Seat .pen) (i : Fin 3)
    {θ : Clocks t.key} {θ' : Hy (ClocksR t.key)} (h : Reads θ θ') :
    (g.pilot a i θ).Runs Ω (r.pipe a i θ') := by
  have ht := (h.apply a.tile).apply 0
  rcases show i = 0 ∨ i = 1 ∨ i = 2 from by omega with rfl | rfl | rfl
  · exact hr.hard Ω ht ((h.apply _).apply _)
  · exact hr.mask Ω ht
  · exact hr.tile Ω

variable {d : Drum KC} {d' : Hy (Drum ℂ)}

theorem emit (hr : g.Runs p r) {ct cm : K} {t' m' : Hy ℝ}
    {q : Ink K KC} {q' : Hy (Ink ℝ ℂ)} (ht : Reads ct t') (hm : Reads cm m')
    (hd : d.Renders d') (hq : q.Renders q') (hp : p.Periodic q)
    (stamp : Coin s.size → σ) (m : MI σ) :
    Models (g.emit ct cm 0 d q stamp m) (r.emit t' m' d' q' stamp m) := by
  rw [Device.emit_eq]
  intro z _ z' hz
  simp only [DeviceR.emit, Finset.sum_apply]
  refine Reads.sum fun n _ => ?_
  by_cases hn : n.On stamp m
  · simp only [ite_eq_left hn]
    exact (hr.write ht hm hd hq hp hn.2).reads_univ hz
  · simp only [ite_eq_right hn]
    exact Reads.zero

variable {q : Clocks t.key → Ink K KC} {q' : Hy (ClocksR t.key → Ink ℝ ℂ)}

theorem hardSeed (hr : g.Runs p r) (a : t.Seat .pen) (hd : d.Renders d')
    (hq : ∀ ⦃θ : Clocks t.key⦄ ⦃θ' : Hy (ClocksR t.key)⦄, Reads θ θ' →
      (q θ).Renders (q' θ'))
    (hp : ∀ θ, p.Periodic (q θ))
    (stamp : Coin s.size → σ) (D : Set (MI σ)) :
    (g.hardSeed a 0 d q stamp).Renders D (r.hardSeed a d' q' stamp) := by
  intro m _ z _ z' hz
  exact (hr.emit ((hz.fst.apply a.tile).apply 0) ((hz.fst.apply a.mask).apply 0)
    hd (hq hz.fst) (hp _) stamp m).reads_univ ((hz.fst.apply a.hard).pair hz.snd)

theorem seed (hr : g.Runs p r) (a : t.Seat .pen) (hd : d.Renders d')
    (hq : ∀ ⦃θ : Clocks t.key⦄ ⦃θ' : Hy (ClocksR t.key)⦄, Reads θ θ' →
      (q θ).Renders (q' θ'))
    (hp : ∀ θ, p.Periodic (q θ))
    (stamp : Coin s.size → σ) (i : Fin 3) (D : Set (MI σ)) :
    (g.seed a 0 d q stamp i).Renders D (r.seed a d' q' stamp i) := by
  by_cases hi : i = 0
  · simp only [Device.seed, DeviceR.seed, ite_eq_left hi]
    exact hr.hardSeed a hd hq hp stamp D
  · simp only [Device.seed, DeviceR.seed, ite_eq_right hi]
    exact Series.RendersOn.zero

end Device.Runs

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen
