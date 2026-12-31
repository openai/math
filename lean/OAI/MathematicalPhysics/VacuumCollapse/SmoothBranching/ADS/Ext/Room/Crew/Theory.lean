module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RRoomCrewSeat
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BRawRules

/-!
# Bare terms and layer certificates

* The bare contribution to an operator automatically respects
  width and probe wages and symmetries of suitable inputs.
* Operators made using the WKB mechanism have layer certificates.
  Often the wave solver is actually called at a modified metric, say,
  with a coarse extension patched in at a deep collar. What we
  calculate with then is the bare density of our metric plus the load
  at the *modified* metric; the modification must agree locally
  for actual use of the equation. But the calls themselves are on
  global metrics, and are watched by global estimates (which can
  include comparing the results of different calls).
* Below are interface results to arrange the certificates, in
  particular to switch between the real field and its complexification.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Crew

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra ZoomCalc EE.Spot Radial

def complexify [Zoom] (g : MetricSlice K) : MF :=
  fun x => (g x).map KC.ofK

/-- Load at this metric is backed by the layer in question. This can
be one call at one spectator value. The optics aren't needed here. -/
def Backed [Zoom] (lam : K) (r : Raw.Layer) (g L : MetricSlice K) : Prop :=
  ∃ H, r (complexify g) (Raw.E lam (complexify g) + complexify L) H

class Theory : Prop where

  vacuum_width [Zoom] (lam : K) {w : ℝ} {g : Sheet} (hg : Fit w g) :
    UniformZ w (vacuum lam g)
  vacuum_on [Zoom] (lam : K) {w : ℝ} {g : Sheet} (hg : Fit w g)
    {P : Roger} (hP : Test P) (hp : On P g) :
    On P (vacuum lam g)
  vacuum_symmetric [Zoom] (lam : K) {w : ℝ} {g : Sheet} (hg : Fit w g) :
    symmetric (vacuum lam g)
  vacuum_invariant [Zoom] (lam : K) {w : ℝ} {g : Sheet} (hg : Fit w g)
    {group : Set Turn} (hi : invariant group g) :
    invariant group (vacuum lam g)

  ein_congr [Zoom] (lam : K) {g g' : MetricSlice K} {x : Point}
    (h : NearZ x {y | g y = g' y}) :
    ein lam g x = ein lam g' x

  complexify_ein [Zoom] (lam : K) {g : MetricSlice K}
    {w : ℝ} (hw : UniformZ w g) (hd : ∀ x, (g x).det < 0) :
    complexify (ein lam g) = Raw.E lam (complexify g)
  priceOn_complexify [Zoom] {U : Set Point} {p : ℝ} {f : MetricSlice K} :
    Raw.PriceOn U p (complexify f) ↔ Raw.PriceOn U p f

  backed_lip [Zoom] {lam : K} {r r' : Raw.Layer} {g g' L L' : MetricSlice K}
    (hg : Backed lam r g L) (hg' : Backed lam r' g' L')
    {U : Set Point} {top gain p : ℝ} (h : r.Lip r' lam U top gain)
    (hp : Raw.PriceOn U p (g - g')) :
    Raw.PriceOn U (min top (p + gain)) (L - L')

  free_of_rec [Request] [Design] [Forecast] [Zoom] {a : Agency} (ha : a.OK)
    {v : K} {x : Point} {top : ℝ}
    (h : ∀ g, a.Standing g → ∃ f r,
      Set.EqOn (slice g v) f (disc a.y.B0 x) ∧
      Backed a.lam r f (slice (a.load g) v) ∧
      r.Rec (disc a.y.B0 x) top a.y.crewWin) :
    a.FreeAt v x top

export Crew.Theory (vacuum_width vacuum_on vacuum_symmetric vacuum_invariant ein_congr
  complexify_ein priceOn_complexify backed_lip free_of_rec)

variable [Zoom]

theorem complexify_sub (g f : MetricSlice K) :
    complexify (g - f) = complexify g - complexify f := by
  funext x
  ext i j : 1
  exact KC.ofK_sub _ _

theorem complexify_add (g f : MetricSlice K) :
    complexify (g + f) = complexify g + complexify f := by
  funext x
  ext i j : 1
  exact KC.ofK_add _ _

/-- Real density from a successful program gives a backed load. -/
theorem backed_of_real [Theory] (lam : K) {g F : MetricSlice K}
    {w : ℝ} (hw : UniformZ w g) (hd : ∀ x, (g x).det < 0)
    {r : Raw.Layer} {H : OH} (h : r (complexify g) (complexify F) H) :
    Backed lam r g (F - ein lam g) := by
  refine ⟨H, ?_⟩
  rw [complexify_sub, complexify_ein lam hw hd, add_sub_cancel]
  exact h

variable [Request] [Design] [Forecast]

namespace Agency

variable {a b : Agency} {v v' : K} {U : Set Point} {D : Set Spot}
  {top gain p : ℝ} {g g' : Sheet}

theorem Cross.congr (h : a.Cross b v v' U top gain)
    (hg : a.Standing g) (hg' : b.Standing g') (he : ∀ x ∈ U, g (v, x) = g' (v', x)) :
    ∀ x ∈ U, Price top (a.load g (v, x) - b.load g' (v', x)) := by
  simpa only [sub_add_cancel, min_self] using
    (h (p := top - gain) hg hg' (fun x hx => by rw [he x hx, sub_self]; exact Price.zero))

theorem Match.compare (h : a.Match b D top gain)
    (hg : a.Standing g) (hg' : b.Standing g') (hp : Raw.PriceOn D p (g - g')) :
    Raw.PriceOn D (min top (p + gain)) (a.load g - b.load g') :=
  fun x => h x.1 hg hg' (fun y hy => hp (x.1, y) hy) x.2

theorem Match.congr (h : a.Match b D top gain)
    (hg : a.Standing g) (hg' : b.Standing g') (he : Set.EqOn g g' D) :
    Raw.PriceOn D top (a.load g - b.load g') :=
  fun x => (h x.1).congr hg hg' (fun _ hy => he hy) x.2

theorem Strong.compare (h : a.Strong) (hg : a.Standing g) (hg' : a.Standing g')
    (hp : Price p (g - g')) :
    Price (min a.y.crewCut (p + a.y.crewWin)) (a.load g - a.load g') :=
  fun x => h.lip x.1 hg hg' (fun y _ => hp (x.1, y)) x.2 (Set.mem_univ _)

theorem Cross.weaken (h : a.Cross b v v' U top gain) {t c : ℝ}
    (ht : t ≤ top) (hc : c ≤ gain) :
    a.Cross b v v' U t c :=
  fun _ _ _ hg hg' hp x hx =>
    (h hg hg' hp x hx).mono (min_le_min ht (by gcongr))

theorem Cross.symm (h : a.Cross b v v' U top gain) : b.Cross a v' v U top gain :=
  fun _ _ _ hg hg' hp x hx =>
    (h hg' hg (fun y hy => (hp y hy).sub_symm) x hx).sub_symm

theorem Match.weaken (h : a.Match b D top gain) {t c : ℝ}
    (ht : t ≤ top) (hc : c ≤ gain) : a.Match b D t c :=
  fun v => (h v).weaken ht hc

theorem Match.symm (h : a.Match b D top gain) : b.Match a D top gain :=
  fun v => (h v).symm

theorem Cheap.mono (h : a.Cheap D top) {D' : Set Spot}
    (hD : D' ⊆ D) (hp : p ≤ top) : a.Cheap D' p :=
  fun _ hg x hx => (h hg x (hD hx)).mono hp

theorem Free.mono (h : a.Free D top) {D' : Set Spot}
    (hD : D' ⊆ D) (hp : p ≤ top) : a.Free D' p :=
  fun v x hx _ _ hg hq => (h v x (hD hx) hg hq).mono (by gcongr)

theorem Spin.load_invariant [Theory] {group : Set Turn} (h : a.Spin group)
    (hg : a.Standing g) (hi : invariant group g) : invariant group (a.load g) := by
  intro t ht x
  rw [load, Pi.sub_apply, Pi.sub_apply,
    h hg hi t ht x, vacuum_invariant a.lam hg.toFit hi t ht x, mul_sub, sub_mul]

theorem OK.load_symmetric [Theory] (ha : a.OK) (hg : a.Standing g) :
    symmetric (a.load g) :=
  fun x => (ha.symm hg x).sub (vacuum_symmetric a.lam hg.toFit x)

end Agency

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Crew
