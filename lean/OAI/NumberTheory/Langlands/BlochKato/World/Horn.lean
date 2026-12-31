module

public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.PastureAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.Ray
public import OAI.NumberTheory.Langlands.BlochKato.MarkerBridge.Gust
public import OAI.NumberTheory.Langlands.BlochKato.Window
public import OAI.NumberTheory.Langlands.BlochKato.Section.Scope.SunAPI

/-!
# Closed convex hull pairing
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.World.Booth

open Section ArithmeticIntersections Packet Mark

open Square Viewer MarkerBridge

attribute [local instance] World.good

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} {W : World C k B E r s} [HaveMarker]
  {T : Surface (C.G k)}
  [LMS.CompletionTheory.{0}]
  {b : W.Booth T} {i : Bool} {p : T.Bad} {h : Heat W.Ext}
  {R : b.Room i p → W.Sea p.val → Prop}

section
variable (b i p h R)

/-- The input to the pairing constructions. -/
structure Cruise : Prop where
  l : b.Lit h
  t : b.Pasture i p R

def note (x : b.F) (t : ℝ) : b.Room i p :=
  (b.F.farScope i p).sun ((spark x).scale t)

/-- Provisional small convex set in Room. -/
def horn : Set (b.Room i p) :=
  closure (geoConvexHull
    {x | ∃ a t, b.viewer.Lantern i a ∧ 0 ≤ t ∧ x = b.note i p a t})

def Pond : Set (W.Air p.val) :=
  relImage (fun x z => R x z.ref) (b.horn i p)

end

omit [LMS.CompletionTheory.{0}] in section

theorem note_mem {a} (ha : b.viewer.Lantern i a) {t} (ht : 0 ≤ t) :
    b.note i p a t ∈ b.horn i p :=
  subset_closure (subset_geoConvexHull _ ⟨a,t,ha,ht,rfl⟩)

theorem horn_span {S : Set (b.Room i p)} (cl : IsClosed S) (co : GeoConvex S)
    (gen : ∀ a, b.viewer.Lantern i a → ∀ t, 0 ≤ t → b.note i p a t ∈ S) :
    b.horn i p ⊆ S := by
  refine closure_minimal (geoConvexHull_min ?_ co) cl
  rintro _ ⟨a,t,ha,ht,rfl⟩
  exact gen a ha t ht

theorem horn_closed : IsClosed (b.horn i p) := isClosed_closure

theorem horn_convex : GeoConvex (b.horn i p) := (geoConvex_geoConvexHull _).closure

end

private theorem dist_ref (x y : W.Air p.val) :
    dist x.ref y.ref = logPrime p.val * dist x y := by
  rw [Yard.dist_eq]
  exact (mul_inv_cancel_left₀ (logPrime_pos _).ne' _).symm

theorem ref_cont : Continuous (fun x : W.Air p.val => x.ref) := by
  refine (LipschitzWith.of_dist_le_mul
    (K := ⟨logPrime p.val, (logPrime_pos _).le⟩)
    (fun x y => (dist_ref x y).le)).continuous

namespace Cruise

variable (c : Cruise b i p h R)
include c

theorem sim : SimGraph 1 (fun x (z : W.Air p.val) => R x z.ref) where
  pos := zero_lt_one
  dist_scale := by
    intro x y z w a d
    rw [one_mul]
    apply mul_left_cancel₀ (logPrime_pos p.val).ne'
    rw [← dist_ref]
    exact c.t.dist_scale a d
  closed := c.t.closed.preimage (continuous_fst.prodMk (ref_cont.comp continuous_snd))

theorem paired_dist {x y} {z w : W.Air p.val} (a : R x z.ref) (d : R y w.ref) :
    dist z w = dist x y := by simpa using c.sim.dist_scale a d

theorem interp_pair {x y} {z w : W.Air p.val}
    (a : R x z.ref) (d : R y w.ref) {t} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    R (interp x y t) (interp z w t).ref := by
  rw [Yard.ref_interp]
  exact c.t.interp_mem c.t.convex a d ht ht'

private theorem dom_convex :
    GeoConvex (relDom (fun x (z : W.Air p.val) => R x z.ref)) := by
  rintro x ⟨z,a⟩ y ⟨w,d⟩ t ht ht'
  exact ⟨_, c.interp_pair a d ht ht'⟩

theorem pond_closed : IsClosed (b.Pond i p R) := c.sim.image_closed horn_closed

theorem pond_convex : GeoConvex (b.Pond i p R) :=
  c.sim.image_convex c.dom_convex horn_convex

theorem exists_label {a} (ha : b.viewer.Lantern i a) :
    ∃ u, b.TalksTo i p a u R := by
  cases ha with
  | ext u => exact ⟨_, c.t.ext u⟩
  | test P f u hp hn hw d => exact ⟨_, c.t.test P u hp hn hw d⟩

end Cruise

def _root_.OAI.NumberTheory.Langlands.BlochKato.World.vapor (W : World C k B E r s)
    (p : Nat.Primes) (u : W.mega.space.pred Mat.one) (t : ℝ) : W.Air p :=
  W.marker.vapor (W.spec p) (atmosphereScale p) u (t * logPrime p)

/-- Inductive version of paired hull. -/
theorem Cruise.paired (c : Cruise b i p h R) {x} (hx : x ∈ b.horn i p) :
    ∃ z : W.Air p.val, R x z.ref := by
  refine horn_span c.sim.dom_closed c.dom_convex ?_ hx
  intro a ha t ht
  obtain ⟨u,q⟩ := c.exists_label ha
  exact ⟨W.vapor p.val u t, q t ht⟩

theorem Cruise.induction (c : Cruise b i p h R)
    (Q : b.Room i p → W.Air p.val → Prop)
    (cl : IsClosed {v : b.Room i p × W.Air p.val | Q v.1 v.2})
    (co : ∀ ⦃x z y w⦄, Q x z → Q y w →
      ∀ ⦃t⦄, 0 ≤ t → t ≤ 1 → Q (interp x y t) (interp z w t))
    (init : ∀ a, b.viewer.Lantern i a → ∀ t, 0 ≤ t →
      ∃ u, b.TalksTo i p a u R ∧ Q (b.note i p a t) (W.vapor p.val u t))
    {x} (hx : x ∈ b.horn i p) {z : W.Air p.val} (hz : R x z.ref) :
    Q x z := by
  let T := fun y w => R y w.ref ∧ Q y w
  have sim : SimGraph 1 T :=
    ⟨zero_lt_one, fun a b => c.sim.dist_scale a.1 b.1, c.sim.closed.inter cl⟩
  have co' : GeoConvex (relDom T) := by
    rintro x ⟨z,a,j⟩ y ⟨w,d,k⟩ t ht ht'
    exact ⟨_, c.interp_pair a d ht ht', co j k ht ht'⟩
  have hx' : x ∈ relDom T := by
    refine horn_span sim.dom_closed co' ?_ hx
    intro a ha t ht
    obtain ⟨u,h,k⟩ := init a ha t ht
    exact ⟨W.vapor p.val u t, h t ht, k⟩
  obtain ⟨w,a,b⟩ := hx'
  rwa [(c.sim.eq_iff hz a).mpr rfl]

omit [LMS.CompletionTheory.{0}] in
theorem horn_sun {x} (hx : x ∈ b.viewer.wick i) (t) :
    (b.F.farScope i p).sun (x.scale t) ∈ b.horn i p := by
  obtain ⟨a,ha,rfl⟩ := hx
  rw [← Score2.dilate_eq, ← dilate_clamp, Score2.dilate_eq]
  exact note_mem ha (le_max_right _ _)

namespace Cruise

variable [Cart.WindowAPI] [Fam.BasicAPI]
variable (c : Cruise b i p h R)
include c

theorem window : (b.cart h).Window (b.F.farScope i p) :=
  (b.valid_cart c.l.heat).window (T.far_nonneg i p) (T.deg_far_pos i p)

variable [Scope.SunAPI]

theorem sf : (b.F.farScope i p).SunFacts := c.window.valid.sf

theorem note_zero (a) : b.note i p a 0 = 0 := by
  rw [note, ← Score2.dilate_eq, zero_dilate, c.sf.sun_zero]

theorem horn_zero : 0 ∈ b.horn i p := by
  rw [← c.note_zero (b.viewer.bar ⊥)]
  exact note_mem (.ext _) le_rfl

theorem zero : R 0 (0 : W.Air p.val).ref := by
  have hz : R (b.note i p (b.viewer.bar ⊥) 0)
      (W.spindrift p.val (W.fresh.emb ⊥) 0) := c.t.ext _ _ le_rfl
  have hs (u) : W.mega.sun (W.spec p.val) u 0 = 0 := by
    apply Mega.Cell.ext
    simp [Mega.pt_sun]
  simpa [c.note_zero, World.spindrift, hs] using hz

theorem pond_zero : 0 ∈ b.Pond i p R := ⟨0,c.horn_zero,c.zero⟩

end Cruise

end OAI.NumberTheory.Langlands.BlochKato.World.Booth
