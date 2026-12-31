module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Vertex.Continue

/-!
# Profile lemma

A regular blowup regime (good on all sufficiently small balls, locally on
an open connected set), with images down the end of the cylinder. Work along an
ultrafilter. Choose one window and a limiting projection to the echo cylinder.
Glue the polynomial of the local profile geometries using volume. Obtain
a global profile, projecting to the echo, and force collapse for profiles
with suitable complete rays.

Later this is used in two domains: all space for a "worst ball" blowup,
the past cone for dyadic blowups.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Vertex

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Matrix
open scoped ContDiff Topology Matrix.Norms.Elementwise

open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

/-- Second order curve on the positive half-line, with jets in P. -/
def Ray (S : Set X) (P : X → X → X → Prop) (γ v a : ℝ → X) :=
  ∀ t : ℝ, 0 ≤ t → γ t ∈ S ∧ HasDerivAt γ (v t) t ∧ HasDerivAt v (a t) t ∧ P (γ t) (v t) (a t)

/-- No complete null ray without tidal curvature. -/
def NoRay (g : Field) (D : Set X) :=
  ∀ γ v a, Ray D (Free g) γ v a → v 0 = 0

/-- Enough complete rays through the base point, in profile q.
(If a pointing map kills every complete direction it must vanish.) -/
def Tested (S : Set X) (x : X) (q : Coeff) :=
  ∀ B : Matrix4, Points B →
    (∀ γ v a, Ray S (Flight q) γ v a → γ 0 = x → B *ᵥ v 0 = 0) → B = 0

private lemma vanishing {S D : Set X} {x : X} {q : Coeff}
    {F : X → X} {g : Field} (maps : MapsTo F S D)
    (proj : ∀ y ∈ S, Projects q F g y) (points : Points (jacmat F x))
    (no : NoRay g D) (test : Tested S x q) :
    jacmat F x = 0 := by
  apply test _ points
  intro γ v a h e
  rw [← e]
  apply no (F ∘ γ) (fun t => jacmat F (γ t) *ᵥ v t) (fun t => accel F (γ t) (v t) (a t))
  intro t ht
  obtain ⟨m,d,d',f⟩ := h t ht
  have p := proj _ m
  refine ⟨maps m, ?_, ?_, p.map _ _ f⟩
  · dsimp only
    rw [jacmat_mulVec]
    exact (p.diff.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t d
  · have j := (p.diff.jacmat (r := 1) (by decide)).differentiableAt one_ne_zero
    exact (j.hasFDerivAt.comp_hasDerivAt t d).matrix_mulVec d'

/-! ## Statement format -/

/-- The cylinder end `tail` admits shrinking windows into ray-tested echoes. -/
structure Echo (c : Cell) (tail : Filter X) : Prop where
  vacuum : c.Vacuum
  cover (u : Ultrafilter ℕ) (a : ℕ → X) (ha : Tendsto a u tail) :
    ∃ (w : Window) (D : Set X),
      (∃ p, Tendsto (fun i => a i - w.shift i) u (𝓝 p)) ∧
      (∀ b : ℕ → X, Tendsto b u tail → ∀ p, Tendsto (fun i => b i - w.shift i) u (𝓝 p) → p ∈ D) ∧
      (∀ p ∈ D, w.Good c u p) ∧ Tendsto w.L u (𝓝 0) ∧ NoRay w.g D

/-- End blowup, on region S. -/
structure Blowup (c : Cell) (tail : Filter X) (l : Filter ℕ) (z : ℕ → Zoom) (S : Set X) : Prop where
  zoom : ∀ᶠ i in l, (z i).In c
  flat : ∀ x ∈ S, FlatNear l z x
  deep : ∀ x ∈ S, Tendsto (fun t => (z t.1).f t.2) (l ×ˢ 𝓝 x) tail

/-- Collapse: in a vanishing-height frame, globally the coordinate limit
is rational; the frame's first-order approximation gives normalized increments. -/
structure Collapse (c : Cell) (d : Device) (l : Filter ℕ) (z : ℕ → Zoom) (S : Set X)
    (x : X) (q : Coeff) (b : ℕ → Frame) (H : X → X) : Prop where
  frames : ∀ᶠ i in l, (b i).p = (z i).f x ∧ (b i).Valid c
  zero : Tendsto (fun i => (b i).A) l (𝓝 0)
  rational : RationalMap q H
  loc : Local H x
  center : H x = 0
  cone : ∃ r : ℝ, 0 < r ∧
    (Cone.minkowski 4).pull (jacmat H x) = (Cone.minkowski 4).scale r
  reads : ∀ y ∈ S, Reads l d z b y (H y)
  short : ∀ y ∈ S, ∀ᶠ t in l ×ˢ 𝓝 y,
    d.exp (b t.1).p (d.log (b t.1).p ((z t.1).f t.2)) = (z t.1).f t.2
  fine : ∃ B : Matrix4, 0 < ((B * jacmat H x) *ᵥ vertical) 0 ∧
    ∀ y ∈ S, Tendsto (fun i => ‖(b i).A‖⁻¹ • ((z i).f y - (z i).f x)) l (𝓝 (B *ᵥ H y))

structure Profile (c : Cell) (d : Device) (l : Filter ℕ) (z : ℕ → Zoom) (S : Set X)
    (x : X) (q : Coeff) (unit : ℕ → ℝ) : Prop where
  sharp : Sharp q
  vague : Vague S l (fun i => (z i).volume c) q unit
  small : Tendsto unit l (𝓝 0)
  collapse : Tested S x q → ∃ b H, Collapse c d l z S x q b H

/-! ## Global projection -/

structure Atlas (c : Cell) (d : Device) (u : Ultrafilter ℕ) (z : ℕ → Zoom) (S : Set X)
    (w : Window) (F : X → X) : Prop where
  isOpen : IsOpen S
  conn : IsPreconnected S
  small : Tendsto w.L u (𝓝 0)
  no : ∃ D, MapsTo F S D ∧ NoRay w.g D
  scene : ∀ x ∈ S, ∃ s, Scene c d u z w F x s

variable {c : Cell} {d : Device} {u : Ultrafilter ℕ} {z : ℕ → Zoom}
  {S : Set X} {x : X} {tail : Filter X} {w : Window}

/-- A landing in one window continues throughout S.
Indeed, zoom-image increments are locally controlled by some window at each point. -/
private lemma land_all (conn : IsPreconnected S)
    (cov : ∀ a ∈ S, ∃ w', ∀ᶠ b in 𝓝 a, ∃ p, Lands u z w' b p)
    (hx : x ∈ S) (start : ∃ p, Lands u z w x p)
    (y) (hy : y ∈ S) : ∃ p, Lands u z w y p := by
  refine propagate conn (fun a => ∃ p, Lands u z w a p) ?_ hx start y hy
  intro a ha
  obtain ⟨g,hg⟩ := cov a ha
  have claim {a p} (gp : Lands u z g a p) :
      (∃ q, Lands u z w a q) ↔ ∃ v, Tendsto (fun i => g.shift i - w.shift i) u (𝓝 v) := by
    constructor
    · rintro ⟨q,hq⟩
      exact ⟨_, (hq.point.sub gp.point).congr fun i => sub_sub_sub_cancel_left ..⟩
    · rintro ⟨v,t⟩
      exact ⟨_, (gp.add (t.comp tendsto_fst)).congr fun i => sub_add_sub_cancel ..⟩
  obtain ⟨_,ga⟩ := hg.self_of_nhds
  filter_upwards [hg]
  rintro b ⟨_,gb⟩
  exact (claim ga).trans (claim gb).symm

private lemma build (echo : Echo c tail) (dev : d.Valid c)
    (ho : IsOpen S) (conn : IsPreconnected S) (hx : x ∈ S)
    (bl : Blowup c tail u z S) (good : ∀ y ∈ S, GoodNear c d u z y) :
    ∃ w F, Atlas c d u z S w F := by
  have deep y (hy : y ∈ S) := at_point (bl.deep y hy)
  have patch y (hy : y ∈ S) := dev.patch u z y bl.zoom (bl.flat _ hy) (good _ hy)
  have cov y (hy : y ∈ S) : ∃ w', ∀ᶠ b in 𝓝 y, ∃ p, Lands u z w' b p := by
    obtain ⟨w',D,⟨p,t⟩,mem,ok,-⟩ := echo.cover u _ (deep y hy)
    obtain ⟨s,h⟩ := patch y hy _ _ (ok _ (mem _ (deep y hy) p t)) t
    exact ⟨w', h.lands.mono fun _ l => ⟨_,l⟩⟩
  obtain ⟨w,D,⟨p,t⟩,mem,ok,sm,no⟩ := echo.cover u _ (deep x hx)
  obtain ⟨s,h⟩ := patch x hx w p (ok _ (mem _ (deep x hx) p t)) t
  choose! F land using land_all conn cov hx ⟨_,h.lands.self_of_nhds⟩
  have maps : MapsTo F S D := fun y hy => mem _ (deep y hy) _ (land y hy).point
  refine ⟨w,F,ho,conn,sm,⟨D,maps,no⟩,?_⟩
  intro y hy
  have win := ok _ (maps hy)
  obtain ⟨r,k⟩ := patch y hy _ _ win (land y hy).point
  exact ⟨r, echo.vacuum, bl.zoom, (bl.flat _ hy).self_of_nhds.1,
    (eventually_mem_set.mpr (ho.mem_nhds hy)).mono land, win, k⟩

namespace Atlas

variable {F : X → X} {q : Coeff} {unit : ℕ → ℝ} [CurvatureAPI] [ConformalAPI]
  (h : Atlas c d u z S w F)
  (v : Vague S u (fun i => (z i).volume c) q unit)
include h v

/-- Each scene works with q by the overlap lemma. -/
private lemma compatible (hx : x ∈ S) {s} (hs : Scene c d u z w F x s) :
    Projects q F w.g x ∧
    (jacmat F x = 0 → ∃ H, Sight u d z w (F x) q x s H ∧ s.H =ᶠ[𝓝 x] H) := by
  obtain ⟨p,-,sh,proj,T,t,v'⟩ := hs.profile
  obtain ⟨⟨a,ha,e⟩,-⟩ := v'.overlap v t (h.isOpen.mem_nhds hx)
  rw [e]
  exact ⟨proj.scale ha.ne', fun hz => hs.valid.sight (hs.small hz) sh ha.ne'⟩

private lemma constant (hx : x ∈ S) (test : Tested S x q) (y) (hy : y ∈ S) :
    F y = F x ∧ jacmat F y = 0 := by
  have proj y (hy : y ∈ S) : Projects q F w.g y := by
    obtain ⟨s,hs⟩ := h.scene y hy
    exact (h.compatible v hy hs).1
  have start : jacmat F x = 0 := by
    obtain ⟨s,hs⟩ := h.scene x hx
    obtain ⟨D,maps,no⟩ := h.no
    exact vanishing maps proj hs.points_jac no test
  refine propagate h.conn (fun a => F a = F x ∧ jacmat F a = 0) ?_ hx ⟨rfl,start⟩ y hy
  intro a ha
  by_cases e : jacmat F a = 0
  · obtain ⟨s,hs⟩ := h.scene a ha
    filter_upwards [(hs.locally_constant e).eventually_nhds] with b hb
    have f : F =ᶠ[𝓝 b] fun _ => F a := hb
    have j : jacmat F b = 0 := by
      rw [f.jacmat_eq]
      ext
      simp [jacmat,pd]
    rw [e,j,hb.self_of_nhds]
  · have tj := ((proj a ha).diff.jacmat (r := 1) (by decide)).continuousAt
    exact (tj.eventually_ne e).mono fun _ ne =>
      iff_of_false (fun hp => e hp.2) (fun hp => ne hp.2)

private lemma collapse (hx : x ∈ S) (test : Tested S x q) :
    ∃ b H, Collapse c d u z S x q b H := by
  have cn := h.constant v hx test
  have sight y (hy : y ∈ S) {s} (hs : Scene c d u z w F y s) :
      ∃ H, Sight u d z w (F x) q y s H ∧ s.H =ᶠ[𝓝 y] H := by
    rw [← (cn y hy).1]
    exact (h.compatible v hy hs).2 (cn y hy).2
  have cov y (hy : y ∈ S) : ∃ s H, Sight u d z w (F x) q y s H := by
    obtain ⟨s,hs⟩ := h.scene y hy
    obtain ⟨H,k,-⟩ := sight y hy hs
    exact ⟨s,H,k⟩
  have land y (hy : y ∈ S) : Lands u z w y (F x) := by
    obtain ⟨s,hs⟩ := h.scene y hy
    rw [← (cn y hy).1]
    exact hs.lands.self_of_nhds
  obtain ⟨s,hs⟩ := h.scene x hx
  obtain ⟨H,k,e⟩ := sight x hx hs
  have hz := (cn x hx).2
  have reads := k.continue h.isOpen h.conn land v.positive cov hx
  have short y (hy : y ∈ S) :
      ∀ᶠ t in (u : Filter ℕ) ×ˢ 𝓝 y, d.exp (s.b t.1).p
        (d.log (s.b t.1).p ((z t.1).f t.2)) = (z t.1).f t.2 := by
    filter_upwards [(tendsto_fst.prodMk (land y hy)).eventually k.small.short] with t ht
    dsimp only at ht
    rwa [add_sub_cancel] at ht
  refine ⟨s.b,H,hs.valid.frame.mono fun _ e => ⟨e.1,e.2.1⟩, hs.small hz, k.rational,
    k.loc.self_of_nhds, e.self_of_nhds.symm.trans hs.valid.center,
    ?_, reads, short, ?_⟩
  · rw [← e.jacmat_eq]
    exact hs.valid.center_cone
  · obtain ⟨B,t,p⟩ := hs.normalized
    rw [← e.jacmat_eq]
    refine ⟨B,p,fun y hy => hs.fine hz t (at_point (reads y hy)) ?_⟩
    filter_upwards [hs.valid.frame, (short y hy).curry] with i hi si
    rw [Frame.emit,Patch.coords,Function.comp_apply,Frame.read,mulVec_inv_mulVec₀ hi.2.1.det]
    exact si.self_of_nhds

end Atlas

theorem profile [CurvatureAPI] [ConformalAPI] (echo : Echo c tail) (dev : d.Valid c)
    (ho : IsOpen S) (conn : IsPreconnected S) (hx : x ∈ S)
    (bl : Blowup c tail u z S) (good : ∀ y ∈ S, GoodNear c d u z y) :
    ∃ q unit, Profile c d u z S x q unit := by
  obtain ⟨w,F,h⟩ := build echo dev ho conn hx bl good
  obtain ⟨s,hs⟩ := h.scene x hx
  obtain ⟨q,sq,-,-,loc⟩ := hs.profile
  have v : Vague S u (fun i => (z i).volume c) q s.unit := by
    refine Vague.glue conn ?_ hx loc
    intro y hy
    obtain ⟨r,hr⟩ := h.scene y hy
    obtain ⟨p,-,-,-,T,t,v⟩ := hr.profile
    exact ⟨T,t,p,r.unit,v⟩
  exact ⟨q,s.unit,sq,v,hs.unit h.small,h.collapse v hx⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Vertex
