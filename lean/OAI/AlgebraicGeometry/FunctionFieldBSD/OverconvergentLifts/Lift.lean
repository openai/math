module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.OverconvergentLifts.Germ
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerFiltrations.Defs

/-!
# Matching tangents lift into near, with estimates
-/

@[expose] public section
noncomputable section
open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence AGp

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

open Depth

namespace Crystal.Tube

variable {p : ℕ} [Fact p.Prime] {R k : Type} [CommRing R] [CommRing k] {π : R →+* k}
  {A : AGp (Sp k)} {U : A.UVE} {m : Model p π U}
  {X : Probe p π} (Z : Tube X) (c : Package m)

lemma lift_matches {x : A.atPt X.r} {t : A.TanAt X.r} (h : Matches Z.v x t)
    (a : m.Idx → X.T) (ha : ∀ i, X.ρ (a (.inl i)) = c.aBasis.coord X.r t i) :
    ∃ y ∈ Z.near c, c.src X y = x ∧
      (∀ i, Z.w^2 ∣ c.dev X y i - Z.w * a i) ∧ (∀ i, Z.w ∣ c.trc X y i) := by
  obtain ⟨b, e, d⟩ := h
  have hbase : (interval (Sp.pt X.r) Z.v).map (RingHom.id _) = Sp.pt Z.probe.r :=
    (Scheme.pt.map_id _).trans (Sp.pt_map ..)
  let z := A.map _ hbase b
  have z₁ : A.mapPt _ Z.start.r z = 0 := by
    unfold z; rw [mapPt,AGp.map_map]
    exact e.start
  have hv : (Sp.pt X.r).map Z.r = Sp.pt Z.b := Sp.pt_map ..
  have hz : A.mapPt _ Z.kissS z = (A.tanMap _ hv t).over := by
    rw [Tan.over_eq, ← d _ Z.rv hv]
    unfold z; rw [mapPt,AGp.map_map]
    ext : 1
    rw [thickEquiv,val_ptReindex,val_map,val_map]
    rfl
  have hs : Z.slope z = A.tanMap _ hv t := by
    rw [slope,AddMonoidHom.comp_apply,hz,tanLogAt_over]
  obtain ⟨y,hy,ys,yd⟩ := Z.lift c z z₁ a fun i => by
    rw [hs,c.aBasis.coord_tanMap, Function.comp_apply,← ha,Z.r_ρ]
  refine ⟨_,⟨y,hy,rfl⟩,?_,yd,Z.stop_trc c hy⟩
  rw [c.src_adv,ys]
  unfold z; rw [mapPt,AGp.map_map]
  exact e.stop

end Crystal.Tube

lemma Depth.Matches.cart
    {R : Type} [CommRing R] {S T : Scheme.{0}} {u : S ⟶ T} {G : AGp S} {H : AGp T}
    (a : Cart u G H) {s : S.pt R} {t : T.pt R} (h : u.pt s = t)
    {w : R} {x : H.pt t} {v : H.Tan t} (m : Matches w x v) :
    Matches w ((a.pt h).symm x) ((a.tanPt h).symm v) := by
  obtain ⟨y,e,d⟩ := m
  have hw : u.pt (interval s w) = interval t w := by
    rw [interval, interval, Scheme.pt.pt_map,h]
  refine ⟨(a.pt hw).symm y, ⟨?_,?_⟩, ?_⟩
  · apply (a.pt h).injective
    rw [a.pt_map hw h _ _ (interval_start t w),AddEquiv.apply_symm_apply,e.start,map_zero]
  · apply (a.pt h).injective
    rw [a.pt_map hw h _ _ (interval_stop t w),AddEquiv.apply_symm_apply,e.stop,AddEquiv.apply_symm_apply]
  intro _ _ g hg s' hs
  have h' : u.pt s' = t.map g := by rw [← hs, Scheme.pt.pt_map,h]
  apply (a.pt (thick_pt h')).injective
  rw [a.pt_map hw (thick_pt h') _ _ (interval_tangent g hg rfl), AddEquiv.apply_symm_apply,
    ← a.pt_tan h', a.tan_tanMap h h' _ _ rfl, LinearEquiv.apply_symm_apply]
  exact d _ hg rfl

open La

lemma Family.matches_along
    {p : ℕ} [Fact p.Prime] (f : Family (Line.win p)) {I R : Type} [CommRing R]
    (b : f.A.TanBasis I) (P : ProbeEnd p R)
    {w : O R} {v : K R} (hv : invU R w = v)
    {x : f.N.G.pt P.s} {t} (m : Matches w x t) :
    ∃ t', Matches v (f.along P x) t' ∧ b.coord P.r t' = (f.grid b P).coord t :=
  ⟨_, (m.map _ hv rfl).cart _ P.comm, rfl⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD
