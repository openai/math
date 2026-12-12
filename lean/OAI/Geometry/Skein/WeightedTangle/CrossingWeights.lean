import OAI.Geometry.Skein.WeightedTangle.CrossingTransport
import OAI.Geometry.Skein.WeightedTangle.OppositeLabels

/-!
Positive rescaling preserves the order of the weights. Reweighting commutes with the standard
crossing construction.
-/

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)
set_option genInjectivity false

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

set_option backward.isDefEq.lazyProjDelta false

lemma Site.pin_center (u : WeightedTangle.Site M) (i) :
    BoundaryFrame (u.fiber (u.port i).weight) (u.port i).center ≠ 0 := by
  intro h
  obtain ⟨x, n⟩ := exists_ne (0 : Plane)
  refine n (DFunLike.congr_fun ((u.marked i).symm.trans (show _ = 0 from ?_)) x)

  unfold pullFrame
  unfold Port.center at h
  rw [h]
  rfl

private lemma Site.pin_color {u v : WeightedTangle.Site M} (x : M.bd.X) {a b : ℝ}
    (ha : BoundaryFrame (u.fiber a) x ≠ 0) (hb : BoundaryFrame (v.fiber b) x ≠ 0)
    (pin : ∀ i, ∃ j, u.port i = v.port j) (na : a ≠ 0) : a = b := by
  obtain ⟨i, rfl, rfl⟩ := u.covers a na x ha
  obtain ⟨j, e⟩ := pin i
  rw [e] at hb ⊢
  exact v.mergesWeights.disjointWeights _ _ _ (v.pin_center j) hb

lemma Site.by_pins {u v : WeightedTangle.Site M} (sig : u.boundary = v.boundary)
    (n : u.count = v.count)
    (pin : ∀ i, u.port i = v.port (i.cast n)) : u = v := by
  refine bit_ext sig (funext fun c => ?_) n pin
  apply Background.unphased_ext
  apply spot_ext
  funext x
  have comb : MergesWeights (fun a => BoundaryFrame (u.fiber a)) (BoundaryFrame v.boundary) :=
    sig ▸ u.mergesWeights

  change BoundaryFrame (u.fiber c) x = BoundaryFrame (v.fiber c) x
  by_cases m : BoundaryFrame v.boundary x = 0
  · exact Eq.trans (by_contradiction fun h => h ((comb.any _ _ h).symm.trans m))
      (Eq.symm (by_contradiction fun h => h ((v.mergesWeights.any _ _ h).symm.trans m)))
  obtain ⟨a, ha⟩ := not_forall.mp (mt (comb.none x) m)
  obtain ⟨b, hb⟩ := not_forall.mp (mt (v.mergesWeights.none x) m)
  obtain rfl : a = b := by
    by_cases z : a = 0; swap
    · exact Site.pin_color x ha hb (fun i => ⟨_, pin i⟩) z
    by_cases t : b = 0
    · exact z.trans t.symm
    exact (Site.pin_color x hb ha (fun j => ⟨j.cast n.symm, (pin (j.cast n.symm)).symm⟩) t).symm
  rcases eq_or_ne a c with rfl|d
  · exact (comb.any _ _ ha).symm.trans (v.mergesWeights.any _ _ hb)
  exact Eq.trans (by_contradiction fun h => d (comb.disjointWeights _ _ _ ha h))
    (Eq.symm (by_contradiction fun h => d (v.mergesWeights.disjointWeights _ _ _ hb h)))

open Crossing

variable [Finite I]

private def picked (p : I → Prop) :=
  (Finite.equivFin (Bool × { i // p i })).symm

private lemma aligned (p q : I → Prop) (h : p = q) :
    ∃ n : Nat.card (Bool × { i // p i }) = Nat.card (Bool × { i // q i }),
      ∀ i, (picked p i).1 = (picked q (i.cast n)).1 ∧
        (picked p i).2.val = (picked q (i.cast n)).2.val := by
  cases h
  exact ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩

namespace Reweighting

lemma site_site (r : Reweighting) (k : I → ℝ) (f : Bool → EndpointConfig I) (u : Realizable f) :
    r.site (braidSite k f u) = braidSite (r ∘ k) f u := by
  obtain ⟨n, e⟩ := aligned (fun i => k i ≠ 0) (fun i => r (k i) ≠ 0)
    (funext fun _ => propext (not_congr (r.zero _).symm))
  refine Site.by_pins rfl n (fun i => ?_)

  have p (j : PortIndices k) (l : PortIndices (r ∘ k))
      (ab : j.1 = l.1 ∧ j.2.val = l.2.val) :
      r.port (portAt k f j) = portAt _ f l := by
    obtain ⟨_, _, _⟩ := j; obtain ⟨_, _, _⟩ := l
    rcases ab with ⟨e1, e2⟩
    cases e1; cases e2
    rfl
  exact p _ _ (e i)

lemma scale_preservesOrder (k) (h : 0 < k) :
    PreservesOrder ((scale k h).profileMap (scale_inj h) False) (Equiv.mulLeft₀ k h.ne') where
  profile w := pushforward_inj (scale_inj h) w
  crossingSite _ _ := site_site (scale k h) _ _ _
  sort {_} ab := ⟨mul_ne_zero h.ne' ab.1, ab.2.imp
    (fun z => (mul_eq_zero_iff_left h.ne').mpr z)
    (fun t => mul_lt_mul_of_pos_left t h)⟩

end Reweighting

lemma Crossing.reweighting_coloredCrossing {L : ProfileMap False} {r : ℝ ≃ ℝ}
    (s : PreservesOrder L r)
    (k : Bool → ℝ) (m : Framing) (e : Offset) (h : Legal k e) (h' : Legal (r ∘ k) e) :
    L.profile (coloredCrossing k m e h).profile = (coloredCrossing (r ∘ k) m e h').profile := by
  funext b
  obtain ⟨a, rfl⟩ := r.surjective b
  rw [s.profile]
  funext z
  by_cases u : ∃ i, k i = a ∧ pos e.val i z.2.val = z.1.val
  · obtain ⟨i, rfl, v⟩ := u
    exact (coloredCrossing_eval h i z v).trans (coloredCrossing_eval h' i z v).symm
  exact Eq.trans (by_contradiction fun n => u ((coloredCrossing_support ..).mp n))
    (Eq.symm <| by_contradiction fun n =>
      let ⟨i, g, j⟩ := (coloredCrossing_support ..).mp n
      u ⟨i, r.injective g, j⟩)

lemma Crossing.reweighting_crossingTerm {L : ProfileMap False} {r : ℝ ≃ ℝ} (s : PreservesOrder L r)
    {X Y : Labels} (i : L.LabelLift X Y)
    (k : Bool → ℝ) (m : Framing) (e : Offset) (h : e.val ≠ 0) :
    HEq (i.termMap.mapRegular (crossingTerm X k m e h)) (crossingTerm Y (r ∘ k) m e h) := by
  have aux {u v : WeightedTangle.Site Manifold.Collars.planeCylinder} (g : u = v)
      (x : ClosedTerm Y True u) (y : ClosedTerm Y True v)
      (w : x.profile = y.profile) (j : x.marks = y.marks) : HEq x y := by
    cases g
    exact heq_of_eq (ClosedTerm.ext w j)
  exact aux (s.crossingSite k m) _ _ (reweighting_coloredCrossing s k m e (.inr h) (.inr h))
    (image_empty i.mark)

end

end OAI.Geometry.Skein.WeightedTangle
