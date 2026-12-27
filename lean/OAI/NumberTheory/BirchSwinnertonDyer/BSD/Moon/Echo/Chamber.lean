module

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.WltAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Echo.Broadcast
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Echo.Spot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.SpringAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Prism
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Projection
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Geometric
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.LisseTwist
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Dimension
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Chart
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Criteria

/-!
# The concentrated functor

With no rational points and on a line open, choose one spot
(a closed point). For D the derived open push of
the unit away from this spot, take

    F(A) = K!(D ⊙ A).

This is concentrated in degree 1 on lisse ordinary adic,
and trace matches the trace on K!(A): the other contribution
lives on the spot, where trace is zero by the field case.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Echo

open CategoryTheory AlgebraicGeometry Box

variable {k : Type} [Field k] [Finite k] {p : Nat.Primes} {X : Land}

private theorem low_bound (v : (spec k).Inv p) {f : X ⟶ spec k}
    (hf : Chart 1 f) (a : IsAffine X.scm) (V : Voice p X) :
    (K! f V.box).GE 1 := by
  exact Box.k_ge v hf a V.adic V.lives.lisse V.single.derived

variable {L : Type} [Field L] [Countable L]

private theorem k_le [IsAlgClosed L] {g : X ⟶ spec L} (v : (spec L).Inv p) (hg : Chart 1 g)
    {A : Box X} (a : Primary p A)
    (test : ∀ {i} (t : A ⟶ U p X), Deg i t → i ≤ 0 → t = 0) :
    (K! g A).LE 1 := by
  have c : Cocart g (bieye v hg a) 2 := bieye_cocart v hg a
  apply (le_twist v 1 (a.K g)).mp
  refine fun x i h => ac_detect x _ (primary_twist v 1 _ x) i (fun t d => ?_)
  apply c.ext
  rw [map_zero, Limits.comp_zero]
  exact test _ (c.deg.comp (d.pb g)) (by omega)

private theorem le_pull {A : Box (spec k)} {u : spec L ⟶ spec k} {i}
    (h : (pull u A).LE i) : A.LE i := by
  let x := pt L
  intro y j d a t
  obtain ⟨r⟩ := field_focus (u x) y
  apply (A.H.lives_field r).1
  rw [map_zero]
  exact h x d ((A.H.fly r).deg₀ t)

private structure Booth (v : (spec k).Inv p) (h : X ⟶ affine Unit (spec k)) where
  aff : IsAffine X.scm
  lane_open : Op h
  Y : Land
  Z : Land
  [ne : Nonempty Z.scm]
  j : Y ⟶ X
  i : Z ⟶ X
  hj : Op j
  hi : Cl i
  e : Set.range i = (Set.range j)ᶜ
  fin : FinMap (i ≫ h ≫ lane k)
  S : Box X
  s : S ⟶ U p X
  r : R j (U p Y) ⟶ S
  q : Triangle s (runit j (U p X)) r
  spot : Spot (v.pull (i ≫ h ≫ lane k)) i s

attribute [local instance] Booth.ne

namespace Booth

variable {h : X ⟶ affine Unit (spec k)} {v : (spec k).Inv p}

local notation "π" => h ≫ lane k

private theorem exists_booth (v : (spec k).Inv p) (o : Op h)
    (a : IsAffine X.scm) [Nonempty X.scm] : Nonempty (Booth v h) := by
  have c := lane.chart.pre_et o.et o.sepMap
  obtain ⟨L,_,_,i,hi⟩ := c.compact.ft.exists_cl_point
  obtain ⟨Y,j,hj,d⟩ := hi.complement
  have e : Set.range i = (Set.range j)ᶜ := by rw [d, compl_compl]
  obtain ⟨fin,et⟩ := ff_maps (i ≫ π)
  obtain ⟨eye⟩ := Wlt.eyes v hi c (et.chart fin.proper.sepMap)
  obtain ⟨S,s,r,q⟩ := (deg_runit j (U p X)).triangle_middle
  have a0 : Nonempty (spec L).scm := inferInstanceAs (Nonempty (Spec (.of L)))
  exact ⟨⟨a,o,Y,spec L,j,i,hj,hi,e,fin,S,s,r,q,
    spot_of_triangle hi hj e eye q ((primary_U p Y).R j)⟩⟩

variable (b : Booth v h)

include b in
private theorem chart : Chart 1 π :=
  lane.chart.pre_et b.lane_open.et b.lane_open.sepMap

private noncomputable abbrev D := R b.j (U p b.Y)

private theorem high (A : Voice p X) :
    (K! (π) (b.D ⊙[p] A.box)).LE 1 := by
  have : AlgebraicGeometry.IsIntegral (spec k).scm :=
    inferInstanceAs (AlgebraicGeometry.IsIntegral (Spec (.of k)))
  obtain ⟨L,_,_,_,u,-,H⟩ := exists_geoBC' (spec k)
  have c := b.chart.compact
  obtain ⟨X',x,g,q⟩ := c.ft.pb u
  obtain ⟨Y',y,j,qj⟩ := b.hj.ft.pb x
  obtain ⟨Z',z,i,qi⟩ := b.hi.ft.pb x
  have sp := b.spot.bc b.e b.q qi qj (H c.ft q b.j b.hj.ft qj _)

  obtain ⟨w,-⟩ := ((qi.paste_vert q).mem_range (pt L)).mpr (ft_surj b.fin.ft _)
  have : Nonempty Z'.scm := ⟨w.top⟩
  have : Nonempty X'.scm := ⟨(i w).top⟩
  have := lane.fiber b.lane_open q

  have a := primary_tensor p b.D A.box
  apply le_pull (u := u)
  apply (((K_bc v c q).deg a).le_iff₀ _).mpr
  exact k_le (v.pull u) (b.chart.bc q) (a.pull x)
    (fun _ => sp.glare (A.adic.primary.pull x) (A.single.derived.pull x)
      (A.lives.lisse.pull x) (b.q.pb x))

private theorem low (A : Voice p X) :
    (K! (π) (b.D ⊙[p] A.box)).GE 1 := by
  have a := A.adic.primary
  have := isIso_leftUnitor a
  exact ((b.q.whiskerRight p A.box).km (π)).ge_right
    ((b.spot.single_tensor a A.single.derived).ge.K (π))
    ((((deg_leftUnitor (p := p) (A := A.box)).km (π)).ge_iff₀ 1).mpr (low_bound v b.chart b.aff A))

private theorem spot_adic (A : Voice p X) : Adic p (b.S ⊙[p] A.box) := by
  have := (b.spot.on_tensor A.box).isIso_runit b.hi
  apply (adic_iso (runit b.i (b.S ⊙[p] A.box))).mpr
  refine Adic.R_proper ?_ (v.pull (π)) b.hi.proper
  obtain ⟨w,-,_⟩ := b.spot.atZ_tensor A.box
  have a := A.adic.pull b.i
  exact (adic_iso w).mpr ((adic_twist_iff _ _ a.primary).mpr a)

private theorem ua (A : Voice p X) : Adic p (U p X ⊙[p] A.box) := by
  have := isIso_leftUnitor A.adic.primary
  exact (adic_iso (leftUnitor p A.box)).mpr A.adic

private theorem adic (A : Voice p X) : Adic p (b.D ⊙[p] A.box) :=
  (b.q.whiskerRight p A.box).adic_right (b.spot_adic A) (ua A)

private noncomputable def ear : ConeEar p X k where
  F A := K! (π) (b.D ⊙[p] A)
  m := (km (π)).comp (whiskerLeft p b.D)
  id A := by simp
  comp f g := by simp
  triangle q := (q.whiskerLeft p b.D).km (π)
  i := 1
  single A := single_iff.mpr ⟨b.low A, b.high A⟩
  adic A := (b.adic A).K v b.chart.compact

private theorem spot_zero (n : IsEmpty (Sections (π))) (A : Voice p X)
    {t : b.S ⊙[p] A.box ⟶ b.S ⊙[p] A.box} (d : Deg 0 t) :
    chi p (km (π) t) = 0 := by
  have a := b.spot_adic A
  apply no_samples.mp
  have z := of_finMap v b.fin (a.pull b.i) (d.pb b.i)
  apply (open_iff v b.chart.compact b.hj b.hi b.e a d z).mp
  have t0 := b.spot.on_tensor A.box
  rw [b.e,supported_compl_range] at t0
  exact zero _ (t0.eq_of_src ..)

private theorem match_chi (n : IsEmpty (Sections (π))) (A : Voice p X)
    {t : A.box ⟶ A.box} (d : Deg 0 t) :
    chi p (b.ear.m t) = chi p (km (π) t) := by
  have := isIso_leftUnitor A.adic.primary
  have e : chi p (km (π) (U p X ◁[p] t)) = chi p (km (π) t) :=
    chi_switch₀ deg_leftUnitor (leftUnitor_natural t).symm
  rw [← e, chi_triangle v b.chart.compact (b.spot_adic A) (ua A) (b.adic A)
    (b.q.whiskerRight p A.box) (exchange_right _ d)
    (exchange_right _ d) (exchange_right _ d), b.spot_zero n A (d.whiskerLeft p _), zero_add]
  rfl

end Booth

/-- A concentrated functor recording the compact traces. -/
public theorem chamber {h : X ⟶ affine Unit (spec k)}
    (v : (spec k).Inv p) (o : Op h) (a : IsAffine X.scm) [Nonempty X.scm]
    (n : IsEmpty (Sections (h ≫ lane k))) :
    ∃ e : ConeEar p X k, ∀ (A : Voice p X) (t : A.Raw A),
      chi p (e.m (dcl t)) = chi p (km (h ≫ lane k) (dcl t)) := by
  obtain ⟨b⟩ := Booth.exists_booth v o a
  exact ⟨_, fun A t => b.match_chi n A (A.closed A t).deg_dcl⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Echo
