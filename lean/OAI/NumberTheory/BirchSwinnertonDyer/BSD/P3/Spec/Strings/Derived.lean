module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Strings.Finite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Strings.Fence

/-!
# Derived recovery via finite replay on a fence
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Strings
open _root_.CategoryTheory CategoryTheory Limits BSDSpec.Laurent Score Impact Replay

open Filter
open Raw Common
variable {K : Type} [Field K] [NumberField K] [Places K] {S : Finset Nat.Primes}
  {p : Nat.Primes} {J : Type 1} [LargeCategory J]
  (A : Atlas K S)
  {z : J ⥤ Arms K S}
  {x : Ch (Players A z ℤ_[p] none)}

/-- Play on the reductions. -/
abbrev reductions (lat : Replay.Lattice x) (hp : p ∈ S) :
    Ch (Players A (fenced (L := Hub.lobby A) z) ℤ_[p] (some S)) :=
  lat.small hp

abbrev muted (lat : Replay.Lattice x) (hp : p ∈ S) : Muted (sing A x) where
  v := sing A (reductions A lat hp)
  red i a := ModuleCat.ofHom ((lat i).reduce a).hom
  reduces i a := ⟨(lat i).surj a, ((lat i).obj a.1).obj.toModPow_exact _⟩
  equivariant i a := ((lat i).reduce a).comm
  natural i {_ _} f := ModuleCat.hom_ext (LinearMap.ext ((lat i).move_reduce f))
  diff i i' a := ModuleCat.hom_ext (LinearMap.ext
    ((lat i).app_reduce (lat i') (x.d i i') a))
  small := small A (reductions A lat hp)

variable {A} {C : P4.Context} {D : Sheet C} {I : Finset ℝ}
  {χ : GalS K S →ₜ* Duplex} {a b : J → ℤ}

theorem lattice_recovery (c : Conductor (A.portsF D I) (D.PWC .f)) (h : Seismic A χ)
    (u : Voice (winds A) z ℤ_[p]) (hp : p ∈ S) (past : HasFinitePast J)
    (lat : u.Lattice) (band : u.Bounded a b) :
    LatticeRecovery (Hub.diagram D A I) χ u a := by
  have := asFinitePast past
  obtain ⟨x,rfl⟩ := represented_all A u
  change Replay.Lattice x at lat
  change Band a b x at band
  refine ⟨Loc x,⟨sounded A x⟩,muted A lat hp,deep A ?_⟩
  filter_upwards [performance_ok c h (.padic p) (reductions A lat hp) (band.small lat hp)] with s hs
  refine deep A ?_
  filter_upwards [hs] with t ht
  obtain ⟨d,hd⟩ := ht
  have win := int_recovers lat hp band hd
  obtain ⟨Z,m⟩ := win.exists_match
  exact ⟨d,⟨Z,mirror_iff.mpr m⟩,
    fun Y hY => ⟨_,⟨rolled Y⟩,tune (win.any_match Y (mirror_iff.mp hY))⟩⟩

theorem derived (cmp : A.FComparison D I) (r : 2 ≤ I.card) (h : Seismic A χ) :
    Score.Derived (Hub.diagram D A I) χ (winds A) where
  finite u _ _ := finite_recovery (conductor cmp r) h u
  lattice u _ _ := lattice_recovery (conductor cmp r) h u

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Strings
