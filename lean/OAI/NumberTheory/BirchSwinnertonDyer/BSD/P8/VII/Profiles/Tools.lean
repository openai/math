module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Profiles.Local
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Component

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Profiles

open BSD.Common CategoryTheory

section

variable {R : Type} [CommRing R]

/-- A section of a profile. -/
structure Sec (P : Profile R) where
  app (s : Spark R) : P.pt s
  natural {s t : Spark R} (i : s.K →+* t.K) (h : i.comp s.ι = t.ι) :
    P.map i h (app s) = app t
  specialize (b : Place R) : P.sp b (app _) = app _

variable {P : Profile R}

def Mark.sec {X : Sch R} (m : Mark P X) (x : X.pt (.id R)) : Sec P where
  app s := m.app s (X.map s.ι rfl x)
  natural i h := by rw [← m.natural, X.map_map_eq h]
  specialize b := by
    rw [← X.map_map_eq b.generic, m.specialize, X.map_map_eq b.residue]
    · rfl
    · exact b.generic

namespace Chart

variable (c : Chart P) (u : Sec P)

def shift : Chart P where
  X := c.X
  aff := c.aff
  smooth := c.smooth
  mark := {
    app s x := c.mark.app s x - u.app s
    natural i h x := by rw [map_sub, c.mark.natural, u.natural]
    specialize b x := by rw [map_sub, c.mark.specialize, u.specialize] }
  injective s _ _ e := c.injective s (sub_left_inj.mp e)
  reflect := by
    rintro s t i h z ⟨x, e : c.mark.app t _ - u.app _ = _⟩
    obtain ⟨y, hy⟩ := c.reflect i h (z + u.app s) ⟨x, by rw [map_add, u.natural, ← e, sub_add_cancel]⟩
    exact ⟨y, sub_eq_iff_eq_add.mpr hy⟩
  lift := by
    rintro b z ⟨x, e : c.mark.app b.special _ - u.app _ = _⟩
    obtain ⟨y, hy⟩ := c.lift b (z + u.app _) ⟨x, by rw [map_add, u.specialize, ← e, sub_add_cancel]⟩
    exact ⟨y, sub_eq_iff_eq_add.mpr hy⟩

theorem mem_shift (s : Spark R) (z : P.pt s) :
    z ∈ Set.range ((c.shift u).mark.app s) ↔
    z + u.app s ∈ Set.range (c.mark.app s) :=
  exists_congr (fun _ => sub_eq_iff_eq_add)

end Chart

end

section

variable {K : Type} [Field K] {G : GS K} [G.LocallyFiniteType]

/-- Prove geometric connectedness by a map generating via differences. -/
theorem geomConnected {X : Sch K} (u : X ⟶ G.space)
    (hc : ∀ s : Spark K, PreconnectedSpace (X.bc s.ι).scheme.left)
    (h : ∀ (s : Spark K) {B : Type} [AddCommGroup B] (q : G.pt s.ι →+ B),
      (∀ x y, q (u.app _ x) = q (u.app _ y)) → ∀ z, q z = 0) :
    G.GeomConnected := by
  have all : Set.univ ⊆ connectedComponent G.origin := by
    intro p _
    obtain ⟨s, z, rfl⟩ := exists_spark p
    have := hc s
    change G.pt s.ι at z
    let H := G.component.group s.ι
    rw [← G.originComp_contains]
    change z ∈ H
    rw [← QuotientAddGroup.eq_zero_iff]
    apply h s (QuotientAddGroup.mk' H) _ z
    intro x y
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_iff_sub_mem]
    let v := u.bc s.ι
    rw [show ∀ w, w ∈ H ↔ G.originComp.contains w from fun _ => Iff.rfl, G.originComp_rat_bc]
    apply (G.bc s.ι).originComp_sub_K (x := v.app _ x) (y := v.app _ y)
    rw [Sch.support_app, Sch.support_app]
    exact (isPreconnected_range v.scheme.left.continuous).subset_connectedComponent
      (Set.mem_range_self _) (Set.mem_range_self _)
  have : PreconnectedSpace G.scheme.left := by
    rw [preconnectedSpace_iff_univ, all.antisymm (Set.subset_univ _)]
    exact isPreconnected_connectedComponent
  exact ⟨G.model, Sch.geomConnected_of_rat (0 : G.pt (.id K))⟩

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Profiles
