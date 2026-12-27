module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.H1Restriction

/-!
# Inflation-restriction at an open normal subgroup with no invariants
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Anchor

open CategoryTheory Function

variable {R G H : Type} [CommRing R]
    [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    (M : CRep R G) (φ : H →ₜ* G)
    (normal : ∀ (g : G) (b : H), ∃ a : H, g * φ a = φ b * g)

def Fixed (x : M) : Prop := ∀ b : H, M.ρ (φ b) x = x

include normal

private lemma fixed (z : M.Z1) (h : M.restZ1 φ z = 0) (g : G) :
    Fixed M φ (z g) := by
  have hz (a) : z (φ a) = 0 := DFunLike.congr_fun h a
  intro b
  obtain ⟨a,ha⟩ := normal g b
  have := z.conjugate g ha
  rw [hz,hz,map_zero,zero_add] at this
  exact sub_eq_zero.mp this.symm

private lemma inj_of_zero
    (h : ∀ z : M.Z1, M.restZ1 φ z = 0 → (∀ g, Fixed M φ (z g)) → z = 0) :
    Injective (M.restH1 φ) := by
  rw [injective_iff_map_eq_zero]
  intro x
  obtain ⟨z,rfl⟩ := H1.mk_surjective x
  rw [restH1_mk,H1.mk_eq_zero_iff,H1.mk_eq_zero_iff]
  rintro ⟨x,hx⟩
  have h0 : M.restZ1 φ (M.coboundary x - z) = 0 := by
    rw [map_sub,restZ1_coboundary,hx,sub_self]
  exact ⟨x,sub_eq_zero.mp (h _ h0 (fixed M φ normal _ h0))⟩

/-- Restriction injective with no invariants. -/
lemma inj
    (none : ∀ x, Fixed M φ x → x = 0) :
    Injective (M.restH1 φ) :=
  inj_of_zero M φ normal fun _ _ h => Z1.ext fun g => none _ (h g)

/-- Restriction injective if invariants come from downstairs and have
no torsion at an exponent of the quotient. -/
lemma inj_stable
    (stable : ∀ x, Fixed M φ x → ∀ g, M.ρ g x = x)
    (n : ℕ) (exp : ∀ g : G, ∃ a, φ a = g ^ n)
    (hn : ∀ x, Fixed M φ x → n • x = 0 → x = 0) :
    Injective (M.restH1 φ) := by
  refine inj_of_zero M φ normal fun z h hz => Z1.ext fun g => hn _ (hz g) ?_
  obtain ⟨a,ha⟩ := exp g
  have e (k : ℕ) : z (g ^ k) = k • z g := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ,z.mul,stable _ (hz g),ih,succ_nsmul]
  rw [← e,← ha]
  exact DFunLike.congr_fun h a

omit normal

/-- Conjugation compatibility for a cocycle on the subgroup.
`x` is the would-be value of a lifted cocycle at `g`. -/
def Climbs (z : H → M) (g : G) (x : M) : Prop :=
  ∀ a b, g * φ a = φ b * g →
    M.ρ g (z a) = z b + (M.ρ (φ b) x - x)

include normal

private lemma climbs_mul {z : H → M} {g g' : G} {x x' : M}
    (h : Climbs M φ z g x) (h' : Climbs M φ z g' x') :
    Climbs M φ z (g*g') (x + M.ρ g x') := by
  intro a b e
  obtain ⟨c,hc⟩ := normal g b
  have hc' : g' * φ a = φ c * g' :=
    mul_left_cancel (a := g) (by rw [← mul_assoc,e,← mul_assoc,← mul_assoc,hc])
  rw [map_mul,Module.End.mul_apply,h' a c hc',map_add,h c b hc,map_sub,map_add,
    ←Module.End.mul_apply,←map_mul,hc,map_mul,Module.End.mul_apply]
  abel

open Filter Topology

variable [IsTopologicalGroup G]
    (hn : ∀ x, Fixed M φ x → x = 0)

include hn in
lemma lifts (op : IsOpenEmbedding φ) (z : (M.res φ).Z1)
    (h : ∀ g, ∃ x, Climbs M φ z g x) :
    ∃ y, M.restZ1 φ y = z := by
  choose f hf using h
  have unq g x (hx : Climbs M φ z g x) : f g = x := by
    rw [← sub_eq_zero]
    apply hn
    intro b
    obtain ⟨a,ha⟩ := normal g b
    have := add_left_cancel ((hf g a b ha).symm.trans (hx a b ha))
    rw [map_sub]
    rw [sub_eq_iff_eq_add.mp this]
    abel
  have mul g g' : f (g * g') = f g + M.ρ g (f g') :=
    unq _ _ (climbs_mul M φ normal (hf g) (hf g'))
  have r a : f (φ a) = z a :=
    unq _ _ fun b c e => z.conjugate a (a:=b) (b:=c) (op.injective (by rw [map_mul,map_mul,e]))
  refine ⟨.mk f ?_ mul, Z1.ext r⟩
  rw [continuous_iff_continuousAt]
  intro g
  let l (a : H) := g * φ a
  have hl : IsOpenEmbedding l := (Homeomorph.mulLeft g).isOpenEmbedding.comp op
  have cf : Continuous (f ∘ l) := by
    have eq : f ∘ l = fun a => f g + M.ρ g (z a) := funext fun a => by
      change f (g * φ a) = _
      rw [mul,r]
    rw [eq]
    exact continuous_const.add (continuous_ρ continuous_const z.continuous)
  rw [show g = l 1 by simp [l],ContinuousAt,← hl.map_nhds_eq,tendsto_map'_iff]
  exact cf.tendsto 1

omit normal [IsTopologicalGroup G]

lemma climbs_of_fixed {N : CRep R H}
    (u : M.res φ ⟶ N) (hu : Bijective u)
    (g : G) (ψ : H →ₜ* H) (v : N.res ψ ⟶ N)
    (hj : Injective φ) (hψ : ∀ b, g * φ (ψ b) = φ b * g)
    (hv : ∀ x, v (u x) = u (M.ρ g x))
    (z : (M.res φ).Z1)
    (fix : mapH1 ψ v (u.H1 (H1.mk z)) = u.H1 (H1.mk z)) :
    ∃ x, Climbs M φ z g x := by
  rw [Hom.H1_mk,mapH1_mk,H1.mk_eq_mk_iff] at fix
  obtain ⟨y,hy⟩ := fix
  obtain ⟨x,rfl⟩ := hu.surjective y
  use x
  intro a b h
  obtain rfl : a = ψ b := hj (mul_left_cancel (h.trans (hψ b).symm))
  have := DFunLike.congr_fun hy b
  rw [coboundary_apply,Z1.sub_apply,mapZ1_apply,Hom.Z1_apply,Hom.Z1_apply,
    hv,←u.comm,←map_sub,←map_sub] at this
  exact (sub_eq_iff_eq_add'.mp (hu.injective this.symm))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Anchor
