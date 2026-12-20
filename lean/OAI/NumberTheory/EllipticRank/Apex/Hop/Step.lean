module
public import OAI.NumberTheory.EllipticRank.Apex.Hop.Mix

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind Set

variable {ι : Type} [Fintype ι] {A : Problem ι}

namespace Hop.Cert

variable (C : Cert A)

def grouping (A : Problem ι) : Grouping A where
  X := A.X
  Y := A.Y
  Z := A.Z
  gx := id
  gy := id
  gz := id
  E := A.edge

variable (h : ℝ)

def tint : Tint := ⟨C.q,h,C.δ,(1-C.δ)/C.δ⟩
def χ : Face ι := C.δ⁻¹ • coord none

abbrev fiber (y : A.Y) := {i // C.y i = y}
def chunk (y : A.Y) : Chunk := ⟨1,1,Nat.card (C.fiber y)⟩
def lane (y : A.Y) : (C.chunk y).Lane ≃ C.fiber y := (Finite.equivFin _).symm
def idAt {y} (j : (C.chunk y).Lane) := (C.lane y j).val

def X (i : C.I) := spot (C.K i) 0 (1-C.δ) h (C.x i)
def Y (y : A.Y) := spot (A.sy y) 0 C.δ h y
def Z (i : C.I) := spot (A.sz (C.z i)) (C.shift i h) 1 h (C.z i)

def a (i : C.I) := (1-4*C.q)*h*(C.K i).mass
def b (y : A.Y) := (1-4*C.q)*h/C.δ*(A.sy y).mass

/-- Shared scalar Y multiplying many X, one lane per matched edge
using this Y. Slots worth rates `a` (X), `b` (Y) by collar mass. -/
def facet (y : A.Y) : Facet (grouping A) where
  c := C.chunk y
  r := Sum.elim (fun p => C.a h (C.idAt p.2)) (fun _ => C.b h y)
  χ := C.χ
  x _ j := C.X h (C.idAt j)
  y _ _ := C.Y h y
  z _ j := C.Z h (C.idAt j)

namespace Works
variable {C h} (g : C.Works h)
include g

lemma tiny : 0 < C.δ ∧ C.δ ≤ C.q ∧ C.q ≤ 1/10^6 ∧ 0 < h ∧ h ≤ C.q :=
  ⟨g.cert.δ_pos,g.cert.δ_le,g.cert.q_le,g.pos,g.le⟩

lemma pos_w : 0 < (C.tint h).w := by dsimp only [tint]; cash [g.tiny]

lemma hue : (C.tint h).Good :=
  ⟨g.pos,g.le,g.cert.δ_pos,g.cert.δ_le,g.cert.q_le,g.pos_w.le,
    fun e => (g.pos_w.ne' e).elim⟩

lemma gx (i : C.I) :
    Facet.GoodX (grouping A) (C.tint h) C.χ (C.a h i) (C.X h i) := by
  have t := g.tiny
  refine ⟨spot_good (by cash) (by cash) (Sector.zero_mem_cone _),
    spot_offers (by cash) g.pos g.le (by cash)
      (by cash [(C.K i).mass_pos] unfold [a]),?_,?_,?_,fun e => (g.pos_w.ne' e).elim⟩
  · exact fun _ hp => ⟨_,rfl,Sector.cone_mono (g.cert.subset i)
      (cuff_cone (Sector.zero_mem_cone _) hp)⟩
  · intro p hp
    dsimp only [tint]
    cash [cuff_vert hp]
  · intro _ p hp
    simp [χ,tint]
    cash [cuff_vert hp]

lemma gy (y : A.Y) :
    Facet.GoodY (grouping A) (C.tint h) C.χ (C.b h y) (C.Y h y) := by
  have t := g.tiny
  refine ⟨spot_good (by cash) (by cash) (Sector.zero_mem_cone _),
    spot_offers (by cash) g.pos g.le (by cash) le_rfl,
    fun _ hp => ⟨_,rfl,cuff_cone (Sector.zero_mem_cone _) hp⟩,?_,?_⟩
  · intro p hp
    dsimp only [tint]
    cash [cuff_vert hp]
  · intro p hp
    simp [χ,tint]
    cash [cuff_vert hp]

lemma gz (i : C.I) :
    Facet.GoodZ (grouping A) (C.tint h) (C.Z h i) := by
  have t := g.tiny
  have v := C.shift_in i g.pos
  refine ⟨spot_good zero_lt_one (by cash) (interior_subset v),?_,?_,
    fun e => (g.pos_w.ne' e).elim⟩
  · intro p hp
    have h1 : p ∈ interior (A.sz (C.z i)).cone := by
      simpa using Sector.interior_add v hp.2
    refine interior_mono ?_ h1
    exact fun _ h => ⟨_,rfl,h⟩
  · intro p hp
    dsimp only [tint]
    cash [cuff_vert hp]

omit g in
lemma row (y : A.Y) :
    (∑ j : (C.chunk y).Lane, C.a h (C.idAt j)) =
      ∑ᶠ i : C.fiber y, C.a h i.1 := by
  rw [← finsum_eq_sum_of_fintype]
  exact finsum_comp_equiv (C.lane y) (f := fun i => C.a h i.1)

/-- Scalar rate requirement follows from Hop load. -/
lemma wet (y : A.Y) :
    (C.chunk y).Wet (C.facet h y).r C.q := by
  have t := g.tiny
  refine ⟨by cash,by cash,?_,fun _ => Or.inl ⟨rfl,rfl,fun i k => ?_⟩⟩
  · rintro (⟨i,j⟩|⟨k,i⟩)
    · change 0 < C.a h (C.idAt j)
      cash [(C.K (C.idAt j)).mass_pos] unfold [a]
    · change 0 < C.b h y
      cash [(A.sy y).mass_pos] unfold [b]
  · change (∑ j : (C.chunk y).Lane, C.a h (C.idAt j)) ≤ _ * C.b h y
    rw [row]
    unfold a
    rw [← mul_finsum]
    cash [g.cert.load y,(A.sy y).mass_pos] unfold [b,fiber]

omit g in
lemma location {y : A.Y} (j : (C.chunk y).Lane) :
    C.y (C.idAt j) = y := (C.lane y j).property

lemma facet_good (y : A.Y) :
    (C.facet h y).Good (C.tint h) := by
  refine ⟨g.wet y,fun _ _ => g.gx _,fun _ _ => g.gy _,fun _ _ => g.gz _,?_,?_⟩
  · intro _ _ j
    have e := g.cert.match_edge (C.idAt (y := y) j)
    rw [location] at e
    exact e
  · intro _ _ j p hp r hr
    have m := g.mix (C.idAt (y := y) j) p hp r
    rw [location] at m
    exact ⟨m hr,zero_add _,zero_add _⟩

end Works
end Hop.Cert
end OAI.NumberTheory.EllipticRank.Apex
