module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.Route
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.Clip
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceTate.Transport
public import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.Finite
public import OAI.NumberTheory.Transcendence.Geo.Scheme.FlatRank

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

namespace Deformation

variable {k : Type} [Field k] {B : Base k}

/-- A transport cover beyond the good locus. -/
abbrev Passage (U : B.S.Opens) (p : B.Place) :=
  SurfaceTate.Cover B.β U p.o

namespace Passage

variable {U : B.S.Opens} {p : B.Place} (c : Passage U p)

abbrev C : Base k where
  S := c.B
  β := c.f ≫ B.β
  integral := c.integral
  projective := c.projective
  smooth := (Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mp c.smooth).1
  dim := c.dim

abbrev r : c.C.S ⟶ B.S := c.f

-- Keep the instances local (the transport files have their own).
attribute [local instance] SurfaceTate.Cover.flat SurfaceTate.Cover.finite

def e := c.f.finrank p.point

lemma pos : 0 < c.e :=
  (c.f.one_le_finrank_iff_surjective.mpr c.surjective) _

lemma rank (x : B.S) : c.f.finrank x = c.e :=
  c.f.isLocallyConstant_finrank.apply_eq_of_preconnectedSpace _ _

abbrev point : c.C.Place where
  o := c.mark ≫ c.W.ι
  eq := by
    change (c.mark ≫ c.W.ι) ≫ c.f ≫ B.β = _
    rw [← Category.assoc,Category.assoc c.mark,c.mark_f,p.eq]

lemma point_r : c.point.o ≫ c.r = p.o := (Category.assoc ..).trans c.mark_f
lemma point_mem : c.point.point ∈ c.W := (c.mark (IsLocalRing.closedPoint k)).prop

open Scheme.Hom

lemma et (z : c.B) (h : c.f z ∈ U) : c.f.EtaleAt z := by
  have := c.etale
  have : Etale ((c.f ⁻¹ᵁ U).ι ≫ c.f) := by
    rw [← morphismRestrict_ι]; infer_instance
  exact (etaleAt ((c.f ⁻¹ᵁ U).ι ≫ c.f) ⟨z,h⟩).of_open

lemma over [IsAlgClosed k] (q : B.Place) (h : q.point ∈ U) :
    ∃ s : Fin c.e → c.C.Place,
      Function.Injective (fun j => (s j).point) ∧
      ∀ j, (s j).o ≫ c.r = q.o ∧ c.r.EtaleAt (s j).point ∧ (s j).point ∈ c.W := by
  let y : B.S.pt k := ⟨q.o⟩
  have rk := c.f.finrank_eq_card_pointsFiber y (fun x e => c.et _ (by
    change (c.f.pt x).support ∈ U
    rw [e]; exact h))
  rw [c.rank] at rk
  have := c.f.finite_pointsFiber y
  let x := (Finite.equivFinOfCardEq rk.symm).symm
  have w (j) : (x j).val.hom ≫ c.f = q.o := congrArg Scheme.pt.hom (x j).prop
  let s (j) : c.C.Place := ⟨(x j).val.hom, by
    change _ ≫ c.f ≫ B.β = _
    rw [← Category.assoc,w,q.eq]⟩
  refine ⟨s,fun i j e => x.injective (Subtype.ext (Scheme.pt.ext ?_)), ?_⟩
  · exact ext_of_apply_closedPoint_eq c.C.β (s i).eq (s j).eq e
  · intro j
    have hj : c.f (s j).point ∈ U := by
      have wj : (s j).o ≫ c.f = q.o := w j
      have he : c.f (s j).point = q.point :=
        congrArg (fun f : Sp k ⟶ B.S => f (IsLocalRing.closedPoint k)) wj
      rwa [he]
    exact ⟨w j,c.et _ hj, show (s j).point ∈ (c.W : Set c.B) by rw [c.val_W]; exact .inl hj⟩

lemma clip (bad : Set.range p.o ⊆ (U : Set B.S)ᶜ)
    (ne : (U : Set B.S).Nonempty)
    (g : Gauge B.S) (hg : g.good = U)
    (ink : Gauge B.S) (hi : ink ∣ g) (ip : p.point ∈ ink.good) :
    ∃ δ : Gauge c.C.S, ink.pull c.r ∣ δ ∧ δ.good = c.W ∧
      δ.L.degree c.C.β ≤ g.L.degree B.β * c.e ∧
      ∃ V : c.C.S.Opens, (δ.good : Set c.C.S)ᶜ ⊆ V ∧ δ.pull V.ι = g.pull (V.ι ≫ c.r) := by
  have := c.point.closed
  let V : c.C.S.Opens := ⟨_, c.point.o.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  have mem (z : c.C.S) : z ∈ c.W ↔ c.r z ∈ U ∨ z ∈ Set.range c.point.o :=
    Set.ext_iff.mp c.val_W z
  have cov (z) : z ∈ V ∨ z ∈ c.W :=
    (em (z ∈ Set.range c.point.o)).symm.imp id fun h => (mem z).mpr (.inr h)
  have good : (g.pull c.r).good = V ⊓ c.W := by
    rw [Gauge.pull_good,hg]
    refine le_antisymm (fun z h => ⟨?_,(mem z).mpr (.inl h)⟩)
      (fun z h => ((mem z).mp h.2).resolve_right h.1)
    rintro ⟨x,rfl⟩
    exact bad (show c.r (c.point.o x) ∈ Set.range p.o from
      ⟨x,by rw [← comp_apply,c.point_r]⟩) h
  have dvd : ink.pull c.r ∣ g.pull c.r := by
    obtain ⟨t,e⟩ := hi
    rw [e,Gauge.pull_mul]
    exact dvd_mul_right ..
  have vi : c.W ≤ (ink.pull c.r).good := by
    rw [Gauge.pull_good]
    intro z hz
    change c.r z ∈ ink.good
    rcases (mem z).mp hz with h | ⟨x,rfl⟩
    · obtain ⟨t,e⟩ := hi
      exact (show U ≤ ink.good by rw [← hg,e,Gauge.good_mul]; exact inf_le_left) h
    · rwa [← Scheme.Hom.comp_apply,c.point_r,p.apply]
  obtain ⟨δ,hd,⟨t,eq⟩,w,v⟩ := (g.pull c.r).clip cov good dvd vi
  refine ⟨δ,hd,w,?_, V, (by rw [w]; exact fun z hz => (cov z).resolve_right hz),
    v.trans (g.pull_comp ..).symm⟩
  have tn : (t.good : Set c.C.S).Nonempty := by
    obtain ⟨x,h⟩ := ne
    have := c.surjective
    obtain ⟨z,rfl⟩ := c.r.surjective x
    have : z ∈ (g.pull c.r).good := by rw [Gauge.pull_good,hg]; exact h
    rw [eq,Gauge.good_mul] at this
    exact ⟨z,this.2⟩
  rw [mul_comm,← LineBundle.degree_finite_flat B.β c.r B.dim.le c.rank g.L,
    ← Gauge.pull_L,eq,Gauge.mul_L]
  change _ ≤ LineBundle.degree _ c.C.β
  rw [LineBundle.degree_mul _ c.C.dim.le]
  exact le_add_of_nonneg_right (Gauge.nonneg tn)

end Passage
end Deformation
end OAI.AlgebraicGeometry.FunctionFieldBSD
