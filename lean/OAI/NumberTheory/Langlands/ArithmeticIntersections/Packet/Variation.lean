module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Opt
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutNominal

/-!
# Corner variation

The central variation inequality:
```
g(X) - g(X ∩ a⁻¹Z) ≤ g'(Y) - g'(Z)
```
when `a(X) ≤ Y` and `Z ≤ Y`. This packages horizontal transport (the gap
`[a(X):Z]` equals `[X:a⁻¹Z]`) and supermodularity. Here the fixed packet on
the other side, with some invariant test subobject, is chosen fresh.
We record two elementary rank facts for it, its statement in context,
and consequences for invariance, seeds and preimage bounds.

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter Function TimeGroup _root_.MeasureTheory
open scoped NNReal ENNReal Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

namespace Cut.Hom

variable {Γ : Type} [AddCommGroup Γ] [PartialOrder Γ] [IsOrderedAddMonoid Γ]
  {S : RankPP Mat Γ}
  {a X Y Z U : Cut S} {I J : Ivl S}

lemma gap_adj (ha : a.Hom I J) (hx : I.Has X) (hz : J.Has Z) :
    (a.image X).gap Z = X.gap (a.rev.image Z) := by
  apply le_antisymm
  · have h : a.image (a.rev.image Z) ≤ Z := by rw [ha.image_rev_image hz]; exact inf_le_left
    exact (Cut.gap_anti_right h _).trans (Cut.gap_image_right ..)
  · have h : X ≤ a.rev.image (a.image X) := by
      rw [ha.rev_image_image hx]
      exact le_sup_left
    exact (Cut.gap_mono_left h _).trans (Cut.gap_image_right ..)

lemma variation (ha : a.Hom I J) (hx : I.Has X) (hz : J.Has Z)
    (hxy : a.image X ≤ Y) (hzy : Z ≤ Y) (hu : X ⊓ a.rev.image Z ≤ U) :
    I.size X - I.size U ≤ J.size Y - J.size Z := calc
  _ ≤ X.gap (a.rev.image Z) := by
    rw [I.gap_eq_size_sub_size]
    exact sub_le_sub le_rfl (I.size_mono hu)
  _ ≤ Y.gap Z := by rw [← ha.gap_adj hx hz]; exact Cut.gap_mono_left hxy _
  _ = _ := by rw [J.gap_eq_size_sub_size, inf_of_le_right hzy]

end Cut.Hom

namespace Slots

variable {ι : Type} {S : Space}

variable {A : Slots G ι S}

structure Variation (A : Slots G ι S) (p : ℝ) (g : Chart G ι → Cut S → ℝ) : Prop where
  smul_obj (s : Sym) (P) : A.obj (s • P) = s • A.obj P
  smul (s : Sym) {P X} (hx : (A.obj P).Has X) : g (s • P) (s • X) = g P X
  id_horiz (P) : A.Horizontal P P (A.obj P).ident
  lo (P) : g P (A.obj P).lo = 0
  lip {P X Y} (hx : (A.obj P).Has X) (hy : (A.obj P).Has Y) :
    g P X - g P Y ≤ p * X.gap Y
  move {P Q a X Y Z} (ha : A.Horizontal P Q a)
      (hx : (A.obj P).Has X) (hy : (A.obj Q).Has Y) (hz : (A.obj Q).Has Z)
      (hxy : a.image X ≤ Y) (hzy : Z ≤ Y) :
    g P X - g P (X ⊓ a.rev.image Z) ≤ g Q Y - g Q Z

namespace Variation

variable {p : ℝ} {g : Chart G ι → Cut S → ℝ} (v : A.Variation p g)
  {P Q : Chart G ι} {a X Y Z : Cut S}
omit [Group G] [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G]
include v

lemma mono (hx : (A.obj P).Has X) (hy : (A.obj P).Has Y) (hle : X ≤ Y) : g P X ≤ g P Y := by
  simpa [Cut.gap_of_le hle] using v.lip hx hy

lemma nonneg (hx : (A.obj P).Has X) : 0 ≤ g P X :=
  (v.lo P).symm.trans_le <| v.mono (A.obj P).has_lo hx hx.1

lemma supermod (hx : (A.obj P).Has X) (hy : (A.obj P).Has Y) :
    g P X + g P Y ≤ g P (X ⊔ Y) + g P (X ⊓ Y) := by
  have h := v.move (v.id_horiz P) hx (hx.sup hy) hy (hx.image_ident.trans_le le_sup_left)
    le_sup_right
  rw [Ivl.rev_ident, hy.image_ident] at h
  linarith

/-- A kernel bound, requiring only a weak image estimate. -/
lemma ker (ha : A.Horizontal P Q a) (hx : (A.obj P).Has X) (hy : (A.obj Q).Has Y)
    (hxy : a.image X ≤ Y) :
    g P X - g P (X ⊓ a.ker) ≤ g Q Y := by
  have h := v.move ha hx hy (A.obj Q).has_lo hxy hy.1
  rwa [ha.hom.rel.rev.image_lo, Cut.mulVal_rev, v.lo, sub_zero] at h

/-- Preimage increment bound. -/
lemma preimage (ha : A.Horizontal P Q a)
    (hy : (A.obj Q).Has Y) (hz : (A.obj Q).Has Z) (hzy : Z ≤ Y) :
    g P (a.rev.image Y) - g P (a.rev.image Z) ≤ g Q Y - g Q Z := by
  have hxy : a.image (a.rev.image Y) ≤ Y := by
    rw [ha.hom.image_rev_image hy]
    exact inf_le_left
  have h := v.move ha (ha.hom.rel.rev.has_image _) hy hz hxy hzy
  rwa [inf_of_le_right (Cut.image_mono_right hzy)] at h

lemma iso (ha : A.HIso P Q a) (hx : (A.obj P).Has X) : g P X = g Q (a.image X) := by
  have h : a.Iso (A.obj P) (A.obj Q) := ⟨ha.horizontal.hom,ha.rev_horizontal.hom⟩
  have hy := h.hom.rel.has_image X
  apply le_antisymm
  · have b := v.ker ha.horizontal hx hy le_rfl
    rwa [h.ker, inf_of_le_right hx.1, v.lo, sub_zero] at b
  · have b := v.ker ha.rev_horizontal hy hx (h.rev_image_image hx).le
    rwa [h.rev.ker, inf_of_le_right hy.1, v.lo, sub_zero] at b

/-- Budget two independent pieces. -/
lemma add_le (hx : (A.obj P).Has X) (hy : (A.obj P).Has Y) (hz : (A.obj P).Has Z)
    (hd : X ⊓ Y = (A.obj P).lo) (hxz : X ≤ Z) (hyz : Y ≤ Z) :
    g P X + g P Y ≤ g P Z := by
  refine (v.supermod hx hy).trans ?_
  rw [hd, v.lo, add_zero]
  exact v.mono (hx.sup hy) hz (sup_le hxz hyz)

end Variation

variable {p l : ℝ} {Gfn : Chart G ι → Cut S → ℝ} {P Q : Chart G ι} {a X : Cut S}

section
omit [Group G] [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G]

lemma Variation.viable (v : A.Variation p Gfn) (P) :
    A.Viable Gfn P p := ⟨v.lo P, v.lip, v.supermod⟩

lemma High.image (hx : A.High Gfn l P X) (v : A.Variation p Gfn)
    (ha : A.Horizontal P Q a) :
    A.High Gfn l Q (a.image X) := by
  have hy := ha.hom.rel.has_image X
  refine ⟨hy, ?_⟩
  intro Z hz hzy
  rw [← Cut.gap_of_ge hzy, ha.hom.gap_adj hx.has hz, Cut.gap_def]
  exact (hx.bound (hx.has.inf (ha.hom.rel.rev.has_image _)) inf_le_left).trans
    (v.move ha hx.has hy hz le_rfl hzy)

lemma High.smul (v : A.Variation p Gfn) (hx : A.High Gfn l P X) (g : Sym) :
    A.High Gfn l (g • P) (g • X) := by
  refine ⟨by rw [v.smul_obj]; exact hx.has.smul g, ?_⟩
  intro Z
  obtain ⟨Z,rfl⟩ := (MulAction.surjective g Z)
  rw [v.smul_obj, Ivl.smul_has_smul, Cut.smul_le_smul]
  intro hz hzx
  rw [v.smul _ hx.has, v.smul _ hz]
  simpa using hx.bound hz hzx

end

lemma Variation.seed_invariant (v : A.Variation p Gfn) {e K}
    (hk : A.Invariant e K) (l : ℝ) :
    A.Invariant e (A.seedlings Gfn l K) := by
  have hi {P : Chart G ι} (hp : P.width = e) := (v.viable P).high_seed l (hk.has hp)
  let H := A.seedlings Gfn l K
  refine ⟨fun hp => (hi hp).has, ?_, ?_⟩
  · have h {P : Chart G ι} (hp : P.width = e) (g : Sym) : g • H P ≤ H (g • P) :=
      ((hi hp).smul v g).le_seed
        (by rw [← hk.smul hp, Cut.smul_le_smul]; exact seed_le)
    intro P hp g
    refine le_antisymm (h hp g) ((Cut.smul_le_smul g⁻¹).mp ?_)
    simpa using h ((P.width_smul g).trans hp) g⁻¹
  · intro P Q a hp hq ha
    have he := hk.image hp hq ha
    have iso : a.Iso (A.obj P) (A.obj Q) := ⟨ha.horizontal.hom,ha.rev_horizontal.hom⟩
    apply le_antisymm
    · exact ((hi hp).image v ha.horizontal).le_seed
        ((Cut.image_mono_right seed_le).trans he.le)
    · unfold seedlings
      rw [← iso.image_rev_image (hi hq).has]
      refine Cut.image_mono_right (((hi hq).image v ha.rev_horizontal).le_seed
        ((Cut.image_mono_right seed_le).trans ?_))
      rw [← he, iso.rev_image_image (hk.has hp)]

lemma Sample.probe {f} (h : A.Sample f P X Gfn) : A.Probe Gfn := ⟨_,_,_,h⟩

lemma Sample.read_self {f} (h : A.Sample f P X Gfn) {Y} (hy : (A.obj Q).Has Y)
    (hne : P.wire ≠ Q.wire) (apart : Apart P Y) :
    Gfn Q Y = A.csize f P Q X Y := by
  have hr := h.read 1 hy
  rw [one_smul,one_smul] at hr
  exact hr hne apart

/-- Basic test laws. -/
structure ProbeLaws (A : Slots G ι S) : Prop where
  sample (f) {P X} (hx : (A.obj P).Has X) (hs : Supports {P.wire} X) :
    ∃ g, A.Sample f P X g
  variation {f P X g} (h : A.Sample f P X g) :
    A.Variation ((A.obj P).size X) g
  csize_dual (f : Profile G) (P Q X Y) :
    A.csize f.dual P Q X Y = A.csize f Q P Y X

lemma ProbeLaws.var (h : A.ProbeLaws) (hg : A.Probe Gfn) :
    ∃ p, A.Variation p Gfn := by
  obtain ⟨_,_,_,hs⟩ := hg
  exact ⟨_,h.variation hs⟩

end Slots

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
