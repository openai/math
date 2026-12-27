module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Fixed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Sections

/-!
# Pairs of star loci across which one can extend
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars

open CategoryTheory Limits

universe v v' u u'
variable {ι G : Type} [Group G]
variable {p q : Aster ι G → Prop} {b b' : Base ι G} {C : Type u} [Category.{v} C]

omit [Group G] in
section

/-- A locus closed under shrinking on existing leaves. -/
structure Habitat (b : Base ι G) (p : Aster ι G → Prop) : Prop where
  valid : p ≤ b.Valid
  down {A : Aster ι G} (h : p A) {i} (hi : A.Leaf i) {u : G → Window}
    (k : b.palette.good u) (le : u ≤ A.wind i) : p (A.setWind i u)

/-- An enlargement of habitat for which stars short enough
already lie in the small habitat. -/
structure Span (b : Base ι G) (p q : Aster ι G → Prop) (ℓ : ℝ) : Prop where
  pos : 0 < ℓ
  small : Habitat b p
  large : Habitat b q
  incl : p ≤ q
  cover {A} (h : q A) (k : b.Short ℓ A) : p A

variable {ℓ : ℝ}

lemma Domain.habitat (h : Domain b p) : Habitat b p := by
  refine ⟨h.valid,?_⟩
  obtain ⟨_,s⟩ := h
  rcases s.cases with rfl | ⟨_,_,rfl⟩
  · exact fun h _ _ _ k _ => h.setWind _ k
  · exact fun h _ hi _ k le => h.setWind _ k ((h.2 _ hi).of_le le)

lemma Stage.span' (h : Stage b ℓ p) (k : Domain b q) (le : p ≤ q) :
    Span b p q ℓ :=
  ⟨h.pos,h.domain.habitat,k.habitat,le,fun _ => h.short_le _⟩

lemma Stage.span (h : Stage b ℓ p) : Span b p b.Valid ℓ :=
  h.span' (.long b) h.valid

lemma Habitat.fixed (h : Habitat b p) (i) : Habitat b (Fixed p i) :=
  ⟨(fixed_le p i).trans h.valid,
    fun a _ hi _ k le => ⟨h.down a.1 hi k le,a.2⟩⟩

lemma Span.fixed (h : Span b p q ℓ) (i) : Span b (Fixed p i) (Fixed q i) ℓ :=
  ⟨h.pos,h.small.fixed i,h.large.fixed i,Fixed.mono h.incl i,fun a k => ⟨h.cover a.1 k, a.2⟩⟩

lemma BinaryCut.Within.mono {c : BinaryCut ι G} (h : c.Within p) (le : p ≤ q) :
    c.Within q :=
  ⟨le _ h.parent, le _ h.left, le _ h.right, le _ h.meet⟩

lemma BinaryCut.Within.palette {c : BinaryCut ι G} (h : c.Within b.Valid) :
    b.palette.good c.u ∧ b.palette.good c.v ∧ b.palette.good c.both := by
  refine ⟨?_,?_,?_⟩
  · simpa [BinaryCut.left] using h.left.2 c.i
  · simpa [BinaryCut.right] using h.right.2 c.i
  · simpa [BinaryCut.meet] using h.meet.2 c.i

lemma Habitat.cut (hp : Habitat b p) (c : BinaryCut ι G) (h : p c.parent)
    (gu : b.palette.good c.u) (gv : b.palette.good c.v) (gb : b.palette.good c.both) :
    c.Within p :=
  ⟨h, hp.down h c.leaf gu c.u_le, hp.down h c.leaf gv c.v_le,
    hp.down h c.leaf gb (c.both_u.trans c.u_le)⟩

lemma Habitat.cut_of_valid (hp : Habitat b p) {c : BinaryCut ι G} (hc : c.Within b.Valid)
    (h : p c.parent) : c.Within p :=
  hp.cut c h hc.palette.1 hc.palette.2.1 hc.palette.2.2

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars
