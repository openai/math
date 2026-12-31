module

public import OAI.NumberTheory.Langlands.FundamentalCurve.HeightFacts.Signal
public import OAI.NumberTheory.Langlands.ED.Dome.Scale

/-!
# Restricting to vector bundles at level one

If two assignments on vector bundles agree after this restriction, then
for any finite list of arrows we can find one integer scaling after
which their diagrams on the list agree, up to conjugation by isomorphisms.
-/

namespace OAI.NumberTheory.Langlands.ED.Dome

noncomputable section

open scoped Ac
open AG _root_.CategoryTheory Section Section.Geo

variable [Curve] [IsScheme (TE Unit)] {C : Ac}

/-- Pull a vector bundle from the elliptic curve at level one
(`EP Unit` is the single-coordinate power). -/
@[expose] public def one (X : Bund (EP Unit)) : Geo.Cat (TE Unit) :=
  (QC.pull (TE.level 1)).obj X.obj

@[expose] public def oneMap {X Y : Bund (EP Unit)} (g : X.obj ⟶ Y.obj) :
    Mor (one X) (one Y) :=
  (QC.pull (TE.level 1)).map g

public lemma vb_one (X : Bund (EP Unit)) : vb (one X) := X.property.pull _

/-- Isomorphic restrictions to vector bundles at level one. -/
@[expose] public def First (F G : Assignment Unit C) : Prop :=
  ∃ e : ∀ X, IsoA (F (one X)) (G (one X)),
    ∀ X Y (g : X.obj ⟶ Y.obj),
      F.map (oneMap g) ≫ₐ (e Y).hom = (e X).hom ≫ₐ G.map (oneMap g)

variable [OriginData] [LineData] [Division] [Realize] {W V : Width Unit}
variable {X Y : Bund (EP Unit)}

private def whisker (F : Assignment Unit C) (u : IsoA (line W) (one X)) :
    IsoA (lines F W) (F (one X)) :=
  F.iso (vb_line W) (vb_one X) u

private lemma whisker_square (F : Assignment Unit C)
    {u : IsoA (line W) (one X)} {v : IsoA (line V) (one Y)}
    {f : Division.Arrow W V} {g : X.obj ⟶ Y.obj}
    (h : line.map f ≫ₐ v.hom = u.hom ≫ₐ oneMap g) :
    (lines F).map f ≫ₐ (whisker F v).hom = (whisker F u).hom ≫ₐ F.map (oneMap g) := by
  change F.map _ ≫ₐ F.map v.hom = F.map u.hom ≫ₐ _
  rw [← F.seq (vb_line _) (vb_line _) (vb_one _), h,
    F.seq (vb_line _) (vb_one _) (vb_one _)]

variable [CurveLaw] [AffineLimitLaw] {F G : Assignment Unit C}

/-- After a suitable scaling the assignments agree up to isomorphism
on the observed arrows. -/
public theorem agrees {ι : Type} [Finite ι] (f : ι → Division.Arrow W V)
    (p : First F G) :
    ∃ n : ℕ, n ≠ 0 ∧
      let A := (lines F).subst (times n)
      let B := (lines G).subst (times n)
      ∃ (u : IsoA (A W) (B W)) (v : IsoA (A V) (B V)),
        ∀ i, A.map (f i) ≫ₐ v.hom = u.hom ≫ₐ B.map (f i) := by
  obtain ⟨e, he⟩ := p
  obtain ⟨n, hn, X, Y, s, t, k⟩ := scale f
  let u : IsoA (line (W.pull (times n))) (one X) := iso s
  let v : IsoA (line (V.pull (times n))) (one Y) := iso t
  refine ⟨n, hn, (whisker F u).trans ((e X).trans (whisker G u).symm),
    (whisker F v).trans ((e Y).trans (whisker G v).symm), fun i => ?_⟩
  let a := Division.pull (times n) (f i)
  obtain ⟨g, hg⟩ := k i
  have h : line.map a ≫ₐ v.hom = u.hom ≫ₐ oneMap g := hg
  change (lines F).map a ≫ₐ ((whisker F v).hom ≫ₐ (e Y).hom ≫ₐ (whisker G v).inv) =
    ((whisker F u).hom ≫ₐ (e X).hom ≫ₐ (whisker G u).inv) ≫ₐ (lines G).map a
  apply (whisker G v).hom_isIso.cancel_right.mp
  simp only [Mor.seq_assoc, IsoA.inv_hom, Mor.seq_aid,
    whisker_square G h, IsoA.inv_hom_seq]
  rw [← Mor.seq_assoc, whisker_square F h, Mor.seq_assoc, he]

end
end OAI.NumberTheory.Langlands.ED.Dome
