module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.CurveRules
import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Membership

/-!
# Faithfulness of substitutions

For §24 strict equivariance: a pair of substitutions agreeing as
geometric maps already agree as substitutions. Thus an action on
the geometric object by specified substitutions implies an action
in the sense used for the descent theorem; similarly, equivariance
of a substitution of such objects may be checked geometrically.

Here geometric equality means equality of substituted points before
substitution varying over presented points, tested locally by the
presentation relation on the desired output (i.e. precisely equality
in the associated sheaf).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Frame
open CategoryTheory Context

variable {k : Type} [CommRing k] {G : Ground}
  (F : Frame k G.Z) {c d : Context G.Z}

/-- Agreement on the geometric object. -/
def Same (f g : c ⟶ d) : Prop :=
  ∀ (X : F.site.Test) (a : F.idx X ⟶ c),
    Locally X (fun Y p =>
      F.Agree true Y (F.subst p ≫ a ≫ f) (F.subst p ≫ a ≫ g))

variable {F} [IsSite F.site]

private theorem Same.restrict {f g : c ⟶ d} (h : F.Same f g)
    (D : (F.stage true d).Eqn) :
    D.restrict (F.sub true f) = D.restrict (F.sub true g) := by
  apply Display.Eqn.ext
  intro A
  let X := F.under A
  let a := F.label A
  let B := (F.sub true f).obj A
  let C := (F.sub true g).obj A
  suffices s : Locally X (fun _ p =>
      (D.on B).map (coeff (baseMap p)) = (D.on C).map (coeff (baseMap p))) from
    le_antisymm (Locally.ideal_le (X := X) (s.mono fun _ _ e => e.le))
      (Locally.ideal_le (X := X) (s.mono fun _ _ e => e.ge))
  refine (h X a).mono fun Y p e => ?_
  let U := F.point true Y (F.subst p ≫ a ≫ f)
  let u : U ⟶ B := F.stageArr p (F.agree_refl true _)
  let v : U ⟶ C := F.stageArr p e
  exact (D.map u).trans (D.map v).symm

local notation "C₂" => free G.Z 2

omit [IsSite F.site] in
private theorem Same.test {f g : c ⟶ d} (h : F.Same f g) (i : Fin d.n)
    (s : Fin c.n → G.Z) :
    F.Same (pairShift ((f.label i).z * s (f.label i).leg) 1)
      (pairShift ((g.label i).z * s (g.label i).leg) 1) := by
  let t : C₂ ⟶ c := ⟨fun j => ⟨0,s j⟩, fun _ _ _ => (C₂).part.refl' _⟩
  intro X a
  refine (h X (a ≫ t)).mono fun Y p hp j => ?_
  fin_cases j
  · rw [Category.assoc,Category.assoc] at hp
    exact hp i
  · exact (F.rel_equiv Y).refl _

variable [ContinuousConstSMul G.Z G.Pt]
  {M : Marks G.Pt (F.stage true (free G.Z 1))}
  {N : Marks G.Z (F.stage true (free G.Z 2))}
  (r : F.PatternLaws true M N)
include r

private theorem Same.read {x y : G.Z}
    (h : F.Same (pairShift x 1) (pairShift y 1)) : x = y := by
  let b := Pattern.single x 0
  have e := h.restrict (N.ord b)
  rw [r.shift,r.shift] at e
  have : 1 ∈ (b.shift y 1).carrier := by
    rw [← r.binary_inj e]; simp [b]
  symm
  simpa [b] using this

/-- For geometric equality of substitutions. -/
theorem PatternLaws.same_iff (f g : c ⟶ d) : F.Same f g ↔ f = g := by
  constructor
  · intro h
    refine hom_ext fun i => ?_
    have eq s := (h.test i s).read r
    have ez : (f.label i).z = (g.label i).z := by simpa using eq (fun _ => 1)
    refine Label.ext ?_ ez
    by_contra ne
    obtain ⟨z,hz⟩ := exists_ne (1 : G.Z)
    apply hz
    simpa [Ne.symm ne,ez] using eq (fun j => if j = (f.label i).leg then z else 1)
  · rintro rfl X a; exact Locally.all fun _ _ => F.agree_refl true _

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Frame

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Game.CurveRules

open CategoryTheory

theorem same_iff {k : Type} [Field k] {G : Ground} {g : Game G k}
    {A : Arena G} {s : Scores A g.R} [ContinuousConstSMul G.Z G.Pt]
    (r : g.CurveRules s)
    {c d} (x y : c ⟶ d) :
    (g.curve true).Same x y ↔ x = y :=
  (r.laws true true).same_iff x y

end OAI.NumberTheory.Langlands.FundamentalCurve.Game.CurveRules
