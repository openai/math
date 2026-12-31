module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period.Spark

/-! Kummer calculation with a square-zero extension, formal diagram chase. -/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period

open CategoryTheory Coeff

variable {X : Spc} {A B : Coeff X} {n : ℕ}

/-- Boundary map for units in a square-zero extension of cosimplicial rings. -/
structure Lantern (A : Coeff X) where
  J : Coeff X
  Box : Coeff X
  Red : Coeff X
  j : J.Hom A
  incl : J.Hom Box
  proj : Box.Hom Red
  seed : (Gm X).one.Hom Red
  zero : proj.comp incl = 0
  ok ⦃U⦄ (u : U ⟶ X) : properSite.Chart u →
    LocalSES zariski (incl.pull u) (proj.pull u)

namespace Lantern

variable (a : Lantern A)

lemma ses : LocalSES zariski a.incl a.proj :=
  a.ok (𝟙 X) (properSite.id X)

def ember (x : (Gm X).H zariski 1) : a.J.HH zariski 2 :=
  a.ses.R.δ 1 (a.seed.HH zariski 1 x)

def flame (x : (Gm X).H zariski 1) : A.HH zariski 2 :=
  a.j.HH zariski 2 (a.ember x)

lemma flame_change (b : Lantern B) (f : A.Hom B)
    (u : a.J.Hom b.J) (v : a.Box.Hom b.Box) (w : a.Red.Hom b.Red)
    (h : b.incl.comp u = v.comp a.incl)
    (g : b.proj.comp v = w.comp a.proj)
    (l : f.comp a.j = b.j.comp u)
    (k : w.comp a.seed = b.seed)
    (x) :
    f.HH zariski 2 (a.flame x) = b.flame x := by
  unfold flame ember
  rw [← k, Hom.comp_HH, AddMonoidHom.comp_apply, a.ses.HH_naturality b.ses u v w h g]
  rw [← AddMonoidHom.comp_apply, ← Hom.comp_HH, l, Hom.comp_HH]
  rfl

def fiber : a.J.Hom a.proj.fiber := Path.via _ a.zero

lemma fiber_local ⦃U⦄ (u : U ⟶ X) (hu : properSite.Chart u) :
    (a.fiber.pull u).Local zariski :=
  Path.via_local (show (a.proj.pull u).comp (a.incl.pull u) = 0 from
    congrArg (Hom.pull · u) a.zero) (a.ok u hu)

lemma fiber_ember (z) :
    a.fiber.HH zariski 2 (a.ember z) =
      Path.step a.proj zariski 1 (a.seed.HH zariski 1 z) :=
  Path.via_step a.zero a.ses ..

open Spark

/-- If the Nth power lifts to units, evaluate by raising a root of unity. -/
lemma flame_matches {s : Spark X n} {x z} (h : s.Lit x z)
    (pow : (Gm X).one.Hom a.Box) (e : a.proj.comp pow = a.seed.comp (km X n))
    (f : (cache X (.residue n)).Hom A)
    (w : a.J.Ob.X 0) (hw : a.J.Ob.d 0 w = 0) (k : n • w = 0)
    (hi : a.incl.atX.f 0 w = pow.atX.f 0 s.root)
    (hj : a.j.atX.f 0 w = item f 1) :
    Matches f x (a.flame z) := by
  let c := cyclic w k
  have hc : c 1 = w := cyclic_one w k
  have t : ∀ i, a.J.Ob.d 0 (c i) = 0 :=
    residue_ext (f := (a.J.Ob.d 0).comp c) (g := 0) (by
      rw [AddMonoidHom.comp_apply,hc,hw]; rfl)
  have hf : f = a.j.comp (pack c t) :=
    cache_ext (residue_ext (by rw [item_comp, item_pack, hc, hj]))
  rw [hf]
  suffices Matches (pack c t) x (a.ember z) from this.post a.j
  apply (matches_post _ a.fiber_local).mp
  let L := (km X n).mapFiber _ pow _ e
  have he : a.fiber.comp (pack c t) = L.comp s.kink := by
    apply cache_ext; apply residue_ext
    rw [item_comp, item_pack, hc]
    refine Prod.ext ?_ rfl
    change a.incl.atX.f 0 w = pow.atX.f 0 (item s.angle.one 1)
    rw [angle_one, hi]
  rw [he, fiber_ember, ← Path.map _ zariski _ _ _ e]
  exact Matches.post h L

end Lantern
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period
