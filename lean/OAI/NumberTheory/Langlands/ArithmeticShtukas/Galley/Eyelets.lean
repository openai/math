module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Antenna
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Aye
import OAI.NumberTheory.Langlands.DG.PostH

/-!
# Detect start transport by the stroke
-/

@[expose] public noncomputable section
set_option backward.isDefEq.lazyProjDelta false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley

open Filter _root_.CategoryTheory
open LatticeModifications Supply PIT Emission Probe DG
open scoped Ac
open Brine SSP

private theorem shuttleAux {C D E : Type*} [Category* C] [Category* D] [Category* E]
    (G : C ⥤ E) (R : D ⥤ E)
    {X Y U V : C} {U' V' M N : D} {X' Y' : E}
    {f : X ⟶ Y} {i : X ⟶ U} {j : Y ⟶ V} {s : U ⟶ V}
    {f' : X' ⟶ Y'} {i' : X' ⟶ R.obj U'} {j' : Y' ⟶ R.obj V'} {s' : U' ⟶ V'}
    {u : G.obj U ⟶ R.obj M} {v : G.obj V ⟶ R.obj N}
    {e : M ⟶ N} {a : M ⟶ U'} {b : N ⟶ V'}
    (p : G.obj X ≅ X') (q : G.obj Y ≅ Y')
    (η : e ≫ b = a ≫ s')
    (step : G.map f ≫ q.hom = p.hom ≫ f')
    (send : f ≫ j = i ≫ s)
    (nat : G.map s ≫ v = u ≫ R.map e)
    (l : G.map i ≫ u ≫ R.map a = p.hom ≫ i')
    (r : G.map j ≫ v ≫ R.map b = q.hom ≫ j') :
    f' ≫ j' = i' ≫ R.map s' := by
  rw [← cancel_epi p.hom, ← Category.assoc, ← step, Category.assoc, ← r, ← Category.assoc,
    ← G.map_comp, send, G.map_comp, Category.assoc, ← Category.assoc _ v, nat, Category.assoc,
    ← R.map_comp, η, R.map_comp, ← Category.assoc u, ← Category.assoc, l, Category.assoc]

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I J : Type}
    {U : UFrame I} {V : UFrame J} [Serre.Available.{0}]
    {x : Brine K S U} {y : Brine K S V}

variable {g : Gate x.W y.W} {z : Bow x} {w : Bow y} {b : U.Branch V}
    {H : Flight z w b g}

variable {F : Face} {L : Layout S} {A : Dock z F L} {B : Dock w F L}
    {η : Enh A.D B.D}

variable {σ : Type} {d : σ → ℕ}
    {a : Aperture z F d} {a' : Aperture w F d}
    (r : Antenna H a a') (W : Wake H A B η) {m : S.Move}

namespace Antenna

variable [Fintype σ] [Db.Law]

theorem glider_nat
    (j : (g.pour.post (shape ℚ d)).comp (a.lamp A m) ⟶ (a'.lamp B m).comp η)
    {X Y : A.D.Obj} (e : X ⟶ Y) (t) :
    g.pour.h.map ((a.snapshot A m t).map e) ≫ glider m j t Y =
      glider m j t X ≫ (a'.snapshot B m t).map (η.h.map e) := by
  have h := congrArg (atV · (corner d t.level)) (atV_nat j e)
  rw [atV_comp, atV_comp, DGCat.Obj.comp_h_map, DGCat.Obj.comp_h_map, atV_post_enh] at h
  exact h

variable {X Y : x.Spool} {X' Y' : y.Spool}
    {p : Palm H.helm X.1 X'.1} {q : Palm H.helm Y.1 Y'.1}
    {c : Cover g X X'} {c' : Cover g Y Y'}
variable {u v : z.Y F L}
    {f : z.Arrow F L ⟨u, X⟩ ⟨v, Y⟩}
    {f' : w.Arrow F L ⟨W.echo u, X'⟩ ⟨W.echo v, Y'⟩}
variable (tune : r.Ready W m) (i : a.Inked A m) (i' : a'.Inked B m)

include tune i

/-- Across the antenna, an arrow has exactly its strokes carried over. -/
theorem shuttle (c : Cover g X X') (c' : Cover g Y Y')
    {t} (h : a.Sees u t) (l : a.Sees v t)
    {e e'} (he : r.Certified W u t e) (he' : r.Certified W v t e')
    {k : B.cell (W.echo u) X' ⟶ B.cell (W.echo v) Y'}
    (p : η.h.map (A.send f) ≫ W.start v c' = W.start u c ≫ k) :
    dye ((c.zip e).pass (c'.zip e') (a.stroke m f t)) ≫ a'.ink B m (W.echo v) Y' t =
      a'.ink B m (W.echo u) X' t ≫ (a'.snapshot B m t).map k := by
  exact shuttleAux g.pour.h (a'.snapshot B m t)
    (c.zip e).step (c'.zip e').step
    p ((c.zip e).step_pass _ (a.stroke m f t)) (i.send f t h l)
    (glider_nat tune.fits.iso.hom (A.send f) t)
    (tune.ink _ c h he) (tune.ink _ c' l he')

variable [CertLaw] [WakeLaw] [InkLaw] [PrismLaw] [PricingAPI] [S.Pulls] [U.CI] [V.CI]
include i'

theorem detects (c : Cover g X X') (c' : Cover g Y Y')
    (k : B.cell (W.echo u) X' ⟶ B.cell (W.echo v) Y')
    (pass : ∀ t, a.Sees u t → a.Sees v t → ∀ {e e'},
      r.Certified W u t e → r.Certified W v t e' →
      dye ((c.zip e).pass (c'.zip e') (a.stroke m f t)) ≫ a'.ink B m (W.echo v) Y' t =
        a'.ink B m (W.echo u) X' t ≫ (a'.snapshot B m t).map k) :
    η.h.map (A.send f) ≫ W.start v c' = W.start u c ≫ k := by
  have := W.iso u c
  obtain ⟨j, p⟩ : ∃ j, η.h.map (A.send f) ≫ W.start v c' = W.start u c ≫ j :=
    ⟨inv _ ≫ _, (IsIso.hom_inv_id_assoc ..).symm⟩
  suffices j = k from this ▸ p
  refine i'.detects fun t h l => ?_
  have h := (r.sees W u t).mpr h
  have l := (r.sees W v t).mpr l
  obtain ⟨_, he⟩ := r.exists_cert W i.opens i'.opens h
  obtain ⟨_, he'⟩ := r.exists_cert W i.opens i'.opens l
  exact (r.shuttle W tune i c c' h l he he' p).symm.trans (pass t h l he he')

theorem send (c : Cover g X X') (c' : Cover g Y Y')
    (pass : ∀ t, a.Sees u t → a.Sees v t → ∀ {e e'},
      r.Certified W u t e → r.Certified W v t e' →
      (c.zip e).pass (c'.zip e') (a.stroke m f t) = a'.stroke m f' t) :
    η.h.map (A.send f) ≫ W.start v c' = W.start u c ≫ B.send f' := by
  apply r.detects W tune i i'
  intro t h l _ _ he he'
  rw [pass t h l he he']
  exact i'.send f' t ((r.sees W u t).mp h) ((r.sees W v t).mp l)

end Antenna

variable {u v : z.Y F L} {u' v' : w.Y F L}
variable {X Y : x.Spool} {X' Y' : y.Spool}
    {p : Palm H.helm X.1 X'.1} {q : Palm H.helm Y.1 Y'.1}
    {c : Cover g X X'} {c' : Cover g Y Y'}

/-- Reworded start. -/
abbrev Wake.span (h : W.echo u = u') (c : Cover g X X') :
    η.ob (A.cell u X) ⟶ B.cell u' X' :=
  Eq.mp (congrArg (fun t => η.ob (A.cell u X) ⟶ B.cell t X') h) (W.start u c)

namespace Antenna

/-- Reworded outlet certificate. -/
def Answers (h : W.echo u = u') (t) :
    Cover g (a.page u t) (a'.page u' t) → Prop :=
  h ▸ r.Certified W u t

variable {f : z.Arrow F L ⟨u, X⟩ ⟨v, Y⟩}
    {f' : w.Arrow F L ⟨u', X'⟩ ⟨v', Y'⟩}

variable [Fintype σ] [Db.Law]
variable [CertLaw] [WakeLaw] [InkLaw] [PrismLaw] [PricingAPI] [S.Pulls] [U.CI] [V.CI]

theorem send_span (tune : r.Ready W m) (i : a.Inked A m) (i' : a'.Inked B m)
    (h : W.echo u = u') (l : W.echo v = v')
    (c : Cover g X X') (c' : Cover g Y Y')
    (pass : ∀ t, a.Sees u t → a.Sees v t → ∀ {e e'},
      r.Answers W h t e → r.Answers W l t e' →
      (c.zip e).pass (c'.zip e') (a.stroke m f t) = a'.stroke m f' t) :
    η.h.map (A.send f) ≫ W.span l c' = W.span h c ≫ B.send f' := by
  subst u' v'
  exact r.send W tune i i' c c' pass

end Antenna
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley
