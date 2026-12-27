module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.QPReader
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Motion

/-!
# Readers in families
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open CategoryTheory

namespace Bar.Reader
open Function

variable {C : Type} [TopologicalSpace C]

section
variable {I J I' J' : TopFam C}
variable {F : Reader I J} {G : Reader I' J'} (L : F.Link G)
variable {a b : C} (d : ℕ) (M : Type) [AddCommGroup M]

namespace Link

@[instance_reducible] def fiber (a : C) : (F.fiber a).Link (G.fiber a) :=
  L.map _ (TopFam.preserves_eval a)

lemma fiber_w (a : C) : (L.fiber a).w d = (L.w d).fiber a :=
  (L.map_w d _ (TopFam.preserves_eval a)).symm

lemma motionQ (t : (F.W d).ThreadedT) (u : (G.W d).ThreadedT)
    (q : PathQ a b) (v : ((G.fiber a).W d).B M) :
    t.motionQ M q (((L.fiber a).w d).B M v) =
      ((L.fiber b).w d).B M (u.motionQ M q v) := by
  rw [fiber_w, fiber_w]
  exact t.motionQ_natural u M (L.w d) q v

lemma bijective_fiber (hb : IsIso L.b) (hx : IsIso L.x) (a : C) :
    Bijective (((L.fiber a).w d).B M) :=
  (((L.fiber a).wIso d
    (inferInstanceAs (IsIso ((TopFam.evalFunctor a).map L.b)))
    (inferInstanceAs (IsIso ((TopFam.evalFunctor a).map L.x)))).ev_bijective _)

end Link
end

open Common QP
open scoped Common.Analytic


variable {R : Type} [CommRing R]
variable {Y : QP R}

@[instance_reducible] def fam (S : Reader (trivial R) Y) (σ : Param R C) :
    Reader ((family σ).obj (trivial R)) ((family σ).obj Y) :=
  S.map _ (preserves_family σ)

lemma thread (S : Reader (trivial R) Y) {σ : Param R C} (t : Y.Threaded σ) (d : ℕ) :
    (S.W d).Threaded σ :=
  (S.fam σ).w_threaded (fibered_trivial σ).threaded t d

lemma fiber_fam (S : Reader (trivial R) Y) (σ : Param R C) (c : C) :
    (S.fam σ).fiber c = S.pt (σ c) := rfl

def starFamily (σ : Param R C) : star C ≅ (family σ).obj (trivial R) where
  hom := ⟨fun _ _ => (), (Sch.trivialTotal σ).symm.continuous.comp (star C).continuous_proj⟩
  inv := TopFam.toConst (TopCat.const (Y := Dot) ())
  hom_inv_id := rfl
  inv_hom_id := rfl


lemma Link.motion_alg {I J : TopFam C} {F : Reader I J}
    {σ : Param R C} {G : Reader (trivial R) Y} (L : F.Link (G.fam σ))
    (d : ℕ) (M : Type) [AddCommGroup M]
    (t : (F.W d).ThreadedT) (u : (G.W d).Threaded σ)
    {a b : C} (q : PathQ a b) (v : ((G.W d).pt (σ a)).B M) :
    t.motionQ M q (((L.fiber a).w d).B M v) =
      ((L.fiber b).w d).B M (u.motionQ M q v) :=
  (L.motionQ d M t u q v).trans
    (congrArg (fun g => ((L.fiber b).w d).B M (g v)) (u.motionQ_family M q).symm)

end Bar.Reader
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
