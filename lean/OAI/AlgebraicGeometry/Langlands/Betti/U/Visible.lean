module

public import OAI.AlgebraicGeometry.Langlands.Betti.U.Haze
public import OAI.AlgebraicGeometry.Langlands.Betti.U.Prism

/-! Analytification on affines. -/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti.U

open EtaleTheory CategoryTheory NumberTheory.Langlands.AG Space

variable {S : Type} [CommRing S]

abbrev point (x : ℂ →+* S) := An (Over.mk (sp x))

def prism (x : ℂ →+* S) : Prism (point x) x where
  val y := (show aff S ⟶ complexTest from y.val).hom.toRingHom
  const y r := congrArg (fun g : complexTest ⟶ complexTest => g r) y.over
  holo s := An.holo_coord (u:=sp x) s

lemma pull_beam {X : Over (spec ℂ)} {x : ℂ →+* S}
    (f : Over.mk (sp x) ⟶ X) (a : Gm.Func X.left) :
    Form.pull (An.holo f) (An.beam X a) = (prism x).scalar (Gm.Func.test f.left a) := by
  refine (Form.pull_c ..).trans (Form.c_congr _ ((prism x).holo _).psmooth ?_)
  funext y
  refine Eq.symm ((Gm.Func.eval_map y.val (f.left.app (𝟙 _)) a).trans ?_)
  erw [← Hom.naturality]
  rfl

def focus (p : ℕ) (x : ℂ →+* S) (i) (a : DR.piece (DR.tail p) x i) :
    (Form.filCx (point x) p).cx.X i :=
  Form.ofForm ((prism x).through (DR.val a))
    ((prism x).level (DR.graded _)).1 (by
      by_cases h : a = 0
      · simp [h]
      exact Form.fil_anti (DR.active h).1 ((prism x).level (DR.graded _)).2)

def visible (p : ℕ) : (DR.omega (DR.tail p) ℂ).Hom (slice (haze p)) where
  app x := {
    f i := AddMonoidHom.mk' (focus p x i) (fun a b => Form.val_injective (by
      rw [map_add]
      change (prism x).through (DR.val (a+b)) = _
      rw [map_add,map_add]
      rfl))
    comm _ a := Form.val_injective (by
      change Form.d ((prism x).through _) = (prism x).through (DR.val ((DR.complex _ _).d _ a))
      rw [DR.val_d (f:=x) a trivial,(prism x).through_d])
  }
  natural x f _ a := Form.val_injective (by
    change Form.pull (ray (sp x) (sp f)) ((prism x).through _) =
      (prism (f.comp x)).through (DR.val (((DR.omega (DR.tail p) ℂ).r x f).f _ a))
    rw [DR.val_r]
    exact (prism x).through_nat _ _ _ _ (fun _ _ => rfl) _)

lemma val_visible (p) (x : ℂ →+* S) (i a) :
    Form.val (((visible p).app x).f i a) = (prism x).through (DR.val a) :=
  rfl

variable {X : Spc} (u : X ⟶ spec ℂ)

abbrev foot (x : spec S ⟶ X) : Over.mk (sp (AffCoeff.ring (x ≫ u))) ⟶ Over.mk u :=
  Over.homMk x (AffCoeff.sp_ring _).symm

lemma same (p i : ℕ)
    (a : ((DR.forms (DR.tail p) ℂ).val u).X i) (b : ((haze p).val u).X i)
    (h : ∀ {S : Type} [CommRing S] (x : spec S ⟶ X),
      (prism (AffCoeff.ring (x ≫ u))).through (DR.read u x a) =
        Form.pull (An.holo (foot u x)) (Form.val b)) :
    ((send (visible p)).app u).f i a = ((pack (haze p)).app u).f i b := by
  apply (slice (haze p)).ext_pt
  intro S _ x
  rw [pt_send,pt_pack,packAt,res]
  exact Form.val_injective (h x)

lemma same_const (z : ℂ) :
    ((send (visible 0)).app u).f 0 (DR.constant z u) =
      ((pack (haze 0)).app u).f 0 (Form.constMap _ z) := by
  apply same
  intro S _ x
  rw [DR.read_constant,Prism.through_C,Prism.cst,Form.val_constMap,map_smul,map_one]

end OAI.AlgebraicGeometry.Langlands.Betti.U
