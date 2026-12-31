module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Complex
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.AffCoeff

/-!
# The envelope as an affine coefficient

Its extension will be used with Zariski hypercohomology.
-/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf

variable {R : Type} [CommRing R] (s : R) (d : ℕ)

/-- The infinitesimal presheaf complex. -/
@[instance_reducible]
def coeff : AffCoeff R where
  val x := box s d x
  r x f := step x (f.comp x) f (fun _ ↦ rfl) dvd_rfl le_rfl
  r_id x _ _ := by erw [step_id (s:=s) (d:=d) x]; rfl
  r_r x f g _ _ := by
    rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_f,step_comp]
    all_goals rfl

def prod : (coeff s d).Pair (coeff s d) (coeff s d) where
  app := mulbox s d
  natural _ _ := step_cup ..

variable {s d} {t u : R} {e j : ℕ}
  (hs : t ∣ s) (ht : u ∣ t) (hd : e ≤ d) (he : j ≤ e)

/-- Reduction of order and/or modulus. -/
def drop : (coeff s d).Hom (coeff t e) where
  app x := step x x (RingHom.id _) (fun _ ↦ rfl) hs hd
  natural x f i a := by
    change (step x (f.comp x) f (fun _ ↦ rfl) dvd_rfl le_rfl).f _ _ =
      (step (f.comp x) (f.comp x) ..).f _ ((step x (f.comp x) ..).f _ _)
    rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_f,step_comp,
      ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_f,step_comp]
    all_goals intros; rfl

open CategoryTheory
lemma drop_id (s : R) (d : ℕ) :
    (drop (dvd_refl s) (le_refl d)).extend = (coeff s d).extend.id := by
  ext U u i a
  apply (coeff s d).ext_pt (u ≫ sp (RingHom.id R))
  intro A _ x
  rw [AffCoeff.Along.at_app]
  let y := AffCoeff.ring (x ≫ u)
  change (step y y ..).f i _ = _
  rw [step_id]
  rfl

lemma drop_comp :
    (drop ht he).extend.comp (drop hs hd).extend =
    (drop (ht.trans hs) (he.trans hd)).extend := by
  ext X x i a
  apply (coeff u j).ext_pt (x ≫ sp (RingHom.id R))
  intro A _ y
  rw [Coeff.Hom.comp_app,Cx.Hom.comp_f,AddMonoidHom.comp_apply,
    AffCoeff.Along.at_app,AffCoeff.Along.at_app,AffCoeff.Along.at_app]
  let z := AffCoeff.ring (y ≫ x)
  change (step z z ..).f i ((step z z ..).f i _) = (step z z ..).f i _
  erw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_f,step_comp]
  all_goals rfl

lemma drop_comm :
    (prod s d).extend.Comm (prod t e).extend
      (drop hs hd).extend (drop hs hd).extend (drop hs hd).extend :=
  (prod s d).commute (prod t e) (drop hs hd) (drop hs hd) (drop hs hd) (fun _ ↦ step_cup ..)

variable (s d)

/-- The associated graded coefficient. -/
@[instance_reducible]
def gr : AffCoeff R where
  val x := grade s d x
  r x f := transport s d x (f.comp x) f (fun _ ↦ rfl)
  r_id x _ _ := by erw [transport_id s d x]; rfl
  r_r x f g _ _ := by
    rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_f,transport_comp]
    all_goals rfl

def injectGr : (gr s d).Hom (coeff s (d+1)) where
  app x := inc s d x
  natural _ _ _ _ := rfl

abbrev dropGr : (coeff s (d+1)).Hom (coeff s d) :=
  drop dvd_rfl (Nat.le_succ d)

/-- Residue coefficient. -/
@[instance_reducible]
def residue : AffCoeff R where
  val x := Cx.one (.of (ULift (Red s x)))
  r x f := Cx.oneMap (Ladder.lift
    (Red.push x (f.comp x) f (fun _ ↦ rfl) dvd_rfl).toAddMonoidHom)
  r_id x i a := by
    cases i
    · exact congrArg ULift.up (DFunLike.congr_fun (Red.push_id (s:=s) x) a.down)
    · rfl
  r_r x f g i a := by
    cases i
    · exact congrArg ULift.up (DFunLike.congr_fun (Red.push_comp
        x (f.comp x) _ f g (fun _ ↦ rfl) (fun _ ↦ rfl)
        (dvd_refl s) (dvd_refl s) (fun _ ↦ rfl)) a.down)
    · rfl

variable {A : Type} [CommRing A] (x : R →+* A)

/-- Projection to residue (all higher cochain degrees killed). -/
def πRed : (coeff s (d+1)).Hom (residue s) where
  app x :=
    { f
        | 0 => (Ladder.lift (Env.red s d x (V 0)).toAddMonoidHom)
        | _+1 => 0
      comm _ _ := rfl }
  natural x f i a := by
    cases i
    · exact congrArg ULift.up (DFunLike.congr_fun (Env.red_push
        x (f.comp x) f (fun _ ↦ rfl) (id (α:=V 0)) (dvd_refl s) (le_refl (d+1))).symm a.down)
    · rfl

def ground : R →+ (box s d x).X 0 :=
  (entry s d x 0).symm.toAddMonoidHom.comp (Env.c s d x (V 0)).toAddMonoidHom

lemma entry_ground (r) :
    entry s d x 0 (ground s d x r) = Env.c s d x (V 0) r := rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma ground_cycle (r) : (box s d x).d 0 (ground s d x r) = 0 := by
  apply (entry ..).injective
  simp [entry_d,Finset.sum_range_succ,sgn,entry_ground,Env.face_c]

lemma ground_step {s d} {B : Type} [CommRing B] (y : R →+* B) (f : A →+* B)
    (hf : ∀ r, f (x r) = y r) (hs : t ∣ s) (hd : e ≤ d) (r : R) :
    (step x y f hf hs hd).f 0 (ground s d x r) = ground t e y r :=
  (entry ..).injective (by rw [entry_step,entry_ground,entry_ground,Env.push_c])

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf

