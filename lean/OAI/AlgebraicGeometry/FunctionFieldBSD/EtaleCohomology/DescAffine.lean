module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.DescSplit

import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.Matrix

/-! # Horizontal sections by the affine matrix lemma -/

noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.LineDescent

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence LineBundle

variable {X Y Z W V : Scheme.{0}}

def rawTop (X : Scheme.{0}) : Γ(X, ⊤) →+* X.Raw :=
  RingHom.pi (fun x => X.germOs ⊤ x trivial)

lemma rawTop_inj : Function.Injective (rawTop X) :=
  fun _ _ h => X.germOs_ext fun x _ => congrFun h x

lemma rawOf_top (s : Γ(X, ⊤)) : X.rawOf ⊤ s = rawTop X s :=
  funext fun x => X.rawOf_apply s (show x ∈ (⊤ : X.Opens) from trivial)

lemma rawTop_app (f : X ⟶ Y) (s : Γ(Y, ⊤)) :
    rawTop X (f.appTop s) = f.rawMap (rawTop Y s) :=
  funext fun x => (f.mapOs_germOs ⊤ x trivial s).symm

lemma rawTop_exists {a : X.Raw} (h : (1 : X.Line).Reg a) : ∃ s, rawTop X s = a := by
  have hs : X.RegOn (⊤ : X.Opens) a := fun x _ => (h x).scheme
  obtain ⟨s,e⟩ := hs.exists_section
  exact ⟨s,funext fun x => e x trivial⟩

lemma unit_of_raw {s : Γ(X, ⊤)} (h : IsUnit (rawTop X s)) : IsUnit s :=
  RingedSpace.isUnit_of_isUnit_germ X.toRingedSpace ⊤ s (fun x _ => Pi.isUnit_iff.mp h x)

lemma ratio_raw {L : X.Line} {a t : X.Raw} (ha : L.Reg a) (ht : L.Reg t) (u : IsUnit t) :
    ∃ z : Γ(X, ⊤), t * rawTop X z = a := by
  obtain ⟨t,rfl⟩ := u
  obtain ⟨z,h⟩ := rawTop_exists (a := a * (↑(t⁻¹) : X.Raw)) (by simpa using ha.mul ht.inv)
  exact ⟨z,by rw [h,mul_left_comm]; simp⟩

lemma rank_one (p : Z ⟶ V) [IsAffine Z] [IsAffine V] [Flat p] [Surjective p]
    (G : Γ(pullback p p, ⊤)) (unit : IsUnit G)
    (cocycle : ∀ {W : Scheme.{0}} (a b c : W ⟶ Z)
      (h : a ≫ p = b ≫ p) (k : b ≫ p = c ≫ p),
      (pullback.lift a b h).appTop G * (pullback.lift b c k).appTop G =
        (pullback.lift a c (h.trans k)).appTop G)
    (v : V) :
    ∃ m : Γ(Z, ⊤), ∃ U : V.Opens, v ∈ U ∧ p ⁻¹ᵁ U = Z.basicOpen m ∧
      (pullback.fst p p).appTop m = G * (pullback.snd p p).appTop m := by
  obtain ⟨M,U,h,e,r⟩ := fpqc_matrix p (Matrix.scalar Unit G) (unit.map _) (by
    intros
    ext ⟨⟩ ⟨⟩
    simp [Matrix.mul_apply, cocycle]) v
  rw [Matrix.det_unique] at e
  refine ⟨M () (), U, h, e, ?_⟩
  simpa [Matrix.mul_apply] using congrArg (fun n => n () ()) r

variable {f : Y ⟶ X} (D : Datum f) (g : Z ⟶ Y) (p : Z ⟶ V)

public lemma affine [IsAffine Z] [IsAffine V] [Flat p] [Surjective p]
    (over : ∀ {W : Scheme.{0}} {a b : W ⟶ Z},
      a ≫ p = b ≫ p ↔ (a ≫ g) ≫ f = (b ≫ g) ≫ f)
    (e : Z.Rawˣ) (he : (g.lineMap D.L).Reg e.val) (v : V) :
    ∃ H : Horizontal D g, ∃ U : V.Opens, v ∈ U ∧ ∀ z, p z ∈ U → IsUnit (H.s z) := by
  have r {W : Scheme.{0}} (a : W ⟶ Z) :
      ((a ≫ g).lineMap D.L).Reg (a.rawMap e) := by rw [line_comp]; exact he.pull a
  let A := pullback.fst p p
  let B := pullback.snd p p
  have k : (A ≫ g) ≫ f = (B ≫ g) ≫ f := over.mp pullback.condition
  have reg : ((A ≫ g).lineMap D.L).Reg (d D k * B.rawMap e) := by
    simpa only [div_mul_cancel] using (d_reg D k).mul (r B)
  obtain ⟨G,hG⟩ := ratio_raw reg (r A) (e.isUnit.map _)
  have unit : IsUnit G := unit_of_raw (isUnit_of_mul_isUnit_right
    (show IsUnit (A.rawMap e * _) from by rw [hG]; exact (d_unit D k).mul (e.isUnit.map _)))
  have eq {W : Scheme.{0}} (a b : W ⟶ Z) (h : a ≫ p = b ≫ p) :
      a.rawMap e * rawTop W ((pullback.lift a b h).appTop G) = d D (over.mp h) * b.rawMap e := by
    let j := pullback.lift a b h
    have ja : j ≫ A = a := pullback.lift_fst ..
    have jb : j ≫ B = b := pullback.lift_snd ..
    have t := congrArg j.rawMap hG
    rw [map_mul, map_mul, ← raw_comp, ← raw_comp _ B, ja, jb,
      pull_d D j k (by rw [← Category.assoc, ja]) (by rw [← Category.assoc, jb]) (over.mp h)] at t
    rw [rawTop_app]; exact t
  obtain ⟨m,U,hv,hU,hm⟩ := rank_one p G unit (by
    intro W a b c h l
    have coc : d D (over.mp h) * d D (over.mp l) = d D (over.mp (h.trans l)) :=
      D.cocycle _ _ _ _ _
    apply rawTop_inj
    apply (e.isUnit.map a.rawMap).mul_left_cancel
    rw [map_mul, ← mul_assoc, eq, eq, mul_assoc, eq, ← mul_assoc, coc]) v
  have rs : (g.lineMap D.L).Reg (e.val * rawTop Z m) := by
    rw [mul_comm, ← rawOf_top]
    exact he.left_mul' (fun z => Z.regOn_rawOf ⊤ m z trivial)
  have app {W : Scheme.{0}} (j : W ⟶ pullback p p) (b : pullback p p ⟶ Z) :
      j.appTop (b.appTop m) = (j ≫ b).appTop m := rfl
  have hor {W : Scheme.{0}} (a b : W ⟶ Z) (h : (a ≫ g) ≫ f = (b ≫ g) ≫ f) :
      a.rawMap (e.val * rawTop Z m) = d D h * b.rawMap (e.val * rawTop Z m) := by
    have k := over.mpr h
    have km := congrArg (pullback.lift a b k).appTop hm
    rw [map_mul, app, app, pullback.lift_fst, pullback.lift_snd] at km
    rw [map_mul, map_mul, ← rawTop_app, ← rawTop_app, km, map_mul, ← mul_assoc,
      eq, mul_assoc]
  refine ⟨⟨_,rs,hor⟩,U,hv,?_⟩
  intro z hz
  apply (Pi.isUnit_iff.mp e.isUnit z).mul
  change z ∈ p ⁻¹ᵁ U at hz
  rw [hU, Scheme.mem_basicOpen_top] at hz
  exact hz

end OAI.AlgebraicGeometry.FunctionFieldBSD.LineDescent
