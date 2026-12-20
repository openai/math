module

public import OAI.NumberTheory.BSD.RADCOM.EC.AG.AffineOps
public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Frame
import Mathlib.RingTheory.Localization.Integer

/-! # Localization of bundle maps

Families of line sections closed under multiplication serve as
denominators. Vanishing on the open where all are units implies annihilation
by a single denominator, using tests. To extend a map from the open:
on a product of local rings we clear denominators by the affine
calculation, since all bundles trivialize. For bounded spaces, descend
from such a product by annihilating the discrepancy on the double overlap.
 -/

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.AG

open CategoryTheory

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
variable {X Y Z : Space A}

open Space

variable {D : Type} [CommMonoid D]

/-- A small multiplicative family of line sections. -/
structure Denoms (X : Space A) (D : Type) [CommMonoid D] where
  L : D → Line X
  s : D →* X.Fn
  mul (d e : D) : L (d*e) = L d + L e
  mem (d : D) : s d ∈ (L d).sects

variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

namespace Denoms

variable (w : Denoms X D)

/-- Open defined by the denominators. Use arbitrary `U` in theorems
to allow rewrite-free specialization. -/
def Defines (U : X.Sub) : Prop :=
  ∀ ⦃S⦄ (x : X S), U x ↔ ∀ d, IsUnit (w.s d x)

def pull (u : Y ⟶ X) : Denoms Y D where
  L d := (w.L d).pull u
  s := u.comap.toMonoidHom.comp w.s
  mul _ _ := by rw [w.mul, Line.pull_add]
  mem d := Line.comap_mem _ u (w.mem d)

lemma Defines.pull {w : Denoms X D} {U : X.Sub} (h : w.Defines U) (u : Y ⟶ X) :
    (w.pull u).Defines (U.pull u) :=
  fun _ y => h (u y)

lemma annihilate {V : Bundle X m} {W : Bundle X n} {f : Matrix n m X.Fn}
    (hf : f ∈ V.hom W)
    (z : ∀ {S} (x : X S), (∀ d, IsUnit (w.s d x)) → f.map (Fn.eval x) = 0) :
    ∃ d, w.s d • f = 0 := by
  have step {S} (t : X.Test S) (h : ∀ d, IsUnit (t.src (w.s d))) : f.map t.src = 0 := by
    have k : f.map t.tgt = 0 := z _ fun d => by
      change IsUnit (t.tgt (w.s d))
      rw [w.mem d t]
      exact (Units.isUnit _).mul (h d)
    apply Mat.cancel_left (W.unit t)
    rw [← hf t, k, Matrix.zero_mul, Matrix.mul_zero]
  choose d hd using fun ij : n × m =>
    Fn.exists_mul_eq_zero w.s (f ij.1 ij.2) (fun t h =>
      Matrix.ext_iff.mpr (step t h) ij.1 ij.2)
  refine ⟨∏ ij, d ij, Matrix.ext fun i j => ?_⟩
  obtain ⟨a,e⟩ := Finset.dvd_prod_of_mem d (Finset.mem_univ (i,j))
  change w.s _ * f i j = 0
  rw [e, mul_comm _ a, map_mul, mul_assoc, hd (i,j), mul_zero]

open Bundle

omit [DecidableEq m] [DecidableEq n] in
private lemma clear_reg_matrix (a : X.IsAffine) (r : D →* X.Reg) {U : X.Sub}
    (h : U = invert (MonoidHom.mrange r)) (f : Matrix n m U.space.Fn)
    (hf : ∀ i j, f i j ∈ U.space.Reg) :
    ∃ d, ∃ g : Matrix n m X.Fn, (∀ i j, g i j ∈ X.Reg) ∧
      g.map U.ι.comap = U.ι.comap (r d).val • f := by
  let := U.ι.reg.toRingHom.toAlgebra
  have : IsLocalization (MonoidHom.mrange r) U.space.Reg := by
    subst U; exact a.isLocalization _
  let f' (ij : n × m) : U.space.Reg := ⟨_,hf ij.1 ij.2⟩
  obtain ⟨⟨_,d,rfl⟩,hd⟩ := IsLocalization.exist_integer_multiples (MonoidHom.mrange r)
    Finset.univ f'
  choose g eg using fun ij => hd ij (Finset.mem_univ _)
  exact ⟨d, Matrix.of fun i j => (g (i,j)).val, fun i j => (g (i,j)).property,
    Matrix.ext fun i j => congrArg Subtype.val (eg (i,j))⟩

private lemma clear_ff (a : X.IsAffine) (b : X.FF) (r : D →* X.Reg)
    (hr : ∀ d, ∃ e, (w.L d).Frame e ∧ w.s d = e * (r d).val)
    {U : X.Sub} (h : w.Defines U)
    (V : Bundle X m) (W : Bundle X n)
    {f : Matrix n m U.space.Fn} (hf : f ∈ (V.pull U.ι).hom (W.pull U.ι)) :
    ∃ d, ∃ g ∈ V.hom (W.twist (w.L d)), g.map U.ι.comap = U.ι.comap (w.s d) • f := by
  have hu : U = invert (MonoidHom.mrange r) := by
    refine Sub.ext fun {S} x => ?_
    have k (d) : IsUnit (w.s d x) ↔ IsUnit (evalReg x (r d)) := by
      obtain ⟨e,he,t⟩ := hr d
      rw [t, Fn.mul_apply, mul_comm]
      exact Units.isUnit_mul_units _ (he.unit.map (Fn.eval x)).unit
    simp_rw [h x, k, invert_apply]
    exact ⟨fun p _ ⟨d,hd⟩ => hd ▸ p d, fun p d => p _ ⟨_,rfl⟩⟩
  obtain ⟨i,hi⟩ := b V
  obtain ⟨j,hj⟩ := b W
  obtain ⟨d,g,hg,k⟩ := clear_reg_matrix a r hu _
    (((hi.pull U.ι).mem_iff (hj.pull U.ι) f).mp hf)
  obtain ⟨e,he,t⟩ := hr d
  refine ⟨d, e • (j*g*i⁻¹), Bundle.smul_mem he.mem (Bundle.mul_mem
    (Bundle.mul_mem hj.mem (mem_free_free.mpr hg)) hi.inv_mem), ?_⟩
  rw [Mat.map_smul, Matrix.map_mul, Matrix.map_mul, k, Matrix.mul_smul, Matrix.smul_mul,
    ← Matrix.mul_assoc (j.map _), ← Matrix.mul_assoc (j.map _), (hj.pull U.ι).mul_inv,
    Matrix.one_mul, Matrix.mul_assoc, ← Matrix.map_mul, hi.mul_inv, Mat.map_one,
    Matrix.mul_one, smul_smul, t, map_mul]

section pi

variable {ι : Type} (R : ι → LR A) (v : Denoms (Spec A (∀ i, R i)) D)

private lemma clear_pi {U : (Spec A (∀ i, R i)).Sub} (h : v.Defines U)
    (V : Bundle (Spec A (∀ i, R i)) m) (W : Bundle (Spec A (∀ i, R i)) n)
    {f : Matrix n m U.space.Fn} (hf : f ∈ (V.pull U.ι).hom (W.pull U.ι)) :
    ∃ d, ∃ g ∈ V.hom (W.twist (v.L d)), g.map U.ι.comap = U.ι.comap (v.s d) • f := by
  let r := ((Spec.reg A _).comp (AlgHom.pi fun i => (Fn.eval (X := Spec A (∀ i, R i))
    (Grid.proj R i)))).toMonoidHom.comp v.s
  refine v.clear_ff (IsAffine.spec ..) (FF.spec_pi R) r ?_ h V W hf
  intro d
  refine ⟨_, Line.Frame.bundle_iff.mp ((v.L d).bundle.frame_piFrame R), ?_⟩
  exact Fn.ext _ _ fun g => v.mem d ⟨g, Grid.proj R⟩

end pi

end Denoms

lemma Bundle.desc_surjective (V : Bundle X m) (W : Bundle X n) (u : Y ⟶ X)
    (h : ∀ S, Function.Surjective (u (R := S)))
    {g : Matrix n m Y.Fn} (hg : g ∈ (V.pull u).hom (W.pull u))
    (k : ∀ {S} (x y : Y S), u x = u y → g.map (Fn.eval x) = g.map (Fn.eval y)) :
    ∃ f ∈ V.hom W, f.map u.comap = g := by
  choose y hy using fun S => h S
  let f : Matrix n m X.Fn := Mat.fn fun {S} x => g.map (Fn.eval (y S x))
  have e : f.map u.comap = g := Mat.fn_ext fun x => k _ _ (hy _ _)
  exact ⟨f, mem_hom_of_surjective u h (e.symm ▸ hg), e⟩

namespace Denoms

open Bundle

variable (w : Denoms X D)

lemma clear_desc (V : Bundle X m) (W : Bundle X n) (u : Y ⟶ X)
    (h : ∀ S, Function.Surjective (u (R := S)))
    {g : Matrix n m Y.Fn} (hg : g ∈ (V.pull u).hom (W.pull u))
    (k : ∀ {S} (x y : Y S), u x = u y → (∀ d, IsUnit (w.s d (u x))) →
      g.map (Fn.eval x) = g.map (Fn.eval y)) :
    ∃ d, ∃ f ∈ V.hom (W.twist (w.L d)), f.map u.comap = u.comap (w.s d) • g := by
  let E := Sub.equalizer (fst Y Y ≫ u) (snd Y Y ≫ u)
  let a := E.ι ≫ fst Y Y
  let b := E.ι ≫ snd Y Y
  have eq : a ≫ u = b ≫ u := Hom.ext _ _ fun x => x.2
  have ha : g.map a.comap ∈ (V.pull (a ≫ u)).hom (W.pull (a ≫ u)) := (comap_mem a hg : _)
  have hb : g.map b.comap ∈ (V.pull (a ≫ u)).hom (W.pull (a ≫ u)) := by
    rw [eq]; exact (comap_mem b hg : _)
  obtain ⟨d,e⟩ := (w.pull (a ≫ u)).annihilate (Submodule.sub_mem _ ha hb)
    (fun z hz => by
      ext i j
      exact sub_eq_zero.mpr (Matrix.ext_iff.mpr (k (a z) (b z) z.2 hz) i j))
  rw [smul_sub, sub_eq_zero] at e
  refine ⟨d, desc_surjective _ _ u h ?_ ?_⟩
  · rw [pull_twist]
    exact Bundle.smul_mem (Line.comap_mem _ u (w.mem d)) hg
  · intro S x y p
    rw [Mat.map_smul, Mat.map_smul]
    change w.s d (u x) • _ = w.s d (u y) • _
    rw [← p]
    let z : E.space S := ⟨(x,y),p⟩
    exact Matrix.ext (fun i j => congrArg (Fn.eval z) (Matrix.ext_iff.mpr e i j))

private lemma clear_of_surjective {U : X.Sub} (h : w.Defines U)
    (V : Bundle X m) (W : Bundle X n)
    (f : Matrix n m U.space.Fn) (u : Y ⟶ X)
    (hu : ∀ S, Function.Surjective (u (R := S)))
    (d : D) {g : Matrix n m Y.Fn} (hg : g ∈ (V.pull u).hom ((W.twist (w.L d)).pull u))
    (eg : ∀ {S} (x : Y S) (hx : U (u x)), g.map (Fn.eval x) =
      w.s d (u x) • f.map (Fn.eval (X := U.space) ⟨u x,hx⟩)) :
    ∃ d, ∃ g ∈ V.hom (W.twist (w.L d)), g.map U.ι.comap = U.ι.comap (w.s d) • f := by
  obtain ⟨e,k,hk,eq⟩ := w.clear_desc _ _ u hu hg (fun x y p h' => by
    have hx := (h _).mpr h'
    rw [eg x hx, eg y (p ▸ hx)]
    congr 1
    · rw [p]
    · rw [show (⟨u x,hx⟩ : U.space _) = ⟨u y,p ▸ hx⟩ from Subtype.ext p])
  rw [twist_twist, ← w.mul] at hk
  refine ⟨d*e,k,hk,Mat.fn_ext ?_⟩
  rintro S ⟨z,hz⟩
  obtain ⟨x,rfl⟩ := hu S z
  rw [Mat.map_smul]
  change (k.map u.comap).map (Fn.eval x) = w.s (d*e) (u x) • _
  rw [eq, Mat.map_smul, eg x hz, smul_smul, mul_comm d, map_mul, Fn.mul_apply]
  rfl

/-- On a bounded space, any bundle map on the open of a denominator
system extends globally after multiplying some denominator. -/
lemma clear (b : X.Bounded) {U : X.Sub} (h : w.Defines U)
    (V : Bundle X m) (W : Bundle X n)
    {f : Matrix n m U.space.Fn} (hf : f ∈ (V.pull U.ι).hom (W.pull U.ι)) :
    ∃ d, ∃ g ∈ V.hom (W.twist (w.L d)), g.map U.ι.comap = U.ι.comap (w.s d) • f := by
  obtain ⟨ι,R,x,hx⟩ := b
  let u := Spec.chart x
  let v := U.lift ((U.pull u).ι ≫ u) (fun y => y.2)
  obtain ⟨d,g,hg,eq⟩ := clear_pi R (w.pull u) (h.pull u) (V.pull u) (W.pull u)
    (f := f.map v.comap) (comap_mem v hf : _)
  refine w.clear_of_surjective h V W f u (@hx) d hg ?_
  intro S y hy
  let z : (U.pull u).space S := ⟨y,hy⟩
  change (g.map (U.pull u).ι.comap).map (Fn.eval z) = _
  rw [eq, Mat.map_smul]
  rfl

variable {L : Line X} {s : X.Fn}

def powers (hs : s ∈ L.sects) : Denoms X (Multiplicative ℕ) where
  L d := d.toAdd • L
  s := powersHom _ s
  mul _ _ := add_smul ..
  mem d := Line.pow_mem hs d.toAdd

lemma powers_defines (hs : s ∈ L.sects) : (powers hs).Defines (L.D hs) := by
  intro S x
  change IsUnit (s x) ↔ ∀ d : Multiplicative ℕ, IsUnit ((s ^ d.toAdd) x)
  simp_rw [Fn.pow_apply]
  exact ⟨fun h d => h.pow _, fun h => by simpa using h (.ofAdd 1)⟩

end Denoms

variable {L : Line X} {s : X.Fn}

namespace Bundle

lemma exists_pow_smul_eq_zero (hs : s ∈ L.sects)
    {V : Bundle X m} {W : Bundle X n}
    {f : Matrix n m X.Fn} (hf : f ∈ V.hom W) (z : f.map (L.D hs).ι.comap = 0) :
    ∃ n : ℕ, s^n • f = 0 :=
  (Denoms.powers hs).annihilate hf (fun x h =>
    Matrix.ext fun i j => congrArg (Fn.eval (X := (L.D hs).space)
      ⟨x,(Denoms.powers_defines hs x).mpr h⟩) (Matrix.ext_iff.mpr z i j))

lemma exists_extend (b : X.Bounded) (hs : s ∈ L.sects)
    (V : Bundle X m) (W : Bundle X n)
    {f : Matrix n m (L.D hs).space.Fn}
    (hf : f ∈ (V.pull (L.D hs).ι).hom (W.pull (L.D hs).ι)) :
    ∃ n : ℕ, ∃ g ∈ V.hom (W.twist (n • L)),
      g.map (L.D hs).ι.comap = (L.D hs).ι.comap (s ^ n) • f :=
  (Denoms.powers hs).clear b (Denoms.powers_defines hs) V W hf

lemma exists_extend_sect (b : X.Bounded) (hs : s ∈ L.sects)
    (W : Bundle X n) {f : Matrix n Unit (L.D hs).space.Fn}
    (hf : f ∈ (W.pull (L.D hs).ι).sects) :
    ∃ n : ℕ, ∃ g ∈ (W.twist (n • L)).sects,
      g.map (L.D hs).ι.comap = (L.D hs).ι.comap (s ^ n) • f :=
  exists_extend b hs (free X Unit) W hf

end Bundle

namespace Line

lemma exists_pow_mul_eq_zero (hs : s ∈ L.sects) {M : Line X}
    {f : X.Fn} (hf : f ∈ M.sects) (z : (L.D hs).ι.comap f = 0) :
    ∃ n : ℕ, s^n * f = 0 := by
  obtain ⟨n,e⟩ := Bundle.exists_pow_smul_eq_zero hs (f := Matrix.of fun _ _ => f)
    (M.mem_bundle_sects.mpr hf) (Matrix.ext fun _ _ => z)
  exact ⟨n,Matrix.ext_iff.mpr e () ()⟩

lemma exists_extend (b : X.Bounded) (hs : s ∈ L.sects)
    (M : Line X) {f : (L.D hs).space.Fn}
    (hf : f ∈ (M.pull (L.D hs).ι).sects) :
    ∃ n : ℕ, ∃ g ∈ (n • L + M).sects,
      (L.D hs).ι.comap g = (L.D hs).ι.comap (s ^ n) * f := by
  obtain ⟨n,g,hg,e⟩ := Bundle.exists_extend_sect b hs M.bundle
    (f := Matrix.of fun _ _ => f) ((M.pull _).mem_bundle_sects.mpr hf)
  rw [Line.twist_bundle, Line.mem_bundle_sects] at hg
  exact ⟨n,_,hg, Matrix.ext_iff.mpr e () ()⟩

end Line

namespace Bundle

lemma small_hom (b : X.Bounded) (V : Bundle X m) (W : Bundle X n) :
    Small.{0} (V.hom W) := by
  obtain ⟨ι,R,x,hx⟩ := b
  apply small_of_injective (f := fun f : V.hom W => fun i => f.val.map (Fn.eval (x i)))
  intro f g e
  apply Subtype.ext
  apply Mat.fn_ext
  intro S y
  obtain ⟨u,rfl⟩ := hx y
  apply Mat.cancel_right (V.unit ⟨u,x⟩)
  dsimp only at e
  rw [mem_hom_grid.mp f.property, mem_hom_grid.mp g.property, e]

lemma small_sects (b : X.Bounded) (V : Bundle X m) : Small.{0} V.sects := small_hom b _ _

end Bundle

lemma Line.small_sects (b : X.Bounded) (M : Line X) : Small.{0} M.sects :=
  let _ := M.bundle.small_sects b
  small_of_injective M.sectsEquiv.injective

end OAI.NumberTheory.BSD.RADCOM.AG
