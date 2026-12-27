module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Weights.Sound
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Chi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.ExtractFrame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Adic.Fin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.TensorTwist
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.ChartCore
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.FrConst
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Weights.Music
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.CompactAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Triangle
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.CompactProper
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Criteria
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Finite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.LisseDerived
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Chart
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Induction

/-! Identifying turns over a geometric fiber with Frobenius actions. -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section

namespace BSD.Moon.Weights

open Box Plate CategoryTheory

variable {p : Nat.Primes} {X Y : Land} {i : ℤ}

theorem un_scale (r) : un p X r = scale (primary_U p X) r := (scale_U r).symm

/-! ## Dual comparison for cocartesian arrows -/

section

variable (x : X.Pt) {A : Box X}

/-- Evaluation of an Ext class on the realization. -/
def covector : Piece p A i →+ Module.Dual ℚ_[p] ((V p x A).slice (-i)) where
  toFun h := see x h.val ∘ₗ ((V p x A).sliceSubmodule ℚ_[p] _).subtype
  map_zero' := by change see x 0 ∘ₗ _ = _; simp
  map_add' _ _ := by change see x (_+_) ∘ₗ _ = _; rw [map_add,LinearMap.add_comp]

theorem covector_apply (h : Piece p A i) (a) : covector x h a = see x h.val a := rfl

theorem covector_smul (r) (h : Piece p A i) :
    covector x (r • h) = algebraMap ℤ_[p] ℚ_[p] r • covector x h := by
  ext
  rw [covector_apply,coe_smul,un_scale,see_smul]
  rfl

theorem see_zero (h : Piece p A i) (z : covector x h = 0) :
    see x h.val = 0 := by
  ext a
  rw [Deg.see x (show Deg i h.val from h.prop)]
  exact DFunLike.congr_fun z ((V p x A).sliceProj (-i) a)

theorem covector_span (ha : HasFrame p A)
    (l : Module.Dual ℚ_[p] ((V p x A).slice (-i))) :
    ∃ (r : ℚ_[p]) (h : Piece p A i), l = r • covector x h := by
  obtain ⟨r,f,h⟩ := ha.see x (l.comp ((V p x A).sliceProjLinear ℚ_[p] (-i)))
  refine ⟨r,⟨part i f, deg_part ..⟩,LinearMap.ext (fun a => ?_)⟩
  change _ = r • see x (part i f) a
  rw [see_part x f i a.prop]
  have y : (V p x A).sliceProjLinear ℚ_[p] (-i) a = a := Subtype.ext a.prop
  exact (congrArg l y).symm.trans (DFunLike.congr_fun h a.val)

end

variable {k : Type} [Field k] [Finite k] {A : Box (spec k)}

theorem covector_turn (b : X ⟶ spec k) (x : X.Pt) (h) :
    (phiN p (b x) A (-i)).dualMap (covector x h) =
      covector x (turn p A i (Frob_over b) h) := by
  ext a
  have e : (turn p A i (Frob_over b) h).val = pb b (frEnd A) ≫ h.val := by
    rw [turn_val]
    erw [pb_Frob b (T:=Modular.Auto.PMod p) h.val,
      reindex_trans_assoc,reindex_refl,Category.id_comp]
  change see x h.val (phi p (b x) A a) = see x (turn p A i (Frob_over b) h).val a
  rw [e, see_comp, vm_pb, phi_eq]
  rfl

variable {K : Type} [Field K] [Countable K] [IsAlgClosed K]

theorem match_ac (b : spec K ⟶ spec k) (x : (spec K).Pt)
    (ha : Cofin p (A.stalk (b x)).H) :
    Matches (rationalTurn p A i (Frob_over b)) (phiN p (b x) A (-i)).dualMap := by
  have fr := exists_frame x (pull b A) ha
  refine match_lattice (covector x) (covector_smul x) (covector_turn b x)
    (fun h z => ?_) (covector_span x fr)
  obtain ⟨n,hn⟩ := ac_see_zero fr _ (see_zero x _ z)
  exact ⟨n,Subtype.ext hn⟩

theorem match_cocart {f : X ⟶ spec k} {g : Y ⟶ spec K} {a : Y ⟶ X} {b : spec K ⟶ spec k}
    (w : a ≫ f = g ≫ b) (x : (spec K).Pt)
    {r : Y ⟶ Y} (hr : r ≫ a = a) (h : r ≫ g = g ≫ Frob b)
    {B : Box X} {e : B ⟶ pull f A} {t} (de : Deg t e)
    (he : Cocart g (shiftCocart w e) t) (ha : Cofin p (A.stalk (b x)).H) :
    Matches (rationalTurn p B i hr) (phiN p (b x) A (t-i)).dualMap := by
  rw [← neg_sub]
  exact (match_stair hr (Frob_over b) w h de he).trans (match_ac b x ha)

/-! ## Comparison for the final cartesian arrow -/

section
variable {g : X ⟶ Y} {D : Box Y} {e : pull g D ⟶ U p X}
variable (he : Cart g e) (x : Y.Pt)

theorem cart_enter_deg (h : Piece p (U p X) i) :
    (V p x D).Deg i (enter x (he.lift (C:=U p Y) h.val)) :=
  ((he.deg_lift (C:=U p Y) (u:=h.val) (k:=i) h.prop).cast (sub_zero _)).enter x

def vector : Piece p (U p X) i →+ (V p x D).slice i where
  toFun h := ⟨_,cart_enter_deg he x h⟩
  map_zero' := Subtype.ext (show enter x (he.lift (C:=U p Y) 0) = 0 by simp)
  map_add' h l := Subtype.ext (show enter x (he.lift (C:=U p Y) (h.val+l.val)) = _ by
    rw [map_add,map_add]; rfl)

theorem coe_vector (h : Piece p (U p X) i) :
    (vector he x h).val = enter x (he.lift (C:=U p Y) h.val) := rfl

theorem vector_smul (r) (h : Piece p (U p X) i) :
    vector he x (r • h) = algebraMap ℤ_[p] ℚ_[p] r • vector he x h := by
  apply Subtype.ext
  rw [coe_vector,lift_smul,un_scale,enter_smul]
  · rfl
  · intro c v
    rw [un_scale]
    exact (scale_natural _ _ _ _).symm

theorem vector_span (hd : HasFrame p D) (a : (V p x D).slice i) :
    ∃ (r : ℚ_[p]) (h : Piece p (U p X) i), a = r • vector he x h := by
  obtain ⟨r,u,du,eq⟩ := hd.enter_deg x (show (V p x D).Deg i a from a.prop)
  let h : Piece p (U p X) i := ⟨_, (du.pb g).compR he.deg⟩
  refine ⟨r,h,Subtype.ext ?_⟩
  change _ = r • (vector he x h).val
  rw [coe_vector,(he.lift_eq_iff (v:=u)).mpr (by rfl)]
  exact eq

end

theorem vector_zero {g : X ⟶ spec K} {D : Box (spec K)} {e : pull g D ⟶ U p X}
    (he : Cart g e) (x : (spec K).Pt) (hd : HasFrame p D)
    (h : Piece p (U p X) i) (z : vector he x h = 0) :
    ∃ n : ℕ, p.val ^ n • h = 0 := by
  obtain ⟨n,hn⟩ := ac_enter_zero (y:=x) hd (he.lift (C:=U p _) h.val) (congrArg Subtype.val z)
  rw [← map_nsmul,he.lift_eq_iff,map_zero,Limits.zero_comp] at hn
  exact ⟨n,Subtype.ext hn⟩

/-- Inverse Frobenius on a piece. -/
def back (p : Nat.Primes) (x : (spec k).Pt) (A : Box (spec k)) (i) :
    Module.End ℚ_[p] ((V p x A).slice i) :=
  ((deg_frEnd A).inv₀.vm_graded p x).slice i

theorem back_spec (p : Nat.Primes) (x : (spec k).Pt) (A : Box (spec k)) (i) :
    phiN p x A i * back p x A i = 1 := by
  apply LinearMap.ext
  intro y
  apply Subtype.ext
  change phi p x A (vm p x (inv (frEnd A)) y) = _
  rw [phi_eq,← vm_comp_apply,IsIso.inv_hom_id,vm_id]; rfl

variable {f : X ⟶ spec k} {g : Y ⟶ spec K} {a : Y ⟶ X} {b : spec K ⟶ spec k}
    (w : a ≫ f = g ≫ b) (x : (spec K).Pt)
    {r : Y ⟶ Y} (hr : r ≫ a = a) (h : r ≫ g = g ≫ Frob b)
    {e : pull f A ⟶ U p X} (he : Cart g (shiftCart w e))
include h

omit [IsAlgClosed K] in
theorem vector_turn (z) :
    back p (b x) A i (vector he x z) =
      vector he x (turn p (U p X) i hr z) := by
  apply (phiN_bijective ..).1
  erw [← Module.End.mul_apply,back_spec,Module.End.one_apply]
  symm
  apply Subtype.ext
  rw [coe_phiN,coe_vector,coe_vector,phi_eq]
  erw [← vm_pb p b x (frEnd A),← enter_comp,lift_turn w hr (Frob_over b) h he]
  rw [Category.assoc]
  exact congrArg _ (pb_Frob_cotr b (T:=Modular.Auto.PMod p) _)

include he in
theorem match_cart (ha : Cofin p (A.stalk (b x)).H) :
    Matches (rationalTurn p (U p X) i hr) (back p (b x) A i) :=
  have fr := exists_frame x (pull b A) ha
  match_lattice (vector he x) (vector_smul he x) (vector_turn w x hr h he)
    (vector_zero he x fr) (vector_span he x fr)

end BSD.Moon.Weights

end

/-! Comparing the Ext-turns to compact cohomology, locally and globally. -/

@[expose] public noncomputable section

namespace BSD.Moon.Weights

open CategoryTheory AlgebraicGeometry
open Box Plate

variable {X Y : Land}
variable {p : Nat.Primes} {A B : Box X}
variable {k : Type} [Field k] [Finite k] {f : X ⟶ spec k}
variable {d : ℕ}

/-- Geometric fiber, with action from arithmetic Frobenius. -/
structure Mirror (f : X ⟶ spec k) (x : (spec k).Pt) where
  fiber : Land
  a : fiber ⟶ X
  g : fiber ⟶ spec (Ω x.color)
  r : fiber ⟶ fiber
  sq : PB a g f x.asArrow
  hr : r ≫ a = a
  eqn : r ≫ g = g ≫ Frob x.asArrow

lemma mirror (hf : Ft f) (x : (spec k).Pt) : Nonempty (Mirror f x) := by
  obtain ⟨F,a,g,sq⟩ := hf.pb x.asArrow
  obtain ⟨r,hr,e⟩ := sq.exists_lift a (g ≫ Frob x.asArrow)
    (by rw [sq.w, Category.assoc, Frob_over])
  exact ⟨F,a,g,r,sq,hr,e⟩

namespace Mirror

variable {x : (spec k).Pt} (M : Mirror f x) (v : (spec k).Inv p)

include v in
lemma full (hp : Proper f) (i : ℤ) :
    Matches (rationalTurn p (U p X) i M.hr) (back p x (K! f (U p X)) i) :=
  match_cart M.sq.w (center _) M.hr M.eqn
    (((cartR f (U p X)).base₀ ((K_proper v hp).deg (primary_U p X))).pbc
      v hp (primary_U p X) M.sq)
    ((Music.unit.adic.K v hp.compact).cofin x)

/-- Local reflection in dimension d. -/
def Glint (d : ℕ) (A : Box X) : Prop :=
  ∀ i : ℤ, Matches (rationalTurn p A i M.hr)
    (phiN p x (twist v d (K! f A)) (2*d - i)).dualMap

private lemma cocart_glint (sm : SM f) (hf : Compact f)
    (hA : Adic p A) {e : A ⟶ pull f (twist v d (K! f A))}
    (he : Cocart f e (2*d)) :
    M.Glint v d A := by
  have hs : Cocart M.g (shiftCocart M.sq.w e) (2*d) := by
    exact he.shift_sm v sm M.sq hA.primary (primary_twist v d _)
  exact fun _ => match_cocart M.sq.w (center _) M.hr M.eqn he.deg hs
    ((cofin_Tate v d x).tensor ((hA.K v hf).cofin x))

variable {Z : Land} {j : Y ⟶ X} {T : Box Y}

private lemma ambi (hc : Chart d (j ≫ f)) (ht : Primary p T) :
    ∃ e : T ⟶ pull (j ≫ f) (twist v d (K! (j ≫ f) T)), Cocart (j ≫ f) e (2*d) := by
  exact ⟨_,bieye_cocart v hc ht⟩

private lemma local_glint (sm : SM f) (hf : Compact f) (hj : Op j)
    (hc : Chart d (j ≫ f)) (ht : Primary p T) (hA : Adic p A)
    (a : K! j T ⟶ A) [IsIso a] (da : Deg 0 a) :
    M.Glint v d A := by
  obtain ⟨e,he⟩ := ambi v hc ht
  have hu := ((cocartLeft hj.et T).base₀
    ((K_et (v.pull f) hj.et hj.sepMap).deg ht).inv₀).base₀ da
  have desc : Cocart f
      (hu.desc (C:=pull f (twist v d (K! (j ≫ f) T))) e) (2*d) := by
    apply hu.comp_iff.mp
    rw [hu.desc_fac,zero_add]
    exact he
  have deg := ((K_comp v hf hc.compact).deg ht).compL (da.km f)
  exact M.cocart_glint v sm hf hA (desc.base₀ (deg.whiskerLeft p (Tate v d)))

open Limits

/-- To prove a property of the unit, it suffices to prove it
for extensions by zero which satisfy local reflection, provided
it is stable by extensions. D allows fixing relative dimension. -/
theorem induct (sm : SM f) (hf : Compact f)
    (D : ℕ → Prop)
    (cover : ∀ y : X.Pt, ∃ (Z : Land) (j : Z ⟶ X) (d : ℕ),
      Op j ∧ y ∈ Set.range j ∧ Chart d (j ≫ f) ∧ D d)
    (P : Box X → Prop)
    (zero : ∀ {A}, IsZero A → P A)
    (tri : ∀ {A B C} {a : A ⟶ B} {b : B ⟶ C} {c},
      Adic p A → Adic p B → Adic p C → Triangle a b c →
      P A → P C → P B)
    (glint : ∀ {Y : Land} {t : Y ⟶ X} {d}, Imm t → D d →
      Adic p (K! t (U p Y)) → M.Glint v d (K! t (U p Y)) → P (K! t (U p Y))) :
    P (U p X) := by
  have vx := v.pull f
  obtain ⟨C,_,_,s⟩ := ((K_id vx).deg (primary_U p X)).triangle
  have z := s.isIso_iff.mp inferInstance
  refine tri (Music.unit.adic.K vx (.id _)) Music.unit.adic (adic_zero p z) s ?_ (zero z)
  have ad {Y : Land} {t : Y ⟶ X} (ht : Imm t) :
      Adic p (K! t (U p Y)) := Music.unit.adic.K vx ht.compact
  apply Land.induct_cuts (fun t => P (K! t (U p _)))
  · intro Y t _ _
    exact zero (isZero_K (isZero_iff.mpr fun y => isEmptyElim y.top) _)
  · intro Y V W t ht j i hj hi he
    obtain ⟨_,_,_,τ⟩ := exists_K_triangle vx ht.compact hj hi he (primary_U p Y)
    exact tri (ad (hj.imm.comp ht)) (ad ht) (ad (hi.imm.comp ht)) τ
  · intro Y t ht _ _
    obtain ⟨y,-⟩ := Y.top_surjective Classical.ofNonempty
    obtain ⟨Z,j,d,hj,⟨z,e⟩,hc,hd⟩ := cover (t y)
    obtain ⟨Y',a,b,q⟩ := hj.ft.pb t
    obtain ⟨y',-⟩ := q.exists_pt z y e
    refine ⟨Y',b,hj.bc q,⟨y'.top⟩,?_⟩
    rw [← q.w]
    have ha := ht.bc q.flip
    have l := ha.comp hj.imm
    exact glint l hd (ad l) (M.local_glint v sm hf hj hc ((primary_U p Y').K a) (ad l) _
      ((K_comp vx hj.compact l.compact).deg (primary_U p Y')).inv₀)

lemma silent {i} (hz : IsZero A) :
    Subsingleton (Piece p (pull M.a A) i) :=
  have h : IsZero (pull M.a A) := isZero_iff.mpr fun y => isZero_iff.mp hz (M.a y)
  ⟨fun _ _ => Subtype.ext (h.eq_of_src ..)⟩

end Mirror
end BSD.Moon.Weights

end
end OAI.NumberTheory.BirchSwinnertonDyer
