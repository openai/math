module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Drama

/-!
# Measuring comparisons on sections

Compares the measured sections across enlargement of coefficient ring
and change of axes. The degree map is the affine map of the comparison.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement

open _root_.CategoryTheory CategoryTheory Limits Log SharedCat P2

variable {R : Realization} {m : ℕ}
  {I J : Type} [Finite I] [Finite J] [LinearOrder I] [LinearOrder J]
  {T U : Type} [AddCommGroup T] [AddCommGroup U] [Preorder T] [Preorder U]
  [IsOrderedAddMonoid T] [IsOrderedAddMonoid U]
  {S S' : Subring (End (R.Wmod m))} {h : S ≤ S'}
  {X : Sh I T (Obj (RawOver S))} {Y : Sh J U (Obj (RawOver S'))}

abbrev cash (X : Sh I T (Obj (RawOver S))) := (Sh.push (R.apply m S)).obj X

section

variable {n : ℕ} {V : Subring (End (R.Wmod n))}
  {F : Obj (RawOver S) ⥤ Obj (RawOver V)}
  (η : R.apply m S ⟶ F ⋙ R.apply n V)

section
variable {X X' : Obj (RawOver S)} {Y Y' : Obj (RawOver V)}

def sendCash (u : F.obj X ⟶ Y) : (R.apply m S).obj X ⟶ (R.apply n V).obj Y :=
  η.app X ≫ (R.apply n V).map u

instance [IsIso η] (u : F.obj X ⟶ Y) [IsIso u] : IsIso (sendCash η u) :=
  ((asIso (η.app X)) ≪≫ ((R.apply n V).mapIso (asIso u))).isIso_hom

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem sendCash_sq (u : F.obj X ⟶ Y) (v : F.obj X' ⟶ Y')
    (f : X ⟶ X') (g : Y ⟶ Y') (h : F.map f ≫ v = u ≫ g) :
    (R.apply m S).map f ≫ sendCash η v = sendCash η u ≫ (R.apply n V).map g := by
  rw [sendCash, sendCash, NatTrans.naturality_assoc, Functor.comp_map, Category.assoc,
    ← Functor.map_comp, h, Functor.map_comp]

end

variable {τ : TMap T U} {Z : Sh J U (Obj (RawOver V))} (L : Txn F τ X Z)
variable {d d' : T} {e e' : U}

def payMap (k : τ d = e) :
    (Γ (cash X)).obj d ⟶ (Γ (cash Z)).obj e :=
  (Sh.Γpush (R.apply m S) X).inv.app d ≫ sendCash η (L.app d).hom ≫
    (Sh.Γpush (R.apply n V) Z).hom.app (τ d) ≫ eqToHom (congrArg _ k)

set_option backward.isDefEq.respectTransparency false in
instance [IsIso η] (k : τ d = e) : IsIso (payMap η L k) := by
  unfold payMap
  exact (((Sh.Γpush (R.apply m S) X).app d).symm ≪≫ asIso (sendCash η (L.app d).hom) ≪≫
    (Sh.Γpush (R.apply n V) Z).app _ ≪≫ eqToIso (congrArg _ k)).isIso_hom

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem payMap_naturality (k : τ d = e) (k' : τ d' = e')
    (hd : d ≤ d') (he : e ≤ e') :
    (Γ (cash X)).map (homOfLE hd) ≫ payMap η L k' =
      payMap η L k ≫ (Γ (cash Z)).map (homOfLE he) := by
  subst e e'
  simp only [payMap, eqToHom_refl, Category.comp_id, Category.assoc]
  rw [NatTrans.naturality_assoc, ← NatTrans.naturality]
  exact congrArg (fun u => _ ≫ u) <|
    (sendCash_sq_assoc η _ _ _ _ (L.naturality hd) _).trans (Category.assoc _ _ _)

variable [Vec.Push F]

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem meter_payMap {x : Pt X} {z : Pt Z}
    (f : R.Wmod m ⟶ R.Wmod n)
    (hf : (meterUnit S).inv ≫ sendCash η (Vec.pushIso F).inv = f ≫ (meterUnit V).inv)
    (h : L.pt x = z) (k : τ x.deg = z.deg) :
    meter x ≫ payMap η L k = f ≫ meter z := by
  have kx : F.map x.val.hom ≫ (L.app _).hom =
      (Vec.pushIso F).inv ≫ (L.pt x).val.hom := by
    rw [Txn.val_pt, Txn.vec, Vec.hom_ap, Vec.hom_push]
    simp
  subst z
  rw [payMap, eqToHom_refl, Category.comp_id, meter, meter, Category.assoc, Category.assoc,
    Iso.hom_inv_id_app_assoc, sendCash_sq_assoc η _ _ _ _ kx, ← Category.assoc,
    hf, Category.assoc]
  rfl

end

def budget (h : S ≤ S') :
    R.apply m S ≅ Obj.change (RawOver.enlarge h) ⋙ R.apply m S' :=
  Iso.refl _

variable {τ : TMap T U} (L : Txn (Obj.change (RawOver.enlarge h)) τ X Y)

def pay {d : T} {e : U} (k : τ d = e) :
    (Γ (cash X)).obj d ≅ (Γ (cash Y)).obj e :=
  asIso (payMap (budget h).hom L k)

@[reassoc]
theorem pay_naturality {d d' : T} {e e' : U} (k : τ d = e) (k' : τ d' = e')
    (hd : d ≤ d') (he : e ≤ e') :
    (Γ (cash X)).map (homOfLE hd) ≫ (pay L k').hom =
      (pay L k).hom ≫ (Γ (cash Y)).map (homOfLE he) :=
  payMap_naturality _ L k k' hd he

@[reassoc]
theorem meter_pay {x : Pt X} {y : Pt Y}
    (hk : L.pt x = y) (k : τ x.deg = y.deg) :
    meter x ≫ (pay L k).hom = meter y := by
  refine (meter_payMap (budget h).hom L (𝟙 _) ?_ hk k).trans (Category.id_comp _)
  change (meterUnit S').inv ≫ 𝟙 _ ≫ (R.apply m S').map ((reps _).map (𝟙 _)) = _
  rw [Category.id_comp, Category.id_comp, (reps _).map_id]
  change _ ≫ (R.apply m S').map (𝟙 (vunit _)) = _
  rw [(R.apply m S').map_id, Category.comp_id]

@[reassoc]
theorem pay_step (d : T) :
    (Sh.Γpush (R.apply m S) X).hom.app d ≫ (pay L rfl).hom =
      sendCash (budget h).hom (L.app d).hom ≫
      (Sh.Γpush (R.apply m S') Y).hom.app (τ d) := by
  change _ ≫ payMap _ L rfl = _
  rw [payMap, Iso.hom_inv_id_app_assoc, eqToHom_refl, Category.comp_id]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement
