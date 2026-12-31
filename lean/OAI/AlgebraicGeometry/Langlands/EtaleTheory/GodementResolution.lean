module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Site.Godement
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.OpTotal

/-! # Local exactness of the Godement resolution -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory Site

variable {X U V P : Spc}

namespace CoOp

variable (O : CoOp) (A : Coeff X)

def res {u : U ⟶ X} {v : V ⟶ X} (f : V ⟶ U) (e : f ≫ u = v) :
    (O.value A u).Hom (O.value A v) where
  hom n := ((O.term n).obj A).res f e
  comm α i x := (((O.map α).app A).res f e i x).symm

lemma res_total {u : U ⟶ X} {v : V ⟶ X} (f : V ⟶ U) (e : f ≫ u = v) :
    (O.res A f e).total = (O.obj A).res f e := by subst v; rfl

variable (S : Site) (x : P ⟶ X)

@[instance_reducible]
def stalk : CoCx where
  c n := ((O.term n).obj A).stalk S x
  map α := ((O.map α).app A).stalk S x
  map_id n i y := by
    rw [O.map_id]
    exact (S.stalk x).map_id (((O.term n).obj A).term i) y
  map_comp g f i y := by
    rw [O.map_comp]
    exact (S.stalk x).map_comp (((O.map g).app A).term i) (((O.map f).app A).term i) y

variable {S x} in
def germ (M : S.Nhd x) : (O.value A M.u).Hom (O.stalk A S x) where
  hom n := ((O.term n).obj A).germ M
  comm α := ((O.map α).app A).stalk_germ M

lemma colim :
    CColim ((O.obj A).germTransitions S x) (fun M => (O.germ A M).total) := by
  have e : @Eq (Cx.Transitions (fun M : S.Nhd x => (O.obj A).val M.u))
      ((O.obj A).germTransitions S x)
      (fun f => (O.res A f.map f.over).total) := by
    funext M N f
    exact (O.res_total A f.map f.over).symm
  rw [e]
  exact CColim.total (I := S.Nhd x)
    (D := fun M : S.Nhd x => (O.value A M.u).bix)
    (fun f => (O.res A (Nhd.Hom.map f) (Nhd.Hom.over f)).bix)
    (fun M => (O.germ A M).bix)
    (fun i => ((O.term (i+1)).obj A).colim S x)

lemma aug_stalk_qi (h : (O.stalk A S x).aug.QI) :
    ((O.augObj A).stalk S x).QI := by
  obtain ⟨f,hf,hg⟩ := ((O.obj A).colim S x).compare (O.colim A S x)
  apply (f.qi_of_bijective hf).of_comp
  have e : f.comp ((O.augObj A).stalk S x) = (O.stalk A S x).aug := by
    apply Cx.Hom.ext
    funext n
    apply AddMonoidHom.ext
    intro y
    obtain ⟨M,a,rfl⟩ := (((O.term 0).obj A).colim S x n).rep y
    rw [Cx.Hom.comp_f, AddMonoidHom.comp_apply, Coeff.Hom.stalk_germ, hg]
    exact (O.germ A M).total_aug n a
  exact e ▸ h

end CoOp

namespace Op.Hom

variable {G : Op} (η : Op.identity.Hom G)

lemma co_skip_id (n : ℕ) :
    η.powers.map (Δ.id n).skip = η.insert (S := G.power n) := by
  change η.coMap _ = _
  rw [coMap_skip, coMap_id]
  rfl

variable {S : Site} {x : P ⟶ X}

lemma aug_stalk_qi
    (h : ∀ B : Coeff X, ((G.obj B).stalk S x).Hom (B.stalk S x))
    (hl : ∀ B j b, (h B).f j (((η.app B).stalk S x).f j b) = b)
    (hn : ∀ ⦃B C : Coeff X⦄ (f : B.Hom C) j b,
      (h C).f j (((G.mapX f).stalk S x).f j b) = (f.stalk S x).f j ((h B).f j b))
    (A : Coeff X) : ((η.powers.augObj A).stalk S x).QI := by
  apply CoOp.aug_stalk_qi
  apply CoCx.aug_qi
  intro j
  refine CoAb.Extra.qi
    { h := fun n => (h ((G.power n).obj A)).f j
      left := fun n b => ?_
      natural := fun α b => ?_ }
  · change (h ((G.power n).obj A)).f j ((((η.powers.map (Δ.id n).skip).app A).stalk _ _).f _ b) = _
    rw [co_skip_id]
    exact hl _ _ b
  · change (h _).f _ ((((η.coMap α.take).app A).stalk _ _).f _ b) = _
    rw [coMap_take]
    exact hn ((η.coMap α).app A) j b

end Op.Hom

namespace Site

variable (S : Site) {A B C : Coeff X}

/-- Stalkwise quasi-isomorphism into the Godement resolution. -/
lemma local_resolution (A : Coeff X) : (S.η.powers.aug.app A).Local S :=
  fun q => S.η.aug_stalk_qi (x := q.x) (fun B => retract B q.x)
    (fun _ => retract_η _) (fun _ _ => retract_map) A

lemma power_local {f : A.Hom B} (h : f.Local S) (n : ℕ) :
    ((S.G.power n).mapX f).Local S := by
  induction n with
  | zero => exact h
  | succ n ih =>
    exact Coeff.Hom.local_of (fun _ _ hu => S.G_qi ih hu)

lemma power_lses {f : A.Hom B} {g : B.Hom C} (h : Coeff.LocalSES S f g) (n : ℕ) :
    Coeff.LocalSES S ((S.G.power n).mapX f) ((S.G.power n).mapX g) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    exact Coeff.localSES_of (fun _ _ hu => S.G_ses ih hu)

end Site

namespace CoOp

variable (O : CoOp) {A B C : Coeff X}

lemma total_qi (f : A.Hom B)
    (h : ∀ n, ((O.term (n+1)).mapX f).atX.QI) :
    (O.total.mapX f).atX.QI :=
  (O.valueMap f.arrow (𝟙 X)).total_qi h

lemma total_ses (f : A.Hom B) (g : B.Hom C)
    (h : ∀ n, Cx.SES ((O.term (n+1)).mapX f).atX ((O.term (n+1)).mapX g).atX) :
    Cx.SES (O.total.mapX f).atX (O.total.mapX g).atX :=
  Bix.total_ses (f := (O.valueMap f.arrow (𝟙 X)).bix)
    (g := (O.valueMap g.arrow (𝟙 X)).bix) h

end CoOp

namespace Site

variable (S : Site) {A B C : Coeff X}

lemma resolution_qi {f : A.Hom B} (h : f.Local S) :
    (S.η.powers.total.mapX f).atX.QI :=
  S.η.powers.total_qi f (fun n => S.G_qi (S.power_local h n) (S.id _))

lemma resolution_ses {f : A.Hom B} {g : B.Hom C} (h : Coeff.LocalSES S f g) :
    Cx.SES (S.η.powers.total.mapX f).atX (S.η.powers.total.mapX g).atX :=
  S.η.powers.total_ses f g (fun n => S.G_ses (S.power_lses h n) (S.id _))

end Site
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
