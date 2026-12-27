module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Fabric.DoublePatch.High
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Fabric.Flip
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Fabric.Trapeze

/-!
# Projection diagram maps
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Plate BSD.Common BSD.Common.Sch CategoryTheory Filter Topology

namespace BSD.P6.PathMark.Fabric

variable {X Z : QP ℚ} {F G H : Fabric X}
  {q : X ⟶ Z} {ℓ : X ⟶ Plane} {j : X ⟶ X}
  {c : Z.space.AffChart} {x : X.space.All}

namespace DoublePatch

variable (d : DoublePatch q ℓ j) {i k : Bool} (v : View q ℓ d.eta c i)

/-- The polished push. -/
abbrev base (q : X ⟶ Z) (F : Fabric X) := (F.push q).polish

abbrev back (q : X ⟶ Z) (F : Fabric X) := (base q F).pull q
abbrev upper (ℓ : X ⟶ Plane) (F : Fabric X) := F.twist (twistLine ℓ)
abbrev lower (ℓ : X ⟶ Plane) (F : Fabric X) := F.twist (twistLine ℓ)⁻¹

def baseFun (q : X ⟶ Z) : Fabric X ⥤ Fabric Z := pushing q ⋙ polishing Z
def backFun (q : X ⟶ Z) := baseFun q ⋙ pulling q

def evalBack (q : X ⟶ Z) : backFun q ⟶ 𝟭 (Fabric X) where
  app F := F.polishedEval q
  naturality _ _ f := polishedEval_nat q f

def coord (ℓ : X ⟶ Plane) (i : Bool) (F : Fabric X) : F ⟶ upper ℓ F :=
  ⟨fun x ↦ u ℓ i x • LinearMap.id,fun h ↦ F.scale_in (u_reg ..) h⟩

def uncoord (ℓ : X ⟶ Plane) (i : Bool) (F : Fabric X) : lower ℓ F ⟶ F :=
  ⟨fun x ↦ u ℓ i x • LinearMap.id, by
    intro v x h
    have := F.scale_shift (u_reg ℓ i x) h
    simpa only [inv_mul_cancel,valid_twist,Scale.frm_one,inv_one,one_smul] using! this⟩

theorem coord_nat (ℓ : X ⟶ Plane) (i) (f : F ⟶ G) :
    f ≫ coord ℓ i G = coord ℓ i F ≫ f.twist _ :=
  hom_ext fun x y ↦ (map_smul (f.atPt x) (u ℓ i x) y).symm

private theorem projected {y : Z.space.All} {x : X.space.All}
    (v : (F.push q).Raw) (e : q.hom.allApp x = y) :
    v y ⟨x,e⟩ = F.unpack q v x := by cases e; rfl

def flippedRaw (F : Fabric X) :
    (F.push q).pull q ⟶ F.pull j :=
  pullOut q (fun x ↦ {
    toFun y := y ⟨_,d.q_app x⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
  }) (by
    intro x v h
    rw [←d.q_app x] at h
    refine (F.pull j).cong (F.valid_rebase j (unpack_valid h)) ?_
    exact .of_forall fun y ↦ (projected v (d.q_app y)).symm)

def flipped (F : Fabric X) : back q F ⟶ F.pull j :=
  (F.push q).glean.pull q ≫ d.flippedRaw F

theorem flipped_nat (f : F ⟶ G) :
    (backFun q).map f ≫ d.flipped G = d.flipped F ≫ f.pull j := by
  rw [flipped,flipped]
  change (((f.push q).polish ≫ (G.push q).glean).pull q ≫ d.flippedRaw G) = _
  rw [polish_glean]; rfl

theorem flipped_local (s : (base q F).Sect c) :
    (d.flipped F).sect v.d ((base q F).pullSect v.maps s) =
      F.pullSect (d.map_flip v) (F.localizeAt v.maps ((F.push q).glean.sect c s)) :=
  Sect.ext fun x hx ↦ by
    rw [val_sect,act_apply,val_pull _ _ hx,val_pull _ _ hx,
      val_local _ _ ((d.region_app v x).mpr hx)]
    exact projected (((F.push q).glean.sect c s).val) (d.q_app x)

theorem eval_local (s : (base q F).Sect c) :
    (F.polishedEval q).sect v.d ((base q F).pullSect v.maps s) =
      F.localizeAt v.maps ((F.push q).glean.sect c s) :=
  Sect.ext fun x hx ↦ by
    rw [val_sect,act_apply,val_pull _ _ hx,val_local _ _ hx]
    rfl

private theorem eta_reg (x) : Scale.Reg (twistLine ℓ ^ 2) d.eta x := by
  obtain ⟨c,hx,_⟩ := AffChart.exists_region (x := q.hom.allApp x) (P := fun _ ↦ True) (by simp)
  obtain ⟨i,r⟩ := psVal_cover (ℓ.hom.allApp x)
  let v := d.view c i
  have h := (v.region x).mpr ⟨hx,r⟩
  refine ((AlgAt.mul ((u_reg ℓ i x).pow 2) (v.d.algAt h v.e))).congr ?_
  filter_upwards [v.d.region_mem h] with y hy
  rw [Pi.mul_apply,Pi.mul_apply,Pi.mul_apply,Pi.pow_apply,v.value_e y hy,mul_assoc,
    mul_div_cancel₀ _ (pow_ne_zero 2 (v.ne hy))]

def window (F : Fabric X) : lower ℓ F ⟶ upper ℓ F :=
  ⟨fun x ↦ d.eta x • LinearMap.id, by
    intro v x h
    have := F.scale_shift (d.eta_reg x) h
    rw [sq,←mul_assoc,inv_mul_cancel,one_mul] at this
    exact this⟩

theorem window_nat (f : F ⟶ G) :
    f.twist _ ≫ d.window G = d.window F ≫ f.twist _ :=
  hom_ext fun x y ↦ (map_smul (f.atPt x) (d.eta x) y).symm

def backMap (q : X ⟶ Z) {F G : Fabric X} (f : F ⟶ G) : back q F ⟶ back q G :=
  (backFun q).map f

theorem back_coord (q : X ⟶ Z) (ℓ : X ⟶ Plane) (i) (f : F ⟶ G) :
    backMap q f ≫ backMap q (coord ℓ i G) =
      backMap q (coord ℓ i F) ≫ backMap q (f.twist _) := by
  exact ((backFun q).map_comp ..).symm.trans ((congrArg (backFun q).map (coord_nat ℓ i f)).trans
    ((backFun q).map_comp ..))

def edgePart (q : X ⟶ Z) (ℓ : X ⟶ Plane) (F : Fabric X) (i k : Bool) :
    lower ℓ (back q F) ⟶ back q (upper ℓ F) :=
  uncoord ℓ i (back q F) ≫ backMap q (coord ℓ k F)

private theorem edgePart_nat (q : X ⟶ Z) (ℓ : X ⟶ Plane) (f : F ⟶ G) (i k) :
    (backMap q f).twist _ ≫ edgePart q ℓ G i k =
      edgePart q ℓ F i k ≫ backMap q (f.twist _) := by
  have h : (backMap q f).twist _ ≫ uncoord ℓ i _ =
      uncoord ℓ i _ ≫ backMap q f :=
    hom_ext fun x y ↦ (map_smul ((backMap q f).atPt x) (u ℓ i x) y).symm
  rw [edgePart,edgePart,←Category.assoc,h,Category.assoc,back_coord,Category.assoc]

def diff {F G : Fabric X} (a b : F ⟶ G) : F ⟶ G :=
  ⟨fun x ↦ a.atPt x - b.atPt x,fun h ↦ G.sub (a.valid h) (b.valid h)⟩

private theorem diff_sq {K : Fabric X} (f : F ⟶ G) (g : H ⟶ K)
    {a b : F ⟶ H} {a' b' : G ⟶ K}
    (p : f ≫ a' = a ≫ g) (r : f ≫ b' = b ≫ g) :
    f ≫ diff a' b' = diff a b ≫ g :=
  hom_ext fun x y ↦ by
    change (f ≫ a').atPt x y - (f ≫ b').atPt x y =
      g.atPt x (a.atPt x y - b.atPt x y)
    rw [p,r,map_sub]; rfl

def edge (q : X ⟶ Z) (ℓ : X ⟶ Plane) (F : Fabric X) :
    lower ℓ (back q F) ⟶ back q (upper ℓ F) :=
  diff (edgePart q ℓ F false true) (edgePart q ℓ F true false)

def Drawn (F : Fabric X) : Prop :=
  Trapeze (edge q ℓ F) ((upper ℓ F).polishedEval q) (d.flipped (upper ℓ F))
    ((d.window F).pull j)

universe s t

theorem stitches {C : Type s} [Category.{t} C] (V : C ⥤ Fabric X)
    (h : ∀ i, d.Drawn (V.obj i)) :
    let U := V ⋙ twisting (twistLine ℓ)
    ∃ M : C ⥤ Fabric X, (∀ i, (M.obj i).Ribbon) ∧
      Stitch M (U ⋙ backFun q) U ∧
      Stitch (V ⋙ backFun q ⋙ twisting (twistLine ℓ)⁻¹) M
        (V ⋙ twisting (twistLine ℓ)⁻¹ ⋙ pulling j) := by
  intro U
  let a : V ⋙ backFun q ⋙ twisting (twistLine ℓ)⁻¹ ⟶ U ⋙ backFun q :=
    ⟨fun i ↦ edge q ℓ (V.obj i),fun _ _ f ↦ diff_sq _ _
      (edgePart_nat q ℓ (V.map f) false true) (edgePart_nat q ℓ (V.map f) true false)⟩
  let g : U ⋙ backFun q ⟶ U := Functor.whiskerLeft U (evalBack q)
  let k : U ⋙ backFun q ⟶ U ⋙ pulling j :=
    ⟨fun i ↦ d.flipped (U.obj i),fun _ _ f ↦ d.flipped_nat (U.map f)⟩
  let t : V ⋙ twisting (twistLine ℓ)⁻¹ ⟶ U :=
    ⟨fun i ↦ d.window (V.obj i),fun _ _ f ↦ d.window_nat (V.map f)⟩
  exact trapeze_stitch a g k (Functor.whiskerRight t (pulling j)) h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Fabric.DoublePatch
