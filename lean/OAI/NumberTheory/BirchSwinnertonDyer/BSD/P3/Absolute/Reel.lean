module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Negative

/-!
# Operators on the ledger: operations from coefficients; restrictions
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Set _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Absolute
open P2 SharedCat
open scoped Cut Classical
universe v u
variable {I : Type} {p : Nat.Primes}

open scoped FastTower FastRoll

section
variable {C : Type u} [Category.{v} C]

namespace Ledger
variable {α : Type} [Preorder α]

/-- An operator on a ledger. Products act on the left. -/
structure Op (B : Ledger I p α C) where
  app (P D) : B.obj P D ⟶ B.obj P D
  nat {P Q D E} (h : P ≤ Q) (k : D ≤ E) :
    B.tr h k ≫ app Q E = app P D ≫ B.tr h k

namespace Op

attribute [reassoc] nat

section
variable {B : Ledger I p α C}

lemma ext {f g : B.Op} (h : ∀ P D, f.app P D = g.app P D) : f = g := by
  cases f; cases g; congr 1; exact funext fun _ => funext (h _)

instance : One B.Op := ⟨⟨fun _ _ => 𝟙 _, fun _ _ => by simp⟩⟩

instance : Mul B.Op :=
  ⟨fun f g => ⟨fun P D => g.app P D ≫ f.app P D,
    fun _ _ => by rw [nat_assoc,nat,Category.assoc]⟩⟩

lemma one (P D) : (1 : B.Op).app P D = 𝟙 _ := rfl

lemma mul (f g : B.Op) (P D) :
    (f*g).app P D = g.app P D ≫ f.app P D := rfl

instance : Monoid B.Op where
  one_mul _ := ext (fun _ _ => Category.comp_id _)
  mul_one _ := ext (fun _ _ => Category.id_comp _)
  mul_assoc _ _ _ := ext (fun _ _ => (Category.assoc ..).symm)

lemma ideal [Abelian C] (f : B.Op) (P D e) :
    (B.ideal P D e).push (f.app P D) ≤ B.ideal P D e := by
  rw [← B.image_inc, ← Subobject.image_comp, f.nat, Subobject.image_comp]
  exact Subobject.push_le_image ..

end

variable {B : Ledger I p (Stop p) C} (f g : B.Op)
variable [HasCountableLimits C]

def tower (P D) : B.tower P D ⟶ B.tower P D where
  app n := f.app (P.stage n.unop) D
  naturality _ _ _ := f.nat ..

def finish : B.finish.Op where
  app P D := limMap (f.tower P D)
  nat h k := by
    have eq : B.tot h k ≫ f.tower _ _ = f.tower _ _ ≫ B.tot h k :=
      NatTrans.ext (funext fun _ => f.nat (Row.stage_le h _) k)
    exact (lim.map_comp _ _).symm.trans ((congrArg lim.map eq).trans (lim.map_comp _ _))

@[reassoc] lemma finish_π (P D n) :
    f.finish.app P D ≫ B.π P D n = B.π P D n ≫ f.app (P.stage n) D :=
  limMap_π (f.tower P D) (.op n)

lemma finish_one : (1 : B.Op).finish = 1 :=
  ext (fun _ _ => B.finish_ext (fun _ => by
    rw [finish_π,one,one,Category.id_comp,Category.comp_id]))

lemma finish_mul : (f*g).finish = f.finish*g.finish :=
  ext (fun _ _ => B.finish_ext (fun _ => by
    rw [finish_π,mul,mul,Category.assoc,finish_π,finish_π_assoc]))

variable [Fintype I] [HasFilteredColimitsOfSize.{0,0} C] (τ : Prop)

def film (P D) : B.film τ P D ⟶ B.film τ P D where
  app n := f.finish.app P (Day τ P D n)
  naturality _ _ _ := f.finish.nat ..

def roll : (B.roll τ).Op where
  app P D := colimMap (f.film τ P D)
  nat h k := by
    have eq : B.pan τ h k ≫ f.film τ _ _ = f.film τ _ _ ≫ B.pan τ h k :=
      NatTrans.ext (funext fun _ => f.finish.nat h (next_tr τ h k _))
    exact (colim.map_comp _ _).symm.trans ((congrArg colim.map eq).trans (colim.map_comp _ _))

@[reassoc] lemma ι_roll (P D n) :
    B.ι τ P D n ≫ (f.roll τ).app P D = f.finish.app P (Day τ P D n) ≫ B.ι τ P D n :=
  ι_colimMap (f.film τ P D) n

@[reassoc] lemma start_roll (P D) :
    B.start τ P D ≫ (f.roll τ).app P D = f.finish.app P D ≫ B.start τ P D := by
  rw [start,Category.assoc,ι_roll,nat_assoc]

lemma roll_one : (1 : B.Op).roll τ = 1 :=
  ext (fun _ _ => B.roll_ext (fun _ => by
    rw [ι_roll,finish_one,one,one,Category.id_comp,Category.comp_id]))

lemma roll_mul : (f*g).roll τ = f.roll τ*g.roll τ :=
  ext (fun _ _ => B.roll_ext (fun _ => by
    rw [ι_roll,finish_mul,mul,mul,Category.assoc,ι_roll_assoc,ι_roll]))

variable [Abelian C] [SubobjectComplete C]

lemma dust {P : Runs I p} {i j : I} (hi : i ∈ P.active) (hj : j ∈ P.active)
    {W : Coloring} (D) (X Y : Tile p W) (r) :
    (B.dust τ P D i j X Y r).push ((f.roll τ).app P D) ≤ B.dust τ P D i j X Y r := by
  rw [Ledger.dust,Subobject.push_iSup]
  refine iSup_mono (fun n => ?_)
  rw [← Subobject.push_comp,ι_roll,Subobject.push_comp]
  apply Subobject.push_mono
  exact Subobject.push_le_iff_le_pull.mpr ((B.thread_rim hi hj).le
    ((B.thread_rim hi hj).pull (f.tower _ _)) (fun _ =>
    Subobject.push_le_iff_le_pull.mp (B.rad_of_push B le_rfl hi hj _
      (fun _ _ => f.ideal ..))))

end Op
end Ledger
end

open Mobile
variable {J : Finset ℝ} {s t u : Faces J} {W V U : Coloring}
variable {a : ℝ → Tile p W} {b : ℝ → Tile p V} {c : ℝ → Tile p U}

namespace Negative
variable {C : Type u} [Category.{v} C] [HasCountableLimits C] [HasFilteredColimitsOfSize.{0,0} C]
variable [Abelian C] [SubobjectComplete C] [LengthInf C]
variable [Fintype I] {A : C} {τ : Prop} {P Q R : Runs I p}
variable (N : Negative J I p τ A)

/-- Action and restriction in one. -/
def fire (f : N.B.Op) (h : P ≤ Q) : N.X P ⟶ N.X Q :=
  (f.roll τ).app P _ ≫ N.r h

@[reassoc] lemma fire_two (f g : N.B.Op) (h : P ≤ Q) (k : Q ≤ R) :
    N.fire f h ≫ N.fire g k = N.fire (g*f) (h.trans k) := by
  rw [fire,fire,fire,Ledger.Op.roll_mul,Ledger.Op.mul,
    Category.assoc,Ledger.Op.nat_assoc,Ledger.tr_comp,Category.assoc]

lemma fire_one (h : P ≤ Q) : N.fire 1 h = N.r h := by
  rw [fire, Ledger.Op.roll_one,Ledger.Op.one,Category.id_comp]

lemma fly_fit (f : N.B.Op) (h : Raid s a t b) :
    (N.shutter s a).Fits (N.shutter t b) (N.fire f (N.raid h)) := by
  obtain ⟨v,w,x⟩ := h.same
  apply N.fits_of _ h.le
  intro i hi j hj _ g
  refine ⟨(WeilGroup.deck w).R * g, ?_⟩
  rw [fire,Subobject.push_comp]
  refine (Subobject.push_mono _ (f.dust τ (N.here hi) (N.here hj) _ _ _ _)).trans
    ((N.B.dust_forward _ _ (N.here hi) (N.here hj)).trans ?_)
  rw [x i hi,x j hj]
  unfold shift project
  rw [Ledger.dust_shift]
  exact N.B.dust_pull v

end Negative
end BSD.P3.Absolute

end OAI.NumberTheory.BirchSwinnertonDyer
