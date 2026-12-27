module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.AtlanticObj

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound BSD.Depth
open Filter
namespace BSD.P4.Atlantic

universe v u₀
variable {C : Type u₀} [Category.{v} C] [Preadditive C] [RankCat C] {V : Type}


open Wide Laurent

variable {o : V} {h : V → ℝ} {T : TameSys C} [T.Law] [T.RankComplete]
    {P : Pack C} [T.Packs P]
    {A B D : Atlantic o h T P} {s : Finset V} {a b c : Pole V}


def localSum (f : ∀ v, A.LA v ⟶ B.LA v) (s : Finset V) : A.locals s ⟶ B.locals s :=
  RCat.sigmaMap fun v : s => f v

/-- Preservation at a particular window. -/
def Preserves (f : ∀ v, A.LA v ⟶ B.LA v) (s : Finset V) (a b : Pole V)
    (hs : o ∈ s) : Prop :=
  A.incl s a hs ≫ localSum f s ≫ B.proj s b hs = 0

/-- Adelic diagram arrows, literal outside the distinguished place. -/
structure Hom (A B : Atlantic o h T P) where
  localMap (v : V) : A.LA v ⟶ B.LA v
  finiteMap (v : V) (hv : v ≠ o) : A.band v ⟶ B.band v
  match_local (v : V) (hv : v ≠ o) :
    (localMap v).mat =
      ((finiteMap v hv).laurent (A.coords.band v) (B.coords.band v)).mat
  almost : ∀ᶠ v in cofinite, ∀ hv, (finiteMap v hv).Allows 0 0
  large : ∀ᶠ s in atTop, ∀ hs, Preserves localMap s 0 0 hs

instance : Quiver (Atlantic o h T P) where
  Hom := Hom

section
variable (f f' : ∀ v, A.LA v ⟶ B.LA v) (g : ∀ v, B.LA v ⟶ D.LA v) (s)

@[simp] lemma localSum_id : localSum (fun v => 𝟙 (A.LA v)) s = 𝟙 _ :=
  RCat.sigmaMap_id

@[reassoc] lemma localSum_comp :
    localSum f s ≫ localSum g s = localSum (fun v => f v ≫ g v) s :=
  RCat.sigmaMap_comp ..

@[simp] lemma localSum_zero :
    localSum (fun v => (0 : A.LA v ⟶ B.LA v)) s = 0 :=
  RCat.sigmaMap_zero

lemma localSum_add :
    localSum (fun v => f v + f' v) s = localSum f s + localSum f' s :=
  RCat.sigmaMap_add ..

lemma localSum_neg :
    localSum (fun v => -f v) s = -(localSum f s) :=
  RCat.sigmaMap_neg ..

namespace Preserves
variable {f f' g s} {hs : o ∈ s}

lemma id : Preserves (fun v => 𝟙 (A.LA v)) s a a hs := by
  simp [Preserves]

@[reassoc] lemma factor_i (hf : Preserves f s a b hs) :
    (A.incl s a hs ≫ localSum f s ≫ B.ret s b hs) ≫ B.incl s b hs =
    A.incl s a hs ≫ localSum f s := by
  rw [← Category.assoc,Category.assoc]
  exact (B.splitting s b hs).factor_i _ (by rw [Category.assoc]; exact hf)

@[reassoc] lemma factor_p (hf : Preserves f s a b hs) :
    A.proj s a hs ≫ (A.sec s a hs ≫ localSum f s ≫ B.proj s b hs) =
    localSum f s ≫ B.proj s b hs :=
  (A.splitting s a hs).factor_p _ hf

lemma comp (hf : Preserves f s a b hs) (hg : Preserves g s b c hs) :
    Preserves (fun v => f v ≫ g v) s a c hs := by
  unfold Preserves at hg ⊢
  rw [← localSum_comp_assoc, ← Category.assoc, ← hf.factor_i, Category.assoc,hg,Limits.comp_zero]

lemma zero : Preserves (fun v => (0 : A.LA v ⟶ B.LA v)) s a b hs := by
  simp [Preserves]

lemma add (hf : Preserves f s a b hs) (hf' : Preserves f' s a b hs) :
    Preserves (fun v => f v + f' v) s a b hs := by
  unfold Preserves at *
  rw [localSum_add, Preadditive.add_comp, Preadditive.comp_add, hf,hf',add_zero]

lemma neg (hf : Preserves f s a b hs) :
    Preserves (fun v => -f v) s a b hs := by
  unfold Preserves at *
  simp [localSum_neg, hf]

lemma of_expand [T.AllObj] [T.AllMap]
    (e : ∀ ⦃p⦄ (_ : Covers s a p) (hp : A.wide.High p),
      A.expandAll s hp ≫ localSum f s ≫ B.proj s b hs = 0) :
    Preserves f s a b hs :=
  A.embed_ext s a hs fun hp g => by rw [A.embed_incl_assoc,e g,Limits.comp_zero]

end Preserves
end

@[ext] lemma hom_ext {f g : A ⟶ B} (e : ∀ v, f.localMap v = g.localMap v) : f = g := by
  have p : f.finiteMap = g.finiteMap := funext fun v => funext fun hv =>
    Band.Hom.laurent_injective (A.coords.band v) (B.coords.band v)
      (DSeq.hom_ext (by rw [← f.match_local, ← g.match_local,e]))
  cases f; cases g; cases p; cases funext e; rfl

instance : Category (Atlantic o h T P) where
  id A := {
    localMap := fun _ => 𝟙 _
    finiteMap := fun _ _ => 𝟙 _
    match_local := fun _ _ => by rw [Band.Hom.laurent_id]; rfl
    almost := .of_forall fun _ _ => .id _ le_rfl
    large := .of_forall fun _ _ => .id
  }
  comp f g := {
    localMap := fun v => f.localMap v ≫ g.localMap v
    finiteMap := fun v hv => f.finiteMap v hv ≫ g.finiteMap v hv
    match_local := fun v hv => by
      rw [MatSystem.mat_comp,f.match_local v hv,g.match_local v hv,
        ← Band.Hom.laurent_comp _ _ _]; rfl
    almost := f.almost.mp (g.almost.mono fun _ b a hv => (a hv).comp (b hv))
    large := f.large.mp (g.large.mono fun _ b a hs => (a hs).comp (b hs))
  }
  id_comp f := hom_ext fun _ => Category.id_comp _
  comp_id f := hom_ext fun _ => Category.comp_id _
  assoc f g h := hom_ext fun _ => Category.assoc ..

namespace Hom

def zero : A ⟶ B where
  localMap _ := 0
  finiteMap _ _ := 0
  match_local _ _ := by rw [Band.Hom.laurent_zero]; rfl
  almost := .of_forall fun _ _ => .zero ..
  large := .of_forall fun _ _ => .zero

def neg (f : A ⟶ B) : A ⟶ B where
  localMap v := -f.localMap v
  finiteMap v hv := -f.finiteMap v hv
  match_local v hv := by rw [MatSystem.mat_neg,f.match_local v hv,Band.Hom.laurent_neg]; rfl
  almost := f.almost.mono fun _ a hv => (a hv).neg
  large := f.large.mono fun _ a hs => (a hs).neg

def add (f g : A ⟶ B) : A ⟶ B where
  localMap v := f.localMap v + g.localMap v
  finiteMap v hv := f.finiteMap v hv + g.finiteMap v hv
  match_local v hv := by
    rw [MatSystem.mat_add,f.match_local v hv,g.match_local v hv,Band.Hom.laurent_add]; rfl
  almost := f.almost.mp (g.almost.mono fun _ b a hv => (a hv).add (b hv))
  large := f.large.mp (g.large.mono fun _ b a hs => (a hs).add (b hs))

def sub (f g : A ⟶ B) : A ⟶ B where
  localMap v := f.localMap v - g.localMap v
  finiteMap v hv := f.finiteMap v hv - g.finiteMap v hv
  match_local v hv := by
    rw [MatSystem.mat_sub,f.match_local v hv,g.match_local v hv,Band.Hom.laurent_sub]; rfl
  almost := f.almost.mp (g.almost.mono fun _ b a hv => (a hv).sub (b hv))
  large := f.large.mp (g.large.mono fun _ b a hs => by
    simpa only [sub_eq_add_neg] using (a hs).add (b hs).neg)
end Hom

section
local instance : Zero (A ⟶ B) := ⟨Hom.zero⟩
local instance : Add (A ⟶ B) := ⟨Hom.add⟩
local instance : Neg (A ⟶ B) := ⟨Hom.neg⟩
local instance homGroup : AddCommGroup (A ⟶ B) where
  zero := Hom.zero
  add := Hom.add
  neg := Hom.neg
  sub := Hom.sub
  nsmul := nsmulRec
  zsmul := zsmulRec
  zero_add _ := hom_ext fun _ => zero_add _
  add_zero _ := hom_ext fun _ => add_zero _
  add_assoc _ _ _ := hom_ext fun _ => add_assoc ..
  neg_add_cancel _ := hom_ext fun _ => neg_add_cancel _
  add_comm _ _ := hom_ext fun _ => add_comm ..
  sub_eq_add_neg _ _ := hom_ext fun _ => sub_eq_add_neg ..

instance : Preadditive (Atlantic o h T P) where
  add_comp _ _ _ _ _ _ := hom_ext fun _ => Preadditive.add_comp ..
  comp_add _ _ _ _ _ _ := hom_ext fun _ => Preadditive.comp_add ..

end

namespace Hom

variable (f f' : A ⟶ B) (g : B ⟶ D) (v : V) (hv : v ≠ o)

@[simp] lemma localMap_id :
    (𝟙 A : A ⟶ A).localMap v = 𝟙 _ := rfl

@[simp] lemma localMap_comp :
    (f ≫ g).localMap v = f.localMap v ≫ g.localMap v := rfl

@[simp] lemma localMap_zero :
    (0 : A ⟶ B).localMap v = 0 := rfl

@[simp] lemma localMap_add :
    (f + f').localMap v = f.localMap v + f'.localMap v := rfl

@[simp] lemma localMap_neg :
    (-f).localMap v = -f.localMap v := rfl

@[simp] lemma localMap_sub :
    (f - f').localMap v = f.localMap v - f'.localMap v := rfl

@[simp] lemma finiteMap_id :
    (𝟙 A : A ⟶ A).finiteMap v hv = 𝟙 _ := rfl

@[simp] lemma finiteMap_comp :
    (f ≫ g).finiteMap v hv = f.finiteMap v hv ≫ g.finiteMap v hv := rfl

@[simp] lemma finiteMap_zero :
    (0 : A ⟶ B).finiteMap v hv = 0 := rfl

@[simp] lemma finiteMap_add :
    (f + f').finiteMap v hv = f.finiteMap v hv + f'.finiteMap v hv := rfl

@[simp] lemma finiteMap_neg :
    (-f).finiteMap v hv = -f.finiteMap v hv := rfl

@[simp] lemma finiteMap_sub :
    (f - f').finiteMap v hv = f.finiteMap v hv - f'.finiteMap v hv := rfl

def locals (s : Finset V) : A.locals s ⟶ B.locals s :=
  localSum f.localMap s

@[reassoc (attr := simp)] lemma σι_locals (v : s) :
    RCat.σι _ v ≫ f.locals s = f.localMap v ≫ RCat.σι (fun w : s => B.LA w) v :=
  RCat.σι_map ..

@[reassoc (attr := simp)] lemma locals_σπ (v : s) :
    f.locals s ≫ RCat.σπ _ v = RCat.σπ _ v ≫ f.localMap v :=
  RCat.map_σπ ..

variable (s)

@[simp] lemma locals_id :
    (𝟙 A : A ⟶ A).locals s = 𝟙 _ := localSum_id ..

@[reassoc] lemma locals_comp :
    f.locals s ≫ g.locals s = (f ≫ g).locals s := localSum_comp ..

@[simp] lemma locals_zero :
    (0 : A ⟶ B).locals s = 0 := localSum_zero ..

lemma locals_add :
    (f+f').locals s = f.locals s + f'.locals s := localSum_add ..

lemma locals_neg :
    (-f).locals s = -(f.locals s) := localSum_neg ..

lemma locals_sub :
    (f-f').locals s = f.locals s - f'.locals s := RCat.sigmaMap_sub ..

end Hom

variable (v : V)
abbrev localFunctor : Atlantic o h T P ⥤ RCat T .L where
  obj A := A.LA v
  map f := f.localMap v

instance : (localFunctor (o:=o) (h:=h) (T:=T) (P:=P) v).Additive where
  map_add := rfl

abbrev finiteFunctor (hv : v ≠ o) : Atlantic o h T P ⥤ Band C where
  obj A := A.band v
  map f := f.finiteMap v hv

instance (hv : v ≠ o) : (finiteFunctor (h:=h) (T:=T) (P:=P) v hv).Additive where
  map_add := rfl

abbrev localsFunctor (s : Finset V) : Atlantic o h T P ⥤ RCat T .L where
  obj A := A.locals s
  map f := f.locals s
  map_id _ := Hom.locals_id ..
  map_comp _ _ := (Hom.locals_comp ..).symm

instance (s : Finset V) : (localsFunctor (o:=o) (h:=h) (T:=T) (P:=P) s).Additive where
  map_add := Hom.locals_add ..

variable {I : Type*} (m : Finset I) (f : I → (A ⟶ B))

lemma Hom.localMap_sum :
    (∑ i ∈ m, f i).localMap v = ∑ i ∈ m, (f i).localMap v :=
  (localFunctor v).map_sum ..

lemma Hom.finiteMap_sum (hv : v ≠ o) :
    (∑ i ∈ m, f i).finiteMap v hv = ∑ i ∈ m, (f i).finiteMap v hv :=
  (finiteFunctor v hv).map_sum ..

lemma Hom.locals_sum :
    (∑ i ∈ m, f i).locals s = ∑ i ∈ m, (f i).locals s :=
  (localsFunctor s).map_sum ..

end BSD.P4.Atlantic

end OAI.NumberTheory.BirchSwinnertonDyer
