module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Tower
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Killed

/-! # Adic systems of sheaves and their cohomology -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory

/-- Inverse system of sheaves, level n killed by ℓ^(n+1). -/
structure Adic (ℓ : ℕ) (S : Site) (X : Spc) where
  obj : ℕ → Sh S X
  step (n : ℕ) : (obj (n+1)).Hom (obj n)
  killed (n : ℕ) : (obj n).Killed (ℓ ^ (n+1))

namespace Adic

variable {ℓ : ℕ} {S : Site} {X Y Z : Spc} (A B C : Adic ℓ S X)

@[ext]
structure Hom where
  app (n : ℕ) : (A.obj n).Hom (B.obj n)
  comm (n : ℕ) : (B.step n).comp (app _) = (app n).comp (A.step n)

@[ext]
structure Pair where
  app (n : ℕ) : (A.obj n).Pair (B.obj n) (C.obj n)
  comm (n : ℕ) : (app (n+1)).Comm (app n) (A.step n) (B.step n) (C.step n)

@[simps]
def id : A.Hom A where
  app _ := Sh.id _
  comm _ := rfl

variable {A B C} {A' B' C' : Adic ℓ S X}

lemma Hom.comm_pt (f : A.Hom B) (n p x) :
    (B.step n).pt p ((f.app _).pt p x) = (f.app n).pt p ((A.step n).pt p x) :=
  congrArg (fun g => g.pt p x) (f.comm n)

@[simps]
def Hom.comp (g : B.Hom C) (f : A.Hom B) : A.Hom C where
  app n := (g.app n).comp (f.app n)
  comm n := by ext; simp [comm_pt]

instance : Zero (A.Hom B) := ⟨⟨0, fun _ => by ext; simp⟩⟩
instance : Add (A.Hom B) :=
  ⟨fun f g => ⟨f.app + g.app, fun _ => by ext; simp [Hom.comm_pt]⟩⟩
instance : Neg (A.Hom B) :=
  ⟨fun f => ⟨-f.app, fun _ => by ext; simp [Hom.comm_pt]⟩⟩

instance : AddCommGroup (A.Hom B) where
  add_assoc a b c := Hom.ext (add_assoc a.app b.app c.app)
  zero_add a := Hom.ext (zero_add a.app)
  add_zero a := Hom.ext (add_zero a.app)
  add_comm a b := Hom.ext (add_comm a.app b.app)
  neg_add_cancel a := Hom.ext (neg_add_cancel a.app)
  nsmul := nsmulRec
  zsmul := zsmulRec

@[simp] lemma Hom.zero_app (n) : (0 : A.Hom B).app n = 0 := rfl
@[simp] lemma Hom.add_app (f g : A.Hom B) (n) : (f + g).app n = f.app n + g.app n := rfl
@[simp] lemma Hom.neg_app (f : A.Hom B) (n) : (-f).app n = -f.app n := rfl

def Pair.Comm (p : A.Pair B C) (p' : A'.Pair B' C')
    (f : A.Hom A') (g : B.Hom B') (h : C.Hom C') : Prop :=
  ∀ n, (p.app n).Comm (p'.app n) (f.app n) (g.app n) (h.app n)

variable {p : A.Pair B C} {p' : A'.Pair B' C'} {f : A.Hom A'} {g : B.Hom B'} {h : C.Hom C'}

/-! ## Pullback -/

variable (A) in
@[instance_reducible]
def pull (u : Y ⟶ X) : Adic ℓ S Y where
  obj n := (A.obj n).pull u
  step n := (A.step n).pull u
  killed n := (A.killed n).pull u

def Hom.pull (f : A.Hom B) (u : Y ⟶ X) : (A.pull u).Hom (B.pull u) where
  app n := (f.app n).pull u
  comm n := congrArg (fun h => h.pull u) (f.comm n)

def Pair.pull (p : A.Pair B C) (u : Y ⟶ X) :
    (A.pull u).Pair (B.pull u) (C.pull u) where
  app n := (p.app n).pull u
  comm n q := p.comm n (q.map u)

/-! ## Stalks -/

variable (A) in
@[instance_reducible]
def pt (q : S.Pt X) : Tower ℓ where
  obj n := (A.obj n).pt q
  step n := (A.step n).pt q
  killed n := A.killed n q

def Hom.pt (f : A.Hom B) (q : S.Pt X) : (A.pt q).Hom (B.pt q) where
  app n := (f.app n).pt q
  comm n := f.comm_pt n q

def Pair.pt (p : A.Pair B C) (q : S.Pt X) : (A.pt q).Pair (B.pt q) (C.pt q) where
  app n := (p.app n).pt q
  comm n := p.comm n q

lemma Pair.Comm.pt (c : p.Comm p' f g h) (q) :
    (p.pt q).Comm (p'.pt q) (f.pt q) (g.pt q) (h.pt q) :=
  fun n => c n q

/-! ## Constant systems -/

section

variable (S X) {T U V : Tower ℓ}

@[instance_reducible]
def const (T : Tower ℓ) : Adic ℓ S X where
  obj n := Sh.const S X (T.obj n)
  step n := Sh.constMap S X (T.step n)
  killed n _ := T.killed n

def constMap (f : T.Hom U) : (const S X T).Hom (const S X U) where
  app n := Sh.constMap S X (f.app n)
  comm n := Sh.Hom.ext (funext fun _ => AddMonoidHom.ext (f.comm n))

def constPair (p : T.Pair U V) : (const S X T).Pair (const S X U) (const S X V) where
  app n := Sh.constPair S X (p.app n)
  comm n _ := p.comm n

lemma const_pt (q) : (const S X T).pt q = T := rfl

lemma constMap_pt (f : T.Hom U) (q) : (constMap S X f).pt q = f := rfl

lemma constPair_pt (p : T.Pair U V) (q) : (constPair S X p).pt q = p := rfl

variable {X}

lemma pull_const (u : Y ⟶ X) : (const S X T).pull u = const S Y T := rfl

end

/-! ## Cohomology -/

variable (A)

@[instance_reducible]
def H (i : ℕ) : Tower ℓ where
  obj n := (A.obj n).H i
  step n := (A.step n).H i
  killed n := (A.killed n).H i

def pullH (u : Y ⟶ X) (i) : (A.H i).Hom ((A.pull u).H i) where
  app n := (A.obj n).pullH u i
  comm n x := ((A.step n).pullH u i x).symm

lemma pullH_id (i) : A.pullH (𝟙 _) i = Tower.id _ := by
  ext n x
  exact (A.obj n).pullH_id i x

lemma pullH_pullH (u : Y ⟶ X) (v : Z ⟶ Y) (i) :
    ((A.pull u).pullH v i).comp (A.pullH u i) = A.pullH (v ≫ u) i := by
  ext n x
  exact (A.obj n).pullH_pullH u v i x

lemma pullH_app (u : Y ⟶ X) (i n) :
    (A.pullH u i).app n = (A.obj n).pullH u i := rfl

variable {A}

def Hom.H (f : A.Hom B) (i) : (A.H i).Hom (B.H i) where
  app n := (f.app n).H i
  comm n x := by
    have e := congrArg (fun g => g.H i) (f.comm n)
    simp only [Sh.Hom.comp_H] at e
    exact DFunLike.congr_fun e x

lemma Hom.H_app (f : A.Hom B) (i n) : (f.H i).app n = (f.app n).H i := rfl

lemma id_H (i) : A.id.H i = Tower.id _ :=
  Tower.Hom.ext (funext fun _ => Sh.id_H i)

lemma Hom.comp_H (g : B.Hom C) (f : A.Hom B) (i) :
    (g.comp f).H i = (g.H i).comp (f.H i) :=
  Tower.Hom.ext (funext fun n => Sh.Hom.comp_H (g.app n) (f.app n) i)

lemma Hom.zero_H (i) : (0 : A.Hom B).H i = 0 :=
  Tower.Hom.ext (funext fun _ => Sh.Hom.zero_H i)

lemma Hom.add_H (f g : A.Hom B) (i) : (f+g).H i = f.H i + g.H i :=
  Tower.Hom.ext (funext fun n => Sh.Hom.add_H (f.app n) (g.app n) i)

lemma Hom.pullH (f : A.Hom B) (u : Y ⟶ X) (i) :
    (B.pullH u i).comp (f.H i) = ((f.pull u).H i).comp (A.pullH u i) := by
  ext n x
  exact (f.app n).pullH u i x

variable {i j k : ℕ}

def Pair.cup (p : A.Pair B C) (e : i+j=k) : (A.H i).Pair (B.H j) (C.H k) where
  app n := (p.app n).cup e
  comm n := (p.comm n).cup e

lemma Pair.cup_app (p : A.Pair B C) (e : i+j=k) (n) :
    (p.cup e).app n = (p.app n).cup e := rfl

lemma Pair.Comm.cup (c : p.Comm p' f g h) (e : i+j=k) :
    (p.cup e).Comm (p'.cup e) (f.H i) (g.H j) (h.H k) :=
  fun n => (c n).cup e

lemma Pair.pullH (p : A.Pair B C) (u : Y ⟶ X) (e : i+j=k) :
    (p.cup e).Comm ((p.pull u).cup e) (A.pullH u i) (B.pullH u j) (C.pullH u k) :=
  fun n => (p.app n).pullH u e

/-! ## Sections -/

variable (A)

@[instance_reducible]
def gamma : Tower ℓ where
  obj n := (A.obj n).gammaObj
  step n := (A.step n).gamma
  killed n := (A.killed n).gamma

def gammaPt (q : S.Pt X) : A.gamma.Hom (A.pt q) where
  app _ := .mk' (fun x => x.1 q) (fun _ _ => rfl)
  comm _ _ := rfl

def gammaPull (u : Y ⟶ X) : A.gamma.Hom (A.pull u).gamma where
  app n := (A.obj n).gammaPull u
  comm _ _ := rfl

def enter : A.gamma.Hom (A.H 0) where
  app n := (A.obj n).enter
  comm n := (A.step n).H_enter

lemma pullH_enter (u : Y ⟶ X) :
    (A.pullH u 0).comp A.enter = (A.pull u).enter.comp (A.gammaPull u) :=
  Tower.Hom.ext (funext fun n => AddMonoidHom.ext ((A.obj n).pullH_enter u))

variable {A}

def Hom.gamma (f : A.Hom B) : A.gamma.Hom B.gamma where
  app n := (f.app n).gamma
  comm n x := Subtype.ext (funext fun p => f.comm_pt n p (x.1 p))

lemma Hom.H_enter (f : A.Hom B) :
    (f.H 0).comp A.enter = B.enter.comp f.gamma :=
  Tower.Hom.ext (funext fun n => AddMonoidHom.ext (f.app n).H_enter)

def Pair.gamma (p : A.Pair B C) : A.gamma.Pair B.gamma C.gamma where
  app n := (p.app n).gamma
  comm n x y := Subtype.ext (funext fun q => p.comm n q (x.1 q) (y.1 q))

lemma Pair.cup_enter (p : A.Pair B C) :
    p.gamma.Comm (p.cup rfl) A.enter B.enter C.enter :=
  fun n x y => ((p.app n).cup_enter x y).symm

def gammaConst (S : Site) (X : Spc) (T : Tower ℓ) : T.Hom (const S X T).gamma where
  app _ := .mk' (fun x => ⟨fun _ => x, Sh.const_mem S (𝟙 X) x⟩) (fun _ _ => rfl)
  comm _ _ := rfl

/-! ## Exact sequences -/

def Hom.Injective (f : A.Hom B) := ∀ n, (f.app n).Injective
def Hom.Surjective (f : A.Hom B) := ∀ n, (f.app n).Surjective
def Hom.Bijective (f : A.Hom B) := ∀ n, (f.app n).Bijective
def Exact (f : A.Hom B) (g : B.Hom C) := ∀ n, Sh.Exact (f.app n) (g.app n)
def SES (f : A.Hom B) (g : B.Hom C) := ∀ n, Sh.SES (f.app n) (g.app n)

lemma Hom.Bijective.H {f : A.Hom B} (hf : f.Bijective) (i) : (f.H i).Bijective :=
  fun n => (hf n).H i

namespace SES

variable {f : A.Hom B} {g : B.Hom C} (s : SES f g)
include s

lemma pt (q) : Tower.SES (f.pt q) (g.pt q) :=
  fun n => s n q

lemma pullSES (u : Y ⟶ X) : SES (f.pull u) (g.pull u) :=
  fun n => (s n).pullSES u

def δ (i : ℕ) : (C.H i).Hom (A.H (i+1)) where
  app n := (s n).δ i
  comm n x :=
    ((s (n+1)).naturality (s n) (A.step n) (B.step n) (C.step n)
      (f.comm n).symm (g.comm n).symm i x).symm

lemma injective : (f.H 0).Injective := fun n => (s n).injective

lemma exact_right (i) : Tower.Exact (g.H i) (s.δ i) :=
  fun n => (s n).exact_right i

lemma exact_left (i) : Tower.Exact (s.δ i) (f.H (i+1)) :=
  fun n => (s n).exact_left i

lemma exact_middle (i) : Tower.Exact (f.H i) (g.H i) :=
  fun n => (s n).exact_middle i

lemma pullH (u : Y ⟶ X) (i) :
    (A.pullH u _).comp (s.δ i) = ((s.pullSES u).δ i).comp (C.pullH u i) := by
  ext n x
  exact (s n).pullH u i x

lemma naturality {f' : A'.Hom B'} {g' : B'.Hom C'} (s' : SES f' g')
    (a : A.Hom A') (b : B.Hom B') (c : C.Hom C')
    (ha : f'.comp a = b.comp f) (hb : g'.comp b = c.comp g)
    (i) : (s'.δ i).comp (c.H i) = (a.H _).comp (s.δ i) := by
  ext n x
  exact (s n).naturality (s' n) (a.app n) (b.app n) (c.app n)
    (congrArg (fun k => k.app n) ha) (congrArg (fun k => k.app n) hb) i x

end SES

end Adic

/-! ## ℤℓ -/

namespace Tower

def scalarStep (ℓ n : ℕ) :
    Ab.residue (ℓ^(n+1+1)) →+* Ab.residue (ℓ^(n+1)) :=
  Ab.residueCast (pow_dvd_pow _ (Nat.le_succ _))

@[instance_reducible]
def scalar (ℓ : ℕ) : Tower ℓ where
  obj n := Ab.residue (ℓ^(n+1))
  step n := (scalarStep ℓ n).toAddMonoidHom
  killed _ := Ab.killed_residue

variable (ℓ : ℕ)

def scalarOne : (scalar ℓ).lim where
  val _ := (1 : Ab.residue _)
  compat n := map_one (scalarStep ℓ n)

def scalarMul : (scalar ℓ).Pair (scalar ℓ) (scalar ℓ) where
  app n := @AddMonoidHom.mul (Ab.residue (ℓ^(n+1))) _
  comm n := map_mul (scalarStep ℓ n)

lemma finiteLevels_scalar [NeZero ℓ] : (scalar ℓ).FiniteLevels :=
  fun _ => inferInstanceAs <| Finite (Ab.residue _)

end Tower

namespace Adic

variable (ℓ : ℕ) (S : Site) (X : Spc)

abbrev unit := const S X (Tower.scalar ℓ)

def unitMul : (unit ℓ S X).Pair (unit ℓ S X) (unit ℓ S X) :=
  constPair S X (Tower.scalarMul ℓ)

def unitOne : (unit ℓ S X).gamma.lim where
  val _ := Sh.residueUnit S X _
  compat n := Sh.residueCast_unit S X (pow_dvd_pow ℓ (Nat.le_succ (n+1)))

lemma unitMul_app (n) :
    (unitMul ℓ S X).app n = Sh.residueMul S X _ := rfl

variable {ℓ S X} {Y : Spc}

def action (A : Adic ℓ S X) : (unit ℓ S X).Pair A A where
  app n := (A.killed n).action
  comm n := (A.killed (n+1)).comm_action (pow_dvd_pow _ (Nat.le_succ _)) (A.killed n) (A.step n)

variable {A B : Adic ℓ S X}

lemma pull_action (u : Y ⟶ X) : A.action.pull u = (A.pull u).action :=
  Pair.ext (funext fun n => (A.killed n).pull_action u)

lemma Hom.comm_action (f : A.Hom B) :
    A.action.Comm B.action (Adic.id _) f f :=
  fun n => (A.killed n).comm_action_same (B.killed n) (f.app n)

lemma action_unit : (unit ℓ S X).action = unitMul ℓ S X :=
  Pair.ext (funext fun _ => Sh.action_residue)

end Adic

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
