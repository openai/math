module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Pics

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open CategoryTheory
set_option autoImplicit false

namespace GS

variable {R S : Type} [CommRing R] [CommRing S]
variable {X Y : Sch R} {G H G' H' : GS R} {f : R →+* S}

namespace Var

variable (a : G.Var X) (b : H.Var X)

/-- Morphism to the product. -/
def pair : X ⟶ G.space.prod H.space := Sch.prodLift a.mor b.mor

@[simp] lemma pair_app (x : X.pt f) :
    (pair a b).app f x = (a.app f x, b.app f x) := rfl

@[simp] lemma precomp_pair_fst :
    precomp (pair a b) (fst G H.space) = a := rfl

@[simp] lemma precomp_pair_snd :
    precomp (pair a b) (snd G.space H) = b := rfl

@[simp] lemma pair_fst_snd :
    pair (fst G H.space) (snd G.space H) = 𝟙 _ := rfl

lemma comp_pair (u : Y ⟶ X) :
    u ≫ pair a b = pair (precomp u a) (precomp u b) := rfl

def pairCls : (G.space.prod H.space).Pics →+ X.Pics := (pair a b).pullCls

variable (p : (G.space.prod H.space).Pics)

lemma pair_pullCls : (pair a b).pullCls p = pairCls a b p := rfl

@[simp] lemma pairCls_fst_snd : pairCls (fst G H.space) (snd G.space H) p = p :=
  Sch.id_pullCls p

@[simp] lemma pull_pairCls (u : Y ⟶ X) :
    u.pullCls (pairCls a b p) = pairCls (precomp u a) (precomp u b) p :=
  Sch.pullCls_pullCls u (pair a b) p

@[simp] lemma pairCls_pairCls (a' : G'.Var (G.space.prod H.space))
    (b' : H'.Var (G.space.prod H.space)) (p' : (G'.space.prod H'.space).Pics) :
    pairCls a b (pairCls a' b' p') =
      pairCls (precomp (pair a b) a') (precomp (pair a b) b') p' :=
  pull_pairCls a' b' p' (pair a b)

@[simp] lemma pairCls_pullCls (c : G'.Var (G.space.prod H.space)) (p' : G'.space.Pics) :
    pairCls a b (c.pullCls p') = (precomp (pair a b) c).pullCls p' :=
  pull_pullCls c (pair a b) p'

@[simp] lemma pullCls_pairCls (a : G.Var G'.space) (b : H.Var G'.space) (c : G'.Var X) :
    c.pullCls (pairCls a b p) = pairCls (precomp c.mor a) (precomp c.mor b) p :=
  pull_pairCls a b p c.mor

variable (f)

lemma bc_pair : (pair a b).bc f = pair (baseChange f a) (baseChange f b) := rfl

@[simp] lemma bcCls_pair (f : R →+* S) :
    X.bcCls f (pairCls a b p) =
      pairCls (baseChange f a) (baseChange f b) ((G.space.prod H.space).bcCls f p) :=
  Sch.bcCls_pullCls (pair a b) f p

end Var

open Var

def HPrimitive (G H : GS R) (p : (G.space.prod H.space).Pics) : Prop :=
  ∀ ⦃X : Sch R⦄ (a a' : G.Var X) (b : H.Var X),
    pairCls (a+a') b p = pairCls a b p + pairCls a' b p

def swapCls (G H : GS R) :=
  pairCls (Var.snd H.space G) (Var.fst H G.space)

@[simp] lemma pairCls_swap (a : G.Var X) (b : H.Var X) (p) :
    pairCls b a (swapCls G H p) = pairCls a b p := by simp [swapCls]

@[simp] lemma swapCls_swap (p) : swapCls H G (swapCls G H p) = p := by simp [swapCls]

lemma bcCls_swap (f : R →+* S) (p) :
    (H.space.prod G.space).bcCls f (swapCls G H p) =
      swapCls (G.bc f) (H.bc f) ((G.space.prod H.space).bcCls f p) :=
  bcCls_pair _ _ _ _

structure BiPrimitive (G H : GS R) (p : (G.space.prod H.space).Pics) : Prop where
  left : G.HPrimitive H p
  right : H.HPrimitive G (swapCls G H p)

/-- Domain for testing horizontal additivity. -/
abbrev rows (G H : GS R) := G.space.prod (G.space.prod H.space)

namespace Rows

def x (G H : GS R) : G.Var (rows G H) := Var.fst G _
def y (G H : GS R) : G.Var (rows G H) :=
  precomp (Sch.prodSnd ..) (Var.fst G _)
def b (G H : GS R) : H.Var (rows G H) :=
  precomp (Sch.prodSnd ..) (Var.snd _ H)

@[simp] lemma x_app (p : (rows G H).pt f) : (x G H).app f p = p.1 := rfl
@[simp] lemma y_app (p : (rows G H).pt f) : (y G H).app f p = p.2.1 := rfl
@[simp] lemma b_app (p : (rows G H).pt f) : (b G H).app f p = p.2.2 := rfl

def lift (a a' : G.Var X) (c : H.Var X) : X ⟶ rows G H :=
  Sch.prodLift a.mor (pair a' c)

variable (a a' : G.Var X) (c : H.Var X)

@[simp] lemma lift_app (p : X.pt f) :
    (lift a a' c).app f p = (a.app f p, a'.app f p, c.app f p) := rfl
@[simp] lemma lift_x : precomp (lift a a' c) (x G H) = a := rfl
@[simp] lemma lift_y : precomp (lift a a' c) (y G H) = a' := rfl
@[simp] lemma lift_b : precomp (lift a a' c) (b G H) = c := rfl

end Rows

namespace HPrimitive

variable {p q : (G.space.prod H.space).Pics}

open Rows in
lemma of_rows
    (h : pairCls (x G H + y G H) (b G H) p =
      pairCls (x G H) (b G H) p + pairCls (y G H) (b G H) p) :
    G.HPrimitive H p := by
  intro X a a' c
  simpa using congrArg (Rows.lift a a' c).pullCls h

open Rows in
lemma bc (hp : G.HPrimitive H p) (f : R →+* S) :
    (G.bc f).HPrimitive (H.bc f) ((G.space.prod H.space).bcCls f p) := by
  apply of_rows
  have h := congrArg ((rows G H).bcCls f) (hp (x G H) (y G H) (b G H))
  simp only [bcCls_pair,map_add] at h
  exact h

def eval (hp : G.HPrimitive H p) (b : H.Var X) : G.Var X →+ X.Pics :=
  AddMonoidHom.mk' (fun a => pairCls a b p) (fun _ _ => hp _ _ _)

variable (hp : G.HPrimitive H p) (a : G.Var X) (b : H.Var X)
include hp

lemma zero_pull : pairCls (0 : G.Var X) b p = 0 := map_zero (hp.eval b)

lemma neg_pull : pairCls (-a) b p = -pairCls a b p := map_neg (hp.eval b) a

lemma nsmul_pull (n : ℕ) : pairCls (n • a) b p = n • pairCls a b p :=
  map_nsmul (hp.eval b) n a

lemma add (hq : G.HPrimitive H q) : G.HPrimitive H (p+q) := by
  intro X a a' b
  rw [map_add,map_add,map_add,hp a a',hq a a',add_add_add_comm]

lemma neg : G.HPrimitive H (-p) := by
  intro X a a' b
  simp [hp a a', add_comm]

lemma primitive (y : H.pts R) : G.Primitive (pairCls (gen G) (const y) p) := by
  intro X a a'
  simp
  apply hp

end HPrimitive

namespace BiPrimitive

variable {p q : (G.space.prod H.space).Pics}

lemma swap (hp : G.BiPrimitive H p) : H.BiPrimitive G (swapCls G H p) :=
  ⟨hp.right,by rw [swapCls_swap]; exact hp.left⟩

lemma bc (hp : G.BiPrimitive H p) (f : R →+* S) :
    (G.bc f).BiPrimitive (H.bc f) ((G.space.prod H.space).bcCls f p) :=
  ⟨hp.left.bc f,by rw [← bcCls_swap]; exact hp.right.bc f⟩

lemma right_add (hp : G.BiPrimitive H p) (a : G.Var X) (b b' : H.Var X) :
    pairCls a (b+b') p = pairCls a b p + pairCls a b' p := by
  simpa only [pairCls_swap] using hp.right b b' a

lemma add (hp : G.BiPrimitive H p) (hq : G.BiPrimitive H q) :
    G.BiPrimitive H (p+q) :=
  ⟨hp.left.add hq.left, by rw [map_add]; exact hp.right.add hq.right⟩

lemma neg (hp : G.BiPrimitive H p) : G.BiPrimitive H (-p) :=
  ⟨hp.left.neg, by rw [map_neg]; exact hp.right.neg⟩

end BiPrimitive

/-- Product pullback on classes, along homomorphisms in both variables. -/
def prodPull (u : G' ⟶ G) (v : H' ⟶ H) :=
  pairCls (push u (Var.fst G' H'.space)) (push v (Var.snd G'.space H'))

@[simp] lemma pairCls_prodPull (u : G' ⟶ G) (v : H' ⟶ H)
    (a : G'.Var X) (b : H'.Var X) (p) :
    pairCls a b (prodPull u v p) = pairCls (push u a) (push v b) p := by
  simp [prodPull]

lemma swap_prodPull (u : G' ⟶ G) (v : H' ⟶ H) (p) :
    swapCls G' H' (prodPull u v p) = prodPull v u (swapCls G H p) := by
  simp [prodPull,swapCls]

lemma HPrimitive.prodPull {p} (h : G.HPrimitive H p) (u : G' ⟶ G) (v : H' ⟶ H) :
    G'.HPrimitive H' (prodPull u v p) := by
  intro X a a' b
  simp only [pairCls_prodPull,map_add]
  apply h

lemma BiPrimitive.prodPull {p} (h : G.BiPrimitive H p) (u : G' ⟶ G) (v : H' ⟶ H) :
    G'.BiPrimitive H' (prodPull u v p) :=
  ⟨h.left.prodPull _ _, by rw [swap_prodPull]; exact h.right.prodPull _ _⟩

/-- Cross-effect of a line bundle class. -/
def crossCls (G : GS R) : G.space.Pics →+ (G.space.prod G.space).Pics :=
  ((Var.fst G _) + Var.snd _ G).pullCls -
    (Var.fst G _).pullCls - (Var.snd _ G).pullCls + (0 : G.Var _).pullCls

lemma pair_cross (p) (a b : G.Var X) :
    pairCls a b (G.crossCls p) = (a+b).pullCls p - a.pullCls p - b.pullCls p +
      (0 : G.Var X).pullCls p := by
  simp [crossCls]

lemma pair_cross_symm (p) (a b : G.Var X) :
    pairCls a b (G.crossCls p) = pairCls b a (G.crossCls p) := by
  rw [pair_cross,pair_cross,add_comm a]
  abel

@[simp] lemma swap_cross (p) : swapCls G G (G.crossCls p) = G.crossCls p := by
  rw [swapCls,pair_cross_symm,pairCls_fst_snd]

lemma pair_cross_zero (p) (a : G.Var X) : pairCls a 0 (G.crossCls p) = 0 := by
  rw [pair_cross,add_zero]
  abel

lemma bc_cross (p) (f : R →+* S) :
    (G.space.prod G.space).bcCls f (G.crossCls p) =
      (G.bc f).crossCls (G.space.bcCls f p) := by
  simp only [crossCls,AddMonoidHom.add_apply,AddMonoidHom.sub_apply,map_add,map_sub,bcCls_pull,
    map_zero]
  rfl

/-- The cube property for a class. -/
def Cubical (G : GS R) (p : G.space.Pics) := G.HPrimitive G (G.crossCls p)

namespace Cubical

variable {p : G.space.Pics} (h : G.Cubical p)
include h

lemma biPrimitive : G.BiPrimitive G (G.crossCls p) := ⟨h,by rw [swap_cross]; exact h⟩

lemma bc (f : R →+* S) : (G.bc f).Cubical (G.space.bcCls f p) := by
  unfold Cubical
  rw [← bc_cross]
  exact HPrimitive.bc h f

lemma diagonal (a : G.Var X) :
    pairCls a a (G.crossCls p) =
      a.pullCls p + (-a).pullCls p - 2 • (0 : G.Var X).pullCls p := by
  rw [← neg_neg (pairCls a a _), ← HPrimitive.neg_pull h, pair_cross, neg_add_cancel]
  abel

lemma parallelogram (a b : G.Var X) :
    (a+b).pullCls p + (a-b).pullCls p =
      2 • a.pullCls p + b.pullCls p + (-b).pullCls p - 2 • (0 : G.Var X).pullCls p := by
  have e := HPrimitive.neg_pull h b a
  rw [pair_cross,pair_cross, add_comm (-b), add_comm b] at e
  rw [sub_eq_add_neg a]
  linear_combination (norm := abel) e

end Cubical

end GS
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
