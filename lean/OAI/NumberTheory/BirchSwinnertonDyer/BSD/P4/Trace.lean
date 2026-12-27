module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.SeenTensor

/-!
# Vectors for visible rigs

Vector-level equations are useful to avoid repeated isomorphism transports,
in particular with Day products. `u.flash s` sends a vector in the model
to one at the given sensor.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory


namespace BSD.P4
open P2 Log SharedCat

variable {α β I J K : Type}
variable {R : Realization} [R.World] {b : Budget α} {c : Budget β}
    {B : α → AxBlock ℝ I}

namespace Rig

variable {X Y : Seen R b B} (u : Rig (saw R b B) X) (v : Rig (saw R b B) Y)

def flash (s : Sonde R b B) (x : Vec u.rep) : Vec (X s) :=
  (Vec.push (Obj.change s.change) x).ap (u.iso.hom s)

lemma flash_ap (s : Sonde R b B) (x : Vec u.rep) (f : u.rep ⟶ v.rep) :
    (u.flash s x).ap (u.ap v f s) = v.flash s (x.ap f) := by
  have h : u.iso.hom s ≫ u.ap v f s =
      (Obj.change s.change).map f ≫ v.iso.hom s := congrFun (iso_ap u v f) s
  erw [flash, ← Vec.ap_comp, h, Vec.ap_comp]
  exact congrArg (Vec.ap (v.iso.hom s)) (Vec.push_ap (Obj.change s.change) x f)

lemma span_flash (s : Sonde R b B) {p} (h : Vec.Span p) :
    Vec.Span (u.flash s '' p) := by
  refine ((h.push (Obj.change s.change)).iso (Pi.isoApp u.iso s)).mono ?_
  rintro _ ⟨_, ⟨x,hx,rfl⟩, rfl⟩
  exact ⟨x,hx,rfl⟩

lemma Represented.spanned {u : Rig (saw R b B) X} (h : u.Represented) : Vec.Spanned u.rep :=
  (Obj.spanned_iff _).mpr h

lemma ap_eq_of_flash {p : Set (Vec u.rep)} (hp : Vec.Span p) (hv : v.Represented)
    {f : u.rep ⟶ v.rep} {g : X ⟶ Y}
    (h : ∀ s x, x ∈ p → (u.flash s x).ap (g s) = v.flash s (x.ap f)) :
    u.ap v f = g := by
  funext s
  apply (u.span_flash s hp).ext (v.span_flash s hv.spanned).spanned
  rintro _ ⟨x,hx,rfl⟩
  exact (u.flash_ap v s x f).trans (h _ _ hx).symm

lemma flash_trans (e : X ≅ Y) (s : Sonde R b B) (x : Vec u.rep) :
    (u.trans e).flash s x = (u.flash s x).ap (e.hom s) :=
  Vec.ap_comp ..

attribute [local instance] Vec.pushId in
lemma flash_pull (r : β → α) (le : (b.comp r).Le c)
    (s : Sonde R c (fun i => B (r i))) (x : Vec u.rep) :
    (u.pull r le).flash s (Vec.push (Obj.change (House.pull B r le)) x) =
      u.flash (s.over b B r) x := by
  have h := (s.pullSquare r le).comm x
  refine congrArg (Vec.ap (u.iso.hom (s.over b B r))) ?_
  exact (Vec.ap_id _).symm.trans h

end Rig

section

variable {P Q T C D E : Type*}
    [Category* P] [Category* Q] [Category* T] [Category* C] [Category* D] [Category* E]
    [Preadditive P] [Preadditive Q] [Preadditive T]
    [Preadditive C] [Preadditive D] [Preadditive E]
    [HasVectors P] [HasVectors Q] [HasVectors T]
    [HasVectors C] [HasVectors D] [HasVectors E]
variable {F : P ⥤ C} {G : Q ⥤ D} {H : T ⥤ E} [Vec.Push F] [Vec.Push G] [Vec.Push H]

omit [Preadditive P] [Preadditive Q] [Preadditive C] [Preadditive D] in
lemma VecSquare.comm_ap {u : P ⥤ Q} {v : C ⥤ D} [Vec.Push u] [Vec.Push v]
    (s : VecSquare u v F G) {p : P} {a : C} (x : Vec p) (i : F.obj p ⟶ a) :
    (Vec.push G (Vec.push u x)).ap (s.iso.hom.app _ ≫ v.map i) =
      Vec.push v ((Vec.push F x).ap i) := by
  rw [Vec.ap_comp, s.comm]
  exact Vec.push_ap v (Vec.push F x) i

lemma VecPanel.comm_inv {u : BiAdd P Q T} {v : BiAdd C D E} [Vec.Prod u] [Vec.Prod v]
    (s : VecPanel u v F G H) {p : P} {q : Q} (x : Vec p) (y : Vec q) :
    (Vec.push H (Vec.prod u x y)).ap (s.cmp.app _ _).inv =
      Vec.prod v (Vec.push F x) (Vec.push G y) := by
  rw [← s.comm, ← Vec.ap_comp, Iso.hom_inv_id, Vec.ap_id]

lemma VecPanel.comm_ap {u : BiAdd P Q T} {v : BiAdd C D E} [Vec.Prod u] [Vec.Prod v]
    (s : VecPanel u v F G H) {p : P} {q : Q} {a : C} {z : D}
    (x : Vec p) (y : Vec q) (i : F.obj p ⟶ a) (j : G.obj q ⟶ z) :
    (Vec.push H (Vec.prod u x y)).ap ((s.cmp.app _ _).inv ≫ v.map i j) =
      Vec.prod v ((Vec.push F x).ap i) ((Vec.push G y).ap j) := by
  rw [← s.comm, ← Vec.ap_comp, Iso.hom_inv_id_assoc, Vec.prod_ap]

end

namespace Rig

variable {X : Seen R b B} (u : Rig (saw R b B) X)

lemma flash_grow {C : β → AxBlock ℝ J}
    (r : β → α) (le : (b.comp r).Le c) (hs : ∀ i, (B (r i)).s ⊆ (C i).s)
    (s : Sonde R c C) (x : Vec u.rep) :
    (u.push (growSquare r le hs)).flash s (Vec.push (Obj.change (House.grow r le hs)) x) =
      Vec.push (Obj.change (s.grow b r hs)) (u.flash (s.over b B r) x) :=
  (s.growSquare r le hs).change.comm_ap x (u.iso.hom _)

variable {C : α → AxBlock ℝ J} {D : α → AxBlock ℝ K}

lemma flash_tensor {Y : Seen R b C} (v : Rig (saw R b C) Y)
    (h : ∀ i, Forked (B i).s (C i).s (D i).s) (s : Sonde R b D)
    (x : Vec u.rep) (y : Vec v.rep) :
    (u.tensor (tensorSquare h) v).flash s (Vec.prod (House.tensor h).day x y) =
      Vec.prod (s.tensor h).day (u.flash (s.withBlock B) x) (v.flash (s.withBlock C) y) :=
  (s.tensorPanel h).day.comm_ap x y (u.iso.hom _) (v.iso.hom _)

end Rig

section matrix

variable {A : Type*} [Ring A] {L : Plot A}
variable {S T U : α → Subring A} {S' T' U' : β → Subring A}
variable (h : ∀ i, Cross (S i) (T i) (U i)) (k : ∀ i, Cross (S' i) (T' i) (U' i))
    (r : β → α) (le : (b.comp r).Le c)
    (hs : ∀ i, S (r i) ≤ S' i) (ht : ∀ i, T (r i) ≤ T' i) (hu : ∀ i, U (r i) ≤ U' i)

def vpPanel :
    VecPanel (VP.tensor (L := L) h) (VP.tensor k)
      (VP.pull r le hs) (VP.pull r le ht) (VP.pull r le hu) where
  cmp := {
    app _ _ := Iso.refl _
    naturality _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  }
  unit := Vec.ap_id _

end matrix

variable {C : α → AxBlock ℝ J} {D : α → AxBlock ℝ K}
variable (h : ∀ i, Forked (B i).s (C i).s (D i).s)
variable (r : β → α) (le : (b.comp r).Le c)

def House.pullPanel :
    VecPanel (tensor (R := R) h) (tensor (D := fun i => D (r i)) (fun i => h (r i)))
      (pull B r le) (pull C r le) (pull D r le) :=
  vpPanel _ _ r le _ _ _

namespace Rig

variable {X : Seen R b B} {Y : Seen R b C} {u : Rig (saw R b B) X} {v : Rig (saw R b C) Y}

lemma lIso_tensor_pull (hu : u.Represented) (hv : v.Represented) :
    ((u.tensor (tensorSquare h) v).pull r le).LIso
      ((u.pull r le).tensor
        (tensorSquare (D := fun i => D (r i)) (fun i => h (r i))) (v.pull r le))
      (.refl _) := by
  refine LIso.of_iso ((House.pullPanel h r le).day.cmp.app u.rep v.rep).symm ?_
  refine ap_eq_of_flash _ _ ((hu.spanned.prod hv.spanned (House.tensor h).day).push
    (Obj.change (House.pull D r le))) ((hu.pull r le).tensor _ (hv.pull r le)) ?_
  rintro s _ ⟨_, ⟨x,_,y,_,rfl⟩, rfl⟩
  refine (Vec.ap_id _).trans ?_
  refine (flash_pull _ r le _ _).trans ((flash_tensor u v h _ x y).trans ?_)
  symm
  let t : ∀ i, Forked (B (r i)).s (C (r i)).s (D (r i)).s := fun i => h (r i)
  refine (congrArg (((u.pull r le).tensor (tensorSquare t) (v.pull r le)).flash s)
    ((House.pullPanel h r le).day.comm_inv x y)).trans ?_
  refine (flash_tensor (u.pull r le) (v.pull r le) t s _ _).trans ?_
  exact congrArg₂ (Vec.prod (s.tensor t).day)
    (u.flash_pull r le _ x) (v.flash_pull r le _ y)

end Rig

variable {E : β → AxBlock ℝ J}
variable (hs : ∀ i, (B (r i)).s ⊆ (E i).s)
variable {γ : Type} {d e : Budget γ}
    (q : γ → β) (leq : (c.comp q).Le d)
    (l : (b.comp (r ∘ q)).Le e) (k : e.Le d)

def House.pullGrow :
    VecSquare (grow (R := R) r le hs)
      (grow (B := fun i => B ((r ∘ q) i)) (C := fun i => E (q i)) id k (fun i => hs (q i)))
      (pull B (r ∘ q) l) (pull E q leq) where
  iso := Iso.refl _
  unit := Vec.ap_id _

namespace Rig

variable {X : Seen R b B} {u : Rig (saw R b B) X}

lemma lIso_grow_pull (hu : u.Represented) :
    ((u.push (growSquare r le hs)).pull q leq).LIso
      ((u.pull (r ∘ q) l).push
        (growSquare (C := fun i => E (q i)) id k (fun i => hs (q i)))) (.refl _) := by
  refine LIso.of_iso ((House.pullGrow r le hs q leq l k).change.iso.app u.rep) ?_
  refine ap_eq_of_flash _ _ ((hu.spanned.push (Obj.change (House.grow r le hs))).push
    (Obj.change (House.pull E q leq))) ((hu.pull _ _).push _) ?_
  rintro s _ ⟨_, ⟨x,_,rfl⟩, rfl⟩
  refine (Vec.ap_id _).trans ?_
  refine (flash_pull _ q leq _ _).trans ((u.flash_grow r le hs _ x).trans ?_)
  symm
  let hb : ∀ i, (B ((r ∘ q) (id i))).s ⊆ (E (q i)).s := fun i => hs (q i)
  let sq := growSquare (R := R) (B := fun i => B ((r ∘ q) i)) (C := fun i => E (q i)) id k hb
  refine (congrArg (((u.pull (r ∘ q) l).push sq).flash s)
    ((House.pullGrow r le hs q leq l k).change.comm x)).trans ?_
  refine ((u.pull (r ∘ q) l).flash_grow id k hb s _).trans ?_
  exact congrArg (Vec.push (Obj.change (s.grow e (B := fun i => B ((r ∘ q) i)) id hb)))
    (u.flash_pull (r ∘ q) l _ x)

end Rig
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
