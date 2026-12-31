module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle.WalletTab
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Scanner
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle.Chest

/-!
# Riches through scanner
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle

open _root_.CategoryTheory LatticeModifications Cache DG

open Filter

/-! ## Recover through scanner -/

section

variable {M : Type} [GeneralizedBooleanAlgebra M]
 {D : DGCat.{0}} {s : Scanner D} {P : M → Prop}


lemma epic_of_fat (g : s.Good) {m : M} {r : Row M D.Obj} (f : s.Fat m r)
    {y} (w : s.Warm y) : WalletTab.Epic r y := by
  intro a b e
  let q : Row M D.Obj := ⟨r.src,y,fun c => r.cash c ≫ b⟩
  let u : r ⟶ q := ⟨𝟙 _,a,fun c => (e c).trans (Category.id_comp _).symm⟩
  let v : r ⟶ q := ⟨𝟙 _,b,fun _ => (Category.id_comp _).symm⟩
  exact congrArg Row.Hom.tgt (show u = v from
    (g.extend u.src f (q := q) w (Eventually.of_forall fun _ =>
      ⟨Row.mapHom u _, rfl⟩)).unique rfl rfl)


def Tepid (s : Scanner D) (M : Type) [GeneralizedBooleanAlgebra M] : Prop :=
  ∀ {m : M} {r}, s.Fat m r → r.Both s.Warm

lemma lotto_of_fat (g : s.Good) (add : ∀ i, (s.read i).Additive)
    (tep : Tepid s M)
    {x : D.Obj} {t : M → D.Obj} {cash : ∀ m, M → (x ⟶ t m)}
    (f : ∀ m, P m → s.Fat m ⟨x,t m,cash m⟩)
    (seen : ∀ᶠ i in s.high, Lotto P ((s.read i).obj x) (fun m => (s.read i).obj (t m))
      (fun m c => (s.read i).map (cash m c))) :
    Lotto P x t cash := by
  have faith m pm := (show ∀ a b : x ⟶ t m, _ from
    g.faithful (tep (f m pm)).1 (tep (f m pm)).2)
  constructor
  · intro m pm
    exact ⟨faith m pm _ _ (seen.mono fun i h => by rw [(s.read i).map_zero]; exact (h.add pm).bot),
      fun _ _ d => faith m pm _ _ (seen.mono fun i h => by
        rw [(s.read i).map_add]; exact (h.add pm).add d)⟩
  · intro m pm c
    exact faith m pm _ _ (seen.mono fun i h => h.cut pm c)
  · intro m pm d l n c l2
    exact faith m pm _ _ (seen.mono fun i h => by
      rw [(s.read i).map_zero]; exact h.null pm d l n c l2)
  · intro m n pm pn
    let q : Row M D.Obj := ⟨x,t n,fun c => cash n (c ⊓ m)⟩
    have ex := g.extend (q := q) (𝟙 x) (f m pm) (tep (f n pn)).2 (seen.mono fun i h => by
      obtain ⟨a,w⟩ := h.send pm pn
      rw [(s.read i).map_id]
      exact ⟨⟨𝟙 _,a,fun c => (w c).trans (Category.id_comp _).symm⟩,rfl⟩)
    obtain ⟨u,e⟩ := ex.exists
    exact ⟨u.tgt,fun c => (u.comm c).trans (by rw [e,Category.id_comp])⟩


lemma WalletTab.lotto_of_probe
    {u : D.Obj} {r : M → Row M D.Obj} (k : WalletTab P u r)
    (g : s.Good) (add : ∀ i, (s.read i).Additive)
    (tep : Tepid s M)
    (f : ∀ m, P m → s.Fat m (r m))
    (seen : ∀ᶠ i in s.high, k.Seen (s.read i)) :
    Lotto P u (fun m => (r m).tgt) k.cash := by
  apply lotto_of_fat g add tep _ seen
  intro m pm
  let e : r m ≅ ⟨u,(r m).tgt,k.cash m⟩ :=
    Row.isoMk (k.e pm) (Iso.refl _) (fun c => by
      change (r m).cash c ≫ 𝟙 _ = _ ≫ k.cash m c
      rw [k.cash_of pm,Category.comp_id,Iso.hom_inv_id_assoc])
  filter_upwards [f m pm] with i h
  obtain ⟨_,_,_,_,good,len,a,⟨j⟩⟩ := h
  exact ⟨_,_,_,_,good,len,a,⟨j ≪≫ Row.mapIso e _⟩⟩

end

/-! ## Observation funded by common assembly -/

section

variable {M : Type} [GeneralizedBooleanAlgebra M]
 {D : DGCat.{0}} {P : M → Prop}
 {u : D.Obj} {r : M → Row M D.Obj}

namespace WalletTab

/-- Simultaneous display through one readout. -/
def Funded (k : WalletTab P u r) (L : Metal) (F : D.Obj ⥤ L.C.Obj) :=
  k.Seen F ∧ ∀ m, P m → Cache.Rich m L ((r m).map F)

open scoped Ac

/-- The input shape in an abelian assembly. -/
structure Fund {C : Ac.{0}} [Abel C] [Measured C]
    (P : M → Prop) (v : C) (w : M → C) (cash : ∀ m, M → Mor v (w m)) : Prop where
  length : LengthComplete C
  lotto : Lotto P v w cash
  assembled (m) : P m → Row.Assembled m ⟨v,w m,cash m⟩


lemma fund (k : WalletTab P u r) {H : Heart} {A : Mint H}
    {c} (good : A.Good c) (F : D.Obj ⥤ A.metal.C.Obj)
    {v : H.C} {w : M → H.C} {cash : ∀ m, M → Mor v (w m)}
    (bank : Fund P v w cash)
    (α : F.obj u ⟶ A.up.obj v)
    (display : ∀ {m} (p : P m),
      ∃ i : (r m).map F ≅ (Row.mk v (w m) (cash m)).map A.up,
       i.hom.src = F.map (k.e p).hom ≫ α) :
    k.Funded A.metal F := by
  refine ⟨k.seen_of_displays F (bank.lotto.map A.up) α display,fun m p => ?_⟩
  obtain ⟨i,_⟩ := display p
  exact ⟨H,A.lift,c,_,good,bank.length,bank.assembled m p,⟨i.symm⟩⟩

end WalletTab

end

/-! ## Assembly funding lemma -/

section

open scoped Ac

variable {M : Type} [GeneralizedBooleanAlgebra M] {P : M → Prop}
 {C : Ac.{0}} [Abel C] [Measured C] [LengthComplete C]
 {s : C} {t : M → C} {b : ∀ m, M → Mor s (t m)}

lemma stock {K : M → Sb s}
    (h : ∀ m, P m → ∃ μ, Assembly m K μ (b m) ∧ ∀ d ≤ m, ¬ P d → ∀ c ≤ d, μ c ≤ 0) :
    WalletTab.Fund P s t b :=
  ⟨inferInstance,(assembly_rich h).lotto, fun m p => ⟨_,_,(h m p).choose_spec.1⟩⟩

end

/-! ## A table of joint displays -/

section

variable {M : Type} [GeneralizedBooleanAlgebra M]
 {C J : Type*} [Category* C] [Preadditive C] [Category* J]
 {D : DGCat.{0}} {s : Scanner D} {P : M → Prop}
 {r : M → Row M C} {F : C ⥤ J ⥤ D.Obj}

abbrev Spot (F : C ⥤ J ⥤ D.Obj) (r : M → Row M C) (x : J) (m : M) :=
  ((r m).map F).app x

/-- Coordinatewise tabs and gluing condition on source axes. -/
structure Tables (P : M → Prop) (s : Scanner D)
    (F : C ⥤ J ⥤ D.Obj) (r : M → Row M C) where
  u : J → D.Obj
  k (x) : WalletTab P (u x) (Spot F r x)
  credit (x) : ∀ᶠ i in s.high, (k x).Funded s.L (s.read i)
  agree {m n} (pm : P m) (pn : P n) {x y} (f : x ⟶ y) :
      ((k x).e pm).inv ≫ (F.obj (r m).src).map f ≫ ((k y).e pm).hom =
        ((k x).e pn).inv ≫ (F.obj (r n).src).map f ≫ ((k y).e pn).hom

namespace Tables

variable (B : Tables P s F r)
include B

omit [Preadditive C] in
lemma fat (x : J) (m) (p : P m) : s.Fat m (Spot F r x m) :=
  (B.credit x).mono fun _ h => h.2 m p

lemma tinted [F.Additive]
    (g : s.Good) (add : ∀ i, (s.read i).Additive) (tep : Tepid s M)
    (ff : ∀ a b, (∀ x, s.Warm ((F.obj a).obj x)) → (∀ x, s.Warm ((F.obj b).obj x)) →
      Function.Bijective (F.map (X := a) (Y := b))) :
    Tinted P r := by
  have w m pm x : s.Warm ((F.obj (r m).tgt).obj x) := (tep (B.fat x m pm)).2
  exact tinted_glance r F (fun pm pn => ff _ _ (w _ pm) (w _ pn))
    (fun m pm => (ff _ _ (fun x => (tep (B.fat x m pm)).1) (w m pm)).1) B.k
    (fun x => (B.k x).lotto_of_probe g add tep (B.fat x) ((B.credit x).mono fun _ h => h.1))
    (fun pm pn x y => epic_of_fat g (B.fat x _ pm) (w _ pn y)) B.agree

end Tables

end

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle
