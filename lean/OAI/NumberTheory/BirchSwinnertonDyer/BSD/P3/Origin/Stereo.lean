module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Origin.Ports

/-!
# The doubly pinned slot
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Origin

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits
open P2 SharedCat Track QSlot Refinement Common.Hodge
open scoped Cut RootOrder

variable {p : Nat.Primes}


section General
variable {C : Type*} [Category* C] [Preadditive C]
    {S T : Type*} [Ring S] [Ring T]
    {x y : C}
    (f : S →+* End x) (g : T →+* End y) (i : x ⟶ y)

def Stereo (a : S) (b : T) : Prop :=
  (f a).coeHom ≫ i = i ≫ (g b).coeHom

theorem Stereo.one : Stereo f g i 1 1 := by
  rw [Stereo, map_one, map_one]
  exact (Category.id_comp _).trans (Category.comp_id _).symm

variable {f g i} {a a' : S} {b b' : T}

theorem Stereo.add (h : Stereo f g i a b) (k : Stereo f g i a' b') :
    Stereo f g i (a+a') (b+b') := by
  rw [Stereo, map_add,map_add]
  exact (Preadditive.add_comp ..).trans
    ((congrArg₂ (·+·) h k).trans (Preadditive.comp_add ..).symm)

theorem Stereo.neg (h : Stereo f g i a b) : Stereo f g i (-a) (-b) := by
  rw [Stereo, map_neg,map_neg]
  exact (Preadditive.neg_comp ..).trans
    ((congrArg Neg.neg h).trans (Preadditive.comp_neg ..).symm)

theorem Stereo.mul (h : Stereo f g i a b) (k : Stereo f g i a' b') :
    Stereo f g i (a*a') (b*b') := by
  rw [Stereo,map_mul,map_mul]
  exact (Category.assoc ..).trans ((congrArg (_ ≫ ·) h).trans ((Category.assoc ..).symm.trans
    ((congrArg (· ≫ _) k).trans (Category.assoc ..))))

theorem eval_stereo {A : WindowActions p S} {A' : WindowActions p T}
    {k : AInf p →+* S} {k' : AInf p →+* T}
    (keys : A.Rel A' (Stereo f g i)) (tone : ∀ a, Stereo f g i (k a) (k' a))
    (t : Poly p) :
    Stereo f g i (eval A k t) (eval A' k' t) :=
  eval_rel _ keys tone (Stereo.one ..) Stereo.add Stereo.neg Stereo.mul t

end General

attribute [local irreducible] QSlot

private theorem enter_keys_of_window {C : Type*} [Category* C] [Abelian C]
    (Y : Sh (Option Unit) (Root Unit) C)
    {os as' bs : List (Cut (Root Unit))}
    (a : WindowActions p (TowerEnd Y os))
    (l : Live Y os as') (r : Restr Y as' bs) (k) (D) :
    ((a.map ((Daylight.sectionAct _).comp (TowerEnd.slot as' l))).eval k).app D ≫
      go Y r D =
    go Y r D ≫ sh D ((a.map (TowerEnd.slot bs (l.res r))).eval k) := by
  rw [WindowActions.map_eval, WindowActions.map_eval]
  exact go_op Y r D l (a.eval k)

variable (R : Realization) [R.World] (p : Nat.Primes)
  (n : ℕ) (B : AxBlock ℝ (Option Unit)) (b : ℝ)
  {D : Root Unit}

local notation "X" => wall R p n B
local notation "Z" => seat p R.b

abbrev Box : List (Cut (Root Unit)) := [W₂ p b,Z]

attribute [local instance 2000] Abelian.toPreadditive
attribute [local instance 2100] functorCategoryPreadditive

local instance (priority := high) : NeZero (p.val ^ n) := inferInstance

/-- The quotient of the wall by the cuts in `qs`, as a functor on `Root Unit`. -/
abbrev rowSlot (qs : List (Cut (Root Unit))) :
    Sh (Option Unit) (Root Unit)
      (Obj (Log.RawOver ((R.paletteMod (p.val ^ n)).atSet B.s))) :=
  QSlot X qs

/-- The map on sections induced by a restriction between two quotients of the wall. -/
abbrev goRow {qs rs} (r : Restr X qs rs) (D : Root Unit) :
    G (rowSlot R p n B qs) D ⟶ G (rowSlot R p n B rs) D :=
  go X r D

abbrev chamber := rowSlot R p n B (Box R p b)

local notation "ps" => Box R p b

abbrev fromZ : Restr X [Z] ps := killed_of_subset X (by simp [Box])

abbrev fromW : Restr X [W₂ p b] ps := killed_of_subset X (by simp [Box])

abbrev extraZ : Live X [window p none 1] [Z] := window_live X _ _ _

abbrev extraW : Live X [window p (some ()) 1] [W₂ p b] := window_live X _ _ _

abbrev zBox := (extraZ R p n B).res (fromZ R p n B b)
abbrev wBox := (extraW R p n B b).res (fromW R p n B b)

abbrev enter (D : Root Unit) :
    (film R p p n B).obj D ⟶ G (chamber R p n B b) D :=
  goRow R p n B (fromZ R p n B b) D

abbrev Wenter (D : Root Unit) :
    G (rowSlot R p n B [W₂ p b]) D ⟶ G (rowSlot R p n B ps) D :=
  goRow R p n B (fromW R p n B b) D

abbrev key (i : Option Unit) {qs} (l : Live X [window p i 1] qs) :
    WindowActions p (End (rowSlot R p n B qs)) :=
  (R.windowActs p n B i).map (TowerEnd.slot qs l)

theorem go_key (i : Option Unit) {qs rs} (l : Live X [window p i 1] qs) (r : Restr X qs rs) (D) :
    (key R p n B i l).Rel (key R p n B i (l.res r))
      (Stereo (sec D) (sec D) (goRow R p n B r D)) := by
  intro k
  unfold key
  rw [WindowActions.map_eval,WindowActions.map_eval]
  exact go_op X r D l _

abbrev zKeys := key R p n B _ (zBox R p n B b)
abbrev wKeys := key R p n B _ (wBox R p n B b)

abbrev duet :=
  eval (wKeys R p n B b) (zKeys R p n B b).t

theorem go_duet {rs} (r : Restr X ps rs) (D) (t : Poly p) :
    Stereo (sec D) (sec D) (goRow R p n B r D) (duet R p n B b t)
      (eval (key R p n B _ ((wBox R p n B b).res r)) (key R p n B _ ((zBox R p n B b).res r)).t t) :=
  eval_stereo (go_key R p n B _ _ r D)
    (fun a => go_key R p n B _ _ r D (.t a)) t

theorem enter_keys (k) (D) :
    ((Daylight.acts R p n B).eval k).app D ≫ enter R p n B b D =
      enter R p n B b D ≫ sh D ((zKeys R p n B b).eval k) :=
  enter_keys_of_window X (R.windowActs p n B none) (extraZ R p n B)
    (fromZ R p n B b) k D

private def radio {A : Type*} [Ring A] {ℓ}
    (a : WindowActions p A) (d : PhaseBlock p ℓ) :=
  a.time d.times * a.place d.places

variable {ℓ : ℕ} (d : PhaseBlock p ℓ)
private theorem go_radio {rs} (r : Restr X ps rs) (D) :
    Stereo (sec D) (sec D) (goRow R p n B r D) (radio p (zKeys R p n B b) d)
      (radio p (key R p n B _ ((zBox R p n B b).res r)) d) :=
  (go_key R p n B _ (zBox R p n B b) r D (.time d.times)).mul
    (go_key R p n B _ _ r D (.place d.places))

private theorem enter_radio (D) :
    ((plate R p p n B .absolute).read D ℓ).e d ≫ enter R p n B b D =
      enter R p n B b D ≫ sh D (radio p (zKeys R p n B b) d) := by
  change ((ribbon R p p n B .absolute).read D ℓ).e d ≫ _ = _
  rw [ribbon_eq]
  change ((Daylight.dial R p p n B .absolute).event d).app D ≫ _ = _
  rw [Daylight.event_hit]
  have h (k) : Stereo (((evaluation _ _).obj D).mapEndRingHom _) (sec D)
      (enter R p n B b D) ((Daylight.acts R p n B).eval k)
      ((zKeys R p n B b).eval k) := enter_keys R p n B b k D
  exact (h (.time d.times)).mul (h (.place d.places))

abbrev Third (E : Cut Seam) := triple p R.b (dur p b) E

abbrev finish (E : Cut Seam) : Restr X ps (Third R p b E) :=
  killed_of_subset X (by simp [Third,triple,Box,W₂])

/-- An endomorphism of the row lifting t on the window quotient. -/
def Sings (t : Poly p) (s : (film R p p n B).obj D ⟶ (film R p p n B).obj D) : Prop :=
  s ≫ enter R p n B b D = enter R p n B b D ≫ sh D (duet R p n B b t)

private theorem hush {C : Type*} [Category* C] [Preadditive C]
    {A A' : Type*} [Ring A] [Ring A'] {x y z : C}
    {i : x ⟶ y} {j : y ⟶ z}
    {f : A →+* End y} {g : A' →+* End z}
    {s e : x ⟶ x} {a b : A} {u : A'}
    (hs : s ≫ i = i ≫ (f a).coeHom) (he : e ≫ i = i ≫ (f b).coeHom)
    (k : Stereo f g j (b*a) u) (hu : u = 0) :
    s ≫ e ≫ i ≫ j = 0 := by
  rw [Stereo, hu, _root_.map_zero, map_mul] at k
  change ((f a).coeHom ≫ (f b).coeHom) ≫ j = j ≫ 0 at k
  rw [Category.assoc,comp_zero] at k
  rw [← Category.assoc e, he, Category.assoc, ← Category.assoc, hs, Category.assoc, k, comp_zero]

theorem stopped {V : Set (Phase p)} {t : Poly p} {s}
    (localTest : LocalTest R n t B V)
    (hs : Sings (D := D) R p n B b t s)
    {E : Cut Seam} (ec : E.val.Compact)
    (h : ∀ x ∈ tsupport E.val, ∀ r ∈ d.phases, x • r ∈ V) :
    s ≫ ((plate R p p n B .absolute).read D ℓ).e d ≫
      enter R p n B b D ≫ goRow R p n B (finish R p n B b E) D = 0 := by
  have r := finish R p n B b E
  have k := (go_radio R p n B b d r D).mul (go_duet R p n B b r D t)
  exact hush (f := sec D) (a := duet R p n B b t) (b := radio p (zKeys R p n B b) d)
    hs (enter_radio R p n B b d D) k
    (localTest _ E ec ℓ d h ((wBox R p n B b).res r) ((zBox R p n B b).res r))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Origin
