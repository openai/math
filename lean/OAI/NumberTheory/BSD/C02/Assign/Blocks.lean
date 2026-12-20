module

public import OAI.NumberTheory.BSD.C02.Assign.Points

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Assign.Profile
open HeckeWeil G AR Stamp

variable {Site : Type} {C : Catalog Site} {L : C.kind → Slot}
  {I : Type} [Nonempty I] {ρ : Roster I}
  {A B : palette C ρ}

local notation "F" => palette C ρ

variable {W : RowWeb I C} [W.TrayData] [W.Trays] {P : Profile L W} {s t : Stamp L A}

def stack (K : Slot) (X : K → P.Point A) : P.Point (arrayReg K A) :=
  P.give ((front L A).array K) (W.stack K (fun k => val (X k)))
    (.stack K (fun k => val_good (X k)))

theorem Rep.stack (K : Slot) {x : K → s.Raw W} {X : K → P.Point A}
    (h : ∀ k, Rep s (x k) (X k)) :
    Rep (s.array K) (W.stack K x) (stack K X) := by
  apply (push_iff (s.total.array K) (.stack K (fun k => (h k).good))).mp
  rw [Plan.expand_stack, show (fun k => s.total.expand (x k)) =
    (fun k => val (X k)) from funext fun k => (h k).eq]
  exact give_rep ..

def mix (K : Slot) (g : K.GLQ) (X : P.Point (arrayReg K A)) : P.Point (arrayReg K A) :=
  let h := (full_front L A).array K
  P.give ((front L A).array K) (W.mix K g (read h X)) ((read_rep h X).good.mix K g)

theorem Rep.mix (K : Slot) (g : K.GLQ)
    {x : (s.array K).Raw W} {X : P.Point (arrayReg K A)}
    (h : Rep (s.array K) x X) :
    Rep (s.array K) (W.mix K g x) (mix K g X) := by
  apply (push_iff (s.total.array K) (h.good.mix K g)).mp
  rw [Plan.expand_mix, ← (h.push (s.total.array K)).read_eq ((full_front L A).array K)]
  exact give_rep _ _ _ ((read_rep _ X).good.mix K g)

/-! ## Representation under gates involving arrays -/

private def permLink (K J : Slot) (p : K ≃ J) (s : Stamp L A) :
    ((s.array K).gate ((F).perm K.slots J.slots p ⊠ᵍ (F).id A)).Link (s.array J) where
  e := .refl _
  out := Row.copyPerm K J _ p
  iso := Row.copyPerm K J _ p
  tag _ _ := Tag.ext rfl (Rack.Iso.ext (by rintro (j|j); exact Empty.elim j; rfl))
  pack _ _ _ := rfl

theorem Rep.perm (K J : Slot) (p : K ≃ J)
    {x : (s.array K).Raw W} {X : P.Point (arrayReg K A)}
    (h : Rep (s.array K) x X) :
    Rep (s.array J) (W.reindex (Row.copyPerm K J _ p) x)
      (Profile.act ((F).perm K.slots J.slots p ⊠ᵍ (F).id A) X) :=
  (h.act _).link (permLink K J p s)

private def fuseLink (K J : Slot) (s : Stamp L A) :
    (((s.array J).array K).gate (Win.fuse K.slots J.slots A)).Link (s.array (K*J)) where
  e := .refl _
  out := (Row.prodAssoc _ _ _).symm
  iso := (Row.prodAssoc _ _ _).symm
  tag _ _ := Tag.ext rfl (Rack.Iso.ext (by rintro (j|j); exact Empty.elim j; rfl))
  pack _ _ _ := rfl

theorem Rep.fuse (K J : Slot)
    {x : ((s.array J).array K).Raw W} {X : P.Point (arrayReg K (arrayReg J A))}
    (h : Rep ((s.array J).array K) x X) :
    Rep (s.array (K*J)) (W.reindex (Row.prodAssoc K.row J.row s.row).symm x)
      (Profile.act (Win.fuse K.slots J.slots A) X) :=
  (h.act _).link (fuseLink K J s)

private def gateLink (K : Slot) (g : A ⟶ᵍ B) (s : Stamp L A) :
    ((s.array K).gate ((F).id _ ⊠ᵍ g)).Link ((s.gate g).array K) where
  e := .refl _
  out := .refl _
  iso := .refl _
  tag _ _ := Tag.ext rfl (Rack.Iso.ext (by rintro (j|j); exact Empty.elim j; rfl))
  pack _ _ _ := rfl

private theorem Rep.gate (K : Slot) (g : A ⟶ᵍ B)
    {x : (s.array K).Raw W} {X : P.Point (arrayReg K A)}
    (h : Rep (s.array K) x X) :
    Rep ((s.gate g).array K) x (Profile.act ((F).id _ ⊠ᵍ g) X) := by
  rw [← W.move_refl x]
  exact (h.act _).link (gateLink K g s)

private def tensorLink (K : Slot) (s : Stamp L A) (t : Stamp L B) :
    (((s.array K).prod t).gate ((F).assoc _ A B)).Link ((s.prod t).array K) where
  e := .refl _
  out := Row.prodAssoc _ _ _
  iso := Row.prodAssoc _ _ _
  tag _ _ := Tag.ext rfl (Rack.Iso.ext (by rintro (j|(_|_)); exact Empty.elim j; rfl; rfl))
  pack _ _ _ := rfl

private theorem Rep.tensor (K : Slot) {t : Stamp L B}
    {x : (s.array K).Raw W} {X : P.Point (arrayReg K A)}
    {y : t.Raw W} {Y : P.Point B}
    (h : Rep (s.array K) x X) (j : Rep t y Y) :
    Rep ((s.prod t).array K) (W.reindex (Row.prodAssoc K.row s.row t.row) (W.ten x y))
      (Profile.act ((F).assoc _ A B) (Profile.ten X Y)) :=
  ((h.ten j).act _).link (tensorLink K s t)

private def constLink (K : Slot) (s : Stamp L A) :
    ((plain L ((F).copy K.slots) (.refl 1)).prod s).Link (s.array K) where
  e := .leftUnit s.n
  out := .refl _
  iso := .refl _
  tag _ _ := Tag.ext rfl (Rack.Iso.ext (by rintro (j|j); exact Empty.elim j; rfl))
  pack _ _ _ := rfl

private theorem Rep.const (K : Slot) {x : s.Raw W} {X : P.Point A} (h : Rep s x X) :
    Rep (s.array K) (W.ltensor (W.o 1 K.row) x) (Profile.ten 0 X) :=
  ((rep_plain_zero P ((F).copy K.slots) (.refl 1)).ten h).link (constLink K s)

private def ctrlLink (K : Slot) (g : K → A ⟶ᵍ B) {t : Stamp L B}
    (hs : s.Full) (ht : t.Full) (e : s.n.Iso t.n) :
    ((s.array K).gate ((F).ctrl K.slots g)).Link (t.array K) :=
  let p (k : K) := Link.full (hs.gate (g k)) ht e
  { e := e
    out := Row.copyIso K K (.refl _) (fun k => (p k).out)
    iso := Row.copyIso K K (.refl _) (fun k => (p k).iso)
    tag := by
      rintro i ⟨k,d⟩
      change Tag.array K (k, t.tag i ((p k).out i d)) = _
      rw [(p k).tag]
      exact Tag.ext rfl (Rack.Iso.ext (by rintro (j|j); exact Empty.elim j; rfl))
    pack := by
      rintro i ⟨k,d⟩ y
      exact Prod.ext rfl ((p k).pack i d y) }

private theorem ctrl_stack (K : Slot) (g : K → A ⟶ᵍ B) (X : K → P.Point A) :
    act ((F).ctrl K.slots g) (stack K X) = stack K (fun k => act (g k) (X k)) := by
  let e := alignment ((front L A).gate (g Classical.ofNonempty)) (front L B)
  let p (k : K) := Link.full ((full_front L A).gate (g k)) (full_front L B) e
  exact (((Rep.stack K fun k => val_rep (X k)).act _).link
      (ctrlLink K g (full_front L A) (full_front L B) e)).congr
    (Rep.stack K fun k => ((val_rep (X k)).act (g k)).link (p k))
    (RowWeb.Trays.move_stack K K e.map (.refl _) (fun k => (p k).iso) _)

/-! ## Blocks -/

private theorem Rep.only (K : Slot) (i : K)
    {x u : s.Raw W} {X U : P.Point A} (h : Rep s x X) (j : Rep s u U) :
    Rep (s.array K) (W.stack K (K.slots.only i x u)) (Profile.stack K (K.slots.only i X U)) := by
  refine Rep.stack K (fun k => ?_)
  unfold Slots.only
  split
  · exact h
  · exact j

open RowWeb (duo)
open RowWeb.Trays

private abbrev pair (X Y : P.Point A) : P.Point (arrayReg duo A) :=
  stack duo (fun | false => X | true => Y)

private theorem Rep.pair
    {x y : s.Raw W} {X Y : P.Point A} (h : Rep s x X) (j : Rep s y Y) :
    Rep (s.array duo) (W.pairStack x y) (pair X Y) := by
  apply Rep.stack
  rintro (_|_)
  · exact h
  · exact j

private theorem shear_rule (X Y U V : P.Point A)
    (h₁ : U ≤ X) (h₂ : U ≤ Y) (h₃ : X ≤ V) (h₄ : Y ≤ V) :
    mix duo Slots.boolShear (pair X Y) ⊓ pair V U = pair (X ⊓ Y) U ∧
    mix duo Slots.boolShear (pair X Y) ⊔ pair V U = pair V (X ⊔ Y) := by
  have x := val_rep X; have y := val_rep Y; have u := val_rep U; have v := val_rep V
  have a := (x.pair y).mix duo Slots.boolShear
  have b := v.pair u
  have e := shear_elim (val X) (val Y) (val U) (val V) h₁ h₂ h₃ h₄
  exact ⟨(a.inf b).congr ((x.inf y).pair u) e.1, (a.sup b).congr (v.pair (x.sup y)) e.2⟩

open Slot (ofSlots)

private theorem stack_rep (K : Slots) (X : K → P.Point A) :
    Rep ((front L A).array (ofSlots K)) (W.stack (ofSlots K) (fun k => val (X k)))
      (stack (ofSlots K) X) :=
  Rep.stack _ fun k => val_rep (X k)

private theorem array_rep (K : Slots) (X : P.Point ((F).copy K ▣ A)) :
    Rep ((front L A).array (ofSlots K)) (read ((full_front L A).array (ofSlots K)) X) X :=
  read_rep _ _

instance : Blocks (P.web ρ) where
  stack K := stack (ofSlots K)
  mix K := mix (ofSlots K)
  stack_inf K {_} X Y := by
    exact (Rep.stack (ofSlots K) (fun k => (val_rep (X k)).inf (val_rep (Y k)))).congr
      ((stack_rep K X).inf (stack_rep K Y)) (stack_inf (ofSlots K) ..)
  stack_sup K {_} X Y := by
    exact (Rep.stack (ofSlots K) (fun k => (val_rep (X k)).sup (val_rep (Y k)))).congr
      ((stack_rep K X).sup (stack_rep K Y)) (stack_sup (ofSlots K) ..)
  stack_shift K {_} X t := by
    exact (Rep.stack (ofSlots K) (fun k => (val_rep (X k)).shift t)).congr
      ((stack_rep K X).shift t) (stack_shift (ofSlots K) ..)
  dist_stack K {_} X Y := by
    exact (congrArg (· ^ 2) ((stack_rep K X).dist_eq (stack_rep K Y))).trans
      (dist_stack (ofSlots K) ..)
  stack_const K {_} X := by
    exact (stack_rep K (fun _ => X)).congr ((val_rep X).const _) (stack_const (ofSlots K) ..)
  stack_ten K {_ _} X Y := by
    exact ((stack_rep K X).tensor _ (val_rep Y)).congr
      (Rep.stack _ fun k => (val_rep (X k)).ten (val_rep Y)) (stack_ten (ofSlots K) ..)
  ctrl_stack K {_ _} g X := by exact ctrl_stack (ofSlots K) g X
  perm_stack K J {_} p X := by
    exact ((stack_rep K X).perm _ (ofSlots J) p).congr (stack_rep J (fun j => X (p.symm j)))
      (W.reindex_stack_perm ..)
  fuse_stack K J {_} X := by
    exact ((Rep.stack (ofSlots K) (fun k => stack_rep J (X k))).fuse _ _).congr
      (stack_rep (K.prod J) (fun p => X p.1 p.2))
      (fuse_stack (ofSlots K) (ofSlots J) ..)
  mix_id K {_} X := by
    have x := array_rep K X
    exact (x.mix _ _).congr x (mix_id ..)
  mix_trans K {_} g h X := by
    have x := array_rep K X
    exact (x.mix _ (g.trans h)).congr ((x.mix _ g).mix _ h) (mix_trans ..)
  mix_inf K {_} g X Y := by
    have x := array_rep K X; have y := array_rep K Y
    exact ((x.inf y).mix _ g).congr ((x.mix _ g).inf (y.mix _ g)) (mix_inf ..)
  mix_shift K {_} g X t := by
    have x := array_rep K X
    exact ((x.shift t).mix _ g).congr ((x.mix _ g).shift t) (mix_shift ..)
  dist_mix K {_} g X Y := by
    have x := array_rep K X; have y := array_rep K Y
    exact ((x.mix _ g).dist_eq (y.mix _ g)).trans ((dist_mix ..).trans (x.dist_eq y).symm)
  mix_act K {_ _} g e X := by
    have x := array_rep K X
    exact ((x.gate _ e).mix _ g).uniq ((x.mix _ g).gate _ e)
  mix_ten K {_ _} g X Y := by
    have x := array_rep K X; have y := val_rep Y
    exact ((x.tensor _ y).mix _ g).congr ((x.mix _ g).tensor _ y) (mix_ten ..)
  mix_const K {_} g X := by
    have x := stack_rep K (fun _ => X)
    exact (x.mix _ g).congr x (mix_const ..)
  mix_only K {_} g i j hg X U h := by
    have x := val_rep X; have u := val_rep U
    exact ((x.only (ofSlots K) i u).mix _ g).congr (x.only _ j u)
      (mix_only (ofSlots K) g i j hg _ _ h)
  shear_elim := by exact shear_rule

/-! ## Windows -/

private theorem good_of_stack (K : Slot) {x : K → s.Raw W}
    (h : (s.array K).Good (W.stack K x)) (i : K) : s.Good (x i) := by
  intro p
  have eq : (fun k => p.on (x k)) = x :=
    W.stack_injective K ((W.move_stack_prod K p.e.map p.iso x).symm.trans (h (p.array K)))
  exact congrFun eq i

variable [W.Windowed]

private theorem axis (K : Slot) (i : K)
    {X Y : P.Point A} {Z : P.Point (arrayReg K A)}
    (l : stack K (fun _ => X) ≤ Z) (r : Z ≤ stack K (K.slots.only i Y X)) :
    ∃ b, stack K (K.slots.only i b X) = Z := by
  have x := val_rep X
  have y := val_rep Y
  have z := read_rep ((full_front L A).array K) Z
  obtain ⟨a,e⟩ := RowWeb.Windowed.axis K i
    (((Rep.stack K (fun _ => x)).le_iff z).mp l)
    ((z.le_iff (y.only K i x)).mp r)
  have h : (front L A).Good a := by
    have h := z.good
    rw [← e] at h
    simpa only [Slots.only, ↓reduceIte] using good_of_stack K h i
  exact ⟨_, ((give_rep P _ _ h).only K i x).congr z e⟩

private theorem linear {X Y : P.web ρ A} (h : X ≤ Y) :
    Nonempty (Win.Box.Rep (Win.box h)) := by
  let e (K : Slot) (u : Win.box h K.slots) := read ((full_front L A).array K) u.val
  have E (K : Slot) (u : Win.box h K.slots) :
      Rep ((front L A).array K) (e K u) u.val :=
    read_rep _ _
  refine RowWeb.Windowed.rep (show val X ≤ val Y from h) (Win.box h) e
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro K u v eq
    exact Subtype.ext ((E K u).congr (E K v) eq)
  · intro K
    exact (Rep.stack K (fun _ => val_rep X)).read_eq _
  · intro K
    exact (Rep.stack K (fun _ => val_rep Y)).read_eq _
  · intro K u v
    exact ((E K u).inf (E K v)).read_eq _
  · intro K u v
    exact ((E K u).sup (E K v)).read_eq _
  · intro K g u
    exact ((E K u).mix K g).read_eq _
  · intro K J p u
    exact ((E K u).perm K J p).read_eq _
  · intro K J u
    exact ((Rep.stack K (fun i => E J (u i))).fuse K J).read_eq _

instance : Windows (P.web ρ) where
  axis I := axis (ofSlots I)
  rep := linear
  mix_fuse {A} K J g X := by
    have x := read_rep (((full_front L A).array (ofSlots J)).array (ofSlots K)) X
    exact ((x.mix _ g).fuse _ _).congr ((x.fuse _ _).mix _ _)
      (RowWeb.Windowed.mix_fuse (ofSlots K) (ofSlots J) g _)

end OAI.NumberTheory.BSD.C02.Assign.Profile
