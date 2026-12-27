module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Table


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
noncomputable section

open CategoryTheory

variable {ι : Type} [DecidableEq ι]
variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]

/-- Partition by cells of relative phases, available for any subset
of active axes. -/
structure Tiles (k : Calendar ι) (A : Finset ι) (X : C) where
  cut {I} : I ⊆ A → k.Cell I → (X ⟶ X)
  sum {I} (e : I ⊆ A) : ∑ c, cut e c = 𝟙 X
  monoL {I J} (e : I ⊆ A) (f : J ⊆ A) (s : I ⊆ J) (c : k.Cell J) :
    cut e (k.restr s c) ≫ cut f c = cut f c
  monoR {I J} (e : I ⊆ A) (f : J ⊆ A) (s : I ⊆ J) (c : k.Cell J) :
    cut f c ≫ cut e (k.restr s c) = cut f c
  disjoint {I} (e : I ⊆ A) {c d} : c ≠ d → cut e c ≫ cut e d = 0

namespace Tiles

attribute [reassoc] monoL monoR disjoint

variable {k : Calendar ι} {A B E I : Finset ι} {X Y Z : C} (t : Tiles k A X)

@[reassoc]
lemma idem (e : I ⊆ A) (c) : t.cut e c ≫ t.cut e c = t.cut e c :=
  t.monoL e e Finset.Subset.rfl c

lemma detect (e : I ⊆ A) {f g : Y ⟶ X}
    (h : ∀ c, f ≫ t.cut e c = g ≫ t.cut e c) : f = g := by
  rw [← Category.comp_id f, ← Category.comp_id g, ← t.sum e,
    Preadditive.comp_sum, Preadditive.comp_sum]
  exact Finset.sum_congr rfl fun c _ => h c

def map (F : C ⥤ D) [F.Additive] : Tiles k A (F.obj X) where
  cut e c := F.map (t.cut e c)
  sum e := by rw [← F.map_sum, t.sum, F.map_id]
  monoL e f s c := by rw [← F.map_comp, t.monoL]
  monoR e f s c := by rw [← F.map_comp, t.monoR]
  disjoint e _ _ n := by rw [← F.map_comp, t.disjoint _ n, F.map_zero]

def Twine (u : Tiles k B Y) (f : X ⟶ Y) : Prop :=
  ∀ ⦃J⦄ (i : J ⊆ A) (j : J ⊆ B) c, t.cut i c ≫ f = f ≫ u.cut j c

namespace Twine

lemma id : t.Twine t (𝟙 X) := by intro J i j c; simp

variable {t} {u : Tiles k B Y} {v : Tiles k E Z} {f : X ⟶ Y} {g : Y ⟶ Z}

@[reassoc]
lemma comm (h : t.Twine u f) (i : I ⊆ A) (j : I ⊆ B) c :
    t.cut i c ≫ f = f ≫ u.cut j c := h i j c

lemma comp (hf : t.Twine u f) (hg : u.Twine v g) (s : A ⊆ B) :
    t.Twine v (f ≫ g) := by
  intro J i j c
  rw [hf.comm_assoc i (i.trans s), hg _ j, Category.assoc]

lemma map (h : t.Twine u f) (F : C ⥤ D) [F.Additive] :
    (t.map F).Twine (u.map F) (F.map f) := by
  intro J i j c
  simpa only [F.map_comp] using! congrArg F.map (h i j c)

end Twine
end Tiles

variable {k : Schedule ι}

/-- A finite-prefix evaluation model. -/
structure Page (L : Ledger k C) where
  proper : L.Proper
  action (B) : Rotation (L.seat B)
  seat (B) : Tiles k.toCalendar B.face (L.seat B)
  star (S) : Tiles k.toCalendar (k.active S.face) (L.star S)
  eval {B S} : L.Ready B S → (L.seat B ⟶ L.star S)
  split {B S} (p : L.Ready B S) : IsSplitEpi (eval p)
  constant {B D : Desk k} (u : B ≤ D) (w) :
    (action B).rot w ≫ L.send u = L.send u ≫ (action D).rot w
  send_eval {B D S} (u : B ≤ D) (p : L.Ready B S) (q : L.Ready D S) :
    L.send u ≫ eval q = eval p
  twine_send {B D : Desk k} (u : B ≤ D) : (seat B).Twine (seat D) (L.send u)
  twine_rot (B w) : (seat B).Twine (seat B) ((action B).rot w)
  twine {B S} (p : L.Ready B S) : (seat B).Twine (star S) (eval p)
  vanish (S) {I} (i : I ⊆ k.active S.face) (c) :
    ¬ k.Hits S.toAster (k.region c) → (star S).cut i c = 0
  square {S T} (t : L.admits S T) {B D} (p : L.Ready B S) (q : L.Ready D T)
      (u : B ≤ D) {I} (i : I ⊆ k.active T.face) {c} {w}
      (h : Relative T S.root (k.region c) w) :
    eval p ≫ L.step t ≫ (star T).cut i c =
      L.send u ≫ (action D).rot w ≫ eval q ≫ (star T).cut i c
  need (B : Desk k) (R : ℝ) : ℕ
  redundant {B S I} (i : I ⊆ B.face) {c} {R}
      (h : Venue.Heavy S B (k.region c) R (need B R))
      {D} (p : L.Ready D S) (u : D ≤ B) :
    ∃ f, eval p ≫ f = L.send u ≫ (seat B).cut i c

namespace Page

attribute [reassoc] constant send_eval square

variable {L : Ledger k C}

abbrev rot (P : Page L) (B) (w) := (P.action B).rot w

structure Compatible (P : Page L) (α : L.Operator) : Prop where
  commute (B w) : α.seat B ≫ P.rot B w = P.rot B w ≫ α.seat B
  eval {B S} (p : L.Ready B S) :
    α.seat B ≫ P.eval p = P.eval p ≫ α.star S
  seat (B) : (P.seat B).Twine (P.seat B) (α.seat B)
  star (S) : (P.star S).Twine (P.star S) (α.star S)

attribute [reassoc] Compatible.commute Compatible.eval

def map (P : Page L) (F : C ⥤ D) [F.Additive] : Page (L.map F) where
  proper := P.proper.map F
  action B := (P.action B).map F
  seat B := (P.seat B).map F
  star S := (P.star S).map F
  eval p := F.map (P.eval p)
  split p := by
    have := P.split p
    exact inferInstanceAs (IsSplitEpi (F.map (P.eval p)))
  constant u w := by simpa only [F.map_comp] using! congrArg F.map (P.constant u w)
  send_eval u p q := by simpa only [F.map_comp] using! congrArg F.map (P.send_eval u p q)
  twine_send u := (P.twine_send u).map F
  twine_rot B w := (P.twine_rot B w).map F
  twine p := (P.twine p).map F
  vanish S _ i c h := by simpa only [F.map_zero] using! congrArg F.map (P.vanish S i c h)
  square t _ _ p q u _ i _ _ h := by
    simpa only [F.map_comp] using! congrArg F.map (P.square t p q u i h)
  need := P.need
  redundant i _ _ h _ p u := by
    obtain ⟨f,e⟩ := P.redundant i h p u
    exact ⟨F.map f, by simpa only [F.map_comp] using! congrArg F.map e⟩

lemma Compatible.map {P : Page L} {α} (h : P.Compatible α) (F : C ⥤ D) [F.Additive] :
    (P.map F).Compatible (α.map F) where
  commute B w := by simpa only [F.map_comp] using! congrArg F.map (h.commute B w)
  eval p := by simpa only [F.map_comp] using! congrArg F.map (h.eval p)
  seat B := (h.seat B).map F
  star S := (h.star S).map F

end Page

/-! ### Time adjustment -/

omit [Preadditive C] in
abbrev Ledger.Steps (L : Ledger k C) :=
  (S T : Venue k) → L.admits S T → (L.star S ⟶ L.star T)

omit [Preadditive C] in
abbrev Ledger.reset (L : Ledger k C) (σ : L.Steps) : Ledger k C :=
  { L with step := σ _ _ }

namespace Page

variable {L : Ledger k C} {σ : L.Steps}

/-- Compensation for time changes.

* `e` is a central rotation (one-period exponential).
* `fee` is the exponential for *negative* relative phase.
* Adjusted evaluation at S will incorporate `fee S`; rotation becomes
  the time multiple. `change` is the carry relation: paying this fee,
  turning in the new analytic system, and projecting to a cell is
  the static projected turn followed by the new fee and the exponential
  for the relative winding read on this cell.
-/
structure Rates (P : Page L) (σ : L.Steps) where
  e (X : C) : Rotation X
  central {X Y} (w) (f : X ⟶ Y) : (e X).rot w ≫ f = f ≫ (e Y).rot w
  fee (S) : L.star S ⟶ L.star S
  invertible (S) : IsIso (fee S)
  twine (S) : (P.star S).Twine (P.star S) (fee S)
  change {S T} (t : L.admits S T) {I} (i : I ⊆ k.active T.face) {c} {w}
      (h : Relative T S.root (k.region c) w) :
    fee S ≫ σ S T t ≫ (P.star T).cut i c =
      L.step t ≫ (P.star T).cut i c ≫ fee T ≫ (e _).rot w

attribute [reassoc] Rates.central
attribute [instance] Rates.invertible

def adjust (P : Page L) (r : Rates P σ) : Page (L.reset σ) where
  proper := P.proper
  action B := {
    rot w := P.rot B w ≫ (r.e _).rot w
    rot_zero := by simp [rot]
    rot_add a b := by simp [rot, Rotation.rot_add, r.central_assoc a ((P.action B).rot b)]
  }
  seat := P.seat
  star := P.star
  eval p := P.eval p ≫ r.fee _
  split p := by
    have := P.split p
    exact inferInstanceAs (IsSplitEpi (P.eval p ≫ r.fee _))
  constant u w := by
    change (_ ≫ _) ≫ L.send u = L.send u ≫ _ ≫ _
    rw [Category.assoc, r.central, P.constant_assoc]
  send_eval u p q := P.send_eval_assoc u p q _
  twine_send := P.twine_send
  twine_rot B w := (P.twine_rot B w).comp (fun _ _ _ _ => (r.central _ _).symm)
    Finset.Subset.rfl
  twine p := (P.twine p).comp (r.twine _) p.face.subset
  vanish := P.vanish
  square t _ D p q u _ i c w h := by
    change (_ ≫ _) ≫ σ _ _ t ≫ _ =
      L.send u ≫ (P.rot D w ≫ (r.e _).rot w) ≫ (P.eval q ≫ r.fee _) ≫ _
    simp only [Category.assoc]
    rw [r.change t i h, P.square_assoc t p q u i h, r.central w, (r.twine _).comm_assoc i i]
    simp only [Category.assoc, rot]
  need := P.need
  redundant i _ _ h _ p u := by
    obtain ⟨f,hf⟩ := P.redundant i h p u
    exact ⟨inv (r.fee _) ≫ f, by simpa using! hf⟩

lemma Compatible.adjust {P : Page L} {α} (h : P.Compatible α) (r : Rates P σ)
    (comm : ∀ S, α.star S ≫ r.fee S = r.fee S ≫ α.star S) :
    (P.adjust r).Compatible α where
  commute B w := by
    change _ ≫ P.rot B w ≫ _ = (_ ≫ _) ≫ _
    rw [Category.assoc, h.commute_assoc, r.central]
  eval p := by
    change _ ≫ P.eval p ≫ _ = (_ ≫ _) ≫ _
    rw [Category.assoc, h.eval_assoc, comm]
  seat := h.seat
  star := h.star

end Page

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
