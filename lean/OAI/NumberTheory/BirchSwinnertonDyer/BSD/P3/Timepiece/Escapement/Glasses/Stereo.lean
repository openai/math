module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Glasses.Rays
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Glasses.Strand

/-!
# Stereo criterion
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Timepiece.Escapement.Glasses

/-! ## Polarized test criterion -/

section

open P2 SharedCat Strand Filter Category
open scoped Cut

variable {p : Nat.Primes} {C : Type*} [Category* C]
variable {F G : Strand p ⥤ C}

namespace Focus

variable {x : Live p} {m : Focus x}

/-- One gate transfer test. -/
structure Test (m : Focus x) where
  s : Loose p
  width_eq : width s.val = x.size.val
  v : Place ℚ
  w : Place ℚ
  hv : m.Clear s v
  hw : m.Clear s w

variable (a : Light F) (b : Light G)

/-- Go back through one gate, read through another. -/
def play (t : Test m) : End (F.obj (live x)) :=
  have := shine_iso a t.width_eq t.hv
  inv (shine a t.hv) ≫ shine a t.hw

@[reassoc]
theorem play_spec (t : Test m) : shine a t.hv ≫ play a t = shine a t.hw := by
  rw [play, IsIso.hom_inv_id_assoc]

theorem play_nat (η : F ⟶ G) (t : Test m) :
    play a t ≫ η.app (live x) = η.app (live x) ≫ play b t := by
  have := shine_iso a t.width_eq t.hv
  rw [← cancel_epi (shine a t.hv), play_spec_assoc, shine_nat _ b,
    shine_nat_assoc _ b, play_spec]

variable (m)

/-- Joint detection through cofinitely many gates. -/
def Detects : Prop :=
  ∀ {s : Loose p} {c : C} {f g : c ⟶ F.obj (loose s)},
    (∀ᶠ v in cofinite, ∀ hv : m.Clear s v, f ≫ shine a hv = g ≫ shine a hv) →
    f = g

variable [Abelian C]

/-- The key one-hole step. -/
def Fills : Prop :=
  ∀ θ : End (F.obj (live x)),
    (∀ t : Test m, Commute θ (play a t)) →
    ∀ s : Loose p, ∃ f : End (F.obj (loose s)),
      ∀ v, ∀ hv : m.Clear s v, f ≫ shine a hv = shine a hv ≫ θ

structure Resolved : Prop where
  high : HighRule F
  detects : Detects m a
  fills : Fills m a

variable {m} {a} {b}

theorem Resolved.faithful (A : Resolved m a) (B : Resolved m b) {g h : F ⟶ G}
    (e : g.app (live x) = h.app (live x)) : g = h := by
  apply strand_ext A.high b
  intro s
  apply B.detects
  exact Eventually.of_forall fun v hv => by rw [← shine_nat a, ← shine_nat a, e]

theorem Resolved.criterion (A : Resolved m a) (θ : End (F.obj (live x))) :
    (∀ t : Test m, Commute θ (play a t)) ↔
      ∃ η : F ⟶ F, η.app (live x) = θ := by
  constructor
  · intro h
    choose f spec using A.fills θ h
    have nat {s t} (h : s ≤ t) :
        thread F (l h) ≫ f t = f s ≫ thread F (l h) := by
      apply A.detects
      filter_upwards [m.clear_cofinite s] with v gs gt
      rw [assoc, assoc, spec, thread_shine_assoc _ h gs gt, thread_shine _ h gs gt, spec]
    obtain ⟨η, loose⟩ := Filament.extend A.high A.high a ⟨f, nat⟩
    refine ⟨η, ?_⟩
    obtain ⟨v, gs⟩ := (m.clear_cofinite m.base).exists
    have := shine_iso a m.width_eq gs
    rw [← cancel_epi (shine a gs), shine_nat _ a, loose]
    exact spec _ _ gs
  · rintro ⟨η, rfl⟩ t
    exact play_nat a a η t

end Focus

end

/-! ## Polarized commutation -/

section

open Strand Category

variable {p : Nat.Primes}

/-- Two strands with their target windows, over root parameter D. -/
structure Stereo (D : Type) [Preorder D] (p : Nat.Primes)
    (C : Type*) [Category* C] where
  y : Live p
  z : Live p
  obj : D → Strand p → Strand p → C
  arr {d d'} {s s'} {r r'} (h : d ≤ d') (k : s ≤ s') (l : r ≤ r') :
    obj d s r ⟶ obj d' s' r'
  arr_refl (d s r) : arr (le_refl d) (le_refl s) (le_refl r) = 𝟙 _
  arr_comp {d d' d''} {s s' s''} {r r' r''}
    (h : d ≤ d') (k : s ≤ s') (l : r ≤ r') (h' : d' ≤ d'') (k' : s' ≤ s'') (l' : r' ≤ r'') :
    arr h k l ≫ arr h' k' l' = arr (h.trans h') (k.trans k') (l.trans l')

attribute [reassoc] Stereo.arr_comp

namespace Stereo

variable {D : Type} [Preorder D] {C : Type*} [Category* C]
variable (S : Stereo D p C)

def flip : Stereo D p C where
  y := S.z
  z := S.y
  obj d s r := S.obj d r s
  arr h k l := S.arr h l k
  arr_refl _ _ _ := S.arr_refl ..
  arr_comp := by intros; apply S.arr_comp

/-- Strand along one leaf at any settings of the root and other leaf. -/
def line (d : D) (r : Strand p) : Strand p ⥤ C where
  obj s := S.obj d s r
  map f := S.arr le_rfl f.le le_rfl
  map_id _ := S.arr_refl ..
  map_comp _ _ := (S.arr_comp ..).symm

def slide {d d' r r'} (h : d ≤ d') (l : r ≤ r') : S.line d r ⟶ S.line d' r' where
  app _ := S.arr h le_rfl l
  naturality _ _ f := (S.arr_comp _ f.le _ _ _ _).trans (S.arr_comp ..).symm

/-- Values at the live targets, varying the root. -/
def center : D ⥤ C where
  obj d := S.obj d (live S.y) (live S.z)
  map f := S.arr f.le le_rfl le_rfl
  map_id _ := S.arr_refl ..
  map_comp _ _ := (S.arr_comp ..).symm

/-- A lift to values on one strand as well. -/
structure Image (θ : End S.center) where
  app : ∀ d s, End (S.obj d s (live S.z))
  nat {d d' s s'} (h : d ≤ d') (k : s ≤ s') :
    S.arr h k le_rfl ≫ app d' s' = app d s ≫ S.arr h k le_rfl
  goal (d) : app d (live S.y) = θ.app d

def Visible (θ : End S.center) : Prop :=
  Nonempty (S.Image θ)

/-- Leaning on one leaf: commuting with all operations visible there. -/
def Leans (P : End S.center) : Prop :=
  ∀ θ, S.Visible θ → Commute P θ

variable [Abelian C]

def focal : Focus S.y := Classical.ofNonempty

structure Luminous : Prop where
  light (d r) : Light (S.line d r)
  resolves (d) : S.focal.Resolved (light d (live S.z))

namespace Luminous
attribute [local instance_reducible] line

variable {S} (a : S.Luminous)

open Focus

theorem play_slide (t : Test S.focal) {d d' r r'} (h : d ≤ d') (l : r ≤ r') :
    S.arr h (le_refl (live S.y)) l ≫ play (a.light d' r') t =
    play (a.light d r) t ≫ S.arr h le_rfl l :=
  (play_nat _ _ (S.slide h l) t).symm

def beam (t : Test S.focal) : End S.center where
  app d := play (a.light d (live S.z)) t
  naturality _ _ f := play_slide a t f.le le_rfl

theorem beam_visible (t : Test S.focal) : S.flip.Visible (a.beam t) :=
  ⟨⟨fun d s => play (a.light d s) t, fun h k => play_slide a t h k, fun _ => rfl⟩⟩

/-- An operation is visible precisely if it commutes with the gate tests. -/
theorem criterion (θ : End S.center) :
    S.Visible θ ↔ ∀ t, Commute θ (a.beam t) := by
  constructor
  · rintro ⟨f⟩ t
    refine NatTrans.ext ?_
    funext d
    let η : End (S.line d (live S.z)) :=
      ⟨f.app d, fun _ _ g => f.nat le_rfl g.le⟩
    change play (a.light d (live S.z)) t ≫ θ.app d = θ.app d ≫ play (a.light d (live S.z)) t
    rw [← f.goal]
    exact play_nat _ _ η t
  · intro c
    choose f goal using fun d =>
      ((a.resolves d).criterion (θ.app d)).mp (fun t => NatTrans.congr_app (c t) d)
    refine ⟨⟨fun d => (f d).app, ?_, goal⟩⟩
    intro d d' s s' h k
    have square : S.slide h le_rfl ≫ f d' = f d ≫ S.slide h le_rfl := by
      apply (a.resolves d).faithful (a.resolves d')
      rw [NatTrans.comp_app, NatTrans.comp_app, goal, goal]
      exact θ.naturality (homOfLE h)
    let z := live S.z
    rw [← S.arr_comp (le_refl d) k (le_refl z) h le_rfl le_rfl, assoc]
    have v : S.arr h le_rfl le_rfl ≫ (f d').app s' = (f d).app s' ≫ S.arr h le_rfl le_rfl :=
      NatTrans.congr_app square s'
    rw [v, ← assoc]
    rw [show S.arr le_rfl k le_rfl ≫ (f d).app s' =
      (f d).app s ≫ S.arr le_rfl k le_rfl from (f d).naturality (homOfLE k), assoc]

/-- Elements leaning on the leaf are in the bicommutant of the tests. -/
theorem double {P : End S.center} (hp : S.Leans P)
    (θ : End S.center) (c : ∀ t, Commute θ (a.beam t)) :
    Commute P θ :=
  hp _ ((a.criterion θ).mpr c)

theorem ccr (b : S.flip.Luminous) (t : S.focal.Test) (u : S.flip.focal.Test) :
    Commute (a.beam t) (b.beam u) :=
  (b.criterion _).mp (a.beam_visible t) u

end Luminous

theorem commute (a : S.Luminous) (b : S.flip.Luminous) {P Q : End S.center}
    (hp : S.Leans P) (hq : S.flip.Leans Q) : Commute P Q :=
  a.double hp Q fun t => b.double hq _ (a.ccr b t)

end Stereo

end

end BSD.P3.Timepiece.Escapement.Glasses

end OAI.NumberTheory.BirchSwinnertonDyer
