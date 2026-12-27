module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Neb
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Template
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Dance.Tactic.Tactic

/-! A version of the extended metric Space with letter (rather than slot) tensor
product and relabeling, for comparisons during recentering. This allows treating
products involving both classical and finite-bottom registers, including points
not necessarily in the same component. Modeled after `Sky.lean`. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World

open H.Row Block CAT
open scoped ENNReal

structure Room (S : World) (X : Type) [Finite X] [Nonempty X] where
  space : S.Space (S.fullReg X)

variable {S : World} {X Y Z W : Type} [Finite X] [Finite Y] [Finite Z] [Finite W]
    [Nonempty X] [Nonempty Y] [Nonempty Z] [Nonempty W]

namespace Room

theorem ext {x y : S.Room X} (h : x.space = y.space) : x = y := by cases x; cases y; congr

instance : EMetricSpace (S.Room X) := .induced space (fun _ _ => ext) inferInstance

instance : Zero (S.Room X) := ⟨⟨0⟩⟩

@[simp] theorem space_zero : (0 : S.Room X).space = 0 := rfl

theorem edist_eq (x y : S.Room X) : edist x y = edist x.space y.space := rfl

opaque tenSpec (S : World) (X Y : Type) [Finite X] [Finite Y] [Nonempty X] [Nonempty Y] :
    {f : S.Room X → S.Room Y → S.Room (X × Y) //
      ∀ x y, (f x y).space = join S.a.lam X Y ◂ₛ (x.space ⊗ₛ y.space)} :=
  ⟨fun _ _ => ⟨_⟩,fun _ _ => rfl⟩

opaque permSpec (S : World) (X Y : Type) [Finite X] [Finite Y] [Nonempty X] [Nonempty Y] :
    {f : (X ≃ Y) → S.Room X → S.Room Y //
      ∀ e x, (f e x).space = letters S.a.lam e ◂ₛ x.space} :=
  ⟨fun _ _ => ⟨_⟩,fun _ _ => rfl⟩

def ten (x : S.Room X) (y : S.Room Y) : S.Room (X × Y) := (tenSpec S X Y).val x y

def perm (e : X ≃ Y) (x : S.Room X) : S.Room Y := (permSpec S X Y).val e x

@[simp] theorem space_ten (x : S.Room X) (y : S.Room Y) :
    (x ⊗ₛ y).space = join S.a.lam X Y ◂ₛ (x.space ⊗ₛ y.space) :=
  (tenSpec S X Y).property ..

@[simp] theorem space_perm (e : X ≃ Y) (x : S.Room X) :
    (e ◂ₛ x).space = letters S.a.lam e ◂ₛ x.space :=
  (permSpec S X Y).property ..

variable (x : S.Room X) (y : S.Room Y) (z : S.Room Z) (x' : S.Room X) (y' : S.Room Y)

@[simp] theorem edist_ten_left : edist (x ⊗ₛ y) (x ⊗ₛ y') = edist y y' := by simp [edist_eq]
@[simp] theorem edist_ten_right : edist (x ⊗ₛ y) (x' ⊗ₛ y) = edist x x' := by simp [edist_eq]
theorem edist_ten_sq : edist (x ⊗ₛ y) (x' ⊗ₛ y')^2 = edist x x'^2 + edist y y'^2 := by
  simp [edist_eq, Space.edist_sq_ten]

@[simp] theorem edist_perm (e : X ≃ Y) : edist (e ◂ₛ x) (e ◂ₛ x') = edist x x' := by
  simp [edist_eq]

@[simp] theorem perm_zero (e : X ≃ Y) : e ◂ₛ (0 : S.Room X) = 0 := ext (by simp)

@[simp] theorem perm_refl : Equiv.refl _ ◂ₛ x = x := by
  apply ext; rw [space_perm]; dance; intros; rfl

theorem perm_trans (e : X ≃ Y) (f : Y ≃ Z) : e.trans f ◂ₛ x = f ◂ₛ e ◂ₛ x := by
  apply ext; simp only [space_perm]; dance; intros; rfl

@[simp] theorem symm_perm (e : X ≃ Y) : e.symm ◂ₛ e ◂ₛ x = x := by simp [← perm_trans]
@[simp] theorem perm_symm (e : X ≃ Y) : e ◂ₛ e.symm ◂ₛ y = y := by simp [← perm_trans]

def unit (S : World) : S.Room Unit := 0

def system (S : World) : Dance.System Dance.letters where
  Pt a := S.Room a.X
  unit := unit S
  put := perm
  ten := ten
  put_id := perm_refl
  put_put _ _ _ := (perm_trans ..).symm
  natural _ _ _ _ := by apply ext; simp only [space_perm, space_ten]; dance; intros; rfl
  assoc _ _ _ := by apply ext; simp only [space_perm, space_ten]; dance; intros; rfl
  swap _ _ := by apply ext; simp only [space_perm, space_ten]; dance; intros; rfl
  left _ := by
    let e : Reindex (S.fullReg Unit) 1 :=
      fun i => Equiv.equivPUnit (S.a.Copy i → Unit)
    have h : (unit S).space = e.symm ◂ₛ (0 : S.Space 1) := by simp [unit]
    apply ext; rw [space_perm, space_ten, h]; dance; intros; rfl

instance : Dance.Chart (S.Room X) (system S) ⟨X⟩ where check := rfl

end Room

abbrev Room.Site (p : S.Room X) := S.Neb p.space

namespace RC

variable {p : S.Room X} {q : S.Room Y}

/-- The underlying room point of a point in a based component. -/
def pic (x : p.Site) : S.Room X := ⟨x.val⟩

@[simp] theorem edist_pic (x y : p.Site) : edist (pic x) (pic y) = edist x y := rfl

theorem pic_ext {x y : p.Site} (h : pic x = pic y) : x = y :=
  Neb.ext (congrArg Room.space h)

/-- Tensor of based points. -/
def stack (x : p.Site) (y : q.Site) : (p ⊗ₛ q).Site :=
  (join S.a.lam X Y ◂ₛ (x ⊗ₛ y)).rebase (by simp)

@[simp] theorem pic_stack (x : p.Site) (y : q.Site) : pic (stack x y) = pic x ⊗ₛ pic y := by
  apply Room.ext
  simp [pic, stack]

theorem tensor_stack (p : S.Room X) (q : S.Room Y) : IsTensor (stack (p := p) (q := q)) :=
  ⟨fun _ _ _ _ => by simp only [stack, Neb.dist_rebase, Neb.dist_perm, Neb.dist_sq_ten]⟩

/-- A relabeling respecting the bases. -/
def fly (e : X ≃ Y) (h : e ◂ₛ p = q) (x : p.Site) : q.Site :=
  (letters S.a.lam e ◂ₛ x).rebase (by rw [← h]; simp)

@[simp] theorem pic_fly (e : X ≃ Y) (h : e ◂ₛ p = q) (x : p.Site) :
    pic (fly e h x) = e ◂ₛ pic x := by
  apply Room.ext
  simp [pic, fly]

theorem isometry_fly (e : X ≃ Y) (h : e ◂ₛ p = q) : Isometry (fly e h) :=
  fun _ _ => by rw [← edist_pic, pic_fly, pic_fly, Room.edist_perm, edist_pic]

theorem fresh_strip (x : (p ⊗ₛ q).Site) (y : p.Site)
    (h : freshSwap X Y ◂ₛ (pic x ⊗ₛ pic y) = pic x ⊗ₛ pic y) :
    ∃ z : q.Site, x = stack y z := by
  let x' : S.Neb (p.space ⊗ₛ q.space) :=
    ((join S.a.lam X Y).symm ◂ₛ x).rebase (by simp)
  have h' := congrArg Room.space h
  simp only [Room.space_perm, Room.space_ten, pic] at h'
  obtain ⟨z,hz⟩ := x'.fresh_strip y (by
    let r := ((join S.a.lam X Y).mul (.refl (S.fullReg X))).trans
      (join S.a.lam (X × Y) X)
    apply (Space.isometry_perm r).injective
    simp only [x', Neb.val_rebase, Neb.val_perm]
    refine Eq.trans ?_ (h'.trans ?_) <;> dance <;> intros <;> rfl)
  refine ⟨z, Neb.ext ?_⟩
  simp only [stack, ← hz, x', Neb.val_rebase, Neb.val_perm, Space.perm_perm_symm]

/-! The old system in rooms -/

def old (x : S.Sky X) : S.Room X := ⟨x.space⟩

@[simp] theorem old_ten (x : S.Sky X) (y : S.Sky Y) : old (x ⊗ₛ y) = old x ⊗ₛ old y :=
  Room.ext (by simp [old])

@[simp] theorem old_perm (e : X ≃ Y) (x : S.Sky X) : old (e ◂ₛ x) = e ◂ₛ old x :=
  Room.ext (by simp [old])

@[simp] theorem edist_old (x y : S.Sky X) : edist (old x) (old y) = edist x y := rfl

@[simp] theorem perm_old (e : X ≃ Y) (t : ℝ) :
    e ◂ₛ old (S.beacon X t) = old (S.beacon Y t) := by
  rw [← old_perm, perm_beacon]

theorem ten_old (S : World) (X Y : Type) [Finite X] [Finite Y] [Nonempty X] [Nonempty Y] (t : ℝ) :
    old (S.beacon X t) ⊗ₛ old (S.beacon Y t) = old (S.beacon (X × Y) t) := by
  rw [← old_ten, ten_beacon]

def enterOld (x : S.Sky X) : (old (S.beacon X 0)).Site := x.neb

@[simp] theorem pic_enterOld (x : S.Sky X) : pic (enterOld x) = old x := rfl

@[simp] theorem dist_enterOld (x y : S.Sky X) : dist (enterOld x) (enterOld y) = dist x y := rfl

theorem space_old_beacon (t : ℝ) :
    (old (S.beacon X t)).space = S.mast (S.fullReg X) t := rfl

/-- Reindex induced by a relabeling on a pair. -/
def pairIndex (S : World) (e : X × Y ≃ Z × W) :
    Reindex (S.fullReg X * S.fullReg Y) (S.fullReg Z * S.fullReg W) :=
  (join S.a.lam X Y).trans ((letters S.a.lam e).trans (join S.a.lam Z W).symm)

theorem space_pair (e : X × Y ≃ Z × W) (x : S.Room X) (y : S.Room Y) :
    (e ◂ₛ (x ⊗ₛ y)).space =
      join S.a.lam Z W ◂ₛ pairIndex S e ◂ₛ (x.space ⊗ₛ y.space) := by
  simp [pairIndex, Space.perm_trans]

theorem pair_fixed (e : Equiv.Perm (X × Y)) {x : S.Room X} {y : S.Room Y}
    (h : pairIndex S e ◂ₛ (x.space ⊗ₛ y.space) = x.space ⊗ₛ y.space) :
    e ◂ₛ (x ⊗ₛ y) = x ⊗ₛ y :=
  Room.ext (by rw [space_pair, h, Room.space_ten])

end RC

open RC _root_.Filter Filter

namespace Room

/-- Able to control a fresh GHZ at these cloud temperatures. -/
def Source (x : S.Room X) (l u : ℕ → ℝ) : Prop :=
  ∃ f, x.space = S.bare f ∧ ∀ᶠ m in deep, (f m).Taps (l m) (u m)

variable {l u : ℕ → ℝ} {x : S.Room X} {y : S.Room Y}

theorem Source.ten (hx : x.Source l u) (hy : y.Source l u) : (x ⊗ₛ y).Source l u := by
  obtain ⟨f,hf,hf'⟩ := hx; obtain ⟨g,hg,hg'⟩ := hy
  unfold Source
  rw [space_ten, hf, hg, ten_bare, perm_bare]
  refine ⟨_,rfl, ?_⟩
  filter_upwards [hf',hg'] with m h h'
  exact (h.ten h').perm _

theorem Source.control (hx : x.Source l u)
    (hy : y.space = S.bare (fun m => S.a.ghz _ (l m) (u m)))
    (e : Equiv.Perm (X × Y)) (he : ∀ p, (e p).1 = p.1) :
    e ◂ₛ (x ⊗ₛ y) = x ⊗ₛ y := by
  obtain ⟨f,hf,hf'⟩ := hx
  apply pair_fixed
  rw [hf, hy, ten_bare, perm_bare]
  apply S.bare_congr
  filter_upwards [hf'] with m h
  apply h.control (S.rated_fullReg _)
  intro i p; funext j
  exact he (p.1 j,p.2 j)

theorem Source.control' (hy : y.Source l u)
    (hx : x.space = S.bare (fun m => S.a.ghz _ (l m) (u m)))
    (e : Equiv.Perm (X × Y)) (he : ∀ p, (e p).2 = p.2) :
    e ◂ₛ (x ⊗ₛ y) = x ⊗ₛ y := by
  obtain ⟨f,hf,hf'⟩ := hy
  apply pair_fixed
  rw [hx, hf, ten_bare, perm_bare]
  apply S.bare_congr
  filter_upwards [hf'] with m h
  apply h.controlL (S.rated_fullReg _)
  intro i p; funext j
  exact he (p.1 j,p.2 j)

/-- Source at width t over the new bottom. -/
abbrev Taps (x : S.Room X) (t : ℝ) := x.Source (fun _ => 0) (fun _ => S.k*t)

end Room

namespace RC

variable (S X)

theorem source_old {s : ℝ} {l u : ℕ → ℝ}
    (h : ∀ᶠ m : ℕ in deep, (S.k : ℝ) * -(m:ℝ) ≤ l m ∧ l m ≤ u m ∧ u m ≤ S.k*s) :
    (old (S.beacon X s)).Source l u := by
  unfold Room.Source
  rw [space_old_beacon, mast_eq]
  refine ⟨_,rfl,?_⟩
  filter_upwards [h, S.eventually_above s] with m hm hm'
  exact (Core.Taps.ghz (S.rated_fullReg _) hm').sub hm.1 hm.2.1 hm.2.2

theorem taps_old {s t : ℝ} (ht : 0 ≤ t) (h : t ≤ s) : (old (S.beacon X s)).Taps t :=
  source_old S X (Eventually.of_forall fun _ =>
    ⟨mul_nonpos_of_nonneg_of_nonpos S.k_pos.le (neg_nonpos.mpr (by positivity)),
     mul_nonneg S.k_pos.le ht, mul_le_mul_of_nonneg_left h S.k_pos.le⟩)

variable {X}

theorem control_old {s t : ℝ} (h : s ≤ t) (e : Equiv.Perm (X × Y)) (he : ∀ p, (e p).2 = p.2) :
    e ◂ₛ (old (S.beacon X s) ⊗ₛ old (S.beacon Y t)) =
      old (S.beacon X s) ⊗ₛ old (S.beacon Y t) := by
  have hh : (old (S.beacon Y t)).Source (fun m => S.k * -(m:ℝ)) (fun _ => S.k*s) :=
    source_old S Y ((S.eventually_above s).mono fun _ hm =>
      ⟨le_rfl, hm, mul_le_mul_of_nonneg_left h S.k_pos.le⟩)
  exact hh.control' (by rw [space_old_beacon, mast_eq]; rfl) e he

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.RC
