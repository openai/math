module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Layout
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Mobile.Shutter

/-!
# Camera

Common requirements (for the actual and formal rows).
These drive:
* the absolute diagram, assembled from shutters;
* its behavior under deck, refinement, coefficient operations;
* comparison with star readings on lifted sectors (next files).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Set _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Absolute
open P2 SharedCat
open scoped Cut Classical
universe v u

open Mobile

variable {C : Type u} [Category.{v} C] [Abelian C]
universe w

structure Back (J : Finset ℝ) (I : Type) (p : Nat.Primes) (Z : C) extends Layout J I p where
  Op : Type w
  [mul : Monoid Op]
  X : Runs I p → C
  r {P Q} : P ≤ Q → (X P ⟶ X Q)
  fire {P Q} : Op → P ≤ Q → (X P ⟶ X Q)
  r_id (P) : r (le_refl P) = 𝟙 _
  fire_one {P Q} (h : P ≤ Q) : fire 1 h = r h
  fire_two {P Q R} (f g : Op) (h : P ≤ Q) (k : Q ≤ R) :
    fire f h ≫ fire g k = fire (g*f) (h.trans k)
  entry (P) : Z ⟶ X P
  entry_r {P Q} (h : P ≤ Q) : entry P ≫ r h = entry Q
  shutter {W} (s : Faces J) (a : ℝ → Tile p W) : Shutter I (X (toLayout.atRow s a))
  stable {W} {s t} {a b : ℝ → Tile p W} (u : s ≤ t) (h : Same s a b) (d) :
    ((shutter s a).level d).push (r (toLayout.same u h)) ≤ (shutter t b).level d
  fly_fit {W V} {s t} {a : ℝ → Tile p W} {b : ℝ → Tile p V} (f) (h : Raid s a t b) :
    (shutter s a).Fits (shutter t b) (fire f (toLayout.raid h))
  agree {W} (s : Faces J) (a : ℝ → Tile p W) (d e : Wind I) :
    (∀ i ∈ s.val, d (axis i) = e (axis i)) → (shutter s a).level d ≤ (shutter s a).level e

attribute [instance] Back.mul
attribute [reassoc] Back.fire_two Back.entry_r

namespace Back
variable {J : Finset ℝ} {I : Type} {p : Nat.Primes} {Z : C} (N : Back J I p Z)
variable {s : Faces J} {W : Coloring}

abbrev spot (α : Tag p W s) : N.X (N.full s) ⟶ N.X (N.shardRow α) :=
  N.r (N.full_mask s α.mask)

abbrev lock (s) (a : ℝ → Tile p W) := (N.shutter s a).level

end Back

structure Camera (J : Finset ℝ) (I : Type) (p : Nat.Primes) (Z : C) extends Back J I p Z where
  shine {W s} (α : Tag p W s) : X (toBack.shardRow α) ⟶ X (toBack.full s)
  shine_spot {W s} (α : Tag p W s) : shine α ≫ toBack.spot α = 𝟙 _
  shine_zero {W s} {α β : Tag p W s} : α ≠ β → shine α ≫ toBack.spot β = 0
  total_beam {W s} [Fintype (Tag p W s)] :
    (∑ α : Tag p W s, toBack.spot α ≫ shine α) = 𝟙 _
  fuzz {U : Atelier J p} {s} (A : U.Key s) (P : Runs I p) : Subobject (X P)
  fuzz_fire {U : Atelier J p} {s} {A : U.Key s} {P Q} (f) (h : P ≤ Q) :
    (fuzz A _).push (fire f h) ≤ fuzz A _
  shine_fuzz {U : Atelier J p} {s} {A : U.Key s} {W} (α : Tag p W s) :
    (fuzz A _).push (shine α) ≤ fuzz A _
  fuzz_miss {U : Atelier J p} {s} {A : U.Key s} {W} {α : Tag p W s} :
    A.Tiny W → fuzz A (toBack.shardRow α) ≠ ⊤ → ∃ a, α.Covers a ∧ A.Near a
  lock_fuzz {U : Atelier J p} {s} {A : U.Key s} {W} {a : ℝ → Tile p W} :
    A.Fit a → ∃ d, toBack.lock s a d ≤ fuzz A (toBack.atRow s a)
  fuzz_lock {U : Atelier J p} {W} :
    U.Allows W → ∀ s (a : ℝ → Tile p W) (d : Wind I),
      ∃ A : U.Key s, A.Center a ∧ fuzz A (toBack.atRow s a) ≤ toBack.lock s a d

attribute [reassoc] Camera.shine_spot

namespace Camera

open Back
variable {I : Type} {p : Nat.Primes}
variable {J : Finset ℝ} {s t u : Faces J} {W V U : Coloring}
variable {a : ℝ → Tile p W} {b : ℝ → Tile p V} {c : ℝ → Tile p U}
variable {A : C} {P Q R : Runs I p}
variable (N : Camera J I p A)

@[reassoc] lemma r_fire (f : N.Op) (h : P ≤ Q) (k : Q ≤ R) :
    N.r h ≫ N.fire f k = N.fire f (h.trans k) := by
  rw [← N.fire_one, N.fire_two, mul_one]

@[reassoc] lemma fire_r (f : N.Op) (h : P ≤ Q) (k : Q ≤ R) :
    N.fire f h ≫ N.r k = N.fire f (h.trans k) := by
  rw [← N.fire_one, N.fire_two, one_mul]

lemma fire_iso (f : N.Opˣ) (h : P ≤ Q) (k : Q ≤ P) :
    IsIso (N.fire f h) :=
  ⟨N.fire ↑(f⁻¹) k, by rw [fire_two,Units.inv_mul,fire_one]; exact N.r_id _,
    by rw [fire_two,Units.mul_inv,fire_one]; exact N.r_id _⟩


lemma two (h : P ≤ Q) (k : Q ≤ R) : N.r h ≫ N.r k = N.r (h.trans k) :=
  (congrArg _ (N.fire_one k).symm).trans ((N.r_fire _ _ _).trans (N.fire_one _))

abbrev raw (W) : Wallpaper J (Tile p W) A where
  obj s a := N.X (N.atRow s a)
  act u h := N.r (N.same u h)
  self _ _ := N.r_id _
  two _ _ _ _ := N.two ..
  leg _ _ := N.entry _
  along u h := N.entry_r (N.same u h)


section
variable {a b : ℝ → Tile p W}
abbrev lab (W) : Darkroom J (Tile p W) I A where
  raw := N.raw W
  sh := N.shutter
  stable := N.stable

/-- The lifted tile component on a face. -/
abbrev lift (s) (a : ℝ → Tile p W) := (N.shutter s a).obj
abbrev emit (s) (a : ℝ → Tile p W) := (N.shutter s a).emit

/-- The absolute diagram. -/
abbrev board (W) := (N.lab W).paper
abbrev whole (W) := (N.board W).whole
abbrev legs (W) := (N.board W).start

@[reassoc] lemma emit_act (u : s ≤ t) (h : Same s a b) :
    N.emit s a ≫ (N.board W).act u h =
      Pro.const.map (N.r (N.same u h)) ≫ N.emit t b :=
  (N.lab W).emit_act u h

@[reassoc] lemma legs_at (s) (a : ℝ → Tile p W) :
    (N.legs W).app s ≫ (N.board W).atTile s a =
      Pro.const.map (N.entry (N.atRow s a)) ≫ N.emit s a :=
  (N.board W).start_atTile s a

end

def fly (f : N.Op) (h : Raid s a t b) : N.lift s a ⟶ N.lift t b :=
  (N.shutter s a).map _ (N.fly_fit f h)

@[reassoc] lemma emit_fly (f : N.Op) (h : Raid s a t b) :
    N.emit s a ≫ N.fly f h = Pro.const.map (N.fire f (N.raid h)) ≫ N.emit t b :=
  (N.shutter s a).emit_map _ (N.fly_fit f h)

@[reassoc] lemma fly_two (f g : N.Op) (h : Raid s a t b) (k : Raid t b u c) :
    N.fly f h ≫ N.fly g k = N.fly (g*f) (h.trans k) := by
  rw [← cancel_epi (N.emit s a),emit_fly_assoc,emit_fly,emit_fly,
    ← Category.assoc,← Functor.map_comp,fire_two]

lemma act_eq {a' : ℝ → Tile p W} (e : s ≤ t) (k : Same s a a') :
    (N.board W).act e k = N.fly 1 (.id e k) := by
  rw [← cancel_epi (N.emit s a),emit_act,emit_fly,fire_one]

lemma fly_id : N.fly 1 (.refl (s := s) (a := a)) = 𝟙 _ :=
  (N.act_eq le_rfl .refl).symm.trans ((N.board W).self ..)

lemma fly_leg (f : N.Op) (h : Raid s a t b) (m : A ⟶ A)
    (ok : ∀ {P Q} (h : P ≤ Q), N.entry P ≫ N.fire f h = m ≫ N.entry Q) :
    (N.board W).leg s a ≫ N.fly f h =
      Pro.const.map m ≫ (N.board V).leg t b := by
  change (_ ≫ N.emit s a) ≫ _ = _ ≫ Pro.const.map _ ≫ N.emit t b
  rw [Category.assoc,emit_fly,← Category.assoc,← Pro.const.map_comp,ok,Functor.map_comp,
    Category.assoc]

section
variable (z : (ℝ → Tile p V) → ℝ → Tile p W)
    (same : ∀ {s : Faces J} {b d}, Same s b d → Same s (z b) (z d))
    (ra : ∀ (s : Faces J) b, Raid s (z b) s b)
    (f : N.Op)
include same ra f

def castAt (s : Faces J) : (N.whole W).obj s ⟶ (N.whole V).obj s :=
  (N.board V).draw (fun b => (N.board W).atTile s (z b) ≫ N.fly f (ra s b)) (by
    intro b d h
    rw [← (N.board W).same_atTile_assoc (same h),
        act_eq, act_eq, Category.assoc, fly_two, fly_two, one_mul, mul_one])

@[reassoc] lemma castAt_tile (s b) :
    N.castAt z same ra f s ≫ (N.board V).atTile s b =
      (N.board W).atTile s (z b) ≫ N.fly f (ra s b) :=
  (N.board V).draw_atTile ..

def cast : N.whole W ⟶ N.whole V where
  app := N.castAt z same ra f
  naturality _ _ g := (N.board V).whole_ext (fun _ => by
    rw [Category.assoc,Category.assoc,castAt_tile,
        Wallpaper.map_atTile_assoc _ g,Wallpaper.map_atTile _ g,castAt_tile_assoc,
        act_eq,act_eq,fly_two,fly_two,one_mul,mul_one])

end

lemma tile_fly_eq {a' : ℝ → Tile p W} (e : a = a') (h : Raid s a t b)
    (k : Raid s a' t b) (f : N.Op) :
    (N.board W).atTile s a ≫ N.fly f h = (N.board W).atTile s a' ≫ N.fly f k := by
  subst a'; rfl

/-- Refinement within a face, varying over the face diagram. -/
def refineMap (v : V.Push W) : N.whole W ⟶ N.whole V :=
  N.cast (project v) (fun h => h.project v) (fun s => .pr s v) 1

@[reassoc] lemma refine_tile (v : V.Push W) (s b) :
    (N.refineMap v).app s ≫ (N.board V).atTile s b =
    (N.board W).atTile s (project v b) ≫ N.fly 1 (.pr s v b) :=
  N.castAt_tile (project v) (fun h => h.project v) (fun s => .pr s v) 1 s b

lemma refine_id :
    N.refineMap (.id W) = 𝟙 _ :=
  NatTrans.ext (funext fun _ => (N.board W).whole_ext (fun _ => by
    rw [refine_tile,N.tile_fly_eq (project_id _) _ .refl,fly_id,NatTrans.id_app,
        Category.id_comp,Category.comp_id]))

@[reassoc] lemma refine_two (v : V.Push W) (w : U.Push V) :
    N.refineMap v ≫ N.refineMap w = N.refineMap (w.trans v) :=
  NatTrans.ext (funext fun _ => (N.board U).whole_ext (fun _ => by
    rw [NatTrans.comp_app,Category.assoc,refine_tile,refine_tile,refine_tile_assoc,
        fly_two,mul_one]; rfl))

variable (spin : WeilGroup p →* N.Op)

def turn (W) (w : WeilGroup p) : N.whole W ⟶ N.whole W :=
  N.cast (fun a => shift a w) (fun h => h.shift w) (fun s a => .sh s a w) (spin w)

@[reassoc] lemma turn_tile (w : WeilGroup p) (s) (a : ℝ → Tile p W) :
    (N.turn spin W w).app s ≫ (N.board W).atTile s a =
    (N.board W).atTile s (shift a w) ≫ N.fly (spin w) (.sh s a w) :=
  N.castAt_tile (fun a => shift a w) (fun h => h.shift w) (fun s a => .sh s a w) _ _ _

lemma turn_trivial {w : WeilGroup p} (h : w ∈ W.kernel p) (k : spin w = 1) :
    N.turn spin W w = 𝟙 _ :=
  NatTrans.ext (funext fun _ => (N.board W).whole_ext (fun _ => by
    rw [turn_tile,k,N.tile_fly_eq (shift_same h _) _ .refl,fly_id,NatTrans.id_app,
        Category.id_comp,Category.comp_id]))

lemma turn_one :
    N.turn spin W 1 = 𝟙 _ :=
  N.turn_trivial spin ((W.kernel p).one_mem) (map_one _)

lemma turn_mul (w w') :
    N.turn spin W (w*w') = N.turn spin W w' ≫ N.turn spin W w :=
  NatTrans.ext (funext fun _ => (N.board W).whole_ext (fun _ => by
    rw [turn_tile,NatTrans.comp_app,Category.assoc,turn_tile,turn_tile_assoc,
        fly_two,map_mul]
    exact N.tile_fly_eq (shift_two ..).symm ..))

lemma turn_refine (v : V.Push W) (w) :
    N.turn spin W w ≫ N.refineMap v = N.refineMap v ≫ N.turn spin V w :=
  NatTrans.ext (funext fun _ => (N.board V).whole_ext (fun _ => by
    rw [NatTrans.comp_app,NatTrans.comp_app,Category.assoc,Category.assoc,
        turn_tile,refine_tile,turn_tile_assoc,refine_tile_assoc,fly_two,fly_two,
        one_mul,mul_one]
    exact N.tile_fly_eq (project_shift ..).symm ..))

def action (W) : WeilGroup p →* End (N.whole W) where
  toFun := N.turn spin W
  map_one' := N.turn_one spin
  map_mul' := N.turn_mul spin

end Camera
end BSD.P3.Absolute

end OAI.NumberTheory.BirchSwinnertonDyer
