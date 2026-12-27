module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.System
import Mathlib.Tactic.Linarith

/-!
# Embeddings and pullback

An embedding uses a count-preserving braided additive functor for systems,
a braided additive functor at the level of raw geometries. We allow rescaling
by a constant factor.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory MonoidalCategory
open CategoryTheory.Functor.Monoidal

namespace BSD.H2
open CAT

variable {G H K : Rig}

namespace Raw

structure Embedding (X : Raw G) (Y : Raw H)
    (F : G ⥤ H) [F.Additive] [F.Braided] (c : ℝ) where
  pos : 0 < c
  map {A : G} : X.pt A → Y.pt (F.obj A)
  dist_map {A} (x y : X.pt A) : dist (map x) (map y) = c * dist x y
  map_zero (A) : map (0 : X.pt A) = 0
  map_sup {A} (x y : X.pt A) : map (x ⊔ y) = map x ⊔ map y
  map_inf {A} (x y : X.pt A) : map (x ⊓ y) = map x ⊓ map y
  map_shift {A} (t) (x : X.pt A) : map (shift t x) = shift (c * t) (map x)
  map_act {A B} (e : A ≅ B) (x : X.pt A) : map (e ◃ x) = F.mapIso e ◃ map x
  map_ten {A B} (x : X.pt A) (y : X.pt B) :
    map (x ⊗ₛ y) = μIso F A B ◃ (map x ⊗ₛ map y)
  map_blk {A B C} (s : SumFrame A B C) (x y) : map s⟬x, y⟭ = (s.image F)⟬map x, map y⟭

namespace Embedding

attribute [simp] map_zero map_sup map_inf map_shift map_act map_ten map_blk dist_map

variable {X : Raw G} {Y : Raw H}
  {F : G ⥤ H} [F.Additive] [F.Braided] {c : ℝ}
  (f : X.Embedding Y F c) {A B C : G}

@[simp] theorem norm_map (x : X.pt A) : dist 0 (f.map x) = c * dist 0 x := by
  simpa using f.dist_map 0 x

@[simp] theorem map_inj (x y : X.pt A) : f.map x = f.map y ↔ x = y := by
  rw [← dist_eq_zero, dist_map, mul_eq_zero, or_iff_right f.pos.ne', dist_eq_zero]

@[simp] theorem map_le (x y : X.pt A) : f.map x ≤ f.map y ↔ x ≤ y := by
  rw [← sup_eq_right, ← map_sup, map_inj, sup_eq_right]

theorem mono (A : G) : Monotone (f.map (A := A)) := fun _ _ => (map_le ..).mpr

@[simp] theorem vol_map (x : X.pt A) : vol (f.map x) = c * vol x := by
  have h := congrArg (· ^ 2) (f.dist_map (shift 1 x) 0)
  rw [map_shift, dist_sq_shift, dist_map, map_zero, vol_zero,
    mul_pow c (dist (shift 1 x) 0), dist_sq_shift, vol_zero, mass_eq, mass_eq] at h
  apply mul_left_cancel₀ f.pos.ne'
  linarith only [h]

@[simp] theorem map_proj (s : SumFrame A B C) (z : X.pt C) :
    f.map (prj s z) = prj (s.image F) (f.map z) :=
  (grade_map _ _ _ _ _ f.map_sup f.map_inf (f.map_blk s) z).1.symm

@[simp] theorem map_restr (s : SumFrame A B C) (z : X.pt C) :
    f.map (rst s z) = rst (s.image F) (f.map z) :=
  (grade_map _ _ _ _ _ f.map_sup f.map_inf (f.map_blk s) z).2.symm

@[simp] theorem pair_map (x y : X.pt A) :
    pair (f.map x) (f.map y) = c ^ 2 * pair x y := by
  rw [pair, pair, norm_map, norm_map, dist_map]
  ring

@[simp] theorem cross_map (x x' : X.pt A) (y y' : X.pt B) :
    cross (f.map x) (f.map x') (f.map y) (f.map y') = c ^ 2 * cross x x' y y' := by
  rw [cross, cross, ← Y.dist_act (μIso F A B), ← map_ten, ← map_ten, dist_map, dist_map, dist_map]
  ring

@[simp] theorem centered_map (x : X.pt A) : Centered (f.map x) ↔ Centered x := by
  rw [Centered, ← f.map_zero A, cross_map, mul_eq_zero,
    or_iff_right (pow_ne_zero _ f.pos.ne')]
  rfl

@[fun_prop] theorem continuous (A : G) : Continuous (f.map (A := A)) :=
  (LipschitzWith.of_dist_le_mul (K := ⟨c, f.pos.le⟩) fun _ _ => (dist_map ..).le).continuous

include f in
theorem factor [Y.Factor] : X.Factor := by
  constructor
  intro A B x x' y y'
  apply mul_left_cancel₀ (pow_ne_zero 2 f.pos.ne')
  rw [← f.cross_map, Factor.eq]
  simp only [vol_map]; ring

section
variable [X.Geo] [Y.Geo]

@[simp] theorem map_mix (t : ℝ) (x y : X.pt A) :
    f.map (mix t x y) = mix t (f.map x) (f.map y) :=
  map_mix_of_dist _ c f.dist_map ..

@[simp] theorem map_mid (x y : X.pt A) :
    f.map (mid x y) = mid (f.map x) (f.map y) := f.map_mix ..

variable [X.Conical] [Y.Conical]

@[simp] theorem map_scale (t : ℝ) (x : X.pt A) :
    f.map (scale t x) = scale t (f.map x) :=
  map_scale_of_mix _ (f.map_zero _) f.map_mix ..

@[simp] theorem map_plus (x y : X.pt A) :
    f.map (plus x y) = plus (f.map x) (f.map y) := by
  rw [plus, plus, map_scale, map_mid]
end

def refl (X : Raw G) : X.Embedding X (𝟭 G) 1 where
  pos := one_pos
  map x := x
  dist_map x y := (one_mul _).symm
  map_zero _ := rfl
  map_sup _ _ := rfl
  map_inf _ _ := rfl
  map_shift t x := by rw [one_mul]
  map_act _ _ := rfl
  map_ten _ _ := (X.act_refl _).symm
  map_blk _ _ _ := rfl

/-- Composition with explicitly chosen factor to help defeq. -/
def trans {Z : Raw K} {D : H ⥤ K} [D.Additive] [D.Braided] {d : ℝ}
    (g : Y.Embedding Z D d) {s : ℝ} (h : s = d * c) :
    X.Embedding Z (F ⋙ D) s where
  pos := h.symm ▸ mul_pos g.pos f.pos
  map x := g.map (f.map x)
  dist_map x y := (g.dist_map ..).trans (by rw [dist_map, h, mul_assoc])
  map_zero A := by rw [map_zero, map_zero]
  map_sup x y := by rw [map_sup, map_sup]
  map_inf x y := by rw [map_inf, map_inf]
  map_shift t x := by rw [map_shift, map_shift, h, mul_assoc]
  map_act e x := by rw [map_act, map_act]; rfl
  map_ten x y := by rw [map_ten, map_act, map_ten, ← Device.act_trans]; rfl
  map_blk s x y := by rw [map_blk, map_blk]; rfl

end Embedding
end Raw

variable {P : Places}

structure System.Embedding (S : System P G) (T : System P H) (c : ℝ) where
  F : G ⥤ H
  [additive : F.Additive]
  [braided : F.Braided]
  cnt_obj (A) : cnt (F.obj A) = cnt A
  gen : S.gen.Embedding T.gen F c
  loc (v : P) : (S.loc v).Embedding (T.loc v) F c
  map_R (v) {A} (x : S.gen.pt A) : (loc v).map (S.R v x) = T.R v (gen.map x)

namespace System.Embedding

attribute [instance] additive braided
attribute [simp] cnt_obj map_R

abbrev refl (S : System P G) : S.Embedding S 1 where
  F := 𝟭 _
  cnt_obj _ := rfl
  gen := .refl _
  loc _ := .refl _
  map_R _ _ _ := rfl

variable {S : System P G} {T : System P H} {U : System P K} {c d s : ℝ}

abbrev trans (f : S.Embedding T c) (g : T.Embedding U d) (h : s = d * c) :
    S.Embedding U s where
  F := f.F ⋙ g.F
  cnt_obj A := (g.cnt_obj _).trans (f.cnt_obj A)
  gen := f.gen.trans g.gen h
  loc v := (f.loc v).trans (g.loc v) h
  map_R v _ x := (congrArg (g.loc v).map (f.map_R v x)).trans (g.map_R ..)

end System.Embedding

/-! ## Pullback -/

namespace Raw

variable (X : Raw H) (F : G ⥤ H) [F.Additive] [F.Braided]

def pull : Raw G where
  toDevice := X.toDevice.pull F
  zero A := X.zero (F.obj A)
  lattice A := X.lattice (F.obj A)
  shifted A := X.shifted (F.obj A)
  loose A := X.loose (F.obj A)
  based A := X.based (F.obj A)
  mass_eq A := X.mass_eq (F.obj A)
  act_zero e := X.act_zero (F.mapIso e)
  act_sup e := X.act_sup (F.mapIso e)
  act_shift e := X.act_shift (F.mapIso e)
  ten_zero_zero A B := (congrArg (X.act (μIso F A B)) (X.ten_zero_zero ..)).trans (X.act_zero _)
  sup_ten {A B} x x' y := (congrArg (X.act (μIso F A B)) (X.sup_ten x x' y)).trans (X.act_sup ..)
  inf_ten {A B} x x' y := (congrArg (X.act (μIso F A B)) (X.inf_ten x x' y)).trans (act_inf ..)
  shift_ten {A B} t x y :=
    (congrArg (X.act (μIso F A B)) (X.shift_ten t x y)).trans (X.act_shift ..)
  blk s := X.blk (s.image F)
  proj s := X.proj (s.image F)
  restr s := X.restr (s.image F)
  blk_zero s := X.blk_zero (s.image F)
  blk_sup s := X.blk_sup (s.image F)
  blk_inf s := X.blk_inf (s.image F)
  blk_shift s := X.blk_shift (s.image F)
  dist_blk_sq s x y x' y' := (X.dist_blk_sq (s.image F) x y x' y').trans (by
    rw [share_map F s.gd, share_map F s.gd.symm])
  blk_swap s := X.blk_swap (s.image F)
  blk_assoc s l r x y z := by
    rw [SumFrame.image_assoc]
    exact X.blk_assoc ..
  act_mapIso_blk s t e f x y := by
    change X.act (F.mapIso _) _ = _
    rw [← SumFrame.image_mapIso]
    exact X.act_mapIso_blk ..
  blk_ten {A B C D} s x y z := by
    change X.act (μIso F C D) (X.ten (X.blk (s.image F) x y) z) = _
    rw [X.blk_ten, ← s.right_μIso F D]
    exact X.act_mapIso_blk ..
  shear_id {A} _ s x y h := by
    change X.act (F.mapIso _) _ = _
    rw [SumFrame.map_shearIso, F.map_id]
    exact X.shear_id _ h
  le_upper s := X.le_upper (s.image F)
  upper_le s := X.upper_le (s.image F)
  lower_le s := X.lower_le (s.image F)
  le_lower s := X.le_lower (s.image F)

def pullEmb : (X.pull F).Embedding X F 1 where
  pos := one_pos
  map x := x
  dist_map _ _ := (one_mul _).symm
  map_zero _ := rfl
  map_sup _ _ := rfl
  map_inf _ _ := rfl
  map_shift _ _ := by rw [one_mul]
  map_act _ _ := rfl
  map_ten _ _ := rfl
  map_blk _ _ _ := rfl

instance [X.Geo] : (X.pull F).Geo where
  complete A := inferInstanceAs (CompleteSpace (X.pt (F.obj A)))
  cat A := inferInstanceAs (CAT0 (X.pt (F.obj A)))

instance [X.AllTight] : (X.pull F).AllTight where
  tight A := inferInstanceAs (Tight (X.pt (F.obj A)))

instance [X.Geo] [X.Conical] : (X.pull F).Conical where
  cone A := inferInstanceAs (IsCone (X.pt (F.obj A)))

instance [X.Factor] : (X.pull F).Factor := (X.pullEmb F).factor

end Raw

namespace System

variable (S : System P H) (F : G ⥤ H) [F.Additive] [F.Braided]

abbrev pull : System P G where
  gen := S.gen.pull F
  loc v := (S.loc v).pull F
  R v _ x := S.R v x
  dist_R v _ := S.dist_R v
  norm_R v _ := S.norm_R v
  R_shift v _ := S.R_shift v
  R_act v _ _ e := S.R_act v (F.mapIso e)
  R_ten v A B _ _ :=
    (S.R_act v (μIso F A B) _).trans (congrArg ((S.loc v).act _) (S.R_ten ..))
  R_blk v _ _ _ s := S.R_blk v (s.image F)

abbrev pullEmb (hc : ∀ A, cnt (F.obj A) = cnt A) : (S.pull F).Embedding S 1 where
  F := F
  cnt_obj := hc
  gen := S.gen.pullEmb F
  loc v := (S.loc v).pullEmb F
  map_R _ _ _ := rfl

end System
end BSD.H2

end OAI.NumberTheory.BirchSwinnertonDyer
