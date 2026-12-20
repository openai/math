module
public import OAI.NumberTheory.HeckeWeil.G.DupCat
public import OAI.NumberTheory.HeckeWeil.G.DupReflection
public import OAI.NumberTheory.HeckeWeil.G.Latitude

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

/-! # Lattice and cone structure on the spectator web -/

namespace Dup
open OAI.NumberTheory.HeckeWeil.AR Web Filter
open scoped Topology

variable {F : Frame} {A T : F} {W : Web F}

variable [Lat W] {x y : W (A ▣ T)}

instance : Len (Point W A) := ⟨fun a => finalVal fun T => len (view a T)⟩
instance : Shift (Point W A) := ⟨fun a s => read fun T => shift (view a T) s, 1⟩
instance : Min (Point W A) := ⟨fun a b => read fun T => view a T ⊓ view b T⟩
instance : Max (Point W A) := ⟨fun a b => read fun T => view a T ⊔ view b T⟩
instance : LE (Point W A) := ⟨fun a b => a ⊓ b = a⟩

namespace Rep

variable {a b : Point W A}

lemma len (hx : Rep x a) : len a = len x :=
  final_eq T fun U p => by rw [← hx.run p]; simp [Pad.run, Pad.flow]

lemma shift (hx : Rep x a) (s) : Rep (shift x s) (shift a s) :=
  rep_read fun U p => by rw [← hx.run p]; simp [Pad.run, Pad.flow, Lat.shift_ten, Lat.act_shift]

lemma inf (hx : Rep x a) (hy : Rep y b) : Rep (x ⊓ y) (a ⊓ b) :=
  rep_read fun U p => by
    rw [← hx.run p, ← hy.run p]; simp [Pad.run, Pad.flow, Lat.inf_ten, Lat.act_inf]

lemma sup (hx : Rep x a) (hy : Rep y b) : Rep (x ⊔ y) (a ⊔ b) :=
  rep_read fun U p => by
    rw [← hx.run p, ← hy.run p]; simp [Pad.run, Pad.flow, Lat.sup_ten, Lat.act_sup]

lemma le (hx : Rep x a) (hy : Rep y b) : a ≤ b ↔ x ≤ y :=
  ((hx.inf hy).eq_iff hx).trans inf_eq_left

end Rep

instance : Lattice (Point W A) where
  le := (· ≤ ·)
  sup := (· ⊔ ·)
  inf := (· ⊓ ·)
  le_refl a := by
    obtain ⟨T, x, h⟩ := one a
    exact (h.le h).mpr le_rfl
  le_trans a b c := by
    obtain ⟨T, x, y, z, h, i, j⟩ := three a b c
    rw [h.le i, i.le j, h.le j]
    exact le_trans
  le_antisymm a b := by
    obtain ⟨T, x, y, h, i⟩ := two a b
    rw [h.le i, i.le h, h.eq_iff i]
    exact le_antisymm
  inf_le_left a b := by
    obtain ⟨T, x, y, h, i⟩ := two a b
    exact ((h.inf i).le h).mpr inf_le_left
  inf_le_right a b := by
    obtain ⟨T, x, y, h, i⟩ := two a b
    exact ((h.inf i).le i).mpr inf_le_right
  le_inf a b c := by
    obtain ⟨T, x, y, z, h, i, j⟩ := three a b c
    rw [h.le i, h.le j, h.le (i.inf j)]
    exact le_inf
  le_sup_left a b := by
    obtain ⟨T, x, y, h, i⟩ := two a b
    exact (h.le (h.sup i)).mpr le_sup_left
  le_sup_right a b := by
    obtain ⟨T, x, y, h, i⟩ := two a b
    exact (i.le (h.sup i)).mpr le_sup_right
  sup_le a b c := by
    obtain ⟨T, x, y, z, h, i, j⟩ := three a b c
    rw [h.le j, i.le j, (h.sup i).le j]
    exact sup_le

variable [Rich F]

instance : WBT (Point W A) where
  toCat := (inferInstance : Cat (web W A))
  rate_nonneg := zero_le_one
  shift_zero a := by
    obtain ⟨T, x, h⟩ := one a
    exact (h.shift 0).eq h (by simp)
  shift_shift a s t := by
    obtain ⟨T, x, h⟩ := one a
    exact ((h.shift s).shift t).eq (h.shift _) (Axis.shift_shift ..)
  len_zero := (rep_zero (T := A)).len.trans Axis.len_zero
  len_shift a s := by
    obtain ⟨T, x, h⟩ := one a
    rw [(h.shift s).len, h.len, Axis.len_shift, Lat.rate_one]
    rfl
  dist_sq_shift a b s := by
    obtain ⟨T, x, y, h, i⟩ := two a b
    rw [(h.shift s).dist i, h.dist i, h.len, i.len, Axial.dist_sq_shift, Lat.rate_one]
    rfl
  len_mono a b := by
    obtain ⟨T, x, y, h, i⟩ := two a b
    rw [h.le i, h.len, i.len]
    exact fun g => ValLat.len_mono g
  len_val a b := by
    obtain ⟨T, x, y, h, i⟩ := two a b
    rw [(h.inf i).len, (h.sup i).len, h.len, i.len]
    exact ValLat.len_val ..
  shift_mono s a b := by
    obtain ⟨T, x, y, h, i⟩ := two a b
    rw [h.le i, (h.shift s).le (i.shift s)]
    exact fun g => ShiftLat.shift_mono s g
  monotone_shift a s t g := by
    obtain ⟨T, x, h⟩ := one a
    exact ((h.shift s).le (h.shift t)).mpr (ShiftLat.monotone_shift x g)
  dist_sq_sort a b c d := by
    obtain ⟨T, x, y, z, w, h, i, j, m⟩ := four a b c d
    rw [(h.inf i).dist (j.inf m), (h.sup i).dist (j.sup m), h.dist j, i.dist m]
    exact WBT.dist_sq_sort ..

instance : Lat (web W) where
  kit A := LatKit.of (Point W A)
  rate_one _ := rfl
  act_inf g a b := by
    obtain ⟨T, x, y, h, i⟩ := two a b
    exact ((h.inf i).act g).eq ((h.act g).inf (i.act g)) (Lat.act_inf ..)
  act_shift g a s := by
    obtain ⟨T, x, h⟩ := one a
    exact ((h.shift s).act g).eq ((h.act g).shift s) (Lat.act_shift ..)
  inf_ten a b z0 := by
    obtain ⟨T, x, y, h, i⟩ := two a b
    obtain ⟨_, z, j⟩ := one z0
    exact ((h.inf i).ten j).eq ((h.ten j).inf (i.ten j))
      (by simp [weave, Lat.inf_ten, Lat.act_inf])
  sup_ten a b z0 := by
    obtain ⟨T, x, y, h, i⟩ := two a b
    obtain ⟨_, z, j⟩ := one z0
    exact ((h.sup i).ten j).eq ((h.ten j).sup (i.ten j))
      (by simp [weave, Lat.sup_ten, Lat.act_sup])
  shift_ten a s z0 := by
    obtain ⟨T, x, h⟩ := one a
    obtain ⟨_, z, j⟩ := one z0
    exact ((h.shift s).ten j).eq ((h.ten j).shift s)
      (by simp [weave, Lat.shift_ten, Lat.act_shift])

instance [TrivialCenter W] : TrivialCenter (web W) where
  center a ha := by
    obtain ⟨T, x, h⟩ := one a
    exact h.center.mpr (TrivialCenter.center _ (h.len.symm.trans ha))

lemma inject_law : (inject W).Law where
  inf {A} x y := (rep_inject _ A).eq ((rep_inject x A).inf (rep_inject y A)) (Lat.inf_ten ..)
  sup {A} x y := (rep_inject _ A).eq ((rep_inject x A).sup (rep_inject y A)) (Lat.sup_ten ..)
  shift {A} x s := (rep_inject _ A).eq ((rep_inject x A).shift s) (Lat.shift_ten ..)

omit [Lat W] [Rich F] in
private lemma cancel_tape (T : F) {x y : W A}
    (h : x ⊗ᵍ W.o T = y ⊗ᵍ W.o T) : x = y := (isometry_ten_r _).injective h

lemma lift_law {W' : Web F} [Lat W'] [Idempotent W'] {e : Emb W W'} (g : e.Law) :
    (lift e).Law where
  inf a b := by
    obtain ⟨T, x, y, h, i⟩ := two a b
    apply cancel_tape T
    erw [← (h.inf i).lift, Lat.inf_ten, ← h.lift, ← i.lift, g.inf]
  sup a b := by
    obtain ⟨T, x, y, h, i⟩ := two a b
    apply cancel_tape T
    erw [← (h.sup i).lift, Lat.sup_ten, ← h.lift, ← i.lift, g.sup]
  shift a s := by
    obtain ⟨T, x, h⟩ := one a
    apply cancel_tape T
    erw [← (h.shift s).lift, Lat.shift_ten, ← h.lift, g.shift]

lemma rep_anchor (s) :
    Rep (anchor s : W (A ▣ T)) (anchor s) :=
  rep_zero.shift s

lemma Rep.clip {a : Point W A} (hx : Rep x a) (s t) :
    Rep (clip x s t) (clip a s t) :=
  (hx.inf (rep_anchor t)).sup (rep_anchor s)

instance [AllTight W] : AllTight (web W) where
  tight a := by
    obtain ⟨T, x, h⟩ := one a
    apply isClosed_tight.mem_of_tendsto
      ((h.tendsto_iff (fun t => h.clip (-t) t)).mpr (AllTight.tight x).tendsto_clip)
    exact .of_forall fun _ => (capped_clip ..).tight

variable [Conic W]

instance : Dil (Point W A) := ⟨fun s a => read fun T => dil s (view a T)⟩

omit [Rich F] in
lemma Rep.dil {a : Point W A} (hx : Rep x a) (s) : Rep (dil s x) (dil s a) :=
  rep_read fun U p => by
    rw [← hx.run p]
    unfold Pad.run Pad.flow
    rw [← act_dil, ← ten_dil]
    simp

instance : WBTCone (Point W A) where
  dil_nonpos {t} ht a := by
    obtain ⟨T, x, h⟩ := one a
    exact (h.dil t).eq rep_zero (dil_nonpos ht x)
  dil_one a := by
    obtain ⟨T, x, h⟩ := one a
    exact (h.dil 1).eq h (by simp)
  dil_mul {t s} ht hs a := by
    obtain ⟨T, x, h⟩ := one a
    exact (h.dil _).eq ((h.dil s).dil t) (Cone.dil_mul ht hs x)
  dist_dil {t} ht a b := by
    obtain ⟨T, x, y, h, i⟩ := two a b
    rw [(h.dil t).dist (i.dil t), h.dist i, Cone.dist_dil ht]
  dist_dil_self {t s} ht hs a := by
    obtain ⟨T, x, h⟩ := one a
    rw [(h.dil t).dist (h.dil s), h.size, Cone.dist_dil_self ht hs]
  dil_mono t a b := by
    obtain ⟨T, x, y, h, i⟩ := two a b
    rw [h.le i, (h.dil t).le (i.dil t)]
    exact fun e => WBTCone.dil_mono t e

instance : Conic (web W) where
  cone A := ConeKit.of (Point W A)

end OAI.NumberTheory.HeckeWeil.G.Dup
