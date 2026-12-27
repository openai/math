module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Embedding
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.Convex
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Near
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Fold
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Mix

/-!
# Subgeometries

Including the tight component of the origin; all operations restrict.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory MonoidalCategory _root_.Filter Filter Topology
namespace BSD.H2
open CAT

variable {G H : Rig} {X : Raw G}

namespace Raw
namespace Embedding

variable {A : G}

variable {Y : Raw H} {F : G ⥤ H} [F.Additive] [F.Braided] {c : ℝ} (f : X.Embedding Y F c)

@[simp] theorem map_crop (x : X.pt A) (r : ℝ) (y : X.pt A) :
    f.map (crop x r y) = crop (f.map x) (c * r) (f.map y) := by simp [crop]

@[simp] theorem bound_map (x y : X.pt A) : Bound (f.map x) (f.map y) ↔ Bound x y := by
  constructor
  · rintro ⟨r, h, l, u⟩
    refine ⟨r/c, div_nonneg h f.pos.le, (f.map_le ..).mp ?_, (f.map_le ..).mp ?_⟩
    · rwa [map_shift, mul_neg, mul_div_cancel₀ _ f.pos.ne']
    · rwa [map_shift, mul_div_cancel₀ _ f.pos.ne']
  · rintro ⟨r, h, l, u⟩
    exact ⟨c * r, mul_nonneg f.pos.le h, by simpa using f.mono A l, by simpa using f.mono A u⟩

@[simp] theorem near_map (x y : X.pt A) : Near (f.map x) (f.map y) ↔ Near x y := by
  constructor
  · intro h
    have h' := tendsto_iff_dist_tendsto_zero.mp (h.tendsto_crop.comp
      (tendsto_id.const_mul_atTop f.pos))
    simp only [Function.comp_def, id, ← map_crop, dist_map] at h'
    rw [near_iff_tendsto_crop, tendsto_iff_dist_tendsto_zero]
    simpa [mul_assoc, f.pos.ne'] using h'.const_mul (c⁻¹)
  · exact Near.map_of_bound f.map (f.continuous A) fun _ _ => (f.bound_map ..).mpr

include f in
theorem allTight [Y.AllTight] : X.AllTight :=
  ⟨fun _ => ⟨fun _ _ => (f.near_map ..).mp (near _ _)⟩⟩

end Embedding

/-- Stable under all operations. -/
structure Region (X : Raw G) where
  set (A : G) : Set (X.pt A)
  zero_mem (A) : 0 ∈ set A
  sup_mem {A x y} : x ∈ set A → y ∈ set A → x ⊔ y ∈ set A
  inf_mem {A x y} : x ∈ set A → y ∈ set A → x ⊓ y ∈ set A
  shift_mem {A} (t) {x} : x ∈ set A → shift t x ∈ set A
  act_mem {A B} (e : A ≅ B) {x} : x ∈ set A → e ◃ x ∈ set B
  ten_mem {A B x y} : x ∈ set A → y ∈ set B → x ⊗ₛ y ∈ set (A ⊗ B)
  blk_mem {A B C} (s : SumFrame A B C) {x y} :
    x ∈ set A → y ∈ set B → s⟬x, y⟭ ∈ set C
  proj_mem {A B C} (s : SumFrame A B C) {z} : z ∈ set C → prj s z ∈ set A
  restr_mem {A B C} (s : SumFrame A B C) {z} : z ∈ set C → rst s z ∈ set B

variable {A B C : G}

namespace Region

variable (p : X.Region)

section Construction

local instance (A : G) : Zero (p.set A) := ⟨⟨0, p.zero_mem A⟩⟩

local instance (A : G) : Lattice (p.set A) := Subtype.lattice
  (fun _ _ => p.sup_mem) (fun _ _ => p.inf_mem)

local instance (A : G) : Shifted (p.set A) where
  mass := mass (X.pt A)
  vol x := vol x.1
  shift t x := ⟨_, p.shift_mem t x.2⟩
  mass_nonneg := mass_nonneg
  vol_mono _ _ := @vol_mono (X.pt A) _ _ _ _
  vol_modular x y := vol_modular x.1 y.1
  shift_zero x := Subtype.ext (shift_zero x.1)
  shift_shift s t x := Subtype.ext (shift_shift s t x.1)
  vol_shift t x := vol_shift t x.1
  shift_mono {_ _ x y} h := shift_mono (x:=x.1) (y:=y.1) h

local instance (A : G) : Loose (p.set A) where
  dist_sq_sort x y z w := dist_sq_sort x.1 y.1 z.1 w.1
  dist_sq_shift t x y := dist_sq_shift t x.1 y.1

local instance (A : G) : Based (p.set A) := ⟨(vol_zero (X:=X.pt A))⟩

def raw : Raw G where
  pt A := p.set A
  act e x := ⟨_, p.act_mem e x.2⟩
  ten x y := ⟨_, p.ten_mem x.2 y.2⟩
  blk s x y := ⟨_, p.blk_mem s x.2 y.2⟩
  proj s z := ⟨_, p.proj_mem s z.2⟩
  restr s z := ⟨_, p.restr_mem s z.2⟩
  act_refl x := Subtype.ext (X.act_refl x.1)
  act_trans e f x := Subtype.ext (X.act_trans e f x.1)
  dist_act e x y := X.dist_act e x.1 y.1
  dist_ten_left x y z := X.dist_ten_left x.1 y.1 z.1
  dist_ten_right x y z := X.dist_ten_right x.1 y.1 z.1
  act_tensor e f x y := Subtype.ext (X.act_tensor e f x.1 y.1)
  act_assoc x y z := Subtype.ext (X.act_assoc x.1 y.1 z.1)
  act_braid x y := Subtype.ext (X.act_braid x.1 y.1)
  mass_eq A := X.mass_eq A
  act_zero e := Subtype.ext (X.act_zero e)
  act_sup e x y := Subtype.ext (X.act_sup e x.1 y.1)
  act_shift e t x := Subtype.ext (X.act_shift e t x.1)
  ten_zero_zero A B := Subtype.ext (X.ten_zero_zero A B)
  sup_ten x y z := Subtype.ext (X.sup_ten x.1 y.1 z.1)
  inf_ten x y z := Subtype.ext (X.inf_ten x.1 y.1 z.1)
  shift_ten t x y := Subtype.ext (X.shift_ten t x.1 y.1)
  blk_zero s := Subtype.ext (X.blk_zero s)
  blk_sup s x y z w := Subtype.ext (X.blk_sup s x.1 y.1 z.1 w.1)
  blk_inf s x y z w := Subtype.ext (X.blk_inf s x.1 y.1 z.1 w.1)
  blk_shift s t x y := Subtype.ext (X.blk_shift s t x.1 y.1)
  dist_blk_sq s x y z w := X.dist_blk_sq s x.1 y.1 z.1 w.1
  blk_swap s x y := Subtype.ext (X.blk_swap s x.1 y.1)
  blk_assoc s l r x y z := Subtype.ext (X.blk_assoc s l r x.1 y.1 z.1)
  act_mapIso_blk s t e f x y := Subtype.ext (X.act_mapIso_blk s t e f x.1 y.1)
  blk_ten s x y z := Subtype.ext (X.blk_ten s x.1 y.1 z.1)
  shear_id s x y h := Subtype.ext (X.shear_id s (x:=x.1) (y:=y.1) h)
  le_upper s z := X.le_upper s z.1
  upper_le s z x := X.upper_le s z.1 x.1
  lower_le s z := X.lower_le s z.1
  le_lower s z y := X.le_lower s z.1 y.1

end Construction

def emb : p.raw.Embedding X (𝟭 G) 1 where
  pos := one_pos
  map x := x.1
  dist_map _ _ := (one_mul _).symm
  map_zero _ := rfl
  map_sup _ _ := rfl
  map_inf _ _ := rfl
  map_shift t _ := by rw [one_mul]; rfl
  map_act _ _ := rfl
  map_ten _ _ := (X.act_refl _).symm
  map_blk _ _ _ := rfl

instance [X.AllTight] : p.raw.AllTight := p.emb.allTight
instance [X.Factor] : p.raw.Factor := p.emb.factor

theorem geo [X.Geo] (hc : ∀ A, IsClosed (p.set A))
    (hm : ∀ A, MixClosed (p.set A)) : p.raw.Geo where
  complete A := (hc A).completeSpace_coe
  cat A := inferInstanceAs (CAT0 (p.set A))

theorem conical [X.Geo] [X.Conical] [p.raw.Geo]
    (h : ∀ {A} t, Set.MapsTo (scale t) (p.set A) (p.set A)) : p.raw.Conical where
  cone A := by
    constructor
    refine ⟨fun t x => ⟨_, h t x.2⟩, ?_⟩
    exact
      { zero := fun x => Subtype.ext (scale_zero x.1)
        one := fun x => Subtype.ext (scale_one x.1)
        ray := fun x _ _ hs ht => ray_scale x.1 hs ht
        dist_eq := fun ht x y => dist_scale_scale ht x.1 y.1 }

variable {p}

@[simp] theorem val_zero (p : X.Region) (A : G) : (0 : p.raw.pt A).1 = 0 := rfl

@[simp] theorem val_sup (x y : p.raw.pt A) : (x ⊔ y).1 = x.1 ⊔ y.1 := rfl

@[simp] theorem val_inf (x y : p.raw.pt A) : (x ⊓ y).1 = x.1 ⊓ y.1 := rfl

@[simp] theorem val_shift (t) (x : p.raw.pt A) : (shift t x).1 = shift t x.1 := rfl

@[simp] theorem val_act (e : A ≅ B) (x : p.raw.pt A) : (e ◃ x).1 = e ◃ x.1 := rfl

@[simp] theorem val_ten (x : p.raw.pt A) (y : p.raw.pt B) :
    (x ⊗ₛ y).1 = x.1 ⊗ₛ y.1 := rfl

@[simp] theorem val_blk (s : SumFrame A B C) (x : p.raw.pt A) (y : p.raw.pt B) :
    (s⟬x, y⟭).1 = s⟬x.1, y.1⟭ := rfl

@[simp] theorem val_proj (s : SumFrame A B C) (z : p.raw.pt C) :
    (prj s z).1 = prj s z.1 := rfl

@[simp] theorem val_restr (s : SumFrame A B C) (z : p.raw.pt C) :
    (rst s z).1 = rst s z.1 := rfl

theorem vol_val (x : p.raw.pt A) : vol x.1 = vol x := rfl

theorem dist_val (x y : p.raw.pt A) : dist x.1 y.1 = dist x y := rfl

theorem near_val (x y : p.raw.pt A) : Near x.1 y.1 ↔ Near x y :=
  p.emb.near_map ..

section
variable [X.Geo] [p.raw.Geo]

@[simp] theorem val_mix (t) (x y : p.raw.pt A) : (mix t x y).1 = mix t x.1 y.1 :=
  p.emb.map_mix ..

@[simp] theorem val_mid (x y : p.raw.pt A) : (mid x y).1 = mid x.1 y.1 :=
  p.emb.map_mid ..

variable [X.Conical] [p.raw.Conical]

@[simp] theorem val_scale (t) (x : p.raw.pt A) : (scale t x).1 = scale t x.1 :=
  p.emb.map_scale ..

@[simp] theorem val_plus (x y : p.raw.pt A) : (plus x y).1 = plus x.1 y.1 :=
  p.emb.map_plus ..
end

variable (p)

def closure : X.Region where
  set A := _root_.closure (p.set A)
  zero_mem A := subset_closure (p.zero_mem A)
  sup_mem hx hy := map_mem_closure₂ continuous_sup hx hy fun _ h _ => p.sup_mem h
  inf_mem hx hy := map_mem_closure₂ continuous_inf hx hy fun _ h _ => p.inf_mem h
  shift_mem t _ h := map_mem_closure (by fun_prop) h fun _ => p.shift_mem t
  act_mem e _ h := map_mem_closure (X.continuous_act e) h fun _ => p.act_mem e
  ten_mem hx hy := map_mem_closure₂ (X.continuous_ten ..) hx hy fun _ h _ => p.ten_mem h
  blk_mem s _ _ hx hy :=
    map_mem_closure₂ (X.continuous_blk s) hx hy fun _ h _ => p.blk_mem s h
  proj_mem s _ h := map_mem_closure (X.continuous_proj s) h fun _ => p.proj_mem s
  restr_mem s _ h := map_mem_closure (X.continuous_restr s) h fun _ => p.restr_mem s

end Region

theorem geo_of_allTight (X : Raw G) [X.AllTight]
    (hc : ∀ A, CompleteSpace (X.pt A)) : X.Geo :=
  ⟨hc, fun _ => cat0⟩

variable {x x' : X.pt A} {y y' : X.pt B} {z z' : X.pt C}

theorem bound_blk (s : SumFrame A B C) (hx : Bound x x') (hy : Bound y y') :
    Bound s⟬x, y⟭ s⟬x', y'⟭ := by
  obtain ⟨r, h, k⟩ := (hx.eventually.and hy.eventually).exists
  apply Bound.of_window (a := -r) (b := r)
  · rw [← blk_shift]; exact blk_mono s h.1 k.1
  · rw [← blk_shift]; exact blk_mono s h.2 k.2

theorem near_act (e : A ≅ B) (hx : Near x x') :
    Near (e ◃ x) (e ◃ x') :=
  hx.map _ (X.continuous_act e) (X.act_mono e) (X.act_shift e)

theorem near_ten (hx : Near x x') (hy : Near y y') :
    Near (x ⊗ₛ y) (x' ⊗ₛ y') :=
  (hx.map _ (Device.isometry_ten_right A y).continuous
    (fun _ _ h => ten_mono h le_rfl) (fun _ _ => X.shift_ten ..)).trans
    (hy.map _ (Device.isometry_ten_left x' B).continuous
      (fun _ _ h => ten_mono le_rfl h) (ten_shift x'))

theorem near_blk (s : SumFrame A B C) (hx : Near x x') (hy : Near y y') :
    Near s⟬x, y⟭ s⟬x', y'⟭ :=
  map_mem_closure₂ (X.continuous_blk s) hx hy fun _ h _ => bound_blk s h

theorem near_proj (s : SumFrame A B C) (hz : Near z z') :
    Near (prj s z) (prj s z') :=
  hz.map _ (X.continuous_proj s) (X.proj_mono s) (proj_shift s)

theorem near_restr (s : SumFrame A B C) (hz : Near z z') :
    Near (rst s z) (rst s z') :=
  hz.map _ (X.continuous_restr s) (X.restr_mono s) (restr_shift s)

theorem near_scale [X.Geo] [X.Conical] (t) (hx : Near x x') :
    Near (scale t x) (scale t x') := by
  rcases le_total t 0 with ht | ht
  · simp [scale_nonpos ht, Near.refl]
  apply hx.map_of_bound _ (by fun_prop)
  rintro u v ⟨r, -, l, h⟩
  exact Bound.of_window ((scale_shift ht ..).symm.le.trans (scale_mono t l))
    ((scale_mono t h).trans (scale_shift ht ..).le)

def tightRegion (X : Raw G) : X.Region where
  set _ := {x | Near 0 x}
  zero_mem _ := Near.refl _
  sup_mem := Near.sup
  inf_mem := Near.inf
  shift_mem t _ h := Near.shift_right h t
  act_mem e _ h := by simpa using near_act e h
  ten_mem h k := by simpa using near_ten h k
  blk_mem s _ _ h k := by simpa using near_blk s h k
  proj_mem s _ h := by simpa using near_proj s h
  restr_mem s _ h := by simpa using near_restr s h

abbrev tightPart (X : Raw G) : Raw G := X.tightRegion.raw

instance : X.tightPart.AllTight where
  tight _ := Tight.of_point 0 fun y => (Region.near_val 0 y).mp y.2

instance [∀ A, CompleteSpace (X.pt A)] : X.tightPart.Geo :=
  geo_of_allTight _ fun _ => (isClosed_near_right _).completeSpace_coe

instance [X.Geo] [X.Conical] : X.tightPart.Conical :=
  X.tightRegion.conical fun t _ h => show Near 0 _ by simpa using near_scale t h

end Raw

namespace System

variable {P : Places} (S : System P G) (p : S.gen.Region) [p.raw.Geo] [p.raw.Conical]

abbrev cut : System P G where
  gen := p.raw
  loc := S.loc
  R v _ x := S.R v x.1
  dist_R v _ x y := S.dist_R v x.1 y.1
  norm_R v _ x := S.norm_R v x.1
  R_shift v _ t x := S.R_shift v t x.1
  R_act v _ _ e x := S.R_act v e x.1
  R_ten v _ _ x y := S.R_ten v x.1 y.1
  R_blk v _ _ _ s x y := S.R_blk v s x.1 y.1

abbrev cutEmb : (S.cut p).Embedding S 1 where
  F := 𝟭 _
  cnt_obj _ := rfl
  gen := p.emb
  loc _ := Raw.Embedding.refl _
  map_R _ _ _ := rfl

end System
end BSD.H2

end OAI.NumberTheory.BirchSwinnertonDyer
