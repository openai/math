module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Stab.Bud.BudDevice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Embedding

/-!
# Direct sums in independent spectator states

Passing to a common chart realizes block operations on right-tensored
frames. We verify the full Raw laws and build the embedding.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
namespace Stab
open CategoryTheory MonoidalCategory SharedCat Device

variable {G : Rig} {X : Raw G} {S : Allows G}
variable {A B C Z W T Z' W' : G}

namespace Bud

lemma slots_sum (s : SumFrame A B C) (Z W : G) :
    ((s.right Z).right W).mapIso ((s.right W).right Z)
      (slots A (β_ Z W)) (slots B (β_ Z W)) = slots C (β_ Z W) := by
  apply SumFrame.mapIso_eq <;>
    simp [slots, SumFrame.right_inl, SumFrame.right_inr]

  all_goals token_ext; intros; simp

lemma shard_sum (s : SumFrame A B C) (D Z W : G) :
    ((s.right Z).right (D ⊗ W)).mapIso ((s.right D).right (Z ⊗ W))
      (shuffle4 A Z D W) (shuffle4 B Z D W) = shuffle4 C Z D W := by
  apply SumFrame.mapIso_eq <;>
    simp [SumFrame.right_inl, SumFrame.right_inr]
  all_goals token_ext; intros; simp


variable (s : SumFrame A B C)
variable {u : Bud S X A} {v : Bud S X B} {w : Bud S X C}
variable {x : X.pt (A ⊗ Z)} {y : X.pt (B ⊗ Z)} {z : X.pt (C ⊗ Z)}

def blockKit (u : Bud S X A) (v : Bud S X B) :=
  binary (fun Z => X.blk (s.right Z)) (by
    intro _ _ _ _ _ _ h k
    unfold Agree at *
    rw [Raw.blk_ten, Raw.blk_ten, ← slots_sum s, Raw.act_mapIso_blk, h, k]) u v

def block (u : Bud S X A) (v : Bud S X B) := (blockKit s u v).val

lemma Rep.block (h : u.Rep x) (k : v.Rep y) :
    (u.block s v).Rep ((s.right Z)⟬x, y⟭) := (blockKit ..).2 h k

def projKit (w : Bud S X C) :=
  unary (fun Z => X.proj (s.right Z)) (by
    intro Z W x y h
    unfold Agree at *
    rw [← slots_sum s] at h
    have := congrArg (X.proj ((s.right W).right Z)) h
    simpa using this) w

def proj (w : Bud S X C) := (projKit s w).val

lemma Rep.proj (h : w.Rep z) : (w.proj s).Rep (X.proj (s.right Z) z) :=
  (projKit ..).2 h

def restrKit (w : Bud S X C) :=
  unary (fun Z => X.restr (s.right Z)) (by
    intro Z W x y h
    unfold Agree at *
    rw [← slots_sum s] at h
    have := congrArg (X.restr ((s.right W).right Z)) h
    simpa using this) w

def restr (w : Bud S X C) := (restrKit s w).val

lemma Rep.restr (h : w.Rep z) : (w.restr s).Rep (X.restr (s.right Z) z) :=
  (restrKit ..).2 h


def raw (S : Allows G) (X : Raw G) : Raw G where
  toDevice := device S X
  zero A := (inferInstance : Zero (Bud S X A))
  lattice A := (inferInstance : Lattice (Bud S X A))
  shifted A := (inferInstance : Shifted (Bud S X A))
  loose A := (inferInstance : Loose (Bud S X A))
  based A := (inferInstance : Based (Bud S X A))
  mass_eq _ := rfl
  act_zero := act_zero
  act_sup := act_sup
  act_shift := act_shift
  ten_zero_zero := join_zero
  sup_ten := sup_join
  inf_ten := inf_join
  shift_ten := shift_join
  blk := block
  proj := proj
  restr := restr
  blk_zero {A _ _} _ :=
    ((zero_rep A).block _ (zero_rep A)).eq (zero_rep A) (Raw.blk_zero ..)
  blk_sup s u v w r := by
    obtain ⟨_,_,_,_,_,a,b,c,d⟩ := four u v w r
    exact ((a.sup b).block s (c.sup d)).eq ((a.block s c).sup (b.block s d))
      (Raw.blk_sup ..)
  blk_inf s u v w r := by
    obtain ⟨_,_,_,_,_,a,b,c,d⟩ := four u v w r
    exact ((a.inf b).block s (c.inf d)).eq ((a.block s c).inf (b.block s d))
      (Raw.blk_inf ..)
  blk_shift s t u v := by
    obtain ⟨_,_,_,a,b⟩ := two u v
    exact ((a.shift t).block s (b.shift t)).eq ((a.block s b).shift t)
      (Raw.blk_shift ..)
  dist_blk_sq s u w v r := by
    obtain ⟨_,_,_,_,_,a,b,c,d⟩ := four u v w r
    erw [(a.block s c).dist (b.block s d), a.dist b, c.dist d, Raw.dist_blk_sq]
    simp only [share_tensor_right]
  blk_swap s u v := by
    obtain ⟨_,_,_,a,b⟩ := two u v
    exact (a.block s.swap b).eq (b.block s a) (X.blk_swap (s.right _) _ _)
  blk_assoc s l r u v w := by
    obtain ⟨_,_,_,_,a,b,c⟩ := three u v w
    refine (a.block (s.assoc l r) (b.block r c)).eq ((a.block l b).block s c) ?_
    simp only [SumFrame.right, SumFrame.image_assoc]
    exact Raw.blk_assoc ..
  act_mapIso_blk s t e f u v := by
    obtain ⟨Z,_,_,a,b⟩ := two u v
    refine ((a.block s b).act (s.mapIso t e f)).eq ((a.act e).block t (b.act f)) ?_
    have h : s.mapIso t e f ▷ᵢ Z =
        (s.right Z).mapIso (t.right Z) (e ▷ᵢ Z) (f ▷ᵢ Z) :=
      (s.image_mapIso t e f (tensorRight Z)).symm
    rw [h, Raw.act_mapIso_blk]
  blk_ten s u v w := by
    obtain ⟨_,_,_,_,a,b,c⟩ := three u v w
    refine ((a.block s b).join c).eq ((a.join c).block (s.right _) (b.join c)) ?_
    unfold shard
    rw [Raw.blk_ten, ← shard_sum s, Raw.act_mapIso_blk]
  shear_id s := by
    intro u v h
    obtain ⟨Z,_,_,a,b⟩ := two u v
    refine ((a.block s b).act (s.shearIso _)).eq (a.block s b) ?_
    have e : s.shearIso (𝟙 _) ▷ᵢ Z = (s.right Z).shearIso (𝟙 _) := by
      have e := s.map_shearIso (𝟙 _) (tensorRight Z)
      rw [(tensorRight Z).map_id] at e
      exact e
    rw [e]
    exact Raw.shear_id _ _ ((a.le b).mp h)
  le_upper s w := by
    obtain ⟨Z,_,a⟩ := one w
    exact (a.le ((a.proj s).block s (a.proj s.swap))).mpr (X.le_upper (s.right Z) _)
  upper_le s w u := by
    obtain ⟨Z,_,_,a,b⟩ := two w u
    exact (((a.proj s).block s (a.proj s.swap)).le (a.sup (b.block s (a.proj s.swap)))).mpr
      (X.upper_le (s.right Z) ..)
  lower_le s w := by
    obtain ⟨Z,_,a⟩ := one w
    exact (((a.restr s.swap).block s (a.restr s)).le a).mpr (X.lower_le (s.right Z) _)
  le_lower s w u := by
    obtain ⟨Z,_,_,a,b⟩ := two w u
    exact ((a.inf ((a.restr s.swap).block s b)).le ((a.restr s.swap).block s (a.restr s))).mpr
      (X.le_lower (s.right Z) ..)

def embedding (S : Allows G) (X : Raw G) : X.Embedding (raw S X) (𝟭 _) 1 where
  pos := zero_lt_one
  map := plant S
  dist_map {A} x y := ((plant_rep S x A).dist (plant_rep S y A)).trans (by simp)
  map_zero _ := rfl
  map_sup {A} x y := (plant_rep S _ A).eq ((plant_rep ..).sup (plant_rep ..)) (X.sup_ten ..)
  map_inf {A} x y := (plant_rep S _ A).eq ((plant_rep ..).inf (plant_rep ..)) (X.inf_ten ..)
  map_shift {A} t x := by
    rw [one_mul]
    exact (plant_rep S _ A).eq ((plant_rep ..).shift _) (X.shift_ten ..)
  map_act {A _} e x := (plant_rep S _ A).eq ((plant_rep ..).act e) (by simp)
  map_ten x y := (plant_join ..).trans (((raw S X).act_refl _).symm)
  map_blk {A _ _} s x y :=
    (plant_rep S _ A).eq ((plant_rep ..).block s (plant_rep ..)) (X.blk_ten ..)

end Bud

/-! ## Abstraction of the extension property -/

structure Growth (S : Allows G) (X Y : Raw G) where
  base : X.Embedding Y (𝟭 _) 1
  owns_base {A : G} (u : Y.pt A) :
    ∃ Z, S.ok Z ∧ ∃ x : X.pt (A ⊗ Z), u ⊗ₛ (0 : Y.pt Z) = base.map x
  descends_base {Z : G} (ok : S.ok Z) {A : G} {x : X.pt (A ⊗ Z)} :
    Agree x x → ∃ u : Y.pt A, u ⊗ₛ (0 : Y.pt Z) = base.map x

namespace Growth

variable {Y : Raw G} (g : Growth S X Y)

def map (x : X.pt A) : Y.pt A := g.base.map x

@[simp] lemma map_ten (x : X.pt A) (y : X.pt B) :
    g.map (x ⊗ₛ y) = g.map x ⊗ₛ g.map y :=
  (g.base.map_ten ..).trans (Y.act_refl _)

@[simp] lemma map_act (e : A ≅ B) (x : X.pt A) :
    g.map (e ◃ x) = e ◃ g.map x :=
  g.base.map_act ..

@[simp] lemma map_zero (A : G) : g.map (0 : X.pt A) = 0 := g.base.map_zero _

@[simp] lemma map_sup (x y : X.pt A) :
    g.map (x ⊔ y) = g.map x ⊔ g.map y :=
  g.base.map_sup ..

@[simp] lemma map_inf (x y : X.pt A) :
    g.map (x ⊓ y) = g.map x ⊓ g.map y :=
  g.base.map_inf ..

@[simp] lemma map_shift (t : ℝ) (x : X.pt A) :
    g.map (shift t x) = shift t (g.map x) :=
  (g.base.map_shift ..).trans (by rw [one_mul]; rfl)

@[simp] lemma dist_map (x y : X.pt A) : dist (g.map x) (g.map y) = dist x y :=
  (g.base.dist_map ..).trans (one_mul _)

@[simp] lemma vol_map (x : X.pt A) : vol (g.map x) = vol x :=
  (g.base.vol_map ..).trans (one_mul _)

@[simp] lemma map_blk (s : SumFrame A B C) (x y) : g.map s⟬x, y⟭ = s⟬g.map x, g.map y⟭ :=
  g.base.map_blk ..

@[simp] lemma map_inj (x y : X.pt A) : g.map x = g.map y ↔ x = y :=
  g.base.map_inj ..

lemma isometry (A : G) : Isometry (g.map (A := A)) :=
  Isometry.of_dist_eq g.dist_map

@[simp] lemma agree_map (x : X.pt (A ⊗ Z)) (y : X.pt (A ⊗ W)) :
    Agree (g.map x) (g.map y) ↔ Agree x y := by
  unfold Agree
  rw [← g.map_inj (_ ◃ (x ⊗ₛ _))]
  simp

lemma owns (u : Y.pt A) :
    ∃ Z, S.ok Z ∧ ∃ x : X.pt (A ⊗ Z), u ⊗ₛ 0 = g.map x := g.owns_base _

lemma descends (ok : S.ok Z) {x : X.pt (A ⊗ Z)} (h : Agree x x) :
    ∃ u : Y.pt A, u ⊗ₛ 0 = g.map x := g.descends_base ok h

end Growth

def Bud.growth (S : Allows G) (X : Raw G) : Growth S X (raw S X) where
  base := embedding S X
  owns_base u := by
    obtain ⟨_,ok,_,h⟩ := occupied u
    exact ⟨_,ok,_,h.absorb⟩
  descends_base {_} ok {_ _} h := ⟨_, (of_rep ok _ h).absorb⟩

end Stab
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
