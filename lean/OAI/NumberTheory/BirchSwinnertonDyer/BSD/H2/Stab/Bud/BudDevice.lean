module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Stab.Bud

/-!
# Device and loose lattice of independent spectator states

Lattice operations use common charts. Only tensor needs two separate
spectators; compatibility of its recipe follows by token comparison.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
namespace Stab
open CategoryTheory MonoidalCategory SharedCat Device

variable {G : Rig} {X : Raw G} {S : Allows G}
variable {A B C Z W T Z' W' : G}

namespace Bud

section Metric

variable {u v : Bud S X A} {x y : X.pt (A ⊗ Z)}

def dKit (u v : Bud S X A) :=
  test (fun _ => dist) (by
    intro Z W x y x' y' h k
    unfold Agree at h k
    rw [← dist_ten_right _ x' y' (0 : X.pt Z), ← h, ← k]
    simp) u v

instance : Dist (Bud S X A) := ⟨fun u v => (dKit u v).val⟩

lemma Rep.dist (h : u.Rep x) (k : v.Rep y) : dist u v = dist x y :=
  (dKit u v).2 h k

instance : MetricSpace (Bud S X A) where
  dist_self u := by
    obtain ⟨_,_,a⟩ := u.one
    rw [a.dist a, dist_self]
  dist_comm u v := by
    obtain ⟨_,_,_,a,b⟩ := u.two v
    rw [a.dist b, b.dist a, dist_comm]
  dist_triangle u v w := by
    obtain ⟨_,_,_,_,a,b,c⟩ := u.three v w
    rw [a.dist b, a.dist c, b.dist c]
    apply dist_triangle
  eq_of_dist_eq_zero := by
    intro u v h
    obtain ⟨_,_,_,a,b⟩ := u.two v
    rw [a.dist b] at h
    exact a.eq b (dist_eq_zero.mp h)

end Metric

section Loose

variable {u v : Bud S X A} {x y : X.pt (A ⊗ Z)}

instance : Zero (Bud S X A) := ⟨plant S 0⟩

lemma zero_rep (Z : G) : (0 : Bud S X A).Rep (0 : X.pt (A ⊗ Z)) := by
  simpa using! plant_rep S (0 : X.pt A) Z

def leKit (u v : Bud S X A) :=
  test (fun _ => (· ≤ ·)) (by
    intro Z W x y x' y' h k
    unfold Agree at h k
    rw [← Raw.ten_le_right x' y' (0 : X.pt Z), ← h, ← k]
    simp) u v

instance : LE (Bud S X A) := ⟨fun u v => (leKit u v).val⟩

lemma Rep.le (h : u.Rep x) (k : v.Rep y) : u ≤ v ↔ x ≤ y :=
  Iff.of_eq ((leKit u v).2 h k)

instance : PartialOrder (Bud S X A) where
  le_refl u := by
    obtain ⟨_,_,a⟩ := u.one
    exact (a.le a).mpr le_rfl
  le_trans u v w := by
    obtain ⟨_,_,_,_,a,b,c⟩ := u.three v w
    rw [a.le b, a.le c, b.le c]
    exact le_trans
  le_antisymm u v := by
    obtain ⟨_,_,_,a,b⟩ := u.two v
    rw [a.le b, b.le a, a.eq_iff b]
    exact le_antisymm

def infKit (u v : Bud S X A) :=
  binary (fun _ => (· ⊓ ·)) (by
    intro _ _ _ _ _ _ h k
    unfold Agree at *
    simp only [Raw.inf_ten, Raw.act_inf, h, k]) u v

instance : Min (Bud S X A) := ⟨fun u v => (infKit u v).val⟩

lemma Rep.inf (h : u.Rep x) (k : v.Rep y) : (u ⊓ v).Rep (x ⊓ y) :=
  (infKit u v).2 h k

def supKit (u v : Bud S X A) :=
  binary (fun _ => (· ⊔ ·)) (by
    intro _ _ _ _ _ _ h k
    unfold Agree at *
    simp only [Raw.sup_ten, Raw.act_sup, h, k]) u v

instance : Max (Bud S X A) := ⟨fun u v => (supKit u v).val⟩

lemma Rep.sup (h : u.Rep x) (k : v.Rep y) : (u ⊔ v).Rep (x ⊔ y) :=
  (supKit u v).2 h k


instance : Lattice (Bud S X A) where
  sup := (· ⊔ ·)
  inf := (· ⊓ ·)
  inf_le_left u v := by
    obtain ⟨_,_,_,a,b⟩ := u.two v
    exact ((a.inf b).le a).mpr inf_le_left
  inf_le_right u v := by
    obtain ⟨_,_,_,a,b⟩ := u.two v
    exact ((a.inf b).le b).mpr inf_le_right
  le_sup_left u v := by
    obtain ⟨_,_,_,a,b⟩ := u.two v
    exact (a.le (a.sup b)).mpr le_sup_left
  le_sup_right u v := by
    obtain ⟨_,_,_,a,b⟩ := u.two v
    exact (b.le (a.sup b)).mpr le_sup_right
  le_inf u v w := by
    obtain ⟨_,_,_,_,a,b,c⟩ := u.three v w
    rw [a.le b, a.le c, a.le (b.inf c)]
    exact le_inf
  sup_le u v w := by
    obtain ⟨_,_,_,_,a,b,c⟩ := u.three v w
    rw [a.le c, b.le c, (a.sup b).le c]
    exact sup_le

def volKit (u : Bud S X A) :=
  test (fun _ x _ => vol x) (by
    intro _ _ _ _ _ _ h _
    have := congrArg vol h
    simpa using this) u u

def shiftKit (t : ℝ) (u : Bud S X A) :=
  unary (fun _ => shift t) (by
    intro _ _ _ _ h
    unfold Agree at *
    simp only [Raw.shift_ten, Raw.act_shift, h]) u

def sv (u : Bud S X A) := (volKit u).val

def sh (t : ℝ) (u : Bud S X A) := (shiftKit t u).val


lemma Rep.sv (h : u.Rep x) : sv u = vol x := (volKit u).2 h h

lemma Rep.sh (h : u.Rep x) (t : ℝ) : (sh t u).Rep (shift t x) :=
  (shiftKit t u).2 h

instance : Shifted (Bud S X A) where
  mass := 1
  vol := sv
  shift := sh
  mass_nonneg := zero_le_one
  vol_mono := by
    intro u v
    obtain ⟨_,_,_,a,b⟩ := u.two v
    rw [a.le b, a.sv, b.sv]
    exact fun h => vol_mono h
  vol_modular u v := by
    obtain ⟨_,_,_,a,b⟩ := u.two v
    rw [(a.inf b).sv, (a.sup b).sv, a.sv, b.sv, vol_modular]
  shift_zero u := by
    obtain ⟨_,_,a⟩ := u.one
    exact (a.sh 0).eq a (shift_zero _)
  shift_shift s t u := by
    obtain ⟨_,_,a⟩ := u.one
    exact ((a.sh t).sh s).eq (a.sh _) (shift_shift ..)
  vol_shift t u := by
    obtain ⟨_,_,a⟩ := u.one
    rw [(a.sh t).sv, a.sv, vol_shift, Raw.mass_eq]
  shift_mono := by
    intro s t u v
    obtain ⟨_,_,_,a,b⟩ := u.two v
    rw [a.le b, (a.sh s).le (b.sh t)]
    exact shift_mono

lemma Rep.vol (h : u.Rep x) : vol u = vol x := h.sv

lemma Rep.shift (h : u.Rep x) (t : ℝ) : (shift t u).Rep (shift t x) := h.sh t

instance : Based (Bud S X A) where
  vol_zero := (zero_rep A).vol.trans vol_zero


instance : Loose (Bud S X A) where
  dist_sq_sort u v w t := by
    obtain ⟨_,_,_,_,_,a,b,c,d⟩ := u.four v w t
    rw [(a.inf b).dist (c.inf d), (a.sup b).dist (c.sup d), a.dist c, b.dist d]
    exact dist_sq_sort ..
  dist_sq_shift t u v := by
    obtain ⟨_,_,_,a,b⟩ := u.two v
    rw [(a.shift t).dist b, a.dist b, a.vol, b.vol, dist_sq_shift, Raw.mass_eq]
    rfl

end Loose

def actKit (e : A ≅ B) (u : Bud S X A) :=
  unary (fun Z x => (e ▷ᵢ Z) ◃ x) (by
    intro _ _ _ _ h
    apply Agree.of_beads
    intro _ _ _
    simpa using h.beads (Token.ap e.inv ‹Token B›) _ _) u

def act (e : A ≅ B) (u : Bud S X A) := (actKit e u).val

lemma Rep.act {u : Bud S X A} {x : X.pt (A ⊗ Z)} (h : u.Rep x) (e : A ≅ B) :
    (u.act e).Rep ((e ▷ᵢ Z) ◃ x) :=
  (actKit e u).2 h

def shard (x : X.pt (A ⊗ Z)) (y : X.pt (B ⊗ W)) : X.pt ((A ⊗ B) ⊗ Z ⊗ W) :=
  (shuffle4 A Z B W) ◃ (x ⊗ₛ y)

lemma agree_shard {x : X.pt (A ⊗ Z)} {x' : X.pt (A ⊗ Z')}
    {y : X.pt (B ⊗ W)} {y' : X.pt (B ⊗ W')} (h : Agree x x') (k : Agree y y') :
    Agree (shard x y) (shard x' y') := by
  unfold Agree
  gem_ext
  intro a b i' j' i j
  simp [slots, shard]
  rw [mul_mul_mul_comm, h.beads, k.beads, mul_mul_mul_comm]


def tenKit (u : Bud S X A) (v : Bud S X B) :
    {w : Bud S X (A ⊗ B) //
      ∀ {Z W : G} {x : X.pt (A ⊗ Z)} {y : X.pt (B ⊗ W)},
        u.Rep x → v.Rep y → w.Rep (shard x y)} :=
  Classical.choice (by
    obtain ⟨_,a,_,h⟩ := u.occupied
    obtain ⟨_,b,_,k⟩ := v.occupied
    exact ⟨⟨of (S.ten a b) _ (agree_shard h.self k.self),
      fun c d => agree_shard (h.agree c) (k.agree d)⟩⟩)

def join (u : Bud S X A) (v : Bud S X B) := (tenKit u v).val

lemma Rep.join {u : Bud S X A} {v : Bud S X B}
    {x : X.pt (A ⊗ Z)} {y : X.pt (B ⊗ W)} (h : u.Rep x) (k : v.Rep y) :
    (u.join v).Rep (shard x y) := (tenKit ..).2 h k

def device (S : Allows G) (X : Raw G) : Device G where
  pt := Bud S X
  act := act
  ten := join
  act_refl u := by
    obtain ⟨_,_,a⟩ := u.one
    exact (a.act _).eq a (by simp)
  act_trans e f u := by
    obtain ⟨_,_,a⟩ := u.one
    apply (a.act _).eq ((a.act e).act f)
    rw [← act_trans]
    apply act_congr
    simp
  dist_act e u v := by
    obtain ⟨_,_,_,a,b⟩ := u.two v
    rw [(a.act e).dist (b.act e), a.dist b, dist_act]
  dist_ten_left u v w := by
    obtain ⟨_,_,_,_,a,b,c⟩ := u.three v w
    rw [(a.join b).dist (a.join c), b.dist c]
    simp [shard]
  dist_ten_right u v w := by
    obtain ⟨_,_,_,_,a,b,c⟩ := u.three v w
    rw [(a.join c).dist (b.join c), a.dist b]
    simp [shard]
  act_tensor e f u v := by
    obtain ⟨_,_,_,a,b⟩ := u.two v
    apply ((a.join b).act _).eq ((a.act e).join (b.act f))
    gem_ext; intros
    simp [shard]
  act_assoc u v w := by
    obtain ⟨_,_,_,_,a,b,c⟩ := u.three v w
    apply ((((a.join b).join c).act _).change (α_ _ _ _)).eq (a.join (b.join c))
    gem_ext; intros
    simp [shard, mul_assoc]
  act_braid u v := by
    obtain ⟨_,_,_,a,b⟩ := u.two v
    apply (((a.join b).act _).change (β_ _ _)).eq (b.join a)
    gem_ext; intros
    simp [shard]
    ac_rfl


lemma act_zero (e : A ≅ B) : act e (0 : Bud S X A) = 0 :=
  ((zero_rep B).act e).eq (zero_rep _) (by simp)

lemma act_sup (e : A ≅ B) (u v : Bud S X A) :
    (u ⊔ v).act e = u.act e ⊔ v.act e := by
  obtain ⟨_,_,_,a,b⟩ := u.two v
  exact ((a.sup b).act e).eq ((a.act e).sup (b.act e)) (Raw.act_sup ..)

lemma act_shift (e : A ≅ B) (t : ℝ) (u : Bud S X A) :
    (shift t u).act e = shift t (u.act e) := by
  obtain ⟨_,_,a⟩ := u.one
  exact ((a.shift t).act e).eq ((a.act e).shift t) (Raw.act_shift ..)

lemma join_zero (A B : G) : (0 : Bud S X A).join (0 : Bud S X B) = 0 :=
  ((zero_rep A).join (zero_rep B)).eq (zero_rep _) (by simp [shard])

lemma sup_join (u v : Bud S X A) (w : Bud S X B) :
    (u ⊔ v).join w = u.join w ⊔ v.join w := by
  obtain ⟨_,_,_,_,a,b,c⟩ := u.three v w
  exact ((a.sup b).join c).eq ((a.join c).sup (b.join c))
    (by simp [shard, Raw.sup_ten, Raw.act_sup])

lemma inf_join (u v : Bud S X A) (w : Bud S X B) :
    (u ⊓ v).join w = u.join w ⊓ v.join w := by
  obtain ⟨_,_,_,_,a,b,c⟩ := u.three v w
  exact ((a.inf b).join c).eq ((a.join c).inf (b.join c))
    (by simp [shard, Raw.inf_ten, Raw.act_inf])

lemma shift_join (t : ℝ) (u : Bud S X A) (v : Bud S X B) :
    (shift t u).join v = shift t (u.join v) := by
  obtain ⟨_,_,_,a,b⟩ := u.two v
  exact ((a.shift t).join b).eq ((a.join b).shift t)
    (by simp [shard, Raw.shift_ten, Raw.act_shift])


lemma Rep.absorb {u : Bud S X A} {x : X.pt (A ⊗ Z)} (h : u.Rep x) :
    u.join (0 : Bud S X Z) = plant S x := by
  apply (h.join (zero_rep Z)).eq (plant_rep ..)
  gem_ext; intros
  simp [shard]
  rw [← mul_assoc, h.self.beads, mul_assoc]

lemma plant_join (S : Allows G) (x : X.pt A) (y : X.pt B) :
    plant S (x ⊗ₛ y) = (plant S x).join (plant S y) := by
  apply (plant_rep ..).eq ((plant_rep S x A).join (plant_rep S y B))
  gem_ext; intros
  simp [shard]

end Bud
end Stab
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
