module

public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Length

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.R.Ratio
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.R.Long
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Compact

/-! Length inequalities for mesh ranks. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.R

open Function LinearMap
open scoped ENNReal

variable {E : Point}
  {W : Type} [AddCommGroup W] [Module E.R W]
  {X : Type} [AddCommGroup X] [Module E.R X]
  {Y : Type} [AddCommGroup Y] [Module E.R Y]
  {Z : Type} [AddCommGroup Z] [Module E.R Z]

def mr (f : X →ₗ[E.R] Y) : ℝ≥0∞ := E.length f.range

namespace mr

lemma of_range {f : X →ₗ[E.R] Y} {g : Z →ₗ[E.R] Y}
    (h : ∀ x, ∃ z, g z = f x) : mr f ≤ mr g :=
  E.length_mono (by rintro _ ⟨x,rfl⟩; exact h x)

lemma of_ker {f : X →ₗ[E.R] Y} {g : X →ₗ[E.R] Z}
    (h : ∀ x, g x = 0 → f x = 0) : mr f ≤ mr g := by
  rw [mr,mr,E.length_range,E.length_range]
  exact E.h_mono Set.Subset.rfl h

lemma right (f : X →ₗ[E.R] Y) (g : W →ₗ[E.R] X) : mr (f.comp g) ≤ mr f :=
  of_range fun x => ⟨g x,rfl⟩

lemma left (f : X →ₗ[E.R] Y) (g : W →ₗ[E.R] X) : mr (f.comp g) ≤ mr g :=
  of_ker fun x h => by rw [LinearMap.comp_apply,h,map_zero]

lemma surj (f : X →ₗ[E.R] Y) (g : W →ₗ[E.R] X) (h : Surjective g) :
    mr (f.comp g) = mr f :=
  le_antisymm (right f g) (of_range (h.forall.mpr fun w => ⟨w,rfl⟩))

lemma triangle {f : W →ₗ[E.R] X} (g : W →ₗ[E.R] Y)
    {S : Submodule E.R X} (h : ∀ w, g w = 0 → f w ∈ S) :
    mr f ≤ mr g + E.length S := by
  rw [mr,mr,E.length_range,E.length_range]
  refine (Point.stable_univ.h_triangle _ _).trans (add_le_add le_rfl ?_)
  rw [← E.length_map]
  exact E.length_mono (by rintro _ ⟨w,hw,rfl⟩; exact h w hw)

lemma burst {f : W →ₗ[E.R] X} (g : W →ₗ[E.R] Y)
    (a : Z →ₗ[E.R] X) {Z' : Type} [AddCommGroup Z'] [Module E.R Z'] (b : Z' →ₗ[E.R] X)
    (h : ∀ w, g w = 0 → ∃ z z', a z + b z' = f w) :
    mr f ≤ mr g + (mr a + mr b) := by
  refine (triangle g (S := a.range ⊔ b.range) ?_).trans
    (add_le_add le_rfl (E.length_sup_le ..))
  intro w hw
  obtain ⟨z,z',e⟩ := h w hw
  exact Submodule.mem_sup.mpr ⟨_,⟨z,rfl⟩,_,⟨z',rfl⟩,e⟩

variable {ι : Type} [Fintype ι]
  {A : ι → Type} [∀ i, AddCommGroup (A i)] [∀ i, Module E.R (A i)]
  {B : ι → Type} [∀ i, AddCommGroup (B i)] [∀ i, Module E.R (B i)]

lemma split (f : X →ₗ[E.R] Y)
    (g : ∀ i, A i →ₗ[E.R] B i) (r : ∀ i, X →ₗ[E.R] A i)
    (h : ∀ x, (∀ i, g i (r i x) = 0) → f x = 0) :
    mr f ≤ ∑ i, mr (g i) := by
  unfold mr
  rw [← E.length_pi]
  let t := pi fun i => (g i).rangeRestrict.comp (r i)
  refine le_trans ?_ (E.length_submodule_le t.range)
  change mr f ≤ mr t
  exact of_ker fun x hx => h x fun i => congrArg Subtype.val (congrFun hx i)

lemma cover (r : ∀ i, X →ₗ[E.R] B i)
    (g : ∀ i, A i →ₗ[E.R] B i)
    (h : ∀ a : ∀ i, A i, ∃ x, ∀ i, r i x = g i (a i)) :
    ∑ i, mr (g i) ≤ E.length X := by
  let t : (∀ i, (g i).range) →ₗ[E.R] (∀ i, B i) :=
    pi (fun i => (g i).range.subtype.comp (proj i))
  have hi : Injective t := fun _ _ e => funext fun i => Subtype.ext (congrFun e i)
  unfold mr
  rw [← E.length_pi, ← E.length_range_of_injective t hi]
  refine le_trans (show mr t ≤ mr (pi r) from of_range ?_) ?_
  · intro b
    choose a ha using fun i => (b i).prop
    obtain ⟨x,hx⟩ := h a
    exact ⟨x,funext fun i => (hx i).trans (ha i)⟩
  · exact le_self_add.trans (E.length_range_add_length_ker _).le

end mr



open Filter Topology

lemma avalanche {C : Type*} (ht : C → ℕ) (r : C → ℕ → ℕ → ℕ → ℝ≥0∞)
    (M : ℕ → ℕ)
    (h : ∀ c, (∀ L b n, r c L b n = 0) ∨
      ∃ d e : C, ht d < ht c ∧ ht e < ht c ∧
      ∀ b : ℕ → ℕ, ∃ f : ℕ → ℝ≥0∞, Tendsto f atTop (𝓝 0) ∧
        ∀ L k, r c L (b L) (M L + k) ≤ f L +
          (r d L (b L + M L) k + r e L (b L + M L) k))
    (c : C) (b N : ℕ → ℕ) (hn : ∀ᶠ L in atTop, M L * ht c ≤ N L) :
    Tendsto (fun L => r c L (b L) (N L)) atTop (𝓝 0) := by
  induction c using (measure ht).wf.induction generalizing b N with | h c ih =>
  rcases h c with hz|⟨d,e,hd,he,hde⟩
  · simp [hz]
  obtain ⟨f,hf,hb⟩ := hde b
  let b' L := b L + M L
  let N' L := N L - M L
  have H (x : C) (hx : ht x < ht c) : ∀ᶠ L in atTop, M L * ht x ≤ N' L := by
    filter_upwards [hn] with L hL
    exact Nat.le_sub_of_add_le (by rw [← Nat.mul_succ]; exact (Nat.mul_le_mul_left _ hx).trans hL)
  have ht := hf.add ((ih d hd b' N' (H d hd)).add (ih e he b' N' (H e he)))
  rw [add_zero,add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hn] with L hL
  have heq : M L + N' L = N L :=
    Nat.add_sub_cancel' ((Nat.le_mul_of_pos_right _ (by omega)).trans hL)
  exact heq ▸ hb L (N' L)

end OAI.NumberTheory.Langlands.BlochKato.TP.Local.R

end

/-! Rank limit of mesh products gives exact range inclusions. -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.R

open Filter Topology LinearMap BKF

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A]
  {E : Point} {X : Type} [AddCommGroup X] [Module E.R X]

@[expose]
def Fleck (φ : A →+* Module.End E.R X)
    (x y : AinfC p →+* A) (a a' : TiltO p) (H : ℝ) (e : A) : Prop :=
  ∀ N, Long p H N →
    Tendsto (fun L => mr (φ (e * mesh x y a a' (ticks L) 0 (N L)))) atTop (𝓝 0)

namespace Fleck

local notation "t" => Tilt.pFlat p
local notation "T" => WittVector.teichmuller p

variable {φ : A →+* Module.End E.R X} {x y : AinfC p →+* A}
  {a a' : TiltO p} {H : ℝ} {e : A}
  (st : E.Stone X)
include st

lemma core (hf : Fleck φ x y a a' H e) {N} (hn : Long p H N) {v w : A}
    (hr : ∀ᶠ L in atTop, ∃ u i j, IsUnit (φ u) ∧
      v * u = w * i + mesh x y a a' (ticks L) 0 (N L) * j) :
    range (φ (e*v)) ≤ range (φ w) := by
  let V := range (φ (e*v))
  let W := range (φ w)
  change V ≤ W
  rw [← st.close_eq (A := W) (st.linear_range (φ w)), E.le_close_iff, ← E.length_map_mkQ]
  refine bot_unique (ge_of_tendsto (hf N hn) ?_)
  filter_upwards [hr] with L ⟨u,i,j,hu,h⟩
  let m := mesh x y a a' (ticks L) 0 (N L)
  let M := range (φ (e*m))
  have hV : V ≤ W ⊔ M := by
    rintro _ ⟨z,rfl⟩
    have he : e*v*u = w*(e*i) + e*m*j := by rw [mul_assoc,h]; unfold m; ring
    have he := congrArg φ he
    rw [map_mul, map_add, map_mul φ w, map_mul φ _ j] at he
    obtain ⟨g,hg⟩ := hu.exists_right_inv
    rw [show z = (φ u * g) z by rw [hg]; rfl, Module.End.mul_apply, ← Module.End.mul_apply,
      he, LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply]
    exact Submodule.mem_sup.mpr ⟨_, mem_range_self _ _, _, mem_range_self _ _, rfl⟩
  have hmap := Submodule.map_mono (f := W.mkQ) hV
  rw [Submodule.map_sup, show W.map W.mkQ = ⊥ by simp, bot_sup_eq] at hmap
  exact (E.length_mono hmap).trans (E.length_map_le ..)

lemma zY (hf : Fleck φ x y t t H e) (ha : H < tv a) (k : ℕ) :
    range (φ (e*(x (T a) * y (z p)^k))) ≤ range (φ (x (z p)^k)) := by
  refine hf.core st (long_floor (Fact.out : p.Prime).one_lt ha) ?_
  refine Eventually.of_forall fun L => ?_
  obtain ⟨u,v,h⟩ := ratio x y (ticks L) _ k (a := a)
    (Nat.floor_le (mul_nonneg (tv_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)))
  exact ⟨1,u,v, by simp, by rw [mul_one,h]⟩

lemma yZ (hf : Fleck φ x y t t H e) (k d : ℕ) (hd : H < d) :
    range (φ (e*x (z p)^(k+d))) ≤ range (φ (y (z p)^k)) := by
  refine hf.core st (long_nat hd) ?_
  refine Eventually.of_forall fun L => ?_
  obtain ⟨u,v,h⟩ := ratio_rev x y (ticks L) k d
  exact ⟨1,u,v, by simp, by rw [mul_one,h]⟩

lemma leg (hf : Fleck φ x y a a' H e) {i : ℤ} (hi : H < (p:ℝ)^i) :
    range (φ (e*(y (phi p i (T a)) - x (phi p i (T a'))))) ≤
      range (φ (x (ξ p i))) := by
  refine hf.core st (long_leg (Fact.out : p.Prime).one_lt hi) ?_
  filter_upwards [eventual_legTick i] with L hL
  obtain ⟨u,h⟩ := mesh_leg x y a a' _ _ _ hL
  exact ⟨1,-low x (ticks L) a'*u,1, by simp, by rw [sub_eq_iff_eq_add.mp h]; ring⟩

omit st in
private lemma leg_eq (i : ℤ) :
    ∀ᶠ L in atTop, ∃ u,
      mesh x y t t (ticks L) 0 (p ^ legTick i L) =
        y (ξ p i) - x (ξ p i) * (1 - low x (ticks L) t * u) := by
  filter_upwards [eventual_legTick i] with L hL
  obtain ⟨u,h⟩ := mesh_leg x y t t _ _ _ hL
  refine ⟨u,?_⟩
  rw [sub_eq_iff_eq_add.mp h, ξ, z, map_sub, map_natCast, map_sub,map_natCast]
  ring

lemma xLeg (hf : Fleck φ x y t t H e) {i : ℤ} (hi : H < (p:ℝ)^i) :
    range (φ (e*y (ξ p i))) ≤ range (φ (x (ξ p i))) := by
  refine hf.core st (long_leg (Fact.out : p.Prime).one_lt hi) ?_
  filter_upwards [leg_eq (x:=x) (y:=y) i] with L ⟨u,hu⟩
  exact ⟨1,1-low x (ticks L) t * u,1, by simp, by rw [hu]; ring⟩

lemma yLeg (hf : Fleck φ x y t t H e) {i : ℤ} (hi : H < (p:ℝ)^i)
    (hn : IsNilpotent (φ (x (z p)))) :
    range (φ (e*x (ξ p i))) ≤ range (φ (y (ξ p i))) := by
  refine hf.core st (long_leg (Fact.out : p.Prime).one_lt hi) ?_
  filter_upwards [leg_eq (x:=x) (y:=y) i] with L ⟨u,hu⟩
  refine ⟨1-low x (ticks L) t * u,1,-1,?_,by rw [hu]; ring⟩
  rw [map_sub,map_one]
  obtain ⟨k,hk⟩ := hn
  apply IsNilpotent.isUnit_one_sub
  refine ⟨p^(ticks L)*k, ?_⟩
  rw [← map_pow, mul_pow, low_z, map_mul,map_pow,hk,zero_mul]

end Fleck
end OAI.NumberTheory.Langlands.BlochKato.TP.Local.R
