module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Capture.Plan
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Supply
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.KitGood

/-!
# Badges: sample level certificates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator OC

namespace Kit

open Capture

variable {p : ℕ} [Fact p.Prime] {N L L' : Type} {s : Scale}

/-- Relative ray sites. -/
def raySite (a : Apt N) (t : ℝ) (v : Plane) : Book N :=
  ((a.site v).1,(a.site v).2+t)

@[mk_iff]
structure Badge (K : Kit s p N L) (g : Frame s) (a : Apt N) (t : ℝ) (m : ℕ)
    (q : Slice) (Z : Signal p L) : Prop where
  live : K.Live t Z
  full : K.Full g (0,t) Z (-1)
  sightR : ∀ c ∈ q.right, ∀ u ∈ Set.Icc (0:ℝ) m, K.Live (t+u) Z
  sightL : ∀ c ∈ q.left, ∀ u ∈ Set.Icc (0:ℝ) m, K.Live (t-u) Z
  right : ∀ c ∈ q.right, ∀ i ∈ Finset.range m, K.Full g (0,t+i) Z (-1-i*c)
  left : ∀ c ∈ q.left, ∀ i ∈ Finset.range m, K.Full g (0,t-i) Z (-1+i*c)
  ray : ∀ f ∈ q.rays, ∀ i ∈ Finset.range m, ∀ j ∈ Finset.range m,
    Offer.step g (raySite a t ((i:ℝ) • f.1)) Z (-1+i*f.2) (fine j) ∈ K.stock

variable {C : Cell Plane}

@[mk_iff]
structure Badges (K : Kit s p N L) (g : Frame s) (a : Apt N) (t : ℝ) (m : ℕ)
    (F : Plan C) (Z : Signal p L) (Y : F.I → Signal p L) : Prop where
  badge : ∀ i, K.Badge g a t m (F.piece i) (Y i)
  rest : ∀ j ∈ Finset.range m, K.Full g (0,t) (Z - ∑ i, Y i) j

/-- Transport signals. -/
def relay (f : L' → L) (e : Equiv.Perm Var) : Signal p L →+* Signal p L' where
  toFun Z l := MvPolynomial.rename e (Z (f l))
  map_one' := funext fun _ => map_one _
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_mul' _ _ := funext fun _ => map_mul _ _ _

lemma relay_bit (f : L' → L) (e : Equiv.Perm Var) (B : Set L) :
    relay (p := p) f e (bit B) = bit (f ⁻¹' B) := by
  funext l
  change MvPolynomial.rename e (bit B (f l)) = _
  by_cases h : f l ∈ B <;> simp [bit,h]

/-- Installation with good kits. -/
structure Install (K : Kit s p N L) (K' : Kit s p N L') (t : ℝ) (f : L' → L)
    (e : Equiv.Perm Var) : Prop where
  good : K.Good
  sub : (((K.shift t).pull f).rename e).Sub K'
  good' : K'.Good

namespace Install


variable {K : Kit s p N L} {K' : Kit s p N L'} {f : L' → L} {e : Equiv.Perm Var}
variable {g : Frame s} {a : Apt N} {t u b : ℝ} {m : ℕ} {Z : Signal p L}

lemma live (h : Install K K' t f e) (hl : K.Live u Z) : K'.Live (t+u) (relay f e Z) := by
  rw [add_comm]
  have k := (h.good.shift t).pull f
  exact (((hl.shift t).pull f).rename k e).extend h.sub (k.rename e) h.good'

lemma full (h : Install K K' t f e) (hz : K.Full g (0,u) Z b) :
    K'.Full g (0,t+u) (relay f e Z) b := by
  rw [add_comm]
  exact (((hz.shift t).pull f).rename e).mono h.sub

lemma badge (h : Install K K' t f e) {q} (k : K.Badge g a 0 m q Z) :
    K'.Badge g a t m q (relay f e Z) where
  live := by simpa using h.live k.live
  full := by simpa using h.full k.full
  sightR _ hc _ hu := by simpa using h.live (k.sightR _ hc _ hu)
  sightL _ hc _ hu := by simpa [sub_eq_add_neg] using h.live (k.sightL _ hc _ hu)
  right _ hc _ hi := by simpa using h.full (k.right _ hc _ hi)
  left _ hc _ hi := by simpa [sub_eq_add_neg] using h.full (k.left _ hc _ hi)

  ray _ hf _ hi _ hj := by
    refine h.sub.stock ⟨_,⟨_,⟨_,k.ray _ hf _ hi _ hj,rfl⟩,rfl⟩,?_⟩
    simp only [Offer.shift_step,Offer.pull_step,Offer.rename_step,raySite,add_zero]
    rfl

lemma badges (h : Install K K' t f e) {F : Plan C} {Y} (k : K.Badges g a 0 m F Z Y) :
    K'.Badges g a t m F (relay f e Z) (fun i => relay f e (Y i)) where
  badge i := h.badge (k.badge i)
  rest j hj := by simpa only [add_zero,map_sub,map_sum] using h.full (k.rest j hj)

end Install
end Kit

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
