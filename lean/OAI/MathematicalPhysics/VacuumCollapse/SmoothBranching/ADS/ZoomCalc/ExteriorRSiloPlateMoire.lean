module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary

/-!
# A width-preserving periodizer

Blending in one direction of a vector space with prescribed period `p`.
We can take for the phase reading `t` a normalized coordinate (change of
one under translation by `p`). This also works if `p` is large;
for the width lemma we just need the phase to behave well on a disc.
There is also a real renderer.

For enforcing periods on decoded data, even if the underlying data are
not periodic. See also `kPeriodizeTime` (spherical calculus) for a related
construction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra Set

namespace Moire

variable [Zoom]

def weight (t j : K) : K := K.smoothTransition (3*(t-j) - 1)

theorem price_weight (t j) : Price 0 (weight t j) := Price.smoothTransition _

variable {A B : Type} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
variable (t : A → K) (p : A) (f : A → B)

def tile (j : K) (x : A) : B :=
  (1 - weight (t x) j) • f (x - j • p) + weight (t x) j • f (x - (j+1) • p)

def wrap (x : A) : B := tile t p f (t x).floor x

private theorem agree_le {j k : K} {x}
    (hj : IntK j) (hk : IntK k) (ht : k-1/4 ≤ t x) (ht' : t x ≤ j+5/4) (h : j ≤ k) :
    tile t p f j x = tile t p f k x := by
  rcases h.lt_or_eq with h|rfl
  · have h₁ := hj.add_one_le hk h
    have e : j+1 = k := h₁.eq_or_lt.resolve_right fun hlt => by
      have h₂ := (hj.add .one).add_one_le hk hlt
      linarith
    have w₁ : weight (t x) j = 1 := K.smoothTransition.one_of_one_le (by linarith)
    have w₂ : weight (t x) k = 0 := K.smoothTransition.zero_of_nonpos (by linarith)
    simp [tile, w₁, w₂, e]
  · rfl

theorem wrap_eq {x} {j : K} (hj : IntK j) (hl : j-1/4 ≤ t x) (hu : t x ≤ j+5/4) :
    wrap t p f x = tile t p f j x := by
  rcases le_total (t x).floor j with h|h
  · exact agree_le t p f (.floor _) hj hl
      (by linarith only [(t x).lt_floor_add_one]) h
  · exact (agree_le t p f hj (.floor _) (by linarith only [(t x).floor_le]) hu h).symm

theorem moves {x} {n : K} (hn : IntK n) (he : t (x + n • p) = t x + n) :
    wrap t p f (x + n • p) = wrap t p f x := by
  rw [wrap_eq _ _ _ ((IntK.floor (t x)).add hn)
    (by linarith only [he,(t x).floor_le]) (by linarith only [he,(t x).lt_floor_add_one])]
  unfold wrap tile weight
  rw [he, add_sub_add_right_eq_sub, add_right_comm (t x).floor n 1,
    add_smul _ n, add_sub_add_right_eq_sub, add_smul _ n, add_sub_add_right_eq_sub]

theorem same {x} {b : B} (h : ∀ j : K, IntK j → f (x - j • p) = b) :
    wrap t p f x = b := by
  unfold wrap tile
  rw [h _ (.floor _), h _ ((IntK.floor _).add .one), ← add_smul,
    sub_add_cancel, one_smul]

theorem congr {A' : Type} [AddCommGroup A'] [Module K A']
    (t' : A' → K) (p' : A') (g : A' → B)
    (x : A) (y : A') (ht : t x = t' y)
    (h : ∀ j : K, IntK j → f (x - j • p) = g (y - j • p')) :
    wrap t p f x = wrap t' p' g y := by
  unfold wrap tile
  rw [h _ (.floor _), h _ ((IntK.floor _).add .one), ht]

variable [Prices B] [Arcs B] [Cart B]

theorem price {x r} (h : ∀ j : K, IntK j → Price r (f (x - j • p))) :
    Price r (wrap t p f x) := by
  unfold wrap tile
  apply Price.add
  · exact zero_add r ▸ (Price.one.sub (price_weight _ _)).smul (h _ (.floor _))
  · exact zero_add r ▸ (price_weight _ _).smul (h _ ((IntK.floor _).add .one))

theorem hol_comp [ElemTheory] {C : Type} [Arcs C] {g : C → A} (a : K) {U : Set C}
    (ht : Hol (t ∘ g) U) (maps : MapsTo (t ∘ g) U (disc 0 a))
    (hf : ∀ j, IntK j → Hol (fun y => f (g y - j • p)) U) :
    Hol (wrap t p f ∘ g) U := by
  let k := a.floor
  simp only [Function.comp_def] at *
  have hw : Hol (fun y => weight (t (g y)) k) U :=
    (hol_smoothTransition (3*(a-k)-1)).comp
      (((Hol.const 3).mul (ht.sub (.const k))).sub (.const 1))
      (by
        intro y hy
        apply mem_disc.mpr
        rw [sub_sub_sub_cancel_right, ← mul_sub, sub_sub_sub_cancel_right]
        exact (zero_add (0 : ℝ)) ▸ (Price.ofNat 3).mul_high (mem_disc.mp (maps hy)))
  have hk : IntK k := .floor _
  have ha : Hol (fun y => tile t p f k (g y)) U :=
    ((Hol.const 1).sub hw |>.smul (hf _ hk)).add (hw.smul (hf _ (hk.add .one)))
  apply ha.congr
  intro y hy
  have hi : High 0 (t (g y) - a) := mem_disc.mp (maps hy)
  have hb : High 0 (4 * (t (g y) - a)) := zero_add (0 : ℝ) ▸ (Price.ofNat 4).mul_high hi
  have hs := hb.abs_lt ExactPrice.one.low
  rw [abs_one, abs_lt] at hs
  exact (wrap_eq t p f hk (by dsimp [k]; linarith only [hs,a.floor_le])
    (by dsimp [k]; linarith only [hs,a.lt_floor_add_one])).symm

variable [Prices A] [Arcs A] [Cart A]

theorem hol [ElemTheory] {x r} (ht : Hol t (disc r x))
    (maps : MapsTo t (disc r x) (disc 0 (t x)))
    (hf : ∀ j : K, IntK j → Hol f (disc r (x - j • p))) :
    Hol (wrap t p f) (disc r x) := by
  apply hol_comp t p f (g:=id) (t x) ht maps
  exact fun j hj => (hf j hj).comp (Hol.id.sub (.const _)) fun _ hy =>
    mem_disc.mpr (by rw [sub_sub_sub_cancel_right]; exact mem_disc.mp hy)

end Moire

/-! ## Rendering -/

variable {A B R S : Type}
variable [AddCommGroup R] [Module ℝ R] [AddCommGroup S] [Module ℝ S]

def Moire.raw (t : R → ℝ) (p : R) (f : R → S) (x : R) : S :=
  let j : ℝ := ⌊t x⌋
  let w := Real.smoothTransition (3*(t x-j)-1)
  (1 - w) • f (x - j • p) + w • f (x - (j+1) • p)

variable [Zoom]

private theorem floor_reads {a : K} {x : Hy ℝ} (hx : Reads a x) :
    ∃ j : K, IntK j ∧ j ≤ a ∧ a ≤ j+1 ∧ Reads j (↑⌊x⌋) := by
  have hm : Moderate ↑⌊x⌋ := by
    have h : Moderate (x - ↑⌊x⌋) :=
      (Moderate.const 1).of_bound (.of_le
        (.of_forall (sub_nonneg.mpr (Int.floor_le _)))
        (.of_forall (sub_le_iff_le_add'.mpr (Int.lt_floor_add_one _).le)))
    simpa only [sub_sub_cancel] using hx.moderate.sub h
  obtain ⟨j,hj⟩ := hm.exists_value
  exact ⟨j, ⟨_,hj⟩, hj.le hx (.of_forall (Int.floor_le _)),
    hx.le (hj.add .one) (.of_forall (Int.lt_floor_add_one _).le), hj⟩

variable [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
variable [Prices A] [Arcs A] [Cart A] [Reps A R] [RepsCart A R]
variable [Prices B] [Arcs B] [Cart B] [Reps B S] [RepsCart B S]

variable {t : A → K} {p : A} {f : A → B} {U : Set A}

theorem ModelsOn.moire
    {tr : Hy (R → ℝ)} {pr : Hy R} {fr : Hy (R → S)}
    (hf : ModelsOn f fr U) (ht : ModelsOn t tr U) (hp : Reads p pr)
    (hu : ∀ a ∈ U, ∀ j : K, IntK j → a - j • p ∈ U) :
    ModelsOn (Moire.wrap t p f) (Moire.raw tr pr fr) U := by
  intro a ha x hx
  have he := ht ha hx
  obtain ⟨j,hi,hl,hr,hj⟩ := floor_reads he
  rw [Moire.wrap_eq _ _ _ hi (by linarith only [hl]) (by linarith only [hr])]
  have hw := (((Reads.ofNat 3).mul (he.sub hj)).sub .one).smoothTransition
  have h₀ := hf (hu a ha _ hi) (hx.sub (hj.smul hp))
  have h₁ := hf (hu a ha _ (hi.add .one)) (hx.sub ((hj.add .one).smul hp))
  exact ((Reads.one.sub hw).smul h₀).add (hw.smul h₁)

theorem LiftsOn.moire (hf : LiftsOn f U) (ht : LiftsOn t U)
    (hu : ∀ a ∈ U, ∀ j : K, IntK j → a - j • p ∈ U) :
    LiftsOn (Moire.wrap t p f) U :=
  ⟨_, hf.models.moire ht.models (.rep p) hu⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc
