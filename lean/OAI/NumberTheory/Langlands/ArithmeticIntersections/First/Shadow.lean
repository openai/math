module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Roller
public import OAI.NumberTheory.Langlands.FirstDetect
import OAI.NumberTheory.Langlands.FinPlace.PrimeWeight

/-!
# Single sightings
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First
open OrdFrame Mixed Filter
open scoped Ac

variable {o : OrdFrame} {T : PlaceTower} {G : Engine o T} {R : Roller G}
  {S : ∀ n, (G.ar n).Stationary} {E : Set Nat.Primes}
  {F : GField} {m : o.Axes} {U W : o.Width} {n : ℕ} {p : Nat.Primes}
  {f g : Profile F.G}

lemma sector_exists (T : PlaceTower) (F : GField) (p : Nat.Primes) :
    ∃ n, F ≤ T.K n ∧ Nonempty (AbovePrime (T.K n) p) := by
  obtain ⟨n,h⟩ := T.cofinal F
  refine ⟨n,h,?_⟩
  by_contra! e
  have := FinPlace.sum_weight_abovePrime (T.K n) p
  simp at this

namespace Engine
variable (G)

/-- Project down using exponent zero. -/
def zoom (x : G.Slab F m U) (W : o.Width) : G.Slab F m W :=
  (G.gen.map (rad F m U W 0)).push x

lemma zoom_zoom (x : G.Slab F m U) {V : o.Width} (hv : W.w ≤ V.w) :
    G.zoom (G.zoom x V) W = G.zoom x W := by
  rw [zoom, zoom, zoom, ← Mor.seq_push, ← AF.map_seq,
    rad_comp _ _ _ _ _ le_rfl le_rfl (by simpa using hv), zero_add]

end Engine

namespace Roller

/-- Seen on all sectors over p. -/
structure Shadow (R : Roller G) (p : Nat.Primes) (f : Profile F.G) (x : G.Slab F m U) :
    Prop where
  finite : G.h x < ⊤
  rank_le : rk x ≤ m.r F * f.mass
  covered {n : ℕ} (h : F ≤ T.K n) (v : AbovePrime (T.K n) p)
    {a b : ℝ} (hab : a ≤ b) :
    R.image h v m U f a b ≤ G.sp n v.1 x a b

namespace Shadow

variable {x y : G.Slab F m U} (hx : R.Shadow p f x)
  (h : F ≤ T.K n) (v : AbovePrime (T.K n) p)
include hx

lemma full (e : R.Fits h v m U f) {a b} (hab : a ≤ b) :
    G.sp n v.1 x a b = R.image h v m U f a b :=
  (eq_of_le_of_rk_ge (hx.covered h v hab) (by
    rw [G.rk_sp _ _ hab, e hab]
    exact mul_le_mul_of_nonneg_left hx.rank_le (by linarith))).symm

variable (L : R.Works S E) (hp : p ∈ E) (hf : f.Step)
include L hp hf

lemma rad {i : Ix} (hi : 0 ≤ i) (he : i p = 0) (hw : W.w + i.degree ≤ U.w) :
    R.Shadow p f ((G.gen.map (First.rad F m U W i)).push x) where
  finite := G.finite_push _ hx.finite
  rank_le := ((len G.G).sb_push_le _ _).trans hx.rank_le
  covered h v a b hab := by
    rw [← (L hp h v).away hf hab hi he hw]
    exact (Mor.push_mono _ (hx.covered h v hab)).trans
      (G.sp_natural _ _ _ le_rfl _ _)

lemma zoom (hw : W.w ≤ U.w) :
    R.Shadow p f (G.zoom x W) :=
  hx.rad L hp hf le_rfl rfl (by simpa using hw)

variable (ha : Active p f U.w)
include ha

lemma sp {a b} (hab : a ≤ b) :
    G.sp n v.1 x a b = R.image h v m U f a b :=
  hx.full h v ((L hp h v).active hf ha) hab

lemma rank : rk x = m.r F * f.mass := by
  obtain ⟨_,h,⟨v⟩⟩ := sector_exists T F p
  have hr := G.rk_sp v.1 x zero_le_one
  rw [hx.sp h v L hp hf ha zero_le_one, (L hp h v).active hf ha zero_le_one] at hr
  simpa using hr.symm

lemma unique (hy : R.Shadow p f y) : x = y := by
  obtain ⟨_,h,⟨v⟩⟩ := sector_exists T F p
  refine eq_of_le_of_rk_ge (G.detect v.1 hx.finite hy.finite ?_)
    (hy.rank_le.trans_eq (hx.rank L hp hf ha).symm)
  exact fun _ _ hab => (hx.sp h v L hp hf ha hab).le.trans (hy.covered h v hab)

end Shadow

lemma Route.shadow {x : ∀ U, G.Slab F m U} (hx : R.Route f x) (p : Nat.Primes) (U) :
    R.Shadow p f (x U) where
  finite := hx.finite U
  rank_le := hx.rank_le U
  covered h v _ _ hab := hx.covered U (Set.mem_univ p) h v hab

lemma route_of_tail {x : ∀ U, G.Slab F m U}
    (zoom : ∀ ⦃U W⦄, W.w ≤ U.w → G.zoom (x U) W = x W)
    (tail : ∀ (p : Nat.Primes) (t : ℝ), ∃ U, t ≤ U.w ∧ R.Shadow p f (x U))
    (L : R.Works S Set.univ) (hf : f.Step) :
    R.Route f x := by
  have H (W) (p) : R.Shadow p f (x W) := by
    obtain ⟨_,h,hx⟩ := tail p W.w
    exact zoom h ▸ hx.zoom L trivial hf h
  exact
    { finite := fun U => (H U ⟨2,Nat.prime_two⟩).finite
      rank_le := fun U => (H U ⟨2,Nat.prime_two⟩).rank_le
      zoom := fun h => zoom h
      covered := fun U p _ _ h v _ _ hab => (H U p).covered h v hab }

end Roller

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
