module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Cap

/-!
# Fast multipliers in cap completions

"Fast" means nonvanishing reduction with an upper bound on time-scaled
valuations of the reduction. At level killed by p^m, a fast multiplier
is regular on a radially regular cap; its image includes the tail at m
times this bound. This follows by replacing the multiplier by the mth
power of the Teich lift of its reduction. Sector-wise this reduces to
the corresponding statement for a constant Teich multiplier.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open Local Studio

open Function DC

variable {p : ℕ} [Fact p.Prime]
variable {f g : Light p} {a b : ℝ}

namespace Light

structure Fast (f : Light p) (a : ℝ) : Prop where
  nonneg : 0 ≤ a
  ne : ∀ x, red f x ≠ 0
  le : ∀ x, x.h * tv (red f x) ≤ a

lemma Fast.mono (h : Fast f a) (w : a ≤ b) : Fast f b :=
  ⟨h.nonneg.trans w, h.ne, fun x => (h.le x).trans w⟩

lemma fast_one : Fast (1 : Light p) 0 := by
  constructor <;> simp

lemma Fast.mul (h : Fast f a) (k : Fast g b) : Fast (f*g) (a+b) := by
  refine ⟨add_nonneg h.nonneg k.nonneg, fun x => ?_, fun x => ?_⟩
  · simpa only [map_mul, Steps.mul_apply] using mul_ne_zero (h.ne x) (k.ne x)
  · rw [map_mul, Steps.mul_apply, tv_mul (h.ne _) (k.ne _), mul_add]
    exact add_le_add (h.le x) (k.le x)

lemma Fast.pow (h : Fast f a) (m : ℕ) : Fast (f^m) (m * a) := by
  induction m with
  | zero => simpa using (fast_one (p := p))
  | succ m ih => rw [pow_succ,Nat.cast_succ,add_mul,one_mul]; exact ih.mul h

/-- Factorization on a representation killed by p^m, within the
commuting scalars. -/
lemma axle {A : Type*} [Ring A] (φ : Light p →+* A) (f : Light p) (m : ℕ)
    (kill : (p : A)^m = 0) :
    ∃ g : Light p, φ (lift (red f)^m) = φ (f*g) := by
  obtain ⟨z,hz⟩ := red_eq_zero.mp
    (show red (lift (red f) - f) = 0 by rw [map_sub, red_lift, sub_self])
  let x := lift (red f)
  have dvd : f ∣ x^m - (x-f)^m := by simpa using sub_dvd_pow_sub_pow x (x-f) m
  obtain ⟨g,hg⟩ := dvd
  refine ⟨g, ?_⟩
  rw [← hg,map_sub,show x-f = _ from hz,mul_pow,map_mul,map_pow φ (p : Light p),map_natCast,
    kill,zero_mul,sub_zero]

/-- Resolve the Teich lift sector by sector. -/
lemma tiled (y : Tone p) :
    ∃ (K : GField) (s : Finset ℝ), ∀ i : Slab p K s,
      ∀ x ∈ i.tile, y x = y i.sample := by
  obtain ⟨K,s,h⟩ := (lift y).stop
  refine ⟨K,s,fun i x hx => ?_⟩
  have h' := DFunLike.congr_fun (h K le_rfl s le_rfl i) x
  classical
  simp [hx] at h'
  simpa using congrArg (fun w => w.coeff 0) h'

end Light

namespace Lit.Speed
open Light

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
variable {F : Fabric R D} {e : ℝ →+o D}
variable {S : List (ℝ →+o D)} {K : Set D} {d : D}
variable {l : Lit p F e} (h : l.Speed)
include h

theorem red_injective (reg : ∀ t, 0 ≤ t → F.RadReg e (panes S K t))
    (seen : F.CapSeen e (e::S) K d) (ne : ∀ x, red f x ≠ 0) {m : ℕ}
    (kill : (p : End (F.cap (e::S) K d))^m = 0) :
    Injective (l.capAct seen f).f := by
  let z := red f ^ m
  let φ := l.capAct seen
  obtain ⟨g,hg⟩ := axle φ f m kill
  rw [← map_pow,mul_comm f] at hg
  obtain ⟨K',s,tiles⟩ := tiled z
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  have zero (i : Slab p K' s) : (φ i.tile.ind).f x = 0 := by
    let c := z i.sample
    have nc : c ≠ 0 := by simpa [c,z] using pow_ne_zero m (ne i.sample)
    apply Fabric.CapBy.inj _ (h.cap_proInj reg seen c nc)
    change (φ (teich c)).f _ = _
    rw [map_zero, ← LinearMap.comp_apply, ← Hom.mul_f, ← map_mul,
      mul_comm, ← lift_piece (tiles i), map_mul, hg]
    simp [φ,hx]
  calc
    x = (φ (∑ i : Slab p K' s, i.tile.ind)).f x := by simp [Slab.sum_ind]
    _ = 0 := by simp [zero]

theorem red_image (reg : ∀ t, 0 ≤ t → F.RadReg e (panes S K t))
    (seen : F.CapSeen e (e::S) K d) (ne : ∀ x, red f x ≠ 0) {m : ℕ}
    (kill : (p : End (F.cap (e::S) K d))^m = 0)
    (U : Sector p) (ha : 0 ≤ a) (q : ∀ x ∈ U, (m:ℝ) * (x.h * tv (red f x)) ≤ a)
    (x) (hx : (F.capRes (e::S) (Set.subset_insert (e a) K) d).f x = 0) :
    ∃ y, (l.capAct seen f).f y = (l.capAct seen U.ind).f x := by
  let z := red f ^ m
  let φ := l.capAct seen
  obtain ⟨g,hg⟩ := axle φ f m kill
  rw [← map_pow] at hg
  obtain ⟨K',s,tiles⟩ := tiled z
  have sub (i : Slab p K' s) : ∃ y, (φ f).f y = (φ (i.tile.ind * U.ind)).f x := by
    let c := z i.sample
    have nc : c ≠ 0 := by simpa [c,z] using pow_ne_zero m (ne i.sample)
    have ht : ∀ t ∈ i.tile ⊓ U, t.h * tv c ≤ a := by
      intro t ht
      rw [show c = z t from (tiles _ _ ht.1).symm]
      rw [show z t = _ from Steps.pow_apply .., tv_pow (ne _),mul_left_comm]
      exact q t ht.2
    obtain ⟨y,hy⟩ := h.cap_image_res reg seen _ c nc ha ht x hx
    rw [Sector.ind_inf] at hy
    change (φ (teich c)).f y = _ at hy
    refine ⟨(φ (g * i.tile.ind)).f y, ?_⟩
    have hy' : (φ (i.tile.ind * teich c)).f y = (φ (i.tile.ind * U.ind)).f x := by
      rw [map_mul, Hom.mul_f, LinearMap.comp_apply, hy]
      change (φ i.tile.ind).f ((φ _).f _) = _
      rw [← LinearMap.comp_apply, ← Hom.mul_f, ← map_mul, ← mul_assoc, Sector.ind_mul_self]
    rw [← LinearMap.comp_apply, ← Hom.mul_f, ← map_mul, ← mul_assoc, mul_comm _ i.tile.ind,
      map_mul, ← hg, ← map_mul, lift_piece (tiles i)]
    exact hy'
  choose y hy using sub
  change ∃ y, (φ f).f y = (φ U.ind).f x
  refine ⟨∑ i, y i, ?_⟩
  rw [map_sum, Finset.sum_congr rfl (fun i _ => hy i), ← LinearMap.sum_apply, ← Hom.sum_f,
    ← map_sum, ← Finset.sum_mul, Slab.sum_ind, one_mul]

theorem fast_image (reg : ∀ t, 0 ≤ t → F.RadReg e (panes S K t))
    (seen : F.CapSeen e (e::S) K d) (hf : Fast f a) {m : ℕ}
    (kill : (p : End (F.cap (e::S) K d))^m = 0)
    (x) (hx : (F.capRes (e::S) (Set.subset_insert (e (m*a)) K) d).f x = 0) :
    ∃ y, (l.capAct seen f).f y = x := by
  simpa using h.red_image reg seen hf.ne kill ⊤
    (mul_nonneg (by positivity) hf.nonneg)
    (fun _ _ => mul_le_mul_of_nonneg_left (hf.le _) (by positivity)) x hx

theorem red_send (seen : F.CapSeen e S K d) (ne : ∀ x, red f x ≠ 0)
    (kill : (p : End (F.cap S K d)) = 0)
    (U : Sector p) (ha : 0 ≤ a) (q : ∀ x ∈ U, a ≤ x.h * tv (red f x))
    (x) :
    (F.capRes S (Set.subset_insert (e a) K) d).f ((l.capAct seen (U.ind * f)).f x) = 0 := by
  let φ := l.capAct seen
  let π := (F.capRes S (Set.subset_insert (e a) K) d).f
  have hz : φ f = φ (lift (red f)) := by
    rw [← viaRed_red φ kill f, ← viaRed_red φ kill (lift _), red_lift]
  obtain ⟨K',s,tiles⟩ := tiled (red f)

  have sub (i : Slab p K' s) : π ((φ (i.tile.ind * (U.ind * f))).f x) = 0 := by
    let c := red f i.sample
    rw [← mul_assoc, ← Sector.ind_inf, map_mul, hz, ← map_mul]
    have t : ∀ r ∈ i.tile ⊓ U, red f r = c := fun _ hr => tiles _ _ hr.1
    rw [lift_piece t]
    apply h.cap_send_res seen _ _ (ne _) ha
    intro r hr
    exact (tiles i r hr.1) ▸ q _ hr.2
  change π ((φ (U.ind * f)).f x) = 0
  rw [← one_mul (U.ind * f), ← Slab.sum_ind p K' s, Finset.sum_mul,
    map_sum, Hom.sum_f, LinearMap.sum_apply, map_sum]
  exact Finset.sum_eq_zero fun i _ => sub i

end Lit.Speed

end OAI.NumberTheory.Langlands.BlochKato.TP.Local
