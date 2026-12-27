module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.VII.Surface

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Polynomial

namespace BSD.P8.VII

open BSDSpec.P8.VII

variable {R S : Type} [CommRing R] [CommRing S]

@[simp] theorem quintic_map (i : R →+* S) : (quintic R).map i = quintic S := by
  simp [quintic]

variable (R)

theorem quintic_natDegree_le : (quintic R).natDegree ≤ 5 := by
  unfold quintic
  compute_degree!

@[simp] theorem quintic_coeff_five : (quintic R).coeff 5 = 1 := by
  simp [quintic, coeff_X_pow, coeff_X, coeff_one]

theorem quintic_monic : (quintic R).Monic :=
  monic_of_natDegree_le_of_coeff_eq_one _ (quintic_natDegree_le _) (quintic_coeff_five _)

@[simp] theorem quintic_natDegree [Nontrivial R] : (quintic R).natDegree = 5 :=
  natDegree_eq_of_le_of_coeff_ne_zero (quintic_natDegree_le _) (by simp)

@[simp] theorem quintic_degree [Nontrivial R] : (quintic R).degree = 5 := by
  simp [degree_eq_natDegree (quintic_monic _).ne_zero]

theorem quintic_derivative :
    derivative (quintic R) = 5 * X ^ 4 + 3 * X ^ 2 + 2 * X + 1 := by
  norm_num [quintic, map_ofNat]

theorem quintic_bezout :
    (450 * X ^ 3 + 65 * X ^ 2 - 1890 * X + 2204) * quintic R +
      (-90 * X ^ 4 - 13 * X ^ 3 + 342 * X ^ 2 - 500 * X + 93) *
      derivative (quintic R) = 2297 := by
  rw [quintic_derivative]
  unfold quintic
  ring

variable {R}

theorem quintic_separable (h : IsUnit (2297 : R)) : (quintic R).Separable := by
  have h' : IsUnit (2297 : R[X]) := by simpa [map_ofNat] using h.map C
  obtain ⟨u, hu⟩ := h'.exists_left_inv
  rw [← quintic_bezout, mul_add, ← mul_assoc, ← mul_assoc u] at hu
  exact ⟨_, _, hu⟩

/-- The affine quintic model is smooth, with two invertible. -/
class Healthy (R : Type) [CommRing R] : Prop where
  two : IsUnit (2 : R)
  good : IsUnit (2297 : R)

instance (K : Type) [Field K] [CharZero K] : Healthy K where
  two := by norm_num
  good := by norm_num

namespace Healthy

variable [Healthy R]

theorem map (i : R →+* S) : Healthy S where
  two := by simpa [map_ofNat] using IsUnit.map i (two (R := R))
  good := by simpa [map_ofNat] using IsUnit.map i (good (R := R))

variable (R)

theorem two_ne [Nontrivial R] : (2 : R) ≠ 0 := two.ne_zero

theorem separable : (quintic R).Separable := quintic_separable good

variable {R}

theorem slope {x : R} (hx : (quintic R).eval x = 0) :
    IsUnit ((derivative (quintic R)).eval x) := by
  obtain ⟨a, b, h⟩ := separable R
  refine isUnit_iff_exists_inv'.mpr ⟨b.eval x, ?_⟩
  simpa [hx] using congrArg (eval x) h

end Healthy

variable {K L : Type} [Field K] [Field L]

/-- The affine branch locus (roots of the quintic). -/
@[ext] structure Branch (K : Type) [Field K] where
  x : K
  root : (quintic K).eval x = 0

namespace Branch

@[simps] def point (θ : Branch K) : Cpt K :=
  ⟨θ.x, 0, by simp [θ.root]⟩

@[simps] def map (i : K →+* L) (θ : Branch K) : Branch L :=
  ⟨i θ.x, by rw [← quintic_map i, eval_map_apply, θ.root, map_zero]⟩

theorem map_injective (i : K →+* L) : Function.Injective (map i) :=
  fun _ _ h => Branch.ext (i.injective (congrArg x h))

def rootsEquiv (K : Type) [Field K] [DecidableEq K] :
    Branch K ≃ ↥(quintic K).roots.toFinset where
  toFun θ := ⟨θ.x, Multiset.mem_toFinset.mpr ((mem_roots (quintic_monic _).ne_zero).mpr θ.root)⟩
  invFun x := ⟨x, (mem_roots (quintic_monic _).ne_zero).mp (Multiset.mem_toFinset.mp x.property)⟩
  left_inv _ := rfl
  right_inv _ := rfl

open Classical in
instance : Fintype (Branch K) := Fintype.ofEquiv _ (rootsEquiv K).symm

theorem card (K : Type) [Field K] [IsAlgClosed K] [Healthy K] : Fintype.card (Branch K) = 5 := by
  classical
  rw [Fintype.card_congr (rootsEquiv K), Fintype.card_coe,
    Multiset.toFinset_card_of_nodup (nodup_roots (Healthy.separable K)),
    IsAlgClosed.card_roots_eq_natDegree, quintic_natDegree]

theorem map_bijective [IsAlgClosed K] [IsAlgClosed L] [Healthy K] (i : K →+* L) :
    Function.Bijective (map i) :=
  have : Healthy L := Healthy.map i
  (Fintype.bijective_iff_injective_and_card _).mpr ⟨map_injective _, by rw [card, card]⟩

end Branch

open Classical in
/-- Regularized Kummer evaluation at a branch. -/
def symbol (θ : Branch K) (x : K) : K :=
  if x = θ.x then ((derivative (quintic K)).eval θ.x)⁻¹ else x - θ.x

def delta (θ : Branch K) (u : K[X]) : K :=
  (u.roots.map (symbol θ)).prod

theorem symbol_ne [Healthy K] (θ : Branch K) (x : K) : symbol θ x ≠ 0 := by
  unfold symbol
  split
  · exact inv_ne_zero (Healthy.slope θ.root).ne_zero
  · exact sub_ne_zero.mpr ‹_›

theorem symbol_map (i : K →+* L) (θ : Branch K) (x : K) :
    symbol (θ.map i) (i x) = i (symbol θ x) := by
  classical
  unfold symbol
  simp only [Branch.map_x, i.injective.eq_iff]
  split
  · rw [map_inv₀, ← quintic_map i, derivative_map, eval_map_apply]
  · rw [map_sub]

theorem delta_ne [Healthy K] (θ : Branch K) (u : K[X]) : delta θ u ≠ 0 := by
  apply Multiset.prod_ne_zero
  simp [symbol_ne]

theorem delta_map [IsAlgClosed K] (i : K →+* L) (θ : Branch K) (u : K[X]) :
    delta (θ.map i) (u.map i) = i (delta θ u) := by
  unfold delta
  rw [map_multiset_prod, (IsAlgClosed.splits u).roots_map]
  simp [symbol_map]

theorem quintic_sub_ne (v : K[X]) : quintic K - v ^ 2 ≠ 0 := by
  intro h
  replace h := congrArg natDegree (sub_eq_zero.mp h)
  rw [quintic_natDegree, natDegree_pow] at h
  omega

theorem dvd_quintic_ne {u v : K[X]} (h : u ∣ quintic K - v ^ 2) : u ≠ 0 :=
  ne_zero_of_dvd_ne_zero (quintic_sub_ne v) h

theorem dvd_quintic_eval {u v : R[X]} (h : u ∣ quintic R - v ^ 2) {x : R} (hx : u.eval x = 0) :
    v.eval x ^ 2 = (quintic R).eval x := by
  have := map_dvd (evalRingHom x) h
  symm
  simpa [hx, sub_eq_zero] using this

theorem dvd_quintic_map {u v : R[X]} (h : u ∣ quintic R - v ^ 2) (i : R →+* S) :
    u.map i ∣ quintic S - v.map i ^ 2 := by
  simpa using map_dvd (mapRingHom i) h

end BSD.P8.VII

namespace BSDSpec.P8.VII

open BSD.P8.VII

namespace Cpt

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable (i : R →+* S) (p : Cpt R)

@[ext] theorem ext {p q : Cpt R} (hx : p.x = q.x) (hy : p.y = q.y) : p = q := by
  cases p; cases q; congr

@[simp] theorem map_x : (p.map i).x = i p.x := rfl
@[simp] theorem map_y : (p.map i).y = i p.y := rfl
@[simp] theorem flip_x : p.flip.x = p.x := rfl
@[simp] theorem flip_y : p.flip.y = -p.y := rfl
@[simp] theorem seed_x : (seed R).x = 0 := rfl
@[simp] theorem seed_y : (seed R).y = 1 := rfl

@[simp] theorem map_seed : (seed R).map i = seed S := by ext <;> simp

@[simp] theorem map_flip : p.flip.map i = (p.map i).flip := by ext <;> simp

@[simp] theorem flip_flip : p.flip.flip = p := by ext <;> simp

@[simp] theorem map_id : p.map (RingHom.id R) = p := rfl

theorem map_map (j : S →+* T) : (p.map i).map j = p.map (j.comp i) := rfl

theorem map_injective {i : R →+* S} (hi : Function.Injective i) :
    Function.Injective (Cpt.map i) :=
  fun _ _ h => Cpt.ext (hi (congrArg x h)) (hi (congrArg y h))

theorem eq_or_flip [NoZeroDivisors R] {p q : Cpt R} (h : p.x = q.x) :
    p = q ∨ p = q.flip := by
  have : p.y ^ 2 = q.y ^ 2 := by rw [p.eqn, q.eqn, h]
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp this).imp (Cpt.ext h) (Cpt.ext (q := q.flip) h)

theorem x_surjective {K : Type} [Field K] [IsAlgClosed K] :
    Function.Surjective (x : Cpt K → K) := by
  intro a
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq ((quintic K).eval a) (by decide : 0 < 2)
  exact ⟨⟨a, y, hy⟩, rfl⟩

end Cpt

namespace Mum

variable {K L M : Type} [Field K] [Field L] [Field M]

@[ext] theorem ext {d d' : Mum K} (hu : d.u = d'.u) (hv : d.v = d'.v) : d = d' := by
  cases d; cases d'; congr

@[simps] def map (i : K →+* L) (d : Mum K) : Mum L where
  u := d.u.map i
  v := d.v.map i
  monic := d.monic.map i
  udeg := by rw [natDegree_map]; exact d.udeg
  vdeg := by rw [degree_map, degree_map]; exact d.vdeg
  dvd := dvd_quintic_map d.dvd i

@[simp] theorem map_id (d : Mum K) : d.map (RingHom.id _) = d := by
  ext : 1 <;> simp

theorem map_map (d : Mum K) (i : K →+* L) (j : L →+* M) :
    (d.map i).map j = d.map (j.comp i) := by
  ext : 1 <;> simp [Polynomial.map_map]

theorem map_injective (i : K →+* L) : Function.Injective (Mum.map i) :=
  fun _ _ h => Mum.ext
    (Polynomial.map_injective i i.injective (congrArg u h))
    (Polynomial.map_injective i i.injective (congrArg v h))

end Mum

namespace Abel

variable {R : Type} [CommRing R] {A : Abelian.Points R}
variable (e : Abel A) {K L : Type} [Field K] [Field L]

@[simp] theorem mum_C (f : R →+* K) (c : K) (v : K[X]) : e.mum f (C c) v = 0 := by
  simp [mum]

theorem mum_mul (f : R →+* K) {u₁ u₂ : K[X]} (h : u₁ * u₂ ≠ 0) (v : K[X]) :
    e.mum f (u₁ * u₂) v = e.mum f u₁ v + e.mum f u₂ v := by
  simp [mum, roots_mul h]

theorem mum_linear (f : R →+* K) (p : Cpt K) {v : K[X]} (h : v.eval p.x = p.y) :
    e.mum f (X - C p.x) v = e.app f p := by
  simp [mum, h, p.eqn]

theorem mum_congr (f : R →+* K) {u v w : K[X]} (h : u ∣ v - w) :
    e.mum f u v = e.mum f u w := by
  classical
  unfold mum
  congr 1
  apply Multiset.map_congr rfl
  intro x hx
  have hx' := map_dvd (evalRingHom x) h
  have : v.eval x = w.eval x := by
    simpa [show u.eval x = 0 from (mem_roots'.mp hx).2, sub_eq_zero] using hx'
  simp only [this]

theorem mum_map [IsAlgClosed K] {f : R →+* K} {g : R →+* L}
    (i : K →+* L) (h : i.comp f = g) (u v : K[X]) :
    e.mum g (u.map i) (v.map i) = A.map i h (e.mum f u v) := by
  classical
  unfold mum
  rw [map_multiset_sum, (IsAlgClosed.splits u).roots_map, Multiset.map_map, Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro x _
  have := eval_map_apply (p := quintic K) i x
  rw [quintic_map] at this
  simp only [Function.comp_apply, eval_map_apply, this, ← map_pow, i.injective.eq_iff]
  split
  · exact e.naturality i h ⟨x, _, ‹_›⟩
  · rw [map_zero]

variable {e}

theorem IsJac.mum_neg (h : e.IsJac) [IsAlgClosed K] (f : R →+* K) (u v : K[X]) :
    e.mum f u (-v) = -e.mum f u v := by
  classical
  change _ = (-AddMonoidHom.id (A.pt f)) (e.mum f u v)
  unfold mum
  rw [map_multiset_sum, Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro x _
  simp only [Function.comp_apply, eval_neg, neg_sq]
  split
  · exact h.vertical f ⟨x, _, ‹_›⟩
  · rw [map_zero]

variable {S : Type} [CommRing S]

/-- Base change of an Abel map. -/
def bc (e : Abel A) (i : R →+* S) : Abel (A.bc i) where
  app g := e.app (g.comp i)
  naturality j h p := e.naturality j (by rw [← h]; rfl) p

theorem IsJac.bc (h : e.IsJac) (i : R →+* S) : (e.bc i).IsJac where
  vertical f := h.vertical (f.comp i)
  graph f := h.graph (f.comp i)
  canonical f := h.canonical (f.comp i)

end Abel
end BSDSpec.P8.VII

namespace BSD.P8.VII

open BSDSpec.P8.VII

variable {K : Type} [Field K]

open Classical in
def onCurve (v : K[X]) (x : K) : Cpt K :=
  if h : v.eval x ^ 2 = (quintic K).eval x then ⟨x, v.eval x, h⟩ else Cpt.seed K

/-- The multiset representing a Mumford point (for `u ∣ quintic K - v ^ 2`). -/
def packet (u v : K[X]) : Multiset (Cpt K) := u.roots.map (onCurve v)

theorem packet_card [IsAlgClosed K] (u v : K[X]) : (packet u v).card = u.natDegree := by
  simp [packet, IsAlgClosed.card_roots_eq_natDegree]

theorem packet_mul {u w : K[X]} (h : u * w ≠ 0) (v : K[X]) :
    packet (u * w) v = packet u v + packet w v := by
  simp [packet, roots_mul h]

theorem onCurve_eq {p : Cpt K} {v : K[X]} (h : v.eval p.x = p.y) : onCurve v p.x = p := by
  simp [onCurve, h, p.eqn]

theorem eq_packet {D : Multiset (Cpt K)} {u v : K[X]}
    (hx : D.map Cpt.x = u.roots) (hy : ∀ p ∈ D, v.eval p.x = p.y) :
    D = packet u v := by
  unfold packet
  rw [← hx, Multiset.map_map]
  exact (Multiset.map_id D).symm.trans
    (Multiset.map_congr rfl fun p hp => (onCurve_eq (hy p hp)).symm)

variable {u v : K[X]} (h : u ∣ quintic K - v ^ 2)
include h

theorem packet_x : (packet u v).map Cpt.x = u.roots := by
  unfold packet
  rw [Multiset.map_map]
  refine (Multiset.map_congr rfl ?_).trans (Multiset.map_id _)
  intro x hx
  simp [onCurve, dvd_quintic_eval h (mem_roots'.mp hx).2]

theorem packet_y {p : Cpt K} (hp : p ∈ packet u v) : v.eval p.x = p.y := by
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hp
  simp [onCurve, dvd_quintic_eval h (mem_roots'.mp hx).2]

theorem packet_map [IsAlgClosed K] {L : Type} [Field L] (i : K →+* L) :
    packet (u.map i) (v.map i) = (packet u v).map (Cpt.map i) := by
  symm
  apply eq_packet
  · rw [(IsAlgClosed.splits u).roots_map, ← packet_x h, Multiset.map_map, Multiset.map_map]
    rfl
  · intro p hp
    obtain ⟨p, hp', rfl⟩ := Multiset.mem_map.mp hp
    simp [eval_map_apply, packet_y h hp']

theorem mum_packet {R : Type} [CommRing R] {A : BSDSpec.Abelian.Points R}
    (e : Abel A) (f : R →+* K) :
    e.mum f u v = ((packet u v).map (e.app f)).sum := by
  unfold packet Abel.mum
  rw [Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro x hx
  simp [onCurve, dvd_quintic_eval h (mem_roots'.mp hx).2]

end BSD.P8.VII

end OAI.NumberTheory.BirchSwinnertonDyer
