module

public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Platform

/-!
## Putting a switch in raw coordinates

Undecoded de Rham matrix raw = ξ^n N where N is meromorphic.
Given comparison at cutoff i linked to j and a probe at frequency
f<j, raw_x and raw_y will observe its matrix in étale coordinates.
Here we don't suppose f<i. The observation rule is

```
 yξ^n x(raw) R = σ xξ^n y(raw)
```

where R and σ are a numerator and fee-times-denominator specifying
the étale-coordinate comparison. This file proves the rule, then
specializes it to platforms, integrally modulo a leg power.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.BKF

universe u
variable {p : ℕ} [Fact p.Prime] {S : Surface p} {ι : Type} [Fintype ι] [DecidableEq ι]
variable {A : Type u} [CommRing A]

namespace Packet.Size
variable {V : Packet S ι} (s : V.Size)

/-- Raw-coordinate observation across a pair of probes at one frequency.
sigma combines the cost and the scale of the numerator R. -/
def Echo (P Q : S.O →+* A) (σ : A) (R : Sq ι A) :=
  Q S.uniform ^ s.n • (s.raw.map P * R) = (σ * P S.uniform ^ s.n) • s.raw.map Q

lemma echo {P Q : S.O →+* A} {r t a b j k w c : A} {U L : Sq ι A}
    (rx : r * P S.uniform ^ s.n = a * j) (ry : t * Q S.uniform ^ s.n = b * k)
    (ru : IsUnit r) (tu : IsUnit t)
    (h : k • L = (j * c * t) • s.raw.map Q)
    (d : r • (s.raw.map P * U) = w • L) :
    s.Echo P Q (c * w * b) (a • U) := by
  unfold Echo
  apply smul_cancel ru.isRegular
  apply smul_cancel tu.isRegular
  calc
    _ = (a * b * w) • (k • L) := by
      rw [Matrix.mul_smul, smul_comm r, smul_comm r, d, ← mul_smul, ry]
      simp only [← mul_smul]; ring_nf
    _ = (t * (c * w * b) * (a * j)) • s.raw.map Q := by rw [h, ← mul_smul]; ring_nf
    _ = _ := by rw [← rx]; simp only [← mul_smul]; ring_nf

end Packet.Size

namespace Packet.Frame
variable {V : Packet S ι} {s : V.Size} (F : Frame s) {i j : Cut} {f : ℤ}
variable {x y : AinfC p →+* A} {c d : A} {M N : Sq ι A}

def num (i : Cut) (x y : AinfC p →+* A) (M : Sq ι A) :=
  x (δ p i) ^ s.n • ((F.outlet i).map x * (M * (F.inlet i).map y))

def den (_ : Frame s) (i : Cut) (x y : AinfC p →+* A) (c : A) :=
  c * x (δ p i) ^ s.w * y (δ p i) ^ s.n

lemma rel_num {P : S.O →+* A} (hx : S.Germ f x P) (le : i ≤ j) (hf : ↑f < j) (n) :
    P (S.rel j f) ^ n * P S.uniform ^ n = x (δ p i) ^ n * x (jump p i j) ^ n := by
  rw [← mul_pow, ← map_mul, ← S.d_eq hf, Surface.d, hx.on, ← mul_pow, ← map_mul, δ_mul_jump p le]

lemma read_in {P : S.O →+* A} (hx : S.Germ f x P) (hf : ↑f < j) :
    (F.read f j).map P * (F.inlet j).map x = P (S.rel j f) ^ s.n • s.raw.map P := by
  rw [← hx.read_map, ← Matrix.map_mul, F.read_inlet hf, Size.M, mmap_smul, map_pow]

variable {F}

lemma Link.echo (D : S.Sees) (le : i ≤ j) (hf : ↑f < j)
    (h : F.Link i j x y c M) {P Q} (hx : S.Germ f x P) (hy : S.Germ f y Q) :
    s.Echo P Q (F.den i x y c) (F.num i x y M) := by
  obtain ⟨N, h, e⟩ := h
  have t : (F.read f j).map P * N = c • (F.read f j).map Q := h (RingHom.id _) hf hx hy
  refine s.echo (L := ((F.read f j).map P * (F.up i j).map x) * (M * (F.inlet i).map y))
    (rel_num hx le hf _) (rel_num hy le hf _)
    (((S.rel_unit hf).map P).pow _) (((S.rel_unit hf).map Q).pow _) ?_ ?_
  · rw [mul_assoc, ← mul_assoc _ M, ← Matrix.mul_smul, ← Matrix.smul_mul, e, Matrix.smul_mul,
      Matrix.mul_smul, mul_assoc N, ← Matrix.map_mul, F.up_in D le, ← mul_assoc, t, Matrix.smul_mul, F.read_in hy hf]
    simp only [mul_smul]
  · rw [← Matrix.smul_mul, ← F.read_in hx hf, ← mul_assoc, mul_assoc _ _ ((F.outlet i).map x),
      ← Matrix.map_mul, F.up_spec D le, mmap_smul, map_pow, Matrix.mul_smul, Matrix.smul_mul]

lemma Platform.echo (D : S.Sees) {b : Bench p A} (axis : x (z p) = b.z) {i : ℤ}
    (h : F.Platform b i x y c M) {J : Type u} [CommRing J] (l : A →+* J)
    {P Q} (hx : S.Germ f (l.comp x) P) (hy : S.Germ f (l.comp y) Q) :
    s.Echo P Q (l (F.den i x y c)) ((F.num i x y M).map l) := by
  let m := max (startPage i) (startPage f)
  have hi : i < height m := page_le.mp (le_max_left ..)
  have hf : f < height m := page_le.mp (le_max_right ..)
  obtain ⟨g, e⟩ := (Bench.good_ξ axis hf).lift_base l (by simpa using S.punit.map P) hx.nil_ξ
  have eq : g.comp (b.put m) = l := RingHom.ext e
  subst l
  rw [den, map_mul, map_mul, map_pow, map_pow, num, mmap_smul, map_pow, Matrix.map_mul, Matrix.map_mul]
  exact ((h m hi).map g).echo D (WithBot.coe_le_coe.mpr hi.le) (WithBot.coe_lt_coe.mpr hf) hx hy

end Packet.Frame

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
lemma Pair.congr_rat {a : A} (h : Pair a (p : A)) {M N : Sq ι A}
    (t : ∀ {J : Type u} [CommRing J], IsUnit (p : J) → ∀ l : A →+* J, l a = 0 → M.map l = N.map l) : CongMat a M N := by
  let l := valR p A
  have u : IsUnit (p : RatR p A) := by rw [← map_natCast l p]; exact IsLocalization.Away.algebraMap_isUnit _
  have c : CongMat (l a) (M.map l) (N.map l) := CongMat.check fun f z => t (by simpa using u.map f) (f.comp l) z
  exact CongMat.of_entry fun i j => h.dvd_of_away (RatR p A) (by rw [map_sub]; exact c.entry i j)

abbrev liftPhi (x : AinfC p →+* A) (m : ℤ) := x.comp (phi p m).toRingHom

lemma lift_xi (x : AinfC p →+* A) (m : ℤ) :
    liftPhi x m (ξ p 0) = x (ξ p m) := by
  change x (phi p m _) = _; rw [phi_ξ, zero_add]

namespace Packet.Size
variable {V : Packet S ι} (s : V.Size)

def Shadow (k t : ℕ) (H : Sq ι (AinfC p)) :=
  CongMat (S.uniform ^ k) ((p : S.O) ^ t • s.raw) (H.map (S.leg 0))

lemma shadow (k) : ∃ t H, s.Shadow k t H := by
  let P (w : S.O) t := ∃ a, S.uniform ^ k ∣ (p : S.O) ^ t * w - S.leg 0 a
  have h w : ∃ l, ∀ t ≥ l, P w t := by
    obtain ⟨l, a, g⟩ := S.clear_leg 0 k w
    refine ⟨l, fun t le => ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le le
    refine ⟨p ^ m * a, ?_⟩
    rw [add_comm, pow_add, mul_assoc, map_mul, map_pow, map_natCast, ← mul_sub]
    exact dvd_mul_of_dvd_right g _
  obtain ⟨t, h⟩ := common_nat fun i => common_nat fun j => h (s.raw i j)
  choose a ha using h _ le_rfl
  exact ⟨t, Matrix.of a, CongMat.of_entry ha⟩

variable {s} {H : Sq ι (AinfC p)} {k t : ℕ}

lemma Shadow.eval {f : ℤ} {x : AinfC p →+* A} {P}
    (h : s.Shadow k t H) (hx : S.Germ f x P) (z : x (ξ p f) ^ k = 0) :
    H.map (liftPhi x f) = (p : A) ^ t • s.raw.map P := by
  have e := (show CongMat _ _ _ from h).spec P (by rw [map_pow, hx.xi, z])
  have d a : P (S.leg 0 a) = liftPhi x f a := by
    rw [← S.leg_shift 0 f, zero_add, hx.on]; rfl
  rw [mmap_smul, map_pow, map_natCast, mmap_flat d] at e
  exact e.symm

end Packet.Size

namespace Packet.Frame
variable {V : Packet S ι} {s : V.Size} (F : Frame s) {i j : ℤ} {f : ℤ}
variable {x y : AinfC p →+* A} {c d : A} {M N : Sq ι A}

variable {F}

lemma Platform.shadow (D : S.Sees) {b : Bench p A} (axis : x (z p) = b.z)
    (h : F.Platform b i x y c M) (assoc : Associated (x (ξ p f)) (y (ξ p f)))
    {k t} {H} (g : s.Shadow k t H) :
    CongMat (x (ξ p f) ^ k)
      (y (ξ p f) ^ s.n • (H.map (liftPhi x f) * F.num i x y M))
      ((F.den i x y c * x (ξ p f) ^ s.n) • H.map (liftPhi y f)) := by
  have pair := show Pair (p : A) (x (z p)) from axis.symm ▸ b.ok
  refine ((pair.depth b.pClosed.sep (depth_ξ p f)).symm.pow_left k).congr_rat ?_
  intro J _ pu l d
  have dx : (l.comp x) (ξ p f) ^ k = 0 := by rw [RingHom.comp_apply, ← map_pow, d]
  have dy : (l.comp y) (ξ p f) ^ k = 0 := (assoc.map l).pow_pow.eq_zero_iff.mp dx
  obtain ⟨P, hx⟩ := S.germ pu (x := l.comp x) ⟨k, dx⟩
  obtain ⟨Q, hy⟩ := S.germ pu (x := l.comp y) ⟨k, dy⟩
  rw [mmap_smul, mmap_smul, map_mul, map_pow, map_pow, Matrix.map_mul]
  change ((l.comp y) _ ^ _) • (H.map (liftPhi (l.comp x) f) * _) = (_ * ((l.comp x) _) ^ _) • H.map (liftPhi (l.comp y) f)
  rw [g.eval hx dx, g.eval hy dy, ← hx.xi, ← hy.xi, Matrix.smul_mul, smul_comm, h.echo D axis l hx hy, smul_comm]

end Packet.Frame
end OAI.NumberTheory.Langlands.BlochKato.TP.BKF
