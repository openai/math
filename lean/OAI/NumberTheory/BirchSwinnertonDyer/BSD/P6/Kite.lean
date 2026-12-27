module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar.Crystal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge.Torus

/-!
# Kites

A `Kite` packages a pair of torsion sections at each step in a
p-tower of modular curves, reducing to one another across levels;
plus (in its `Tail`) the smoothing parameters.

Includes basic transition maps of tiles and markings. Note the
two maps on tiles: `redTile` is reduction (analytically,
multiply by the level ratio), `thick` is in the opposite
direction (analytically, same torsion point).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6
open Matrix Function

namespace Esis
open Polar Edge

variable {D L N M : ℕ}

/-- Level reduction. -/
def redTile (d : D ∣ L) : Tile L →+ Tile D where
  toFun x i := ZMod.castHom d (ZMod D) (x i)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; exact map_add (ZMod.castHom d (ZMod D)) _ _

lemma redTile_apply (d : D ∣ L) (x : Tile L) (i) :
    redTile d x i = ZMod.castHom d (ZMod D) (x i) := rfl

lemma redTile_smul (d : D ∣ L) (a : ZMod L) (x : Tile L) :
    redTile d (a • x) = ZMod.castHom d (ZMod D) a • redTile d x := by
  ext
  rw [redTile_apply, Pi.smul_apply, smul_eq_mul, map_mul]; rfl

@[simp] lemma redTile_tile (d : D ∣ L) (x : Row ℤ) :
    redTile d (tile L x) = tile D x := by
  exact funext (fun i => map_intCast (ZMod.castHom d (ZMod D)) (x i))

lemma tile_onto (D) : Surjective (tile D) := by
  intro v
  choose k hk using fun i => ZMod.intCast_surjective (v i)
  exact ⟨k, funext hk⟩

lemma redTile_surjective (d : D ∣ L) : Surjective (redTile d) := by
  intro v
  obtain ⟨x,rfl⟩ := tile_onto D v
  exact ⟨_, redTile_tile d x⟩

@[simp] lemma redTile_self (x : Tile D) : redTile (dvd_refl D) x = x := by
  obtain ⟨x,rfl⟩ := tile_onto D x
  exact redTile_tile _ _

lemma redTile_redTile (d : D ∣ L) (e : L ∣ M) (x : Tile M) :
    redTile d (redTile e x) = redTile (d.trans e) x := by
  obtain ⟨x,rfl⟩ := tile_onto M x
  simp

lemma redTile_pair (d : D ∣ L) (x y : ZMod L) :
    redTile d ![x,y] = ![ZMod.castHom d (ZMod D) x, ZMod.castHom d (ZMod D) y] := by
  ext i; fin_cases i <;> rfl

lemma redTile_box (d : D ∣ L) (x y : Tile L) :
    ZMod.castHom d (ZMod D) (box x y) = box (redTile d x) (redTile d y) := by
  simp only [box, map_sub, map_mul, redTile_apply]

/-- Level reduction. -/
def redLabel (d : D ∣ L) : Label L →* Label D :=
  GeneralLinearGroup.map (ZMod.castHom d (ZMod D))

lemma redLabel_row (d : D ∣ L) (x : Label L) (i) :
    (redLabel d x : Mat (ZMod D)) i = redTile d (x.val i) := rfl

lemma redLabel_det (d : D ∣ L) (x : Label L) :
    GeneralLinearGroup.det (redLabel d x) = ZMod.unitsMap d (GeneralLinearGroup.det x) :=
  GeneralLinearGroup.map_det (ZMod.castHom d (ZMod D)) x

lemma redTile_display (d : D ∣ L) (x : Label L) (v : Tile L) :
    redTile d (display x v) = display (redLabel d x) (redTile d v) :=
  funext <| (ZMod.castHom d (ZMod D)).map_vecMul x.val v

@[simp] lemma redLabel_self (x : Label D) : redLabel (dvd_refl D) x = x :=
  Units.ext <| Matrix.ext (fun i => congrFun (redTile_self (x.val i)))

lemma redLabel_redLabel (d : D ∣ L) (e : L ∣ M) (x : Label M) :
    redLabel d (redLabel e x) = redLabel (d.trans e) x :=
  Units.ext <| Matrix.ext (fun i => congrFun (redTile_redTile d e (x.val i)))

lemma redLabel_incl_red (d : D ∣ L) (x : Mob) :
    redLabel d (incl L (red L x)) = incl D (red D x) :=
  Units.ext <| Matrix.ext (fun i => congrFun (redTile_tile d (x.val i)))

lemma redLabel_tag (d : D ∣ L) (g : Mob) (x : Label L) :
    redLabel d (tag g x) = tag g (redLabel d x) := by
  rw [tag, map_mul, map_inv, redLabel_incl_red, tag]

lemma kite_det_incl (s : Step D) : GeneralLinearGroup.det (incl D s) = 1 :=
  Units.ext s.property

lemma label_lift (d : D ∣ L) (x : Label D) (u : (ZMod L)ˣ)
    (hu : ZMod.unitsMap d u = GeneralLinearGroup.det x) :
    ∃ y : Label L, redLabel d y = x ∧ GeneralLinearGroup.det y = u := by
  obtain ⟨z,hz⟩ := GeneralLinearGroup.det_surjective (n := Fin 2) u
  have hd : GeneralLinearGroup.det (x * (redLabel d z)⁻¹) = 1 := by
    rw [map_mul, map_inv, redLabel_det, hz, hu, mul_inv_cancel]
  let s : Step D := ⟨_, show _ from congrArg Units.val hd⟩
  have hs : incl D s = x * (redLabel d z)⁻¹ := Units.ext rfl
  obtain ⟨g,hg⟩ := red_surjective D s
  refine ⟨incl L (red L g) * z, ?_, ?_⟩
  · rw [map_mul, redLabel_incl_red, hg, hs, inv_mul_cancel_right]
  · rw [map_mul, kite_det_incl, one_mul, hz]

lemma redLabel_surjective [NeZero L] (d : D ∣ L) : Surjective (redLabel d) := by
  intro x
  obtain ⟨u,hu⟩ := ZMod.unitsMap_surjective d (GeneralLinearGroup.det x)
  obtain ⟨y,hy,_⟩ := label_lift d x u hu
  exact ⟨y,hy⟩

variable [NeZero L] [NeZero D]

lemma nsmul_mark (e : L = D * N) (v : Tile L) :
    N • mark L v = mark D (redTile (show D ∣ L from ⟨_,e⟩) v) := by
  obtain ⟨x,rfl⟩ := tile_onto L v
  rw [redTile_tile, mark_cast, mark_cast, ← map_nsmul]
  congr 1
  ext i
  rw [Pi.smul_apply, nsmul_eq_mul]
  have hL : (L:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne L
  have hD : (D:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne D
  field_simp
  rw [e, Nat.cast_mul]; ring

lemma nsmul_spot (e : L = D * N) (m : Label L) (v : Tile L) :
    N • spot m v =
    spot (redLabel (show D ∣ L from ⟨_,e⟩) m) (redTile (show D ∣ L from ⟨_,e⟩) v) := by
  change N • mark L (display m v) = mark D (display _ _)
  rw [nsmul_mark e, redTile_display]

lemma thick_ex (e : L = D * N) :
    ∃ f : Tile D →+ Tile L, ∀ v, mark L (f v) = mark D v := by
  have d : D ∣ L := ⟨_,e⟩
  choose x hx using redTile_surjective d
  have h v : mark L (N • x v) = mark D v := by
    rw [map_nsmul, nsmul_mark e, hx]
  refine ⟨⟨⟨fun v => N • x v, mark_injective _ ?_⟩, ?_⟩, h⟩
  · rw [h, map_zero, map_zero]
  · intro a b
    change N • x _ = _ + _
    exact mark_injective _ (by rw [map_add, h, h, h, map_add])

def thick (e : L = D * N) : Tile D →+ Tile L := (thick_ex e).choose

@[simp] lemma mark_thick (e : L = D * N) (v : Tile D) :
    mark L (thick e v) = mark D v := (thick_ex e).choose_spec v

lemma thick_injective (e : L = D * N) : Injective (thick e) := by
  intro a b h
  exact mark_injective _ (by simpa using congrArg (mark L) h)

lemma thick_redTile (e : L = D * N) (v : Tile L) :
    thick e (redTile (show D ∣ L from ⟨_,e⟩) v) = N • v :=
  mark_injective _ (by rw [mark_thick, map_nsmul, nsmul_mark e])

lemma thick_tile (e : L = D * N) (v : Row ℤ) : thick e (tile D v) = N • tile L v := by
  have d : D ∣ L := ⟨_,e⟩
  rw [← redTile_tile d, thick_redTile]

lemma redTile_thick (e : L = D * N) (d : D ∣ L) (v : Tile D) :
    redTile d (thick e v) = N • v := by
  obtain ⟨w,rfl⟩ := redTile_surjective d v
  rw [thick_redTile, map_nsmul]

lemma spot_thick (e : L = D * N) (m : Label L) (v : Tile D) :
    spot m (thick e v) = spot (redLabel (show D ∣ L from ⟨_,e⟩) m) v := by
  have d : D ∣ L := ⟨_,e⟩
  obtain ⟨w,rfl⟩ := redTile_surjective d v
  rw [thick_redTile, map_nsmul, nsmul_spot e]

omit [NeZero D] in
lemma tile_order (v : Tile D) : D • v = 0 := by
  ext i; simp [nsmul_eq_mul]

lemma exists_mark (x : Tor) : (∃ v, mark D v = x) ↔ D • x = 0 := by
  constructor
  · rintro ⟨v,rfl⟩
    rw [← map_nsmul, tile_order, map_zero]
  · obtain ⟨y,rfl⟩ := proj_surjective x
    rw [← map_nsmul, proj_eq_zero]
    rintro ⟨z,hz⟩
    refine ⟨tile D z, ?_⟩
    rw [mark_cast]
    congr 1; ext i
    have hd : (D:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne D
    rw [div_eq_iff hd, mul_comm]
    simpa only [rowCast_apply, Pi.smul_apply, nsmul_eq_mul] using congrFun hz.symm i

lemma exists_spot (m : Label D) (x : Tor) : (∃ v, spot m v = x) ↔ D • x = 0 := by
  rw [← exists_mark]
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨_,rfl⟩
  · rintro ⟨v,rfl⟩
    obtain ⟨w,rfl⟩ := (display m).surjective v
    exact ⟨w,rfl⟩

lemma exists_thick (e : L = D * N) (v : Tile L) :
    (∃ w, thick e w = v) ↔ D • v = 0 := by
  rw [← (mark_injective L).eq_iff, map_zero, map_nsmul, ← exists_mark]
  refine exists_congr (fun w => ?_)
  rw [← (mark_injective L).eq_iff, mark_thick]

lemma redTile_eq_zero (e : L = D * N) (v : Tile L) :
    redTile (show D ∣ L from ⟨_,e⟩) v = 0 ↔ N • v = 0 := by
  rw [← (thick_injective e).eq_iff, thick_redTile, map_zero]

end Esis

/-! ### Pairs of sections -/

namespace Spray
local instance kiteFact (p : Nat.Primes) : Fact (p.val.Prime) := ⟨p.prop⟩
open Esis Esis.Polar

structure Stair (p : Nat.Primes) where
  D : ℕ → ℕ
  succ (j : ℕ) : D (j+1) = D j * p.val
  large (j : ℕ) : 4 ≤ D j
  dvd : p.val ∣ D 0

variable {p : Nat.Primes}

namespace Stair
variable (s : Stair p)

lemma pos (j : ℕ) : 0 < s.D j := lt_of_lt_of_le (by decide) (s.large j)

instance (j : ℕ) : NeZero (s.D j) := ⟨(s.pos j).ne'⟩

lemma add (j n : ℕ) : s.D (j+n) = s.D j * p.val^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [← Nat.add_assoc, s.succ, ih, pow_succ, mul_assoc]

lemma gap {i j : ℕ} (h : i ≤ j) : s.D j = s.D i * p.val^(j-i) :=
  (congrArg s.D (Nat.add_sub_of_le h).symm).trans (s.add _ _)

lemma step {i j : ℕ} (h : i ≤ j) : s.D i ∣ s.D j := ⟨_, s.gap h⟩

lemma base (j : ℕ) : s.D 0 ∣ s.D j := s.step (Nat.zero_le _)

lemma prime (j : ℕ) : p.val ∣ s.D j := s.dvd.trans (s.base j)

lemma extra (j : ℕ) : p.val ^ (j+1) ∣ s.D j := by
  have h := s.add 0 j
  rw [zero_add] at h
  rw [pow_succ', h]
  exact mul_dvd_mul_right s.dvd _

lemma power (j : ℕ) : p.val ^ j ∣ s.D j := by
  rw [s.gap (Nat.zero_le j), Nat.sub_zero]
  exact dvd_mul_left _ _

/-- The second section. -/
def Q (j : ℕ) : Tile (s.D j) := ![0,1]

lemma Q_red {D j : ℕ} (d : D ∣ s.D j) : redTile d (s.Q j) = ![0,1] := by
  rw [Q, redTile_pair, map_zero, map_one]

lemma Q_down {i j : ℕ} (h : i ≤ j) : redTile (s.step h) (s.Q j) = s.Q i :=
  s.Q_red _

end Stair

structure Smoother (s : Stair p) where
  c : ℕ
  gt : 1 < c
  coprime6 : Nat.Coprime c 6
  coprime (j : ℕ) : Nat.Coprime c (s.D j)

/-- Smoothers, respectively for the two sections. -/
structure Tail (s : Stair p) where
  l : Smoother s
  r : Smoother s

variable {s : Stair p}

lemma Smoother.coprime_p (g : Smoother s) : Nat.Coprime g.c p.val :=
  (g.coprime 0).of_dvd_right s.dvd

lemma Stair.Q_ne_zero (s : Stair p) (j : ℕ) : s.Q j ≠ 0 := by
  intro hz
  apply one_ne_zero (α := ZMod p.val)
  have hv := s.Q_red (s.prime j)
  rw [hz, map_zero] at hv
  exact congrFun hv.symm 1

/-- One entry of the packet: adds the first section. -/
structure Kite (_g : Tail s) where
  P : (j : ℕ) → Tile (s.D j)
  P_down {i j : ℕ} (h : i ≤ j) : redTile (s.step h) (P j) = P i
  P_extra (j : ℕ) : redTile (s.extra j) (P j) = ![1,0]

variable {g : Tail s} (k : Kite g) (j : ℕ)

namespace Kite

lemma P_red {D : ℕ} (d : D ∣ p.val^(j+1)) :
    redTile (d.trans (s.extra j)) (k.P j) = ![1,0] := by
  rw [← redTile_redTile d (s.extra j), k.P_extra, redTile_pair, map_one, map_zero]

lemma P_prime : redTile (s.prime j) (k.P j) = ![1,0] :=
  k.P_red j (dvd_pow_self _ (Nat.succ_ne_zero _))

lemma P_ne_zero : k.P j ≠ 0 := by
  intro hz
  apply one_ne_zero (α := ZMod p.val)
  have hv := k.P_prime j
  rw [hz, map_zero] at hv
  exact congrFun hv.symm 0

lemma box_display {D : ℕ} (d : D ∣ p.val^(j+1)) (m : Label (s.D j)) :
    ZMod.castHom (d.trans (s.extra j)) (ZMod D)
      (box (display m (k.P j)) (display m (s.Q j))) =
    ZMod.castHom (d.trans (s.extra j)) (ZMod D) m.val.det := by
  rw [display_def, display_def, box_vecMul, map_mul, redTile_box, k.P_red j d, s.Q_red]
  simp [box]

end Kite

theorem Stair.big (s : Stair p) (j : ℕ) {d : ℕ} (e : d ∣ s.D 0) :
    p.val ^ j * d ∣ s.D j := by
  rw [s.gap (Nat.zero_le _), Nat.sub_zero, mul_comm (s.D 0)]
  exact mul_dvd_mul_left _ e

/-- Crossing sign. -/
def hushSign (t : ℕ) : ℚ := (-1)^(t*(t+1)/2+t)

lemma hushSign_sq {F : Type*} [Field F] [CharZero F] (t : ℕ) :
    (hushSign t : F) * hushSign t = 1 := by
  unfold hushSign
  rw [← Rat.cast_mul, ← mul_pow]
  simp

end Spray
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6
