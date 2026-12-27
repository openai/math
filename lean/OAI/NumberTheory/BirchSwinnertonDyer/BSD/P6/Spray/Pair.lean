module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Kite

/-!
# Lifts of markings

Over a lower level marking, every pair of independent label lifts
(i.e. chosen independently) occurs at exactly one upper level marking.
This is key to norm and projection formulas.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Matrix Function

namespace BSD.P6.Spray

open Esis Polar Edge

namespace Stair

variable {p : Nat.Primes} (s : Stair p) {i j : ℕ}

lemma unit_of_step (h : i ≤ j) (x : ZMod (s.D j))
    (hx : IsUnit (ZMod.castHom (s.step h) (ZMod (s.D i)) x)) :
    IsUnit x := by
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, ↑n = x := ⟨_, x.natCast_zmod_val⟩
  rw [map_natCast, ZMod.isUnit_iff_coprime] at hx
  rw [ZMod.isUnit_iff_coprime, s.gap h]
  exact hx.mul_right ((hx.of_dvd_right (s.prime i)).pow_right _)

lemma extend_label (h : i ≤ j) (M : Label (s.D i))
    (C : Mat (ZMod (s.D j))) (hC : ∀ a, redTile (s.step h) (C a) = M.val a) :
    ∃ m : Label (s.D j), m.val = C ∧ redLabel (s.step h) m = M := by
  have hu : IsUnit C := by
    rw [Matrix.isUnit_iff_isUnit_det]
    apply s.unit_of_step h
    rw [RingHom.map_det]
    convert (GeneralLinearGroup.det M).isUnit using 1
    exact congrArg Matrix.det (Matrix.ext fun a => congrFun (hC a))
  exact ⟨hu.unit,rfl,Units.ext (Matrix.ext fun a => congrFun (hC a))⟩

end Stair

namespace Kite

private lemma cast_mul_eq {L N D : ℕ} [NeZero L] [NeZero D] (e : L = D * N)
    (d : D ∣ L) (n : N ∣ L) (v : Tile L) (hv : redTile d v = 0)
    (x y : ZMod L)
    (h : ZMod.castHom n (ZMod N) x = ZMod.castHom n (ZMod N) y) (i : Fin 2) :
    x * v i = y * v i := by
  rw [← sub_eq_zero, ← sub_mul]
  obtain ⟨k,hk⟩ := ZMod.intCast_surjective (x-y)
  obtain ⟨m,rfl⟩ : (N:ℤ) ∣ k := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← map_intCast (ZMod.castHom n (ZMod N)),
      hk, map_sub, h, sub_self]
  rw [redTile_eq_zero e] at hv
  rw [← hk, Int.cast_mul, mul_comm _ (m : ZMod L), Int.cast_natCast, mul_assoc,
    ← nsmul_eq_mul, ← Pi.smul_apply, hv]
  simp

variable {p : Nat.Primes} {s : Stair p} {g : Tail s} (k : Kite g) {i j : ℕ}

lemma P_ker (h : i ≤ j) (C : Mat (ZMod (s.D j)))
    (hC : ∀ a, redTile (s.step h) (C a) = 0) :
    k.P j ᵥ* C = C 0 := by
  have d : p.val^(j-i) ∣ p.val^(j+1) := pow_dvd_pow _ (by omega)
  have n := d.trans (s.extra j)
  have hr : redTile n (k.P j) = redTile n ![1,0] := by
    rw [k.P_red j d, redTile_pair,map_zero,map_one]
  ext i'
  change ∑ a, k.P j a * C a i' = _
  calc
    _ = ∑ a, ![1,0] a * C a i' := Finset.sum_congr rfl fun a _ =>
      cast_mul_eq (s.gap h) _ n _ (hC a) _ _ (congrFun hr a) _
    _ = _ := by simp [Fin.sum_univ_two]

lemma Q_act (C : Mat (ZMod (s.D j))) : s.Q j ᵥ* C = C 1 := by
  ext i
  simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Stair.Q]

lemma P_shift (h : i ≤ j) (m n : Label (s.D j))
    (he : redLabel (s.step h) m = redLabel (s.step h) n) :
    display m (k.P j) - display n (k.P j) = m.val 0 - n.val 0 := by
  rw [display_def, display_def, ← vecMul_sub, k.P_ker h]
  · rfl
  · intro a
    change redTile _ (m.val a - n.val a) = 0
    rw [map_sub, ← redLabel_row, ← redLabel_row, he, sub_self]

lemma lift_unique (h : i ≤ j) {m n : Label (s.D j)}
    (he : redLabel (s.step h) m = redLabel (s.step h) n)
    (hx : display m (k.P j) = display n (k.P j))
    (hy : display m (s.Q j) = display n (s.Q j)) : m = n := by
  apply Units.ext
  ext a b
  fin_cases a
  · exact congrFun (sub_eq_zero.mp ((k.P_shift h _ _ he).symm.trans (sub_eq_zero.mpr hx))) b
  · rw [display_def,display_def,Q_act,Q_act] at hy
    exact congrFun hy b

lemma lift_both (h : i ≤ j) (M : Label (s.D i)) (x y : Tile (s.D j))
    (hx : redTile (s.step h) x = display M (k.P i))
    (hy : redTile (s.step h) y = display M (s.Q i)) :
    ∃ m, redLabel (s.step h) m = M ∧ display m (k.P j) = x ∧ display m (s.Q j) = y := by
  obtain ⟨n,rfl⟩ := redLabel_surjective (s.step h) M
  let C : Mat (ZMod (s.D j)) := of ![x - display n (k.P j) + n.val 0, y]
  have hC (a) : redTile (s.step h) (C a) = (redLabel (s.step h) n).val a := by
    fin_cases a
    · change redTile _ (x - _ + n.val 0) = _
      rw [map_add,map_sub,redTile_display,k.P_down h, hx,sub_self,zero_add]
      rfl
    · exact hy.trans (Q_act _)
  obtain ⟨m,hm,hm'⟩ := s.extend_label h _ C hC
  refine ⟨m,hm', ?_, ?_⟩
  · apply sub_left_inj (a := display n (k.P j)) |>.mp
    rw [k.P_shift h m n hm',hm]
    exact add_sub_cancel_right _ _
  · rw [display_def,Q_act,hm]
    rfl

lemma spot_unique (h : i ≤ j) {m n : Label (s.D j)}
    (he : redLabel (s.step h) m = redLabel (s.step h) n)
    (hx : spot m (k.P j) = spot n (k.P j))
    (hy : spot m (s.Q j) = spot n (s.Q j)) : m = n :=
  k.lift_unique h he (mark_injective _ hx) (mark_injective _ hy)

end Kite

variable {p : Nat.Primes} {s : Stair p} {g : Tail s} {i j : ℕ}

/-- Every analytic lift of the torsion point is a high level marking, and
automatically has the expected reduction. -/
lemma stair_lift (h : i ≤ j) (w : Tile (s.D i)) (v : Tor)
    (hv : p.val^(j-i) • v = mark _ w) :
    ∃ x, mark (s.D j) x = v ∧ redTile (s.step h) x = w := by
  have e : s.D j • v = 0 := by
    rw [s.gap h,mul_smul,hv,← map_nsmul,tile_order,map_zero]
  obtain ⟨x,rfl⟩ := (exists_mark v).mpr e
  rw [nsmul_mark (s.gap h)] at hv
  exact ⟨x,rfl,mark_injective _ hv⟩

lemma Kite.spot_both (k : Kite g) (h : i ≤ j) (M : Label (s.D i)) (u v : Tor)
    (hu : p.val^(j-i) • u = spot M (k.P i))
    (hv : p.val^(j-i) • v = spot M (s.Q i)) :
    ∃ m, redLabel (s.step h) m = M ∧ spot m (k.P j) = u ∧ spot m (s.Q j) = v := by
  obtain ⟨x,rfl,hx⟩ := stair_lift h _ _ hu
  obtain ⟨y,rfl,hy⟩ := stair_lift h _ _ hv
  obtain ⟨m,rfl,rfl,rfl⟩ := k.lift_both h M x y hx hy
  exact ⟨m,rfl,rfl,rfl⟩

/-- A single compatible torsion tower with unconstrained lifts, along
the kite's tail. -/
structure Shard (d₀ : Smoother s) where
  P : (j : ℕ) → Tile (s.D j)
  P_down {i j : ℕ} (h : i ≤ j) : redTile (s.step h) (P j) = P i
  off (j : ℕ) : P j ≠ 0
  lift {i j : ℕ} (h : i ≤ j) (M : Label (s.D i)) (w : Tile (s.D j))
    (hw : redTile (s.step h) w = display M (P i)) :
    ∃ m, redLabel (s.step h) m = M ∧ display m (P j) = w

namespace Kite

def left (k : Kite g) : Shard g.l where
  P := k.P
  P_down := k.P_down
  off := k.P_ne_zero
  lift h M x hx := by
    obtain ⟨y,hy⟩ := redTile_surjective (s.step h) (display M (s.Q _))
    obtain ⟨m,hm,hx,_⟩ := k.lift_both h M x y hx hy
    exact ⟨m,hm,hx⟩

def right (k : Kite g) : Shard g.r where
  P := s.Q
  P_down := s.Q_down
  off := s.Q_ne_zero
  lift h M y hy := by
    obtain ⟨x,hx⟩ := redTile_surjective (s.step h) (display M (k.P _))
    obtain ⟨m,hm,_,hy⟩ := k.lift_both h M x y hx hy
    exact ⟨m,hm,hy⟩

@[simp] lemma left_P (k : Kite g) : k.left.P = k.P := rfl
@[simp] lemma right_P (k : Kite g) : k.right.P = s.Q := rfl

end Kite

namespace Shard

variable {d₀ : Smoother s} (r : Shard d₀)

lemma c_ne_zero (j : ℕ) : d₀.c • r.P j ≠ 0 := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod (s.D j))]
  exact ((ZMod.isUnit_iff_coprime _ _).mpr (d₀.coprime j)).smul_eq_zero.not.mpr (r.off j)

lemma lift_spot (h : i ≤ j) (M : Label (s.D i)) (v : Tor)
    (hv : p.val^(j-i) • v = spot M (r.P i)) :
    ∃ m, redLabel (s.step h) m = M ∧ spot m (r.P j) = v := by
  obtain ⟨x,rfl,hx⟩ := stair_lift h _ _ hv
  obtain ⟨m,rfl,rfl⟩ := r.lift h M x hx
  exact ⟨m,rfl,rfl⟩

lemma spot_high (h : i ≤ j) (m : Label (s.D j)) :
    p.val^(j-i) • spot m (r.P j) = spot (redLabel (s.step h) m) (r.P i) := by
  rw [nsmul_spot (s.gap h), r.P_down h]

lemma mark_high (j : ℕ) (M : Label (s.D 0)) (x : Tile (s.D j))
    (hx : redTile (s.base j) x = display M (r.P 0)) :
    p.val^j • mark _ x = spot M (r.P 0) := by
  obtain ⟨m,rfl,rfl⟩ := r.lift (Nat.zero_le j) M x hx
  exact r.spot_high (Nat.zero_le j) m

end Shard

end BSD.P6.Spray

end OAI.NumberTheory.BirchSwinnertonDyer
