module
public import OAI.NumberTheory.BSD.RADCOM.EC.Local.Galois
public import OAI.NumberTheory.BSD.RADCOM.ST.Frob
public import OAI.NumberTheory.BSD.RADCOM.EC.Local.Green
import OAI.NumberTheory.BSD.RADCOM.EC.Local.Contact
import OAI.NumberTheory.RankCircuits.EC.Hasse
import OAI.NumberTheory.RankCircuits.Place.Inertia

/-!
# Frobenius on grids

The n-torsion fields are unramified at good primes not dividing n;
there is an exact Frobenius recurrence on these points.
Via RankCircuits reduction theory.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open OAI.NumberTheory.RankCircuits

variable {p : Nat.Primes}

/-- Inertia criterion phrased using a place of KB. -/
public theorem NF.unram_iff (F : NF) [IsGalois ℚ F] (v : Abs (some p)) :
    Unram F p ↔ ∀ g : Gal(KB/ℚ),
      (∀ x ∈ F, v.abs x ≤ 1 → v.abs (g x - x) < 1) → g ∈ F.fix := by
  obtain ⟨w,rfl⟩ := Emb.av_surjective v
  let w' : FinEmb F p := w.comp (algebraMap F KB)
  have : Normal ℚ F.field := inferInstanceAs (Normal ℚ F)
  have h (g : Gal(KB/ℚ)) : IsInertia w' (AlgEquiv.restrictNormalHom F g) ↔
      ∀ x ∈ F, w.av.abs x ≤ 1 → w.av.abs (g x - x) < 1 := by
    have hs (x : F) :
        ‖w' (AlgEquiv.restrictNormalHom F g x) - w' x‖ = w.av.abs (g x - x) := by
      rw [Emb.abs_av, map_sub]
      change ‖w (algebraMap F KB _) - w x‖ = _
      exact congrArg (fun z : KB => ‖w z - w x‖) (g.restrictNormal_commutes F x)
    unfold IsInertia
    simp only [hs]
    exact ⟨fun H x hx => H ⟨x,hx⟩, fun H x => H x x.property⟩
  rw [unram_iff_inertia w']
  constructor
  · exact fun hu g hg => (F.restrict_eq_one g).mp (hu _ ((h g).mpr hg))
  · intro H σ hσ
    obtain ⟨g,rfl⟩ := AlgEquiv.restrictNormalHom_surjective KB σ
    exact (F.restrict_eq_one g).mpr (H _ ((h g).mp hσ))

namespace Curve
variable (E : Curve)

public section

theorem hasse (hp : E.Good p) : E.tr p ^ 2 ≤ 4 * p.val :=
  ((E.geo_good p).mpr hp).hasse

theorem Good.not_dvd_two_pow {E : Curve} (hp : E.Good p) (k : ℕ) : ¬ p.val ∣ 2^k :=
  fun h => Nat.not_dvd_of_pos_of_lt (by decide) (lt_of_lt_of_le (by decide) hp.1)
    (p.prop.dvd_of_dvd_pow h)

theorem contact_grid (v : Abs (some p)) {n : ℕ} (hn : ¬p.val ∣ n)
    {P : E.Point KB} (hP : P ∈ E.grid n) :
    E.contact v P = 0 := by
  by_contra hne
  have e := E.contact_nsmul v (lt_of_le_of_ne (E.contact_nonneg v P) (Ne.symm hne)) hn
  rw [E.mem_grid.mp hP, contact_zero] at e
  exact hne e.symm


theorem contact_eq_zero_iff {r : RP} (v : Abs r) (P : E.Point KB) :
    E.contact v P = 0 ↔ v.abs P.x ≤ 1 := by
  constructor
  · contrapose!
    intro h
    exact (div_pos (Real.log_pos (h.trans_le (le_max_right _ _))) (by norm_num)).ne'
  · intro h
    simp [contact, max_eq_left h]

theorem contact_dyadic (hp : E.Good p) (v : Abs (some p))
    {P : E.Point KB} (hP : P ∈ E.dyadic) :
    E.contact v P = 0 := by
  obtain ⟨k,hP⟩ := hP
  exact E.contact_grid v (hp.not_dvd_two_pow k) hP

end

section Reduction

open OAI.NumberTheory.RankCircuits.EC
variable (hp : E.Good p) (v : Abs (some p))
local notation "hp'" => Iff.mpr (E.geo_good p) hp
local notation "w" => v.exists_finite.choose
local notation "i" => algebraMap KB ℂ

include hp

private def red : E.Point KB →+ E.geo.Fiber p :=
  ((hp').reduce w).comp (E.uniform.toAddMonoidHom.comp E.uc)

local notation "r" => red E hp v

variable {n : ℕ} (hn : ¬p.val ∣ n) {P Q : E.Point KB}

include hn

private theorem red_point (hP : P ∈ E.grid n) (h : P ≠ 0) :
    r P ≠ 0 ∧
    Red w (i P.x) ((hp').fiber.x (r P)) ∧
    Red w (i P.y) ((hp').fiber.y (r P)) := by
  have h₁ : E.geo.rho (.fin w) (E.uniform (E.uc P)) = 1 := by
    rw [E.geo.rho_eq_one, x_uniform, x_uc, v.exists_finite.choose_spec]
    exact ⟨by simpa, (E.contact_eq_zero_iff v P).mp (E.contact_grid v hn hP)⟩
  refine ⟨((hp').reduce_ne _ _).mpr h₁, ?_, ?_⟩
  · rw [← E.x_uc, ← E.x_uniform]
    exact (hp').red_x w h₁
  · rw [← E.y_uc, ← E.y_uniform]
    exact (hp').red_y w h₁

private theorem red_zero (hP : P ∈ E.grid n) (h : r P = 0) : P = 0 :=
  by_contra fun hp0 => (E.red_point hp v hn hP hp0).1 h

private theorem red_inj (hP : P ∈ E.grid n) (hQ : Q ∈ E.grid n)
    (h : r P = r Q) : P = Q :=
  sub_eq_zero.mp (E.red_zero hp v hn ((E.grid n).sub_mem hP hQ) (by rw [map_sub, h, sub_self]))

omit hp hn in
private theorem same {a b : KB} {A B : RF p} (ha : Red w (i a) A) (hb : Red w (i b) B)
    (h : v.abs b ≤ 1 → v.abs (a - b) < 1) : A = B := by
  have bound := hb.bound
  rw [v.exists_finite.choose_spec] at bound
  rw [ha.eq_iff hb, ← map_sub, v.exists_finite.choose_spec]
  exact h bound

private theorem inertia_grid [NeZero n] (hP : P ∈ E.grid n)
    (g : Gal(KB/ℚ))
    (hg : ∀ x ∈ E.gridField n, v.abs x ≤ 1 → v.abs (g x - x) < 1) :
    E.gal g P = P := by
  rcases eq_or_ne P 0 with rfl|hne
  · exact map_zero _
  have hQ := (E.gal_grid g P).mpr hP
  refine E.red_inj hp v hn hQ hP ?_
  obtain ⟨qn,qx,qy⟩ := E.red_point hp v hn hQ (by simpa)
  obtain ⟨pn,px,py⟩ := E.red_point hp v hn hP hne
  rw [x_gal] at qx
  rw [y_gal] at qy
  obtain ⟨hx,hy⟩ := E.mem_rational.mp (E.grid_le_rational n hP)
  exact (hp').fiber.inj qn pn (same v qx px (hg _ hx)) (same v qy py (hg _ hy))

omit hp hn in
private theorem pow_red {a : KB} {g : Gal(KB/ℚ)} (hg : v.IsFrob g)
    {A B : RF p} (ha : Red w (i a) A) (hb : Red w (i (g a)) B) :
    B = A ^ p.val := by
  have bound := ha.bound
  rw [v.exists_finite.choose_spec] at bound
  exact same v hb (b := a ^ p.val) (by rw [map_pow]; exact ha.pow _) (fun _ => hg _ bound)

private theorem red_frob {g : Gal(KB/ℚ)} (hg : v.IsFrob g) (hP : P ∈ E.grid n) :
    r (E.gal g P) = (hp').frob (r P) := by
  rcases eq_or_ne P 0 with rfl|hne
  · simp
  obtain ⟨qn,qx,qy⟩ := E.red_point hp v hn ((E.gal_grid g P).mpr hP) (by simpa)
  obtain ⟨pn,px,py⟩ := E.red_point hp v hn hP hne
  rw [x_gal] at qx
  rw [y_gal] at qy
  refine (hp').fiber.inj qn (((hp').frob_zero _).not.mpr pn) ?_ ?_
  · rw [(hp').frob_x]
    exact pow_red v hg px qx
  · rw [(hp').frob_y]
    exact pow_red v hg py qy

public theorem frob_grid {g : Gal(KB/ℚ)} (hg : v.IsFrob g)
    (hP : P ∈ E.grid n) :
    E.gal g (E.gal g P) - E.tr p • E.gal g P + p.val • P = 0 := by
  have hQ := (E.gal_grid g P).mpr hP
  apply E.red_zero hp v hn
  · exact (E.grid n).add_mem ((E.grid n).sub_mem ((E.gal_grid g _).mpr hQ)
      ((E.grid n).zsmul_mem hQ _)) ((E.grid n).nsmul_mem hP _)
  rw [map_add, map_sub, map_zsmul, map_nsmul]
  rw [E.red_frob hp v hn hg hQ, E.red_frob hp v hn hg hP]
  exact (hp').frob_char _

public theorem gridField_unram [NeZero n] :
    Unram (E.gridField n) p := by
  obtain ⟨v⟩ := (inferInstance : Nonempty (Abs (some p)))
  rw [NF.unram_iff _ v]
  intro g hg
  rw [mem_fix_gridField]
  exact fun P hP => E.inertia_grid hp v hn hP g hg

end Reduction

public theorem dyadicField_unram (hp : E.Good p) (k : ℕ) :
    Unram (E.dyadicField k) p :=
  E.gridField_unram hp (hp.not_dvd_two_pow k)

public theorem frob_dyadic (hp : E.Good p) {v : Abs (some p)}
    {g : Gal(KB/ℚ)} (hg : v.IsFrob g) {P : E.Point KB} (hP : P ∈ E.dyadic) :
    E.gal g (E.gal g P) - E.tr p • E.gal g P + p.val • P = 0 := by
  obtain ⟨k,hP⟩ := hP
  exact E.frob_grid hp v (hp.not_dvd_two_pow k) hg hP

end Curve
end OAI.NumberTheory.BSD.RADCOM
