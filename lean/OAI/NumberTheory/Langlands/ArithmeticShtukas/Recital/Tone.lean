module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital.Precision
public import OAI.NumberTheory.Langlands.Fr.ObservationAPI

import OAI.NumberTheory.Langlands.Merge
import OAI.NumberTheory.Langlands.Cyc.CycloBasic
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import OAI.NumberTheory.Langlands.Fr.FramedBasic

/-! The pickup for the two-coordinate packets. Each pair letter has a
spectator bit, toggling one coordinate after a relabeling. This
gives exact activation (and later an admissible reading). -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital
open Cyc Digit Fr LatticeModifications.Period EN Lab ArithmeticIntersections.Meters

variable {p : Nat.Primes} {G : Geo finiteKit} {m : ℕ}

abbrev pair (p : Nat.Primes) (m : ℕ) : ALab finiteKit := .ofFinite (Duo p m)
abbrev bit : Lab finiteKit := .ofFinite Bool
abbrev leaf (p : Nat.Primes) (m : ℕ) := (pair p m).lab.prod bit

def lx (a : leaf p m) := ZMod.val a.1.1
def ly (a : leaf p m) := ZMod.val (a.1.2 - (Bool.toNat a.2 : ZMod ((p:ℕ)^m))) + Bool.toNat a.2

abbrev pick (M : PhysicalModel p G) (m : ℕ) : Pickup p G (leaf p m) Ix where
  meter := M
  g := 1
  z a := key p (lx a) (ly a)

theorem view_pair (M : PhysicalModel p G) (a : leaf p m) :
    rel p m ((pick M m).view (mesh p m) a) = a.1 := by
  change rel p m (digit _ _ (key p (lx a) (ly a))) = _
  rw [rel_key]; simp [lx, ly]

theorem pick_even (M : PhysicalModel p G) (m : ℕ) : (pick M m).Even (mesh p m) := by
  intro d
  let e : Equiv.Perm (leaf p m) :=
    Equiv.prodCongr (Equiv.addRight (rel p m d)) (Equiv.refl _)
  refine ⟨e, fun a => (rel p m).injective ?_⟩
  rw [map_add, view_pair, view_pair]; rfl

structure Tone (p : Nat.Primes) (m : ℕ) where
  β : Band p
  n : ℕ
  I : Finset ℕ
  card : I.card ≤ m

namespace Tone

variable (r : Tone p m) (M : PhysicalModel p G)

abbrev frame := r.β.packet r.n r.I

def speed := (r.β.b - r.β.a) * (r.I.card : ℝ)

def dir (z : K p) := (pick M m).dir (r.frame z)
def Z (z : K p) (t : ℝ) := (pick M m).Z (r.frame z) t

variable {M} {z : K p} {w : ℝ}

theorem rate_eq [DegreeAPI p] (hz : Good z) :
    rate 1 (r.frame z) = r.speed := r.β.rate_packet _ _ hz.disk

theorem speed_pos (h : r.I.Nonempty) : 0 < r.speed :=
  mul_pos (sub_pos.mpr r.β.lt) (by exact_mod_cast Finset.card_pos.mpr h)

variable [Observation] (k : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Player M w)
include k

theorem laws (m : ℕ) : (pick M m).Laws w := Observation.laws _ k

theorem low (hz : Good z) : (pick M m).Receives (r.β.low r.I z) := by
  obtain ⟨t,ht,h⟩ := clear_small hz r.card
  have hb := h.low r.β hz.disk
  exact ⟨r.β.low_in _ hz.disk, t, ht, _, hb, (laws k m).uniform ht.le hb (pick_even M m)⟩

theorem receives (hz : Good z) : (pick M m).Receives (r.frame z) :=
  (laws k m).sub (r.low k hz) (r.β.packet_in _ _ hz.disk)
    zero_lt_one (r.β.low_sub _ _ hz.disk)

theorem ray (hz : Good z) {t : ℝ} (ht : 0 ≤ t) :
    (r.dir M z).ray 0 t = r.Z M z t :=
  (laws k m).ray (r.receives k hz) ht

variable [DegreeAPI p]

theorem norm_dir (hz : Good z) : dist (r.dir M z) 0 ^ 2 = w * r.speed := by
  rw [dir, (laws k m).speed (r.receives k hz), ← r.rate_eq hz]

theorem lon_Z (hz : Good z) {t : ℝ} (ht : 0 ≤ t) :
    lon (r.Z M z t) = t * w * r.speed := by
  rw [Z, (laws k m).lon (r.receives k hz) ht, ← r.rate_eq hz]

theorem dir_insert (β : Band p) (n : ℕ) (hz : Good z) (i : ℕ) (I : Finset ℕ)
    (hi : ∀ j ∈ I, i < j) (hc : (insert i I).card ≤ m)
    (ha : ({i} : Finset ℕ).card ≤ m) (hb : I.card ≤ m) :
    dir ⟨β,n,insert i I,hc⟩ M z =
      coneAdd (dir (m:=m) ⟨β,n,{i},ha⟩ M z) (dir ⟨β,n,I,hb⟩ M z) := by
  let a : Tone p m := ⟨β,n,{i},ha⟩
  let b : Tone p m := ⟨β,n,I,hb⟩
  let c : Tone p m := ⟨β,n,insert i I,hc⟩
  have x := a.receives k hz
  have y := b.receives k hz
  exact ((laws k m).splice x y (c.receives k hz) (β.splice n hz hi
    (fun _ ht _ _ h => (laws k m).twin_mono x.toInside y.toInside ht h))).2

/-- To capture all packet directions in a cone, capture singletons. -/
theorem dir_induct (P : Tone p m → Prop)
    (single : ∀ r, (∃ i, r.I = {i}) → P r)
    (merge : ∀ a b c, P a → P b → (∀ z, Good z →
      c.dir M z = coneAdd (a.dir M z) (b.dir M z)) → P c)
    (r : Tone p m) (hr : r.I.Nonempty) :
    P r := by
  obtain ⟨β,n,I,hc⟩ := r
  change I.Nonempty at hr
  induction I using Finset.induction_on_min with
  | empty => simp at hr
  | insert i I hi ih =>
    rcases I.eq_empty_or_nonempty with h|h
    · subst I; exact single _ ⟨i,rfl⟩
    have ha : ({i} : Finset ℕ).card ≤ m :=
      le_trans (Finset.card_le_card (by simp)) hc
    have hb : I.card ≤ m :=
      le_trans (Finset.card_le_card (Finset.subset_insert ..)) hc
    exact merge ⟨β,n,{i},ha⟩ ⟨β,n,I,hb⟩ _ (single _ ⟨i,rfl⟩) (ih hb h)
      (fun _ hz => dir_insert k β n hz i I hi hc ha hb)

theorem dir_ne {z' : K p} (hz : Good z) (hz' : Good z') (hr : r.I.Nonempty)
    (hdiv : modulus r.I z' ∣ modulus r.I z)
    {D : ℝ} (hideal : Cyc.ideal p D ≤ principal (modulus r.I z) ⊔
      principal (coeff r.n z - coeff r.n z')) :
    r.dir M z ≠ r.dir M z' := by
  have ok := ok_modulus r.I hz.disk
  have ok' := ok_modulus r.I hz'.disk
  have x := r.receives k hz
  have y := r.receives k hz'
  have hc : (pick M m).Common (r.frame z) (r.frame z') :=
    ⟨_, r.low k hz, fun _ => r.β.low_sub _ _ hz.disk,
      fun _ => r.β.sub_paint fun _ _ => diag_row ok ok' (J_le.mp (J_dvd hdiv))⟩
  have hpair : pairing (r.dir M z) (r.dir M z') = 0 :=
    (laws k m).pairing_orth x y hc
      (r.β.orth (fun _ => tri_top ok_one ok) (fun _ => tri_top ok_one ok')
        (saturates_row ok ok' (hideal.trans (sup_le_sup le_sup_left le_rfl)))
        (fun _ ht _ _ h => (laws k m).twin_mono x.toInside y.toInside ht h))
  intro he
  rw [← he, pairing_self, r.norm_dir k hz] at hpair
  exact (mul_pos k.model.pos (r.speed_pos hr)).ne' hpair

omit [DegreeAPI p] [Observation] k in
private theorem z_eq {L : Lab finiteKit} {P : Pickup p G L Ix} (law : P.Laws w)
    {f g : ℝ → Fr p Ix} (hf : P.Receives f) (hg : P.Receives g)
    {t : ℝ} (ht : 0 ≤ t) (h : SubTo t f g) (he : rate P.g f = rate P.g g) :
    P.Z f t = P.Z g t := by
  have eq (x) (hx : P.Receives x) (ex : rate P.g x = rate P.g g) :
      pairing (P.Z x t) (P.Z x t) = w * P.overlap f g t t := by
    rw [law.overlap_eq hx hx hx.common_self ht le_rfl]
    unfold Pickup.overlap
    rw [sub_self, zero_mul, zero_mul]
    congr 3
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le ht]
    intro s hs
    rw [law.twin_sub hx.toInside hx.toInside hs.1 (.refl _),
      law.twin_sub hf.toInside hg.toInside hs.1 (h.mono hs.2), ex]
  rw [← dist_eq_zero, ← sq_eq_zero_iff]
  apply le_antisymm _ (sq_nonneg _)
  rw [dist_sq_eq, ← pairing_self, ← pairing_self, eq f hf he, eq g hg rfl]
  linarith [law.overlap_le hf hg ht le_rfl]

theorem Z_eq {z' : K p} (hz : Good z) (hz' : Good z') {t : ℝ} (ht : 0 ≤ t)
    (h : SubTo t (r.frame z) (r.frame z')) :
    r.Z M z t = r.Z M z' t :=
  z_eq (laws k m) (r.receives k hz) (r.receives k hz') ht h
    ((r.rate_eq hz).trans (r.rate_eq hz').symm)

end Tone
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital
