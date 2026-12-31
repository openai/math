module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Banner.Flag
public import OAI.NumberTheory.Langlands.BlochKato.TP.Banner.Flagstaff.Production
public import OAI.NumberTheory.Langlands.BlochKato.TP.Banner.Flagstaff.Pay

/-!
# A flag with estimates

This completes the “pole operators” part of the argument. We prove estimates in the finite
boxes with `pay` and lift directly to the pro-lattice (`bound`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Banner.Flagstaff

open Studio

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

open Y Gait

variable {D : Cadre K} {dye : D.Pigment} {d : Type} [Fintype d]
variable {R : Rates K} {B : Braid D dye} {χ : Chime K d} {S : Finset (Place ℚ)}

namespace Test

variable {P : Production R B χ S} (t : Test P)

private def Bound (N : ℕ) (H : ℝ) (a : ℕ)
    (f : (D.piano 0).Full →ₗ[D.E.R] (D.tower t.c.page).Full) : Prop :=
  (B.alto 0).Bound (B.bass _) f (a * (2 ^ t.c.k * H) ^ N) ((2 * 2 ^ t.c.k) ^ N / H)

variable {N : ℕ} {H : ℝ} {a l : ℕ}

private lemma bound {f} (hH : 2 ≤ H) (ha : 0 < a)
    (h : ∀ m [NeZero m] {r} (_ : 1 ≤ r) {x}, ((D.piano 0).proj m x) ∈ B.sm 0 m r →
      D.E.Force ((2 * 2 ^ t.c.k) ^ N / H) (fun g =>
        g • (D.tower t.c.page).proj m (f x) ∈ dye.banks t.c.page m (a * (2 ^ t.c.k * H) ^ N * r))) :
    t.Bound N H a f := by
  intro r hr
  have sz : 1 ≤ a * (2 ^ t.c.k * H) ^ N :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast ha)
      (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by linarith)))
  refine Point.Force.h_le fun x hx =>
    ((B.bass_ok _).force (one_le_mul_of_one_le_of_one_le sz hr) (x := f x)
      (fun m _ => h m hr ((B.alto_ok _).proj m hr hx))).imp fun g hg => ?_
  change f (g • x) ∈ (B.bass _).ball _
  rwa [D.E.equivar_linearMap _ g x]

variable {C : ℝ} (san : dye.Sane C) (tar : Tariff C P.song.k.unary S.card N)
include san tar

private lemma price (hH : 2 ≤ H) (ha : 0 < a) : t.Bound N H a (t.operator a) := by
  apply t.bound hH ha
  intro m _ r hr x hx
  let z := (D.piano 0).proj m x
  refine t.c.pay san (P.eqp.rect _).mono tar hH hr (by exact_mod_cast ha)
    (fun v h => t.localAnswer a m v h z)
    (t.produced ha m x) ?_
  exact fun v _ h => (P.song.smooth P.hz m).radius_no_log
    ⟨t.fresh, t.c.width⟩ t.pitch ha v h hr hx hH

private lemma diff (hH : 2 ≤ H) (ha : 0 < a) (hl : 0 < l) :
    t.Bound N H l (t.operator (l * a) - l • t.operator a) := by
  apply t.bound hH hl
  intro m _ r hr x hx
  let z := (D.piano 0).proj m x
  rw [LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_nsmul]
  refine t.c.pay san (P.eqp.rect _).mono tar hH hr (by exact_mod_cast hl)
    (fun v h => t.localAnswer (l * a) m v h z - l • t.localAnswer a m v h z)
    ?_ (fun v _ h => (P.song.smooth P.hz m).diff ⟨t.fresh, t.c.width⟩ t.pitch ha hl v h hr hx hH)
  convert (t.produced (Nat.mul_pos hl ha) m x).diff (t.produced ha m x) l using 1
  funext v
  rw [Pi.sub_apply, Pi.smul_apply, replies_eq, replies_eq, smul_sub]
  exact sub_sub_sub_comm ..

end Test

namespace Production

variable (P : Production R B χ S)

open scoped Classical

def Good (x : ℕ) (p : d) : Prop :=
  (x ≠ P.z ∧ D.b x = 1) ∧ Aura.OnPitch χ (label p)

abbrev test {x p} (h : P.Good x p) (k : ℕ) : Test P where
  c := ⟨x, k, P.valid, h.1.2⟩
  fresh := h.1.1
  p := p
  pitch := h.2

/-- Pole operators. -/
def flag : Flag D S d where
  pole x p := if h : P.Good x p then fun k => (P.test h k).operator else fun _ _ => 0

lemma produced {x p} (h : P.Good x p) (k) {a} (ha : 0 < a) :
    (P.test h k).Produced a (P.flag.pole x p k a) := by
  simp only [flag, dite_eq_left h]
  exact (P.test h k).produced ha

lemma flown : P.flag.Flown B := by
  obtain ⟨C, san⟩ := P.ok
  obtain ⟨N, tar⟩ := tariff (san 1).one_le P.song.k.unary S.card
  intro x p
  simp only [flag]
  split
  · rename_i h
    exact flies_of_bounds N fun k _ hH _ ha =>
      ⟨(P.test h k).price san tar hH ha, fun _ => (P.test h k).diff san tar hH ha⟩
  · exact flies_zero

end Production

end OAI.NumberTheory.Langlands.BlochKato.TP.Banner.Flagstaff
