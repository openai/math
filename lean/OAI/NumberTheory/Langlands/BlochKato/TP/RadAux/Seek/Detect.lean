module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Budget.SensorPair
public import OAI.NumberTheory.Langlands.BlochKato.TP.Shape.Sound
public import Mathlib.RingTheory.Nilpotent.Defs
import OAI.NumberTheory.Langlands.BlochKato.TP.RadAux.Seek.Relax
import OAI.NumberTheory.Langlands.BlochKato.TP.RadAux.Protect
import OAI.NumberTheory.Langlands.BlochKato.TP.Slot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-!
# Recovering cone membership of bits from high membership
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace RadAux.Seek

variable {R U : Type} [CommRing R] [AddCommGroup U] [Lattice U] [Module ℝ U]
variable {B : Budget R U} {E : Point} [Module E.R R]
variable [IsOrderedAddMonoid U] [PosSMulMono ℝ U]
variable {S : Type} [AddCommGroup S] [Lattice S] [Module ℝ S]
variable [IsOrderedAddMonoid S] [PosSMulMono ℝ S]

variable {X : Shape B S} (h : X.Sound E)
variable {I : Band} {J : Band}

variable {a b : U} {s : S} {t u : ℝ}

variable [B.toSpectrum.Resonates E] [B.FiniteLength E] [IsReduced R]
variable {x : R}
include h

private theorem unsquare (hi : I.Pos) (hx : x ∈ box X a b s I t)
    (hs : x^2 ∈ box X a b s (I+I) (t+u)) :
    x ∈ box X a b s I ((t+u)/2) := by
  unfold box at *
  obtain ⟨p,hp⟩ := covers_strip h a (t • (b-a)⁺) s (-(t • s⁺)) I
  apply ((protect h hi _ _ _ _ 2 (by decide)).pow_mem (hp hx)).mp
  have band : I.stretch 2 (by decide) = I+I := by ext <;> simp [two_mul]
  rwa [band, smul_neg, two_smul, two_smul, ← add_smul, ← add_smul, add_halves]

variable (hp : x ∈ B.part .unit) (hb : x ∈ B.ray .unit b)
  (he : B.slice .unit (x*x) = x)
  (ha : B.slice .high x ∈ X.cone .high a s)

include hp hb he ha

private theorem step (ht : 0 < t) (ht' : t ≤ 1)
    (hx : x ∈ box X a b s .unit t) :
    x ∈ box X a b s .unit (t*(3/4)) := by
  let J := Band.upto (t/2) (half_pos ht)
  let I : Band := ⟨t/2,1/2,(half_pos ht).le,by linarith,one_half_pos⟩
  have ij : J ≤ Band.unit := ⟨le_rfl,show t/2 ≤ 1 by linarith⟩
  have ii : I ≤ Band.unit := ⟨(half_pos ht).le, (half_lt_self one_pos).le⟩
  have si : I+I ≤ Band.unit :=
    ⟨add_nonneg I.lo_nonneg I.lo_nonneg,(add_halves (1:ℝ)).le⟩
  let y := B.slice J x + B.slice .high x
  have eq : x-y = B.slice I x := by
    have f := B.mem_part.mp hp
    simp only [y,J,B.slice_upto,Spectrum.slice_apply,I,Band.high]
    rw [B.slice_unit] at f
    rw [f]
    abel

  have hu := (half_pos ht).le
  have hy : y ∈ box X a b s .unit (t/2) := by
    refine add_mem (low h ij le_rfl ?_) (mono h (show Band.high ≤ Band.unit from
      ⟨one_half_pos.le, le_rfl⟩) hu ?_)
    · exact B.layer.slice_mem_family J hb
    · rwa [zero]
  have m := middle_square h hx hy hu (half_lt_self ht).le he
    (eq.symm ▸ B.slice_mem_part I x) si
  rw [eq] at m
  have f := unsquare h (show I.Pos from half_pos ht) (slice h hx I) m
  have r := mono h ii (show (t+t/2)/2 ≤ t*(3/4) by linarith) f
  rw [← eq] at r
  exact (sub_add_cancel x y) ▸ add_mem r (mono h le_rfl (by linarith) hy)

theorem detect : x ∈ X.cone .unit a s := by
  apply closed h (b := b)
  intro ε hε
  have f (n : ℕ) : x ∈ box X a b s .unit ((3/4)^n) := by
    induction n with
    | zero => rw [pow_zero]; exact low h le_rfl le_rfl hb
    | succ n ih =>
      rw [pow_succ]
      exact step h hp hb he ha (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) ih
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hε (show (3:ℝ)/4 < 1 by norm_num)
  exact mono h le_rfl hn.le (f n)

omit hp hb he ha

theorem pair (a : U) (s : S) :
    B.SensorPair E (X.cone .high a s) (X.sensor a s) where
  compact := h.compact_family ..
  closed := h.sensor_compact ..
  quiet_le := h.quiet_le_sensor ..
  le := by rw [← Shape.strip_zero]; exact covers_strip h ..
  test {e} he := by
    rw [h.mem_sensor]
    constructor
    · intro f
      exact ⟨⟨a,h.family_le _ _ _ f⟩, h.slice_mem_family _ f⟩
    · rintro ⟨⟨b,hb⟩,ha⟩
      refine detect h e.val_mem hb ?_ ha
      rw [B.slice_unit, ← e.val_mul]
      exact congrArg Spectrum.Trunc.val he

end RadAux.Seek
end OAI.NumberTheory.Langlands.BlochKato.TP
