module

public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Frame

/-!
## All cutoffs

A frame supplies cutoff bases (`inlet`, `outlet`) by shift, with
same basis criterion. This gives the integral transitions and the
exact decoding laws.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.BKF

variable {p : ℕ} [Fact p.Prime] {S : Surface p} {ι : Type} [Fintype ι] [DecidableEq ι]

lemma phi_start (p : ℕ) [Fact p.Prime] (a : ℤ) : phi p (a - 1) (μ p) = δ p a := by
  unfold μ; rw [phi_δ, ← WithBot.coe_add, add_comm, sub_add_cancel]

lemma lt_shift {f : ℤ} {i : Cut} (hf : ↑f < i) (t : ℤ) : (↑(f + t):Cut) < i + ↑t := by
  induction i using WithBot.recBotCoe with
  | bot => simp at hf
  | coe i =>
    rw [← WithBot.coe_add, WithBot.coe_lt_coe]
    exact add_lt_add_left (WithBot.coe_lt_coe.mp hf) _

lemma Surface.d_shift (S : Surface p) (i : Cut) (f t : ℤ) :
    S.d (i + ↑t) (f + t) = S.d i f := by
  unfold d; rw [← phi_δ, S.leg_shift]

lemma Surface.rel_shift (S : Surface p) (i : Cut) (f t : ℤ) :
    S.rel (i + ↑t) (f + t) = S.rel i f := by
  unfold rel; rw [S.d_shift]

lemma Surface.d_jump (S : Surface p) {i j : Cut} (le : i ≤ j) (f) :
    S.d i f * S.leg f (jump p i j) = S.d j f := by
  unfold d; rw [← map_mul, δ_mul_jump _ le]

lemma Surface.rel_jump (S : Surface p) {i j : Cut} (le : i ≤ j) {f : ℤ} (hf : ↑f < i) :
    S.rel i f * S.leg f (jump p i j) = S.rel j f :=
  S.reg.right (by dsimp only; rw [mul_right_comm, ← S.d_eq hf, S.d_jump le, S.d_eq (hf.trans_le le)])

lemma Packet.Size.M_jump {V : Packet S ι} (s : V.Size) {i j : Cut} (le : i ≤ j) {f : ℤ} (hf : ↑f < i) :
    s.M j f = S.leg f (jump p i j) ^ s.n • s.M i f := by
  unfold M
  rw [← S.rel_jump le hf, mul_comm, mul_pow, mul_smul]

lemma jump_reg (p : ℕ) [Fact p.Prime] {i j : Cut} (le : i ≤ j) :
    IsRegular (jump p i j) :=
  IsRegular.of_mul_right (a := δ p i) (by rw [δ_mul_jump _ le]; exact regδ p j)

namespace Packet.Frame

def ray (A : Sq ι (AinfC p)) : Cut → Sq ι (AinfC p) :=
  WithBot.recBotCoe 1 (fun i => A.map (phi p (i - 1)))

section
omit [Fintype ι]
lemma ray_shift (A : Sq ι (AinfC p)) (i) (t : ℤ) :
    (ray A i).map (phi p t) = ray A (i + ↑t) := by
  induction i using WithBot.recBotCoe with
  | bot => rw [WithBot.bot_add]; exact mmap_one _
  | coe i =>
    rw [← WithBot.coe_add]
    exact Matrix.ext fun _ _ =>
      (show phi p t (phi p (i - 1) _) = phi p (i + t - 1) _ by rw [← phi_add]; ring_nf)

lemma ray_start (A : Sq ι (AinfC p)) : ray A start = A :=
  Matrix.ext fun i j => phi_zero p (A i j)

lemma ray_leg_shift (S : Surface p) (A : Sq ι (AinfC p)) (i) (f t : ℤ) :
    (ray A (i + ↑t)).map (S.leg (f + t)) = (ray A i).map (S.leg f) := by
  rw [← ray_shift]
  exact Matrix.ext fun _ _ => S.leg_shift ..

end

variable {V : Packet S ι} {s : V.Size} (F : Frame s) {i j : Cut} {f : ℤ}

def inlet := ray F.U
def outlet := ray F.D

lemma inlet_shift (i) (t : ℤ) : (F.inlet i).map (phi p t) = F.inlet (i + ↑t) := ray_shift ..
lemma outlet_shift (i) (t : ℤ) : (F.outlet i).map (phi p t) = F.outlet (i + ↑t) := ray_shift ..
lemma inlet_bot : F.inlet ⊥=1 := rfl
lemma outlet_bot : F.outlet ⊥=1 := rfl
lemma inlet_start : F.inlet start = F.U := ray_start _
lemma outlet_start : F.outlet start = F.D := ray_start _

lemma out_in (i) : F.outlet i * F.inlet i = δ p i ^ s.w • 1 := by
  induction i using WithBot.recBotCoe with
  | bot => rw [outlet_bot, inlet_bot, δ_bot, one_pow, one_smul, mul_one]
  | coe i =>
    change F.D.map _*F.U.map _=_
    rw [← Matrix.map_mul, F.pair, mmap_smul, mmap_one, map_pow, phi_start]

lemma in_out (i) : F.inlet i * F.outlet i = δ p i ^ s.w • 1 :=
  pair_comm (F.out_in i) ((regδ p i).pow _)

def read (f i) :=
  strip (S.d i f ^ s.w) (s.M i f * (F.outlet i).map (S.leg f))

lemma read_shift (i) (f t : ℤ) : F.read (f + t) (i + ↑t) = F.read f i := by
  unfold read outlet Size.M
  rw [ray_leg_shift, S.rel_shift, S.d_shift]

lemma read_prop (hf : ↑f < i) :
    IsUnit (F.read f i) ∧
    s.M i f * (F.outlet i).map (S.leg f) = S.d i f ^ s.w • F.read f i := by
  induction i using WithBot.recBotCoe with
  | bot => simp at hf
  | coe i =>
    let t := i - 1
    let g := f - t
    have he : (↑i : Cut) = start + ↑t := by unfold start; rw [← WithBot.coe_add]; congr 1; dsimp [t]; omega
    have hg : g < 1 := by rw [WithBot.coe_lt_coe] at hf; dsimp [g, t]; omega
    rw [he, show f = g + t by dsimp [g]; omega, read_shift]
    unfold Size.M outlet
    rw [S.d_shift, S.rel_shift, ray_leg_shift, ray_start]
    obtain ⟨L, hu, e⟩ := F.at_leg g hg
    have r : F.read g start = L := by rw [read, outlet_start, e, strip_smul ((S.d_reg ..).pow _)]
    rw [r]; exact ⟨hu, e⟩

lemma read_unit (hf : ↑f < i) : IsUnit (F.read f i) := (F.read_prop hf).1
lemma read_eq (hf : ↑f < i) :
    s.M i f * (F.outlet i).map (S.leg f) = S.d i f ^ s.w • F.read f i :=
  (F.read_prop hf).2

lemma read_inlet (hf : ↑f < i) :
    F.read f i * (F.inlet i).map (S.leg f) = s.M i f :=
  smul_cancel ((S.d_reg i f).pow s.w) (by
    rw [← Matrix.smul_mul, ← F.read_eq hf, mul_assoc, ← Matrix.map_mul, out_in,
      mmap_smul, mmap_one, map_pow, Matrix.mul_smul, mul_one])

def up (i j) := strip (δ p i ^ s.w) (F.inlet j * F.outlet i)
def dn (i j) := strip (δ p i ^ s.w) (F.inlet i * F.outlet j)

lemma up_bot (i) : F.up ⊥ i = F.inlet i := by
  have := strip_smul ((regδ p ⊥).pow s.w) (F.inlet i)
  simpa [up, outlet_bot] using this

lemma dn_bot (i) : F.dn ⊥ i = F.outlet i := by
  have := strip_smul ((regδ p ⊥).pow s.w) (F.outlet i)
  simpa [dn, inlet_bot] using this

lemma up_self (i) : F.up i i = 1 := by
  rw [up, in_out, strip_smul ((regδ p i).pow _)]
lemma dn_self (i) : F.dn i i = 1 := F.up_self _

variable (P : S.Sees)
include P

lemma up_spec (le : i ≤ j) :
    F.inlet j * F.outlet i = δ p i ^ s.w • F.up i j := by
  refine strip_spec (P.factor_δ _ _ fun f hf => ?_)
  refine ⟨back (F.read f j) * (S.leg f (jump p i j) ^ s.n • F.read f i),
    unit_cancel (F.read_unit (hf.trans_le le)) ?_⟩
  rw [Matrix.map_mul, ← mul_assoc, F.read_inlet (hf.trans_le le),
    s.M_jump le hf, Matrix.smul_mul, F.read_eq hf, Matrix.mul_smul,
    mul_back_mul (F.read_unit (hf.trans_le le)), smul_comm]

lemma dn_spec (le : i ≤ j) :
    F.inlet i * F.outlet j = δ p i ^ s.w • F.dn i j := by
  refine strip_spec (P.factor_δ _ _ fun f hf => ?_)
  refine ⟨back (F.read f i) * (S.leg f (jump p i j) ^ s.m • F.read f j),
    unit_cancel (F.read_unit hf) ?_⟩
  rw [Matrix.map_mul, ← mul_assoc, F.read_inlet hf, Matrix.mul_smul, mul_back_mul (F.read_unit hf)]
  apply smul_cancel ((S.unit_jump le (.inr hf)).isRegular.pow s.n)
  rw [← Matrix.smul_mul, ← s.M_jump le hf, F.read_eq (hf.trans_le le),
    ← S.d_jump le, mul_pow, mul_smul, smul_comm (_ ^ s.n), ← mul_smul (_ ^ s.n), ← pow_add, s.nm]

lemma up_in (le : i ≤ j) : F.up i j * F.inlet i = F.inlet j :=
  smul_cancel ((regδ p i).pow s.w) (by
    rw [← Matrix.smul_mul, ← F.up_spec P le, mul_assoc, out_in, Matrix.mul_smul, mul_one])

lemma out_dn (le : i ≤ j) : F.outlet i * F.dn i j = F.outlet j :=
  smul_cancel ((regδ p i).pow s.w) (by
    rw [← Matrix.mul_smul, ← F.dn_spec P le, ← mul_assoc, out_in, Matrix.smul_mul, one_mul])

lemma up_dn (le : i ≤ j) : F.up i j * F.dn i j = jump p i j ^ s.w • 1 :=
  smul_cancel ((regδ p i).pow s.w) (by
    rw [← Matrix.mul_smul, ← F.dn_spec P le, ← mul_assoc, F.up_in P le, in_out,
      ← mul_smul, ← mul_pow, δ_mul_jump _ le])

lemma dn_up (le : i ≤ j) : F.dn i j * F.up i j = jump p i j ^ s.w • 1 :=
  pair_comm (F.up_dn P le) ((jump_reg p le).pow _)

lemma up_comp {k} (h : i ≤ j) (h' : j ≤ k) : F.up j k * F.up i j = F.up i k :=
  mul_mat_cancel ((regδ p i).pow s.w) (F.in_out i) (by
    rw [mul_assoc, F.up_in P h, F.up_in P h', F.up_in P (h.trans h')])

lemma dn_comp {k} (h : i ≤ j) (h' : j ≤ k) : F.dn i j * F.dn j k = F.dn i k :=
  mat_mul_cancel ((regδ p i).pow s.w) (F.in_out i) (by
    rw [← mul_assoc, F.out_dn P h, F.out_dn P h', F.out_dn P (h.trans h')])

lemma phi_up (t : ℤ) (le : i ≤ j) :
    (F.up i j).map (phi p t) = F.up (i + ↑t) (j + ↑t) :=
  mul_mat_cancel ((regδ p _).pow s.w) (F.in_out (i + ↑t)) (by
    rw [F.up_in P (by gcongr), ← inlet_shift, ← inlet_shift, ← Matrix.map_mul, F.up_in P le])

lemma phi_dn (t : ℤ) (le : i ≤ j) :
    (F.dn i j).map (phi p t) = F.dn (i + ↑t) (j + ↑t) :=
  mat_mul_cancel ((regδ p _).pow s.w) (F.in_out (i + ↑t)) (by
    rw [F.out_dn P (by gcongr), ← outlet_shift, ← outlet_shift, ← Matrix.map_mul, F.out_dn P le])

lemma read_up (hf : ↑f < i) (le : i ≤ j) :
    F.read f j * (F.up i j).map (S.leg f) = S.leg f (jump p i j) ^ s.n • F.read f i :=
  smul_cancel ((S.d_reg i f).pow s.w) (by
    rw [← Matrix.mul_smul, show S.d i f = S.leg f (δ p i) from rfl,
      ← map_pow, ← mmap_smul, ← F.up_spec P le, Matrix.map_mul,
      ← mul_assoc, F.read_inlet (hf.trans_le le), s.M_jump le hf, Matrix.smul_mul, F.read_eq hf,
      map_pow, smul_comm])

lemma step (low : i ≤ ↑f) (high : ↑f < j) :
    ∃ A, IsUnit A ∧ F.read f j * (F.up i j).map (S.leg f) = s.diag * A := by
  have iu : IsUnit ((F.inlet i).map (S.leg f)) :=
    unit_pair (B := (F.outlet i).map (S.leg f))
      (by rw [← Matrix.map_mul, in_out, mmap_smul, mmap_one, map_pow]) ((S.unit_δ low).pow _)
  refine ⟨(S.rel j f ^ s.n • V.U) * back ((F.inlet i).map (S.leg f)),
    (unit_smul ((S.rel_unit high).pow _) V.unit_U).mul (back_unit iu), iu.mul_right_cancel ?_⟩
  rw [mul_assoc, ← Matrix.map_mul, F.up_in P (low.trans high.le), F.read_inlet high,
    mul_assoc, mul_assoc, back_mul iu, mul_one, Matrix.mul_smul]
  rfl

end Packet.Frame

namespace Packet.Tate
variable {V : Packet S ι} (h : V.Tate)

lemma inlet (i) : h.frame.inlet i = δ p i • 1 := by
  induction i using WithBot.recBotCoe with
  | bot => rw [Frame.inlet_bot, δ_bot, one_smul]
  | coe i =>
    change (μ p • (1 : Sq ι _)).map _=_
    rw [mmap_smul, mmap_one, phi_start]

lemma up (P : S.Sees) {i j} (le : i ≤ j) : h.frame.up i j = jump p i j • 1 :=
  mul_mat_cancel ((regδ p i).pow _) (h.frame.in_out i) (by
    rw [h.frame.up_in P le, h.inlet j, h.inlet i, Matrix.mul_smul, mul_one, ← mul_smul, δ_mul_jump p le])

end Packet.Tate
end OAI.NumberTheory.Langlands.BlochKato.TP.BKF
