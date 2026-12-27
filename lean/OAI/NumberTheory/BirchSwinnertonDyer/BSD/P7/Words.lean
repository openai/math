module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Obs.Digits


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7
open Arch NumberField

variable {p : Plan} {n : ℕ}

local notation "𝕍" => p.V n
local notation "𝕄" => p.W (p.M n)
local notation "𝕌" => p.W (p.b n)
local notation "P" => p.main n

namespace Plan
variable (p n)

abbrev V := Fin p.r → 𝕄
abbrev Xraw := Fin p.u → 𝕌
abbrev Xlo := ∀ i, p.W (p.tail n i)
abbrev Xhi := ∀ i, p.W (p.e n i)
abbrev Xs := p.Xlo n × p.Xhi n

def split : p.Xraw n ≃ p.Xs n :=
  (Equiv.piCongrRight (fun i => (p.rowGen n i).split (p.tail_add n i))).trans
    ⟨fun f => (fun i => (f i).1, fun i => (f i).2), fun x i => (x.1 i, x.2 i),
     fun _ => rfl, fun _ => rfl⟩

/-- Active digits: v, x and x' respectively. -/
abbrev Active := 𝕍 × p.Xs n × p.Xraw n

/-- Number of active digits. -/
def T := p.r * p.M n + 2 * p.u * p.b n

def hiSum := ∑ i, p.e n i

/-- All digits including inactive (used in transport). -/
abbrev Strings := p.Active n × p.W (p.s n)

lemma card_x : Nat.card (p.Xraw n) = p.q ^ (p.u * p.b n) := by
  rw [Nat.card_fun, Nat.card_fin, p.card, pow_mul']

lemma card_active : Nat.card (p.Active n) = p.q ^ p.T n := by
  rw [Nat.card_prod, Nat.card_prod, ← Nat.card_congr (p.split n), card_x,
    Nat.card_fun, Nat.card_fin, p.card, ← pow_mul', ← pow_add, ← pow_add,
    ← two_mul, ← mul_assoc]
  rfl

lemma card_strings : Nat.card (p.Strings n) = p.q ^ (p.T n + p.s n) := by
  rw [Nat.card_prod, card_active, p.card, pow_add]

lemma b_le_T : p.b n ≤ p.T n := by
  exact (Nat.le_mul_of_pos_left (p.b n) (mul_pos (by decide) p.u_pos)).trans (Nat.le_add_left ..)

lemma hi_tail : p.hiSum n + ∑ i, p.tail n i = p.u * p.b n := by
  rw [add_comm, hiSum, ← Finset.sum_add_distrib]
  simp [tail_add]

lemma free_aux : p.free n + (p.hiSum n + p.u * p.b n +
    p.r * (p.M n - p.low n)) = p.T n := by
  rw [T, ← Nat.sub_add_cancel (p.low_le_M n), Nat.add_sub_cancel, Nat.mul_add, free]
  linear_combination p.hi_tail n

end Plan

variable {Y Z : Type}

namespace Source

variable (S : Source p n Y) (y : Fin p.N × Y)
    (w : p.W (p.b n) → Equiv.Perm (p.Xs n))
    (a : p.Xraw n)

/-- Forgotten coordinate. -/
def m (v : 𝕍) : 𝕌 :=
  p.red (p.b_le_M n) (S.pick y ⬝ᵥ v)

/-- Transverse observation. -/
def o (v : 𝕍) : 𝕍 :=
  v - p.wd (p.M n) ((P).rep (S.m y v)) • S.col y

lemma m_o (v : 𝕍) : S.m y (S.o y v) = 0 := by
  unfold o m
  rw [dotProduct_sub, dotProduct_smul, S.pick_dot, smul_eq_mul, mul_one, map_sub,
    Radix.red_wd, Radix.Gen.wd_rep, sub_self]

lemma m_add_col (x : 𝕍) (hx : S.m y x = 0) (i : 𝕌) :
    S.m y (x + p.wd (p.M n) ((P).rep i) • S.col y) = i := by
  unfold m at *
  rw [dotProduct_add, dotProduct_smul, S.pick_dot, smul_eq_mul, mul_one, map_add,
    hx, zero_add, Radix.red_wd, Radix.Gen.wd_rep]

/-- Information read by a source as a function on active digits. -/
def report (d : p.Active n) : p.Active n :=
  (S.o y d.1, w (S.m y d.1) d.2.1, d.2.2 - S.m y d.1 • a)

def decode (d : p.Active n) (i : 𝕌) : p.Active n :=
  (d.1 + p.wd (p.M n) ((P).rep i) • S.col y, (w i).symm d.2.1, d.2.2 + i • a)

theorem decode_report (d : p.Active n) :
    S.decode y w a (S.report y w a d) (S.m y d.1) = d := by
  simp only [decode, report, o, Equiv.symm_apply_apply, sub_add_cancel]

theorem report_decode (d : p.Active n) (ho : S.m y d.1 = 0) (i : 𝕌) :
    S.report y w a (S.decode y w a d i) = d := by
  simp only [report, decode, o, m_add_col _ _ _ ho, Equiv.apply_symm_apply, add_sub_cancel_right]

def reportFiber (d : p.Active n) :
    {d' // S.report y w a d = S.report y w a d'} ≃ 𝕌 where
  toFun d' := S.m y d'.val.1
  invFun i :=
    ⟨S.decode y w a (S.report y w a d) i,
      (report_decode S y w a (S.report y w a d) (m_o S y d.1) i).symm⟩
  left_inv d' := Subtype.ext (by obtain ⟨d', eq⟩ := d'; dsimp; rw [eq, decode_report])
  right_inv i := m_add_col _ _ _ (m_o _ _ _) i

/-- Balanced observation with the given report. -/
def observe : Obs (p.Active n) :=
  Obs.ofFun (S.report y w a) (p.q ^ p.b n) (fun d => by
    rw [Nat.card_congr (S.reportFiber y w a d), p.card])

theorem observe_rel (d d' : p.Active n) :
    S.observe y w a d d' ↔ S.report y w a d = S.report y w a d' := Iff.rfl

theorem observe_digits : (S.observe y w a).Digits p.q (p.T n - p.b n) := by
  apply Obs.digits_ofFun
  rw [← pow_add, Nat.add_sub_of_le (p.b_le_T n), p.card_active]

def raw (m : 𝕌) (i : Fin p.u) : 𝓞 p.E := cut (S.wt y i * embed ((P).rep m))

def refShift (m : 𝕌) : Equiv.Perm (p.Xs n) :=
  (p.split n).symm.trans ((Equiv.subRight (p.wd _ ∘ S.raw y m)).trans (p.split n))

/-- Reference observation. -/
def reference := S.observe y (S.refShift y) 0

variable (t : Fin p.u → Arch p.E)

def boost (m : 𝕌) (i) := cut (t i * embed ((P).rep m))

def delta (m : 𝕌) : p.Xs n :=
  (fun i => p.wd _ (S.raw y m i), fun i => p.wd _ (boost t m i))

def slide (m : 𝕌) : Equiv.Perm (p.Xs n) :=
  Equiv.subRight (S.delta y t m)

def stage := S.observe y (S.slide y t) 0

theorem stage_rel (d d' : p.Active n) :
    S.stage y t d d' ↔
      S.o y d.1 = S.o y d'.1 ∧
      d.2.1 - S.delta y t (S.m y d.1) = d'.2.1 - S.delta y t (S.m y d'.1) ∧
      d.2.2 = d'.2.2 := by
  simp only [stage, observe_rel, report, smul_zero, sub_zero, Prod.mk.injEq]
  rfl

def target (i : Fin p.u) : Arch p.E :=
  S.wt y i / (p.rowGen n i).arch

def initial := S.stage y 0

def finish := S.stage y (S.target y)

theorem initial_digits : (S.initial y).Digits p.q (p.T n - p.b n) := S.observe_digits _ _ _

theorem finish_digits : (S.finish y).Digits p.q (p.T n - p.b n) := S.observe_digits _ _ _

theorem initial_aux {d d' : p.Active n} (h : S.initial y d d') :
    d.2.1.2 = d'.2.1.2 ∧ d.2.2 = d'.2.2 := by
  obtain ⟨_,h,k⟩ := (S.stage_rel ..).mp h
  exact ⟨by simpa [delta, boost] using congrArg Prod.snd h, k⟩

end Source

def Plan.hide (p : Plan) (n) :=
  (p.standard (p.short n)).split (p.short_add n)

namespace Near

variable [Fintype Y] [Fintype Z] {S : Source p n Y}
    {g : Bip (Fin p.N) (Fin p.r) Y Z (p.nearErr n)}
    (G : Near S g) (y : Fin p.N × Y)

/-- Reading at the end of the shear. -/
def spare := S.observe y (S.refShift y) (G.spread.aug y)

def file (d : p.Active n) :=
  (S.report y (S.refShift y) (G.spread.aug y) d, (p.hide n (S.m y d.1)).2)

def fileFiber (d : p.Active n) :
    {d' // G.file y d = G.file y d'} ≃ p.W (p.short n) :=
  Equiv.ofBijective (fun d' => (p.hide n (S.m y d'.val.1)).1) (by
    let e := (S.reportFiber y (S.refShift y) (G.spread.aug y) d).trans (p.hide n)
    constructor
    · rintro ⟨x,hx⟩ ⟨z,hz⟩ he
      have r := e.injective (a₁ := ⟨x, congrArg Prod.fst hx⟩) (a₂ := ⟨z, congrArg Prod.fst hz⟩)
        (Prod.ext he (by have k := congrArg Prod.snd (hx.symm.trans hz); exact k))
      exact Subtype.ext (Subtype.mk.inj r)
    · intro i
      obtain ⟨⟨x,hx⟩,h⟩ := e.surjective (i, (G.file y d).2)
      exact ⟨⟨x, Prod.ext hx (by have k := congrArg Prod.snd h.symm; exact k)⟩, congrArg Prod.fst h⟩)

/-- Balanced refinement revealing a few more digits of m. -/
def ideal : Obs (p.Active n) :=
  Obs.ofFun (G.file y) (p.q ^ p.short n) (fun d => by
    rw [Nat.card_congr (G.fileFiber y d), p.card])

lemma ideal_rel (d d' : p.Active n) :
    G.ideal y d d' ↔ G.file y d = G.file y d' := Iff.rfl

end Near
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7
