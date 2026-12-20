module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.JetCompression.Synthesis
public import OAI.AlgebraicGeometry.FunctionFieldBSD.JetCompression.Output
public import OAI.NumberTheory.Transcendence.Shared.PowBound

/-!
# Compression for the packet, choosing parameters
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Carrier

open Coding Endpoint Filter

structure Request (d : ℕ) where
  h : ℕ
  l : ℕ
  N : ℕ
  h_pos : 0 < h
  l_ge : d * (h+6) ≤ l
  N_pos : 0 < N
  two_le : 2 ≤ d

variable {k : Type} [Field k] {d : ℕ} {U : Panel k d}

namespace Request

def size (r : Request d) := r.h + r.l + r.N

variable (p : ℕ) [Fact p.Prime]

def target (c : ℕ) (r : Request d) :=
  (2 * c * r.h + 2) * (1 + d * r.h * r.l) * (9 * r.N)

def setup (c : ℕ) (r : Request d) : Setup d where
  c := c
  h := r.h
  l := r.l
  N := 9 * r.N
  b := p ^ (Nat.log p (r.target c) + 1)
  two_le := r.two_le
  h_pos := r.h_pos
  l_ge := r.l_ge
  N_pos := Nat.mul_pos (by decide) r.N_pos
  b_ge := (Nat.lt_pow_succ_log_self (Fact.out : p.Prime).one_lt _).le

lemma exists_pow (c : ℕ) (r : Request d) : ∃ a : ℕ, (r.setup p c).P = p ^ a :=
  ⟨_, (pow_mul ..).symm⟩

lemma polynomial (D : DeformationData U) (c A : ℕ) :
    ∃ e : ℕ, ∀ r : Request d, D.ceiling A (r.setup p c) ≤ r.size ^ e := by
  let B : Request d → ℝ := fun r => r.size
  have base {f : Request d → ℕ} (hf : ∀ r, f r ≤ r.size) :
      PowBound (fun r => f r) B :=
    (PowBound.self B).of_le (fun _ => by positivity) (fun r => Nat.cast_le.mpr (hf r))
  have hh := base (f := h) (by unfold size; omega)
  have hl := base (f := l) (by unfold size; omega)
  have hn := base (f := N) (by unfold size; omega)
  have ht : PowBound (fun r => r.target c) B := by
    unfold target
    push_cast
    repeat' first | apply PowBound.const | apply PowBound.mul | apply PowBound.add | assumption
  have hb : PowBound (fun r => (r.setup p c).b) B := by
    refine (ht.mul (PowBound.const p)).of_le (fun _ => by positivity) (fun r => ?_)
    have pos : 0 < r.target c := by unfold target; have := r.N_pos; positivity
    exact_mod_cast show (r.setup p c).b ≤ r.target c * p by
      dsimp [setup]
      rw [pow_succ]
      exact Nat.mul_le_mul_right _ (Nat.pow_log_le_self p pos.ne')

  have hm : PowBound (fun r => (r.setup p c).m) B := by
    unfold Setup.m Setup.P
    push_cast
    exact hh.mul (hb.pow _)
  have hj : PowBound (fun r => (r.setup p c).jetLength D.cost) B := by
    unfold Setup.jetLength Setup.padding Setup.B Setup.s Setup.P
    push_cast
    repeat' first | apply PowBound.mul | apply PowBound.add | apply PowBound.pow
    all_goals first | assumption | exact PowBound.const _ | change PowBound (fun _ => ↑c) B; exact PowBound.const _
  have fin : PowBound (fun r => D.ceiling A (r.setup p c)) B := by
    dsimp only [DeformationData.ceiling, Setup.P]
    push_cast
    have ha := (hj.add hm).pow A
    exact ha.mul ((hj.mul ha).mul ((hb.pow 2).pow 2))
  obtain ⟨e,he⟩ := fin.bound.exists
  refine ⟨e, fun r => ?_⟩
  have hs : 2 ≤ r.size := by unfold size; have := r.h_pos; have := r.N_pos; omega
  dsimp only [B] at he
  exact_mod_cast he r (by exact_mod_cast hs)

end Request

variable [Extraction] [PushGood] [DilateVanish] [Available]

lemma compressed [Fact (ringChar k).Prime] [IsAlgClosed k]
    (D : DeformationData U) :
    ∃ A : ℕ, ∀ {n} (B : D.Packet n), Compressed U A B.GU := by
  obtain ⟨c,E,_,ab⟩ := Available.abundant D.S D.path D.path_smooth D.smooth D.smooth_D
    D.line D.trivial
  obtain ⟨A,hA⟩ := Request.polynomial (ringChar k) D (D.overhead c) E
  refine ⟨A, ?_⟩
  intro n B h l N hh hl hn
  let r : Request d := ⟨h,l,N,hh,hl,hn,U.surface.two_le⟩
  let q := r.setup (ringChar k) (D.overhead c)
  obtain ⟨a,ha⟩ : ∃ a : ℕ, q.P = ringChar k ^ a := r.exists_pow ..
  have : PerfectRing k (ringChar k) := PerfectField.toPerfectRing _
  let σ := iterateFrobeniusEquiv k (ringChar k) a
  have hs (z) : σ z = z ^ q.P := by rw [ha]; rfl
  obtain ⟨x⟩ := Extraction.extractor k q
  obtain ⟨C,hC,hf⟩ := B.synthesis q x ab le_rfl
  rw [frequently_atTop]
  intro m
  obtain ⟨e,hme,g⟩ := frequently_atTop.mp hf m
  refine ⟨e+a, by omega, σ, C, hC.trans (hA r), fun i => ?_⟩
  exact Panel.output ha hs x (g i).1 ((g i).2.mono (le_of_eq (by
    change (9 : ℝ)/((9*N : ℕ) : ℝ) = 1/(N : ℝ)
    push_cast
    field_simp)))

instance compression [Gabber] : Compression where
  compress U D := by
    obtain ⟨A,hA⟩ := compressed D
    refine ⟨A, fun hn hc hs z α zero => ?_⟩
    obtain ⟨g,B,hg,hB⟩ := DeformationData.packet z hs hn hc α zero
    exact ⟨g,B.r,B.GU,hg,B.pos,hB,hA B⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Carrier
