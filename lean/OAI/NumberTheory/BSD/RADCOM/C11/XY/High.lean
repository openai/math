module

public import OAI.NumberTheory.BSD.RADCOM.C11.XY.Code

/-!
# Algebraic interpolation paths; lowering from high degrees
-/

@[expose] public section
noncomputable section
open scoped Classical
open Finset

namespace OAI.NumberTheory.BSD.RADCOM.C11.XY

variable {T k R : Type*} [Zero T] [Field k]

/-- Scalar tuple convention on the curve:
`x` and `y` denote the usual rational functions away from the origin;
as sections of weights 2 and 3 we set their values at the origin to 1.
`s` is the basic degree-one section. -/
structure Base (T k : Type*) [Zero T] [Field k] where
  s : T → k
  x : T → k
  y : T → k
  s0 : s 0 = 0
  s1 : ∀ t, t ≠ 0 → s t = 1
  x0 : x 0 = 1
  y0 : y 0 = 1
  cubic : ∀ t, t ≠ 0 → y t ^ 2 = x t ^ 3 - x t
  /-- Either a branch point, or another point over this x. -/
  branches : ∀ t, t ≠ 0 →
    (y t = 0 ∧ 3 * x t ^ 2 - 1 ≠ 0) ∨ ∃ u, u ≠ 0 ∧ x t = x u ∧ y t ≠ y u
  rich : ∃ t u v, t ≠ 0 ∧ u ≠ 0 ∧ v ≠ 0 ∧
    x t = x u ∧ y t ≠ y u ∧ x t ≠ x v
  H : ℕ → Set (T → k)
  one_mem : 1 ∈ H 0
  s_mem : s ∈ H 1
  x_mem : x ∈ H 2
  y_mem : y ∈ H 3
  mul_mem {m n} {g h} : g ∈ H m → h ∈ H n → g * h ∈ H (m + n)
  boost : ∀ n, 2 ≤ n → ∀ S : Finset T, ∃ D : Finset T,
    D.card = n ∧ Disjoint D S ∧ ∃ g ∈ H n, ∀ t, g t = 0 ↔ t ∈ D

variable [Ring R] [Algebra k R]

section
omit [Zero T]

def sm (g : T → k) (f : T → R) (t : T) := g t • f t

@[simp] lemma sm_apply (g : T → k) (f : T → R) (t : T) :
    sm g f t = g t • f t := rfl

@[simp] lemma sm_one (f : T → R) : sm (1 : T → k) f = f := by ext; simp

lemma sm_act (g : T → k) (p : T → Rˣ) (f : T → R) :
    act p (sm g f) = sm g (act p f) := funext fun _ => mul_smul_comm ..

end

/-- Family of perfect codes in degrees from `b` on, stable by section multiplication. -/
structure High (B : Base T k) (b : ℕ) (U : ℕ → Set (T → R)) : Prop where
  code {d} : b ≤ d → Code d (U d)
  mult {d n f g} : b ≤ d → f ∈ U d → g ∈ B.H n → sm g f ∈ U (d + n)

variable {B : Base T k} {b d : ℕ} {U : ℕ → Set (T → R)}

lemma High.stripped (P : High B b U) (p : T → Rˣ) :
    High B b (fun d => strip p (U d)) where
  code hd := (P.code hd).stripped p
  mult hd hf hg := by rw [mem_strip, sm_act]; exact P.mult hd hf hg

/-- Recover degree d by imposing membership after all scalar boosts into
the range of given degrees. -/
def low (B : Base T k) (b : ℕ) (U : ℕ → Set (T → R)) (d : ℕ) : Set (T → R) :=
  {f | ∀ n, b ≤ d + n → ∀ g ∈ B.H n, sm g f ∈ U (d + n)}

lemma High.low_eq (P : High B b U) (hd : b ≤ d) :
    low B b U d = U d := by
  ext f
  constructor
  · intro h; simpa using h 0 hd 1 B.one_mem
  · intro h n _ g hg; exact P.mult hd h hg

lemma scancel {a : k} (ha : a ≠ 0) {x y : R} : a • x = a • y ↔ x = y :=
  ⟨fun h => by rw [← inv_smul_smul₀ ha x, h, inv_smul_smul₀ ha],
    fun h => by rw [h]⟩

namespace LowAux

/-- To interpolate in degree d at S from data a:
boost by g with zero set D, and interpolate at S ∪ D. -/
structure PartialTuple (B : Base T k) (b : ℕ) (U : ℕ → Set (T → R)) (d : ℕ)
    (S : Finset T) (a : T → R) where
  D : Finset T
  disj : Disjoint D S
  high : b ≤ d + D.card
  g : T → k
  gmem : g ∈ B.H D.card
  zeros : ∀ t, g t = 0 ↔ t ∈ D
  v : T → R
  mem : v ∈ U (d + D.card)
  data : ∀ t ∈ S, v t = g t • a t
  van : ∀ t ∈ D, v t = 0

variable {S : Finset T} {a : T → R}

lemma exists_pt (P : High B b U) (hd : S.card = d) (a : T → R) (F : Finset T) :
    ∃ p : PartialTuple B b U d S a, Disjoint p.D F := by
  obtain ⟨D, hD, dd, g, hg, z⟩ := B.boost (b + 2) (by omega) (S ∪ F)
  obtain ⟨dd, dd'⟩ := disjoint_union_right.mp dd
  have hz : b ≤ d + D.card := by omega
  have hs : (S ∪ D).card = d + D.card := by
    rw [card_union_of_disjoint dd.symm, hd]
  obtain ⟨v, hv, e⟩ := (P.code hz).onto hs (fun t => g t • a t)
  refine ⟨⟨D, dd, hz, g, hD.symm ▸ hg, z, v, hv,
    fun t ht => e t (mem_union_left _ ht), ?_⟩, dd'⟩
  intro t ht; rw [e t (mem_union_right _ ht), (z t).mpr ht, zero_smul]

lemma cross (P : High B b U) (hd : S.card = d)
    (p q : PartialTuple B b U d S a) (dd : Disjoint p.D q.D) (t : T) :
    q.g t • p.v t = p.g t • q.v t := by
  have hc : (S ∪ p.D ∪ q.D).card = d + p.D.card + q.D.card := by
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨q.disj.symm, dd⟩),
      card_union_of_disjoint p.disj.symm, hd]
  have m := P.mult p.high p.mem q.gmem
  have n := P.mult q.high q.mem p.gmem
  rw [add_right_comm] at n
  refine congrFun ((P.code (p.high.trans (Nat.le_add_right ..))).ext m n hc ?_) t
  intro x hx
  rw [sm_apply, sm_apply]
  rw [mem_union, mem_union] at hx
  rcases hx with (h|h)|h
  · rw [p.data x h, q.data x h, smul_comm]
  · rw [p.van x h, (p.zeros x).mpr h, smul_zero, zero_smul]
  · rw [q.van x h, (q.zeros x).mpr h, smul_zero, zero_smul]

lemma glue (P : High B b U) (hd : S.card = d) (a : T → R) (t : T) :
    ∃ x : R, (t ∈ S → x = a t) ∧
      ∀ q : PartialTuple B b U d S a, q.v t = q.g t • x := by
  obtain ⟨p, dp⟩ := exists_pt P hd a {t}
  have np : p.g t ≠ 0 := (p.zeros t).not.mpr (disjoint_singleton_right.mp dp)
  let x := (p.g t)⁻¹ • p.v t
  have e : p.g t • x = p.v t := smul_inv_smul₀ np _
  refine ⟨x, fun ht => (scancel np).mp (e.trans (p.data t ht)), ?_⟩
  intro q
  obtain ⟨r, dr⟩ := exists_pt P hd a ({t} ∪ p.D ∪ q.D)
  rw [disjoint_union_right, disjoint_union_right, disjoint_singleton_right] at dr
  have er : r.v t = r.g t • x := by
    rw [← scancel np, cross P hd r p dr.1.2, smul_comm _ _ x, e]
  rw [← scancel ((r.zeros t).not.mpr dr.1.1), cross P hd q r dr.2.symm, er,
    smul_comm]

lemma onto [Infinite T] (P : High B b U) (hd : S.card = d) (a : T → R) :
    ∃ f ∈ low B b U d, ∀ t ∈ S, f t = a t := by
  choose f e g using glue P hd a
  refine ⟨f, ?_, e⟩
  intro n hn h hh
  obtain ⟨D, hc⟩ := exists_card_eq (α := T) (d + n)
  obtain ⟨v, hv, ev⟩ := (P.code hn).onto hc (sm h f)
  suffices v = sm h f from this ▸ hv
  funext t
  obtain ⟨p, dp⟩ := exists_pt P hd a ({t} ∪ D)
  rw [disjoint_union_right, disjoint_singleton_right] at dp
  have hd' : (D ∪ p.D).card = d + n + p.D.card := by
    rw [card_union_of_disjoint dp.2.symm, hc]
  have eqn : sm p.g v = sm h p.v := by
    have m := P.mult hn hv p.gmem
    have m' := P.mult p.high p.mem hh
    rw [add_right_comm] at m'
    refine (P.code (hn.trans (Nat.le_add_right ..))).ext m m' hd' ?_
    intro r hr
    rw [sm_apply, sm_apply]
    rcases mem_union.mp hr with hr|hr
    · rw [ev r hr, sm_apply, g r p, smul_comm]
    · rw [p.van r hr, (p.zeros r).mpr hr, zero_smul, smul_zero]
  have ht := congrFun eqn t
  rw [sm_apply, sm_apply, g t p, smul_comm] at ht
  exact (scancel ((p.zeros t).not.mpr dp.1)).mp ht

lemma ext (P : High B b U) (hd : S.card = d)
    {f f'} (hf : f ∈ low B b U d) (hf' : f' ∈ low B b U d)
    (e : ∀ t ∈ S, f t = f' t) : f = f' := by
  funext t
  obtain ⟨D, hc, dd, g, hg, z⟩ := B.boost (b + 2) (by omega) ({t} ∪ S)
  rw [disjoint_union_right, disjoint_singleton_right] at dd
  have hs : (S ∪ D).card = d + (b + 2) := by
    rw [card_union_of_disjoint dd.2.symm, hd, hc]
  have h : b ≤ d + (b + 2) := by omega
  refine (scancel ((z t).not.mpr dd.1)).mp
    (congrFun ((P.code h).ext (hf _ h g hg) (hf' _ h g hg) hs ?_) t)
  intro r hr
  rw [sm_apply, sm_apply]
  rcases mem_union.mp hr with hr|hr
  · rw [e r hr]
  · rw [(z r).mpr hr, zero_smul, zero_smul]

end LowAux

lemma High.lowCode [Infinite T] (P : High B b U) (d : ℕ) :
    Code d (low B b U d) where
  onto hd := LowAux.onto P hd
  ext hf hf' _ hd := LowAux.ext P hd hf hf'
  zero n hn g _ := by
    have e : sm g (0 : T → R) = 0 := funext fun _ => smul_zero _
    rw [e]; exact (P.code hn).zero
  add {f f'} hf hf' n hn g hg := by
    have e : sm g (f + f') = sm g f + sm g f' := funext fun _ => smul_add ..
    rw [e]; exact (P.code hn).add (hf _ hn g hg) (hf' _ hn g hg)
  mul {f} hf r n hn g hg := by
    have e : sm g (rm f r) = rm (sm g f) r := funext fun _ => (smul_mul_assoc ..).symm
    rw [e]; exact (P.code hn).mul (hf _ hn g hg) _

lemma High.lower [Infinite T] (P : High B b U) : High B 1 (low B b U) where
  code _ := P.lowCode _
  mult {d n f g} _ hf hg m hm h hh := by
    have e : sm h (sm g f) = sm (g * h) f := by
      ext; rw [sm_apply, sm_apply, sm_apply, Pi.mul_apply, mul_smul, smul_comm]
    rw [e, add_assoc]
    exact hf _ (by omega) _ (B.mul_mem hg hh)

/-- Recover any interpolation coefficient from one d+≥2 coefficient,
up to scalar. The witnesses depend only on the scalar system. -/
lemma coeff_lift (B : Base T k) (R : Type*) [Ring R] [Algebra k R]
    {S : Finset T} {b d e} (hc : S.card = d) (hd : b ≤ d) (he : d + 2 ≤ e)
    {s} (hs : s ∈ S) (t : T) :
    ∃ F : Finset T, F.card = e ∧ s ∈ F ∧ ∃ a : k,
      ∀ (U : ℕ → Set (T → R)), High B b U →
        coeff (U d) S s t = a • coeff (U e) F s t := by
  obtain ⟨D, hD, dd, g, hg, z⟩ := B.boost (e - d) (by omega) ({t} ∪ S)
  rw [disjoint_union_right, disjoint_singleton_right] at dd
  have hd' : d + (e - d) = e := by omega
  have hc' : (S ∪ D).card = e := by
    rw [card_union_of_disjoint dd.2.symm, hc, hD, hd']
  refine ⟨_, hc', mem_union_left _ hs, (g t)⁻¹ * g s, fun U P => ?_⟩
  have c := P.code hd
  have m := P.mult hd (c.coeff_mem hc s) hg
  rw [hd'] at m
  have hz : ∀ r ∈ S ∪ D, r ≠ s → sm g (coeff (U d) S s) r = 0 := by
    intro r hr ne
    rw [sm_apply]
    rcases mem_union.mp hr with hr|hr
    · rw [(c.coeff_spec hc s).2 r hr, ite_eq_right ne, smul_zero]
    · rw [(z r).mpr hr, zero_smul]
  have h := (P.code (d := e) (by omega)).by_site m hc' s hz t
  rw [sm_apply, sm_apply, c.coeff_self hc hs, mul_smul_comm, mul_one] at h
  rw [mul_smul, ← h, inv_smul_smul₀ ((z t).not.mpr dd.1)]

end OAI.NumberTheory.BSD.RADCOM.C11.XY
