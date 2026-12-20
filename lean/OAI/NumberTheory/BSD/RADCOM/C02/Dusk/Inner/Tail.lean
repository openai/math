module

public import OAI.NumberTheory.RankCircuits.W.Digit

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Dusk.Inner

open OAI.NumberTheory.RankCircuits Spectrum Momentum W
open scoped RealInnerProductSpace Pointwise

variable {S : Scene} {F : Frame S} {p : Nat.Primes}

structure Tail (F : Frame S) where
  n : F.M
  ne : n ≠ 0

namespace Tail
variable (t : Tail F) {b s : ℝ} (M : Model S (Cp p))

def low (b : ℝ) := half t.n b
def high (b : ℝ) := half (-t.n) (-b)

lemma lc (hb : 0 < b) : IsCell (t.low b) := isCell_half _ hb.ne'
lemma hc (hb : 0 < b) : IsCell (t.high b) :=
  isCell_half _ (neg_ne_zero.mpr hb.ne')

lemma mem_high {q : F.M} : q ∈ t.high b ↔ b < ⟪t.n,q⟫ := by simp [high]

lemma nozero (hb : 0 < b) : 0 ∉ t.high b := by simpa [mem_high] using hb.le

lemma disj : Disjoint (t.high b) (t.low b) :=
  Set.disjoint_left.mpr fun _ hx => (t.mem_high.mp hx).not_gt

lemma cut (hb : 0 < b) (x) :
    M.wact.e F (t.low b) x + M.wact.e F (t.high b) x = x := by
  have h : IsCut Set.univ t.n b := ⟨.univ, t.ne, fun _ => hb.ne'⟩
  simpa [low, high, M.wact.univ] using M.wact.cut F h x

lemma lowlow (hb : 0 < b) (hs : 0 < s) (hs' : 0 < b-s) (x y) :
    M.wact.e F (t.high b) (M.wact.e F (t.low s) x * M.wact.e F (t.low (b-s)) y) = 0 := by
  apply M.wact.disjoint_range F (t.hc hb) (t.lc hb) t.disj
  refine M.wact.mul F (t.lc hs) (t.lc hs') (t.lc hb) ?_
    (M.wact.idempotent F (t.lc hs) x) (M.wact.idempotent F (t.lc hs') y)
  rintro _ ⟨u, hu, v, hv, rfl⟩
  simp only [low, mem_half, inner_add_right] at *
  linarith

def Good (k : ℕ) (x : W p M.A) : Prop :=
  ∀ b > 0, Deep k b (M.wact.e F (t.high b) x)

variable {k : ℕ}

lemma scalar (r : Ainf p) :
    t.Good M k (algebraMap (Ainf p) _ r) := by
  intro b hb
  rw [Algebra.algebraMap_eq_smul_one, map_smul,
    M.wact.one_zero F (t.hc hb) (t.nozero hb), smul_zero]
  exact deep_zero

variable {t M} {x y : W p M.A}

lemma Good.project (hx : t.Good M k x) {U} (hu : IsCell U) :
    t.Good M k (M.wact.e F U x) := by
  intro b hb
  rw [M.wact.inter F (t.hc hb) hu, Set.inter_comm,
    ← M.wact.inter F hu (t.hc hb)]
  exact Model.deep_e F U (hx b hb)

lemma Good.shorten (hx : t.Good M k x) {m} (hm : m ≤ k) :
    t.Good M m x := fun b hb => (hx b hb).shorten hm

lemma Good.add (hx : t.Good M k x) (hy : t.Good M k y) :
    t.Good M k (x+y) := by
  intro b hb
  rw [map_add]
  exact (hx b hb).add (hy b hb)

private lemma mul_aux (hx : t.Good M k x) (hy : t.Good M k y)
    (hb : 0 < b) {c} (hc : c < b)
    {d : ℝ} (hd : 0 ≤ d) (hxd : Deep k d x) (n : ℕ)
    (hn : c ≤ d + n*(b-c)) :
    Deep k c (M.wact.e F (t.high b) (x*y)) := by
  induction n generalizing d x with
  | zero =>
    have e : c ≤ d := by simpa using hn
    exact Model.deep_e F _ ((hxd.mono e).mul_right y)
  | succ n ih =>
    rcases le_or_gt c d with h|h
    · exact Model.deep_e F _ ((hxd.mono h).mul_right y)
    let s := d+(b-c)
    have hs : 0 < s := by unfold s; linarith
    have hs' : 0 < b-s := by unfold s; linarith
    rw [← t.cut M hs x, add_mul, map_add]
    apply Deep.add
    · rw [← t.cut M hs' y, mul_add, map_add, t.lowlow M hb hs hs', zero_add]
      apply Model.deep_e
      exact ((Model.deep_e F (t.low s) hxd).mul (hy _ hs')).mono (by unfold s; linarith)
    · apply ih (hx.project (t.hc hs)) hs.le (hx s hs)
      simpa [s, add_mul, add_assoc, add_comm, add_left_comm] using hn

lemma Good.mul (hx : t.Good M k x) (hy : t.Good M k y) :
    t.Good M k (x*y) := by
  intro b hb
  refine deep_of_lt fun c hc => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt (c/(b-c))
  apply mul_aux hx hy hb hc le_rfl (deep_nonpos le_rfl) n
  rw [zero_add]
  exact ((div_lt_iff₀ (sub_pos.mpr hc)).mp hn).le

lemma Good.phi (hx : t.Good M k x) (j : ℤ) :
    t.Good M k (W.phi j x) := by
  intro b hb
  have hp := qpow_pos p j
  obtain ⟨d, hd, rfl⟩ : ∃ d > 0, b = (p.val:ℝ)^j * d :=
    ⟨_, div_pos hb hp, (mul_div_cancel₀ b hp.ne').symm⟩
  have g := (deep_phi j).mpr (hx d hd)
  rw [M.phi_e F (t.hc hd), high, half_smul _ _ hp, mul_neg] at g
  exact g

variable (t M) in
lemma filtered (k) : W.Filtered (fun _ => t.Good M k) where
  zero _ := by simpa using t.scalar M (k:=k) 0
  int n := by simpa using t.scalar M (k:=k) n
  add := Good.add
  mul := Good.mul
  phi j hx := hx.phi j

lemma Good.error (hx : t.Good M k x) (hb : 0 < b) :
    Deep k b (D (M.wact.e F (t.high b) x) - M.wact.e F (t.high b) (D x)) := by
  have low := M.D_support F (t.lc hb) (M.wact.idempotent F (t.lc hb) x)
  have high := M.D_support F (t.hc hb) (M.wact.idempotent F (t.hc hb) x)
  have e := (t.filtered M k).error_add (h:=0)
    (hx.project (t.lc hb)) (hx.project (t.hc hb)) b hb
  rwa [t.cut M hb x, map_sub, map_add,
    M.wact.disjoint_range F (t.hc hb) (t.lc hb) t.disj low, high, zero_add] at e

lemma good_succ :
    t.Good M (k+1) x ↔ t.Good M 1 x ∧ t.Good M k (D x) := by
  constructor
  · intro hx
    refine ⟨hx.shorten (by omega), fun b hb => ?_⟩
    have e := (hx.shorten k.le_succ).error hb
    simpa using (deep_succ.mp (hx b hb)).2.sub e
  · rintro ⟨hx,hD⟩
    induction k with
    | zero => exact hx
    | succ k ih =>
      have g := ih (hD.shorten k.le_succ)
      intro b hb
      refine deep_succ.mpr ⟨(deep_succ.mp (hx b hb)).1, ?_⟩
      simpa using (g.error hb).add (hD b hb)

lemma good_iff :
    t.Good M k x ↔ ∀ i < k, t.Good M 1 (D^[i] x) := by
  induction k generalizing x with
  | zero =>
    exact ⟨fun _ i hi => by omega, fun _ _ _ => deep_empty⟩
  | succ k ih =>
    rw [good_succ, ih]
    constructor
    · rintro ⟨h,g⟩ (_|i) hi
      · exact h
      · exact g i (by omega)
    · exact fun h => ⟨h 0 (by omega), fun i hi => h (i+1) (by omega)⟩

variable (t) {α : Type} (σ : M.Symbol α)

lemma const (r : Ainf p) :
    t.Good M k (σ.wval (fun _ => r)) := by
  change t.Good M k (σ.wval (algebraMap _ _ r))
  rw [AlgHom.commutes]
  exact t.scalar M r

def goodRing (k : ℕ) : Subring (α → Ainf p) where
  carrier := {f | t.Good M k (σ.wval f)}
  zero_mem' := t.const σ 0
  one_mem' := t.const σ 1
  add_mem' := by simp only [Set.mem_ofPred_eq, map_add]; exact fun hf hg => hf.add hg
  neg_mem' := by
    simp only [Set.mem_ofPred_eq, map_neg]
    exact fun hf => (t.filtered M k).neg (h:=0) hf
  mul_mem' := by simp only [Set.mem_ofPred_eq, map_mul]; exact fun hf hg => hf.mul hg

variable [Finite α]

lemma readout (x : α → ℤ)
    (hx : t.Good M k (σ.wval (fun a => (x a : Ainf p))))
    (f : α → Ainf p) (hf : ∀ i j, x i ≡ x j [ZMOD (p.val:ℤ)^k] → f i = f j) (n : ℕ) :
    t.Good M n (σ.wval f) := by
  rw [good_iff]
  intro m _
  rw [← σ.wval_iter]
  apply interpolate (t.goodRing σ 1) (fun _ => t.const σ _)
  intro i j h
  obtain ⟨l,hl,u⟩ := digit_separate
    (show ¬ x i ≡ x j [ZMOD (p.val:ℤ)^k] from fun e => h (congrArg _ (hf i j e)))
  refine ⟨fun a => D^[l] (x a:Ainf p), ?_, u⟩
  change t.Good ..
  rw [σ.wval_iter]
  exact good_iff.mp hx l hl

lemma bit (x : α → ℤ)
    (hx : t.Good M k (σ.wval (fun a => (x a : Ainf p))))
    (z : α → Bool) (hz : ∀ i j, x i ≡ x j [ZMOD (p.val:ℤ)^k] → z i = z j)
    {U} (hu : IsCell U) (hb : 0 < b) (h : U ⊆ t.high b) :
    ‖M.act.e F U (σ.val (fun i => if z i then 1 else 0))‖ ≤ Real.exp (-b) := by
  let f : α → Ainf p := fun i => if z i then 1 else 0
  have hf := t.readout σ x hx f (fun i j h => by simp [f, hz i j h])
  have g (n) : Deep n b (M.wact.e F U (σ.wval f)) := by
    rw [← M.wact.e_subset F hu (t.hc hb) h]
    exact Model.deep_e F U (hf n b hb)
  have a := norm_le_of_deep g
  rw [M.ghost_e F hu, zpow_zero, one_smul, σ.ghost_wval] at a
  simpa [f, apply_ite] using a

end Tail
end OAI.NumberTheory.BSD.RADCOM.Dusk.Inner
