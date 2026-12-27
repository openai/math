module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Restrict
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Stairs


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits

namespace BSD.P3.Global

open SharedCat Filter
attribute [local instance] Abelian.hasFiniteBiproducts

variable {I : Type} {R : Type*} [Ring R] {σ : Supports I R}
variable {C : Type*} [Category* C] [Abelian C]
variable {t : Stats C} {n : ℕ}

/-- Replicate along a new index, then insert a test along that
index (replicated along the old tray). -/
def Stair.advance {X : C} (c : Tray C) (F : Stair n (c.obj X))
    {ι : Type} [Fintype ι] (U : Subobject (arr X ι)) :
    Stair (n+1) ((c.next ι).obj X) :=
  (F.multi (std _ ι)).test (((c.rows X).cols ι).cut U)

namespace Stair

variable {X Y : C} {c : Tray C} {F : Stair n (c.obj X)}
variable {ι : Type} [Fintype ι] {U : Subobject (arr X ι)}

lemma advance_le {G : Stair n (c.obj X)} (h : ∀ i, F i ≤ G i)
    {V} (e : U ≤ V) (i) : F.advance c U i ≤ G.advance c V i := by
  cases i with
  | zero => simp
  | succ i =>
    simp only [advance, test_succ, multi_apply]
    exact sup_le_sup ((std ..).cut_mono (h _)) (inf_le_inf
      ((std ..).cut_mono (h _)) (((c.rows _).cols _).cut_mono e))

lemma braid_old {G : Stair n (c.obj X)} (h : ∀ i, F (i+1) ≤ G i)
    (i) : F.advance c U (i+1) ≤ G.advance c U i := by
  cases i with
  | zero => simp
  | succ i =>
    simp only [advance, test_succ, multi_apply]
    exact sup_le_sup ((std ..).cut_mono (h _)) (inf_le_inf
      ((std ..).cut_mono (h _)) le_rfl)

lemma braid_new {V} (i) : F.advance c U (i+1) ≤ F.advance c V i := by
  cases i with
  | zero => simp
  | succ i =>
    simp only [advance, test_succ, multi_apply]
    exact (sup_le ((std ..).cut_mono (F.step _)) inf_le_left).trans le_sup_left

lemma advance_total {m : Mass C} (hf : m.Finite X) :
    (F.advance c U).total m.size =
      Fintype.card ι * F.total m.size + c.n * m.size U := by
  erw [advance, mass_test _ _ ((hf.tray c).rows (std ..)), mass_multi, Mass.size_cut]

def Tail (A : Act σ X) (c : Tray C) (G : Stair n (c.obj X)) :=
  ∀ i, (A.array c).Inv ∅ (G i)

lemma tail_start {A : Act σ X} : Tail A c (start _) := by
  intro i
  rw [start_apply]
  split
  · exact .top
  · exact .bot

lemma Tail.advance {A : Act σ X} {T : RTests σ} {l : T.L} (h : Tail A c F)
    (hx : A.Valid (T.b l).s) (P) :
    Tail A (c.next _) (F.advance c (T.patch l P A)) := by
  rw [Stair.advance, ← T.patch_array]
  intro i
  cases i with
  | zero => rw [top]; exact .top
  | succ i =>
    exact ((h (i+1)).cut _).sup (((h i).cut _).inf (RTests.patch_inv (hx.array c) P))

end Stair

namespace RTests

/-- A list of n test labels; index 0 tested last. -/
structure Tape (T : RTests σ) (n : ℕ) where
  at' : Fin n → T.L

namespace Tape

variable {T : RTests σ}

instance : CoeFun (T.Tape n) (fun _ => Fin n → T.L) := ⟨at'⟩

abbrev tail (L : T.Tape (n+1)) : T.Tape n := ⟨fun i => L i.succ⟩

variable {X : C}

variable (C) in
def tray : {n : ℕ} → T.Tape n → Tray C
  | 0, _ => .unit C
  | _+1, L => (tray L.tail).next (T.out (L 0))

abbrev Tests (L : T.Tape n) (X : C) :=
  (i : Fin n) → Subobject (arr X (T.out (L i)))

def run : {n : ℕ} → (L : T.Tape n) → L.Tests X → Stair n ((L.tray C).obj X)
  | 0, _, _ => .start _
  | _+1, L, U => Stair.advance _ (run L.tail (fun i => U i.succ)) (U 0)

variable {L : T.Tape n} {U V : L.Tests X}

lemma mono (h : ∀ i, U i ≤ V i) (j) : L.run U j ≤ L.run V j := by
  induction n generalizing j with
  | zero => exact le_rfl
  | succ n ih =>
    exact Stair.advance_le (ih (L := L.tail) (fun i => h i.succ)) (h 0) j

lemma braid (k : Fin n) (h : ∀ i, i ≠ k → U i = V i) (j) :
    L.run U (j+1) ≤ L.run V j := by
  induction n generalizing j with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    rw [run, run]
    cases k using Fin.cases with
    | zero =>
      simp_rw [fun i => h i.succ (Fin.succ_ne_zero i)]
      exact Stair.braid_new _
    | succ k =>
      rw [h 0 (Fin.succ_ne_zero k).symm]
      exact Stair.braid_old (ih k (fun i ne => h _ (by simpa))) _

lemma loss {m : Mass C} (hf : m.Finite X) {ε : ℝ}
    (h : ∀ i, m.size (V i) - m.size (U i) ≤ T.N (L i) * ε) :
    (L.run V).total m.size - (L.run U).total m.size ≤ (L.tray C).n * (ε*n) := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    let a (Z : L.Tests X) :=
      Stair.advance _ (L.tail.run fun i => Z i.succ) (Z 0)
    change (a V).total m.size - (a U).total m.size ≤ _
    unfold a
    rw [Stair.advance_total hf, Stair.advance_total hf,
      add_sub_add_comm, ← mul_sub, ← mul_sub]
    refine (add_le_add
      (mul_le_mul_of_nonneg_left (ih (L := L.tail)
        (U := fun i => U i.succ) (V := fun i => V i.succ) (fun i => h i.succ)) (by positivity))
      (mul_le_mul_of_nonneg_left (h 0) (by positivity))).trans_eq ?_
    rw [tray, Tray.n_next]
    unfold N Tray.n
    push_cast; ring

variable (L)

def tests (A : Act σ X) (P : Fin n → Tiling T.d) : L.Tests X :=
  fun i => T.patch (L i) (P i) A

def stairs (A : Act σ X) (P : Fin n → Tiling T.d) :=
  L.run (L.tests A P)

lemma positive (h : ∀ i, 1 ≤ (T.N (L i) : ℝ)) :
    0 < ((L.tray C).n : ℝ) := by
  induction n with
  | zero => simp [tray]
  | succ n ih =>
    rw [tray, Tray.n_next, Nat.cast_mul]
    exact mul_pos (zero_lt_one.trans_le (h 0)) (ih L.tail (fun i => h i.succ))

end Tape

def bMean (T : RTests σ) (l : T.L) := T.β l / T.N l

namespace Tape

variable {T : RTests σ} (L : T.Tape n)

def μ := ∑ i, T.bMean (L i)

def center (P : Fin n → Tiling T.d) :=
  ∑ i, (P i).vol * T.bMean (L i)

end Tape
end RTests

namespace Clash

variable (D : Clash σ t)

/-- Basic conditions on individual selection. -/
structure Fit (a : ℝ) (l : D.T.L) : Prop where
  eqv : D.src.Eqv D.tgt (D.T.b l).s D.U.proj
  width : 1 ≤ (D.T.N l : ℝ)
  scale : D.c = D.T.N l * (4*a)
  lo : 4*a ≤ D.T.bMean l
  hi : D.T.bMean l ≤ 1

variable {a : ℝ}

lemma fit [Uncountable I] :
    ∀ᶠ l in D.T.labels, D.c = D.T.N l * (4*a) → D.Fit a l := by
  filter_upwards [D.lower, D.T.tendsto.eventually D.eqv.often] with l hlo he e
  have hn := D.distinguished.pos.trans_le (hlo.trans (D.beta_le l))
  exact ⟨he, by exact_mod_cast (Nat.succ_le_of_lt (Nat.cast_pos.mp hn)), e,
    (le_div_iff₀' hn).mpr (e ▸ hlo), (div_le_one hn).mpr (D.beta_le l)⟩

structure Selected (a : ℝ) (L : D.T.Tape n) : Prop where
  pos : 0 < a
  inj : Function.Injective L
  fit (i) : D.Fit a (L i)
  calm (P) : (L.stairs D.src P).Calm t.r (L.center P)
  light (P) : (L.stairs D.tgt P).Light t.e (L.μ - 4*a*n)

variable {D} {L : D.T.Tape n}

lemma Selected.tail {X : C} (A : Act σ X)
    (h : ∀ i, A.Valid (D.T.b (L i)).s) (P) :
    Stair.Tail A (L.tray C) (L.stairs A P) := by
  induction n with
  | zero => exact Stair.tail_start
  | succ n ih =>
    exact (ih (L := L.tail) (fun i => h i.succ) (fun i => P i.succ)).advance (h 0) (P 0)

lemma Fit.valid {l} (h : D.Fit a l) : D.tgt.Valid (D.T.b l).s :=
  h.eqv.valid_tgt (Act.valid_full ..)

lemma Fit.beta {l} (h : D.Fit a l) :
    D.T.β l = D.T.N l * D.T.bMean l :=
  (mul_div_cancel₀ _ (zero_lt_one.trans_le h.width).ne').symm

open RTests

lemma Selected.step [Uncountable I] (h : D.Selected a L) :
    ∀ᶠ l in D.T.labels, D.c = D.T.N l * (4*a) →
      D.Selected a (n := n+1) ⟨Fin.cons l L⟩ := by
  have ps := eventually_countable_forall.mpr (fun P =>
    eventually_countable_forall.mpr (fun i => D.restrict_src
      (tail (L := L) D.src (fun _ => Act.valid_full ..) P i)))
  have pt := eventually_countable_forall.mpr (fun P =>
    eventually_countable_forall.mpr (fun i => D.restrict_tgt
      (tail (L := L) D.tgt (fun i => (h.fit i).valid) P i)))
  filter_upwards [ps,pt,D.fit (a := a), eventually_countable_forall.mpr
      (fun i => D.T.avoid (L i))] with l s t' f ne e
  specialize f e
  refine ⟨h.pos, Fin.cons_injective_iff.mpr
    ⟨fun ⟨i,eq⟩ => ne i eq, h.inj⟩, Fin.cases f h.fit, ?_, ?_⟩
  · intro P
    let Q (i : Fin n) := P i.succ
    rw [Tape.center,Fin.sum_univ_succ,add_comm (_:ℝ)]
    change (Stair.advance _ (L.stairs D.src Q) (D.T.patch l (P 0) D.src)).Calm
      t.r (L.center Q + (P 0).vol * D.T.bMean l)
    rw [Stair.advance, ← D.T.patch_array]
    refine ((h.calm Q).multi _).test (t.fin _) ?_
    intro i
    refine (s Q i (P 0)).trans ?_
    rw [Stair.multi_apply, Mass.size_cut,f.beta]
    unfold N; ring
  · intro P
    let Q (i : Fin n) := P i.succ
    rw [Tape.μ,Fin.sum_univ_succ]
    change (Stair.advance _ (L.stairs D.tgt Q) (D.T.patch l (P 0) D.tgt)).Light
      t.e (D.T.bMean l + L.μ - _)
    let p := D.T.bMean l - 4*a
    have hp : 0 ≤ p := sub_nonneg.mpr f.lo
    have hp' : p ≤ 1 := (sub_le_self _ (by have := h.pos; positivity)).trans f.hi
    rw [Stair.advance, ← D.T.patch_array, show D.T.bMean l + L.μ - 4*a*(n+1 : ℕ)
      = (L.μ - 4*a*n) + p by unfold p; push_cast; ring]
    refine ((h.light Q).multi _).test ((D.fin.tray (L.tray C)).rows
      (std _ (D.T.out l))) hp hp' ?_
    intro i
    refine (t' Q i (P 0)).trans ?_
    rw [Stair.multi_apply, Mass.size_cut, f.beta, e, ← mul_sub]
    refine (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (mul_nonneg (by positivity) hp) (P 0).le)
      (t.e.size_nonneg _)).trans_eq ?_
    unfold N p
    ring

/-- Choose n tests in a given uncountable family of constant width. -/
lemma select [Uncountable I] {p : D.T.L → Prop} (ha : 0 < a)
    (hp : ∃ᶠ l in D.T.labels, D.c = D.T.N l * (4*a) ∧ p l)
    (n : ℕ) : ∃ L : D.T.Tape n, D.Selected a L ∧ ∀ i, p (L i) := by
  induction n with
  | zero =>
    refine ⟨⟨Fin.elim0⟩, ⟨ha, Function.injective_of_subsingleton _, (fun i => Fin.elim0 i), ?_, ?_⟩,
      (fun i => Fin.elim0 i)⟩
    · intro P
      simp only [Tape.center, Finset.univ_eq_empty, Finset.sum_empty]
      exact Stair.calm_start _
    · intro P
      simp only [Tape.μ, Finset.univ_eq_empty, Finset.sum_empty, Nat.cast_zero, mul_zero, sub_zero]
      exact Stair.light_start _
  | succ n ih =>
    obtain ⟨L,h,good⟩ := ih
    obtain ⟨l,⟨e,ok⟩,k⟩ := (hp.and_eventually h.step).exists
    exact ⟨_, k e, Fin.cases ok good⟩

open Real
namespace Selected

lemma lo (h : D.Selected a L) : 4*a*n ≤ L.μ := by
  simpa [Tape.μ,mul_comm] using Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => (h.fit i).lo)

lemma hi (h : D.Selected a L) : L.μ ≤ n := by
  simpa [Tape.μ] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (h.fit i).hi)

lemma center (h : D.Selected a L) {g : ℝ} (hg : 0 ≤ g)
    {P : Fin n → Tiling D.T.d} (hv : ∀ i, 1-g ≤ (P i).vol) :
    L.μ - g*n ≤ L.center P := by
  rw [Tape.μ,Tape.center,mul_comm]
  rw [show (n : ℝ)*g = ∑ _ : Fin n, g by simp, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum (fun i _ => ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hv i)
    (le_trans (by have := h.pos; positivity) (h.fit i).lo))
  linarith only [mul_le_mul_of_nonneg_left (h.fit i).hi hg]

lemma source (h : D.Selected a L) (hn : 0 < n)
    {U : L.Tests D.W.X} {ε g : ℝ} (hg : 0 ≤ g)
    (P : Fin n → Tiling D.T.d) (hv : ∀ i, 1-g ≤ (P i).vol)
    (hu : ∀ i, U i ≤ L.tests D.src P i)
    (loss : ∀ i, t.r.size (L.tests D.src P i) - t.r.size (U i) ≤ D.T.N (L i) * ε)
    {j : ℕ} (hj : j ≤ n) (hi : j ≤ ⌈L.μ - g*n - a*n⌉₊) :
    (L.tray C).n - t.r.size (L.run U j) ≤ (L.tray C).n * ((ε*n + √n)/(a*n)) := by
  rw [← D.width]
  refine (h.calm P).source (t.fin _) (Tape.mono hu) ?_ hn h.pos hj
    (hi.trans (Nat.ceil_mono (sub_le_sub_right (h.center hg hv) _)))
  rw [D.width]
  exact Tape.loss (t.fin _) loss

lemma target (h : D.Selected a L) (ha : a ≤ 1)
    (P : Fin n → Tiling D.T.d) {j : ℕ} (hj : j ≤ n) (hlo : L.μ - 2*a*n ≤ j) :
    t.e.size (L.stairs D.tgt P j) ≤
      (L.tray C).n * (t.e D.U.quot * exp (-(a^2) * n)) := by
  rw [← mul_assoc, ← Mass.tray]
  exact (h.light P).target (D.fin.tray _) h.pos ha hj (by linarith only [hlo])

end Selected
end Clash
end BSD.P3.Global

end OAI.NumberTheory.BirchSwinnertonDyer
