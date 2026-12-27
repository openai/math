module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Series.Batch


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
variable {X Y Z : C} {A : Act σ X} {B : Act σ Y}

namespace Series

open Polar
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Tree (Path)
open scoped BigOperators

variable {S : Series σ} {m : Mass C} {T : Subobject X}

private lemma spill (t : m.Finite X) {f : X ⟶ Y} [Epi f] {U V} (h : Subobject.MapsTo f U V)
    {p} (hp : p ∈ Set.Icc (0:ℝ) 1) (u : m.size U = p * m X) :
    p * m Y - v p * m X ≤ m.size V := by
  rcases min_le_iff.mp (min_le_v hp) with e|e
  · apply le_trans _ (m.size_nonneg V)
    exact sub_nonpos.mpr (mul_le_mul e (t.le_epi f) (m.nonneg _) (v_nonneg _))
  · linarith [(t.quot U).le_epi h.quot, t.val_sub U, (t.epi f).val_sub V,
      mul_le_mul_of_nonneg_right hp.2 (m.nonneg Y),
      mul_le_mul_of_nonneg_right e (m.nonneg X)]

variable [Uncountable I] [S.Bond C]

namespace Batch.Common

variable {d : ℕ} {G : S.Batch m A d}
variable (k : ∀ i, A.Inv (G.b i).s T)
variable {j a} (h : G.Common j a)
include k h

private lemma bound_tree :
    (G.grid j).n * (a.p * m T.quot - (9/10)^d * m X) ≤
      𝔼 i, m.size (G.leaf (A.quot T) j .bd i) := by
  let g := G.grid j
  let Q := G.result (A.quot T) j .bd
  have maps (x) : Subobject.MapsTo (g.map T.proj) (G.result A j .bd x) (Q x) := by
    refine Tree.rel _ (fun u v => u.inf v) (fun u v => u.sup v) (fun i => ?_) x
    exact ((G.axis j i).along _).maps (S.push_bd_quot (k i) _).le
  have s (x) : z a.p x * (g.n * m T.quot) - v (z a.p x) * (g.n * m X) ≤ m.size (Q x) := by
    rw [← m.tray, ← m.tray]
    have := (g.uniform T.proj).epi
    exact spill (G.ex.fin.tray g) (maps x) (z_mem h.interval x)
      (by rw [m.tray]; exact h.size ..)
  rw [← Tree.mean _ ((G.ex.fin.quot T).tray g).size_modular]
  apply le_trans _ (Finset.expect_le_expect fun x _ => s x)
  rw [Finset.expect_sub_distrib, ← Finset.expect_mul, ← Finset.expect_mul, mean_z]
  linarith [mul_le_mul_of_nonneg_right (polar h.interval d)
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) g.n) (m.nonneg X))]

private lemma bound :
    a.n * (a.p * m T.quot - (9/10)^d * m X) ≤
      𝔼 i, m.size (S.bd (G.b i) (A.quot T) j) :=
  h.readout (bound_tree k h) (fun _ => m.size_cut ..) (fun _ _ => m.size_nonneg _)

private lemma two {a'} (h' : G.Common (j+1) a') :
    S.f m (A.quot T) j ≤ (9/10)^d * ((a.n : ℝ) + a'.n) * m X := by
  obtain ⟨i⟩ := (inferInstance : Nonempty (Path d))
  have balance : a.p * a.n + a'.p * a'.n = (a.n : ℝ) := by
    rw [← h.frac i, ← h.n i, ← h'.frac i, ← h'.n i,
      ← G.ex.alt_frac G.pos (G.atB i), ← G.ex.alt_frac G.pos (G.atB i), S.alt_succ]
    push_cast
    ring
  let u j i := m.size (S.bd (G.b i) (A.quot T) j)
  have e (i) : u j i + u (j+1) i = a.n * m T.quot - S.f m (A.quot T) j := by
    have v := (G.atB i).quot (k i)
    have y := G.ex.fin.quot T
    rw [← h.n i]
    unfold u
    linarith [S.size_cyc m v y j, S.size_next m v y j]
  have l := add_le_add (bound k h) (bound k h')
  rw [← Finset.expect_add_distrib,
    Finset.expect_congr rfl (fun i _ => e i), Fintype.expect_const] at l
  linarith [congrArg (· * m T.quot) balance]

end Batch.Common

namespace Exact

open scoped ENNReal

theorem quot (ex : S.Exact m A) (k : A.Inv ∅ T) : S.Exact m (A.quot T) := by
  have v := ex.valid.quot k
  have y := ex.fin.quot T
  rcases (m.nonneg X).eq_or_lt with h|pos
  · apply S.exact_of_zero m v
    have hq := m.ext.len_quot_le T
    rw [←ex.fin.ofReal, ←h, ENNReal.ofReal_zero] at hq
    exact nonpos_iff_eq_zero.mp hq
  refine ⟨v,y,fun j => ?_⟩
  obtain ⟨⟨a,a'⟩,h⟩ : ∃ q : Profile × Profile, ∃ᶠ b in fresh I,
      S.profile b j = q.1 ∧ S.profile b (j+1) = q.2 :=
    frequently_countable (Eventually.of_forall (fun _ => ⟨(_, _), rfl, rfl⟩)).frequently
  have le : S.f m (A.quot T) j ≤ 0 := by
    have t := (decay.mul_const ((a.n : ℝ) + a'.n)).mul_const (m X)
    rw [zero_mul,zero_mul] at t
    refine ge_of_tendsto' t fun d => ?_
    obtain ⟨G,g⟩ := ex.sample pos (h.and_eventually k.often) d
    exact Batch.Common.two (G := G) (fun i => (g i).2) (fun i => (g i).1.1) (fun i => (g i).1.2)
  obtain ⟨b,hb⟩ := v.often.exists
  rw [S.van_iff m hb y, S.size_cyc m hb y, le.antisymm (S.f_nonneg ..), add_zero]

variable {D : Act σ Z}

theorem sub (ex : S.Exact m A) (k : A.Inv ∅ T) : S.Exact m (A.sub T) :=
  .left k.short ex (ex.quot k)

theorem good (ex : S.Exact m A) (k : A.Inv ∅ T) : S.Good m A T :=
  ⟨k,ex.sub k⟩

theorem grade (ex : S.Exact m A) {U} (k : A.Inv ∅ T) (l : A.Inv ∅ U) (e : T ≤ U) :
    S.Exact m (A.grade T U) :=
  .right (k.short_grade l e) (ex.sub k) (ex.sub l)

lemma epi (ex : S.Exact m A) {f : X ⟶ Y} [Epi f] (hf : A.Eqv B ∅ f) :
    S.Exact m B := by
  obtain ⟨_,e⟩ := hf.iso_epi rfl
  exact (ex.quot hf.kernel).iso e

lemma ends (ex : S.Exact m B) (h : A.Short B D) :
    S.Exact m A ∧ S.Exact m D := by
  obtain ⟨_,_,_,g,h'⟩ := h.ses
  have := h'.epi
  exact ⟨left h ex (ex.epi g), ex.epi g⟩

lemma mono (ex : S.Exact m B) {f : X ⟶ Y} [Mono f] (hf : A.Eqv B ∅ f) :
    S.Exact m A := by
  refine (ex.ends (.of hf hf.image.proj ⟨?_,inferInstance,inferInstance⟩)).1
  rw [pair_iff, Subobject.kernel_proj]

end Exact
end Series
end BSD.P3.Global

end OAI.NumberTheory.BirchSwinnertonDyer
