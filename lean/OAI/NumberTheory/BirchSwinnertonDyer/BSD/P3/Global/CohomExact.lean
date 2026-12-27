module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Cycles
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Mass
import OAI.NumberTheory.BirchSwinnertonDyer.ComplexesSES

/-!
# Exactness in a length
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits

namespace BSD.P3.Global

open SharedCat Filter
attribute [local instance] Abelian.hasFiniteBiproducts
open scoped ENNReal

variable {I : Type} {R : Type*} [Ring R] {σ : Supports I R}
variable {C : Type*} [Category* C] [Abelian C]
variable {X Y Z : C}
variable {A : Act σ X} {B : Act σ Y} {D : Act σ Z}
variable {s : Set I} {b : Block I}

namespace Act.Short

variable {m : Mass C}

theorem length (h : A.Short B D) (m : Mass C) : m.ext Y = m.ext X + m.ext Z := by
  obtain ⟨_,_,_,_,e⟩ := h.ses
  exact len_ses _ e

theorem finite (h : A.Short B D) : m.Finite Y ↔ m.Finite X ∧ m.Finite Z := by
  simp only [Mass.Finite, h.length, ENNReal.add_ne_top]

theorem mass (h : A.Short B D) (hy : m.Finite Y) : m Y = m X + m Z :=
  hy.val_eq_add (h.length m)

end Act.Short

namespace Series

variable (S : Series σ) (m : Mass C)

theorem eval_ses {U V W : RObj (σ.R b.s) C} (f : U ⟶ V) (g : V ⟶ W)
    (h : IsSES f.hom g.hom) :
    IsSES ((S.eval b).map f) ((S.eval b).map g) :=
  IsSES.of_f fun j =>
    (matches_amap (S.index b j) f.hom).ses (matches_amap _ g.hom) h

/-- Cohomology length. -/
def fExt (A : Act σ X) (j : ℤ) : ℝ≥0∞ := m.ext (S.coh A j)

/-- Cohomology length, as a real number. -/
def f (A : Act σ X) (j : ℤ) : ℝ := m (S.coh A j)

theorem f_real (A : Act σ X) (j) : S.f m A j = (S.fExt m A j).toReal := m.real_eq _
theorem f_nonneg (A : Act σ X) (j) : 0 ≤ S.f m A j := m.nonneg _

structure Les (A : Act σ X) (B : Act σ Y) (D : Act σ Z) : Prop where
  left (j) : S.fExt m A j ≤ S.fExt m D (j-1) + S.fExt m B j
  mid (j) : S.fExt m B j ≤ S.fExt m A j + S.fExt m D j
  right (j) : S.fExt m D j ≤ S.fExt m B j + S.fExt m A (j+1)

structure Exact (A : Act σ X) : Prop where
  valid : A.Valid ∅
  fin : m.Finite X
  van (j) : S.fExt m A j = 0

variable [Uncountable I] [S.Bond C]

theorem fExt_H (h : A.Valid b.s) (j) :
    S.fExt m A j = m.ext ((S.H b j).obj h.obj) :=
  m.ext.len_iso (S.cohIso h j)

theorem les (h : A.Short B D) (t : B.Valid ∅) : S.Les m A B D := by
  obtain ⟨_,_,hf,hg,k⟩ := h.ses
  obtain ⟨b,t',hf',hg'⟩ := (t.often.and (hf.often.and hg.often)).exists
  have := k.mono
  have := k.epi
  have a := hf'.valid_src t'
  have d := hg'.valid_tgt t'
  have l := S.eval_ses (hf'.hom a t') (hg'.hom t' d) k
  constructor <;> intro j <;> rw [S.fExt_H m a, S.fExt_H m t', S.fExt_H m d]
  · exact m.ext.len_le_of_exact (l.exact₁' (j-1) j (sub_add_cancel ..)).exact
  · exact m.ext.len_le_of_exact (l.exact₂ j).exact
  · exact m.ext.len_le_of_exact (l.exact₃ j).exact

theorem fExt_plus (a : A.Valid ∅) (t : B.Valid ∅) (j) :
    S.fExt m (A.plus B) j = S.fExt m A j + S.fExt m B j :=
  (m.ext.len_iso (S.coh_plus a t j).some).trans (m.ext.len_biprod ..)

theorem fExt_iso (a : A.Valid ∅) {i : X ≅ Y} (hi : A.Eqv B ∅ i.hom) (j) :
    S.fExt m A j = S.fExt m B j :=
  m.ext.len_iso (S.coh_iso a hi j).some

variable {ι : Type} [Fintype ι] {r : Rows ι X Y}

theorem fExt_rows (a : A.Valid ∅) (t : B.Valid ∅) (h : r.Aligns A B ∅) (j) :
    S.fExt m A j = Fintype.card ι * S.fExt m B j := by
  rw [←nsmul_eq_mul]
  exact (m.ext.len_iso (S.coh_rows a t h j).some).trans (len_rows _ (std ..))

theorem fExt_piece (h : A.Valid b.s) (j) :
    S.fExt m A j = m.ext (S.piece b A j) :=
  m.ext.len_iso (S.coh_piece h j).some

theorem cyc_length (h : A.Valid b.s) (j) :
    m.ext.size (S.cyc b A j) = m.ext.size (S.bd b A j) + S.fExt m A j := by
  rw [S.fExt_piece m h]; exact (S.short_co h j).length m

theorem fExt_le (h : A.Valid b.s) (j) : S.fExt m A j ≤ S.n b j * m.ext X := by
  rw [n, ←nsmul_eq_mul, ←len_rows m.ext (S.row b X j)]
  apply le_trans _ (m.ext.size_le_len (S.cyc b A j))
  rw [S.cyc_length m h]
  exact le_add_self

theorem fExt_below (h : A.Valid ∅) {j} (hj : ∀ b, j < S.lo b) : S.fExt m A j = 0 := by
  obtain ⟨_,a⟩ := h.often.exists
  simpa [S.n_below _ (hj _)] using S.fExt_le m a j

theorem exact_of_zero (h : A.Valid ∅) (e : m.ext X = 0) : S.Exact m A := by
  obtain ⟨_,a⟩ := h.often.exists
  refine ⟨h, by simp [Mass.Finite, e], fun j => ?_⟩
  simpa [e] using S.fExt_le m a j

namespace Exact

variable {S m}

theorem iso (p : S.Exact m A) {i : X ≅ Y} (hi : A.Eqv B ∅ i.hom) : S.Exact m B :=
  ⟨hi.valid_tgt p.valid, p.fin.epi i.hom, fun j =>
    (S.fExt_iso m p.valid hi j).symm.trans (p.van j)⟩

theorem plus (p : S.Exact m A) (q : S.Exact m B) : S.Exact m (A.plus B) :=
  ⟨p.valid.plus q.valid, p.fin.biprod q.fin, fun j => by
    rw [S.fExt_plus m p.valid q.valid, p.van, q.van, add_zero]⟩

theorem rows (p : S.Exact m B) (a : A.Valid ∅) (h : r.Aligns A B ∅) : S.Exact m A :=
  ⟨a, p.fin.rows r, fun j => by rw [S.fExt_rows m a p.valid h, p.van, mul_zero]⟩

theorem array (p : S.Exact m A) (c : Tray C) : S.Exact m (A.array c) :=
  p.rows (p.valid.array c) (A.align_array ..)

theorem pow (p : S.Exact m A) (κ : Type) [Fintype κ] : S.Exact m (A.pow κ) :=
  p.array (.of κ)

theorem step (p : S.Exact m A) (b j) : S.Exact m (S.step b A j) :=
  p.pow _

theorem left (h : A.Short B D) (p : S.Exact m B) (q : S.Exact m D) :
    S.Exact m A :=
  ⟨h.left p.valid, (h.finite.mp p.fin).1, fun j => by
    simpa [q.van, p.van] using (S.les m h p.valid).left j⟩

theorem mid (h : A.Short B D) (t : B.Valid ∅) (p : S.Exact m A) (q : S.Exact m D) :
    S.Exact m B :=
  ⟨t, h.finite.mpr ⟨p.fin,q.fin⟩, fun j => by
    simpa [q.van, p.van] using (S.les m h t).mid j⟩

theorem right (h : A.Short B D) (p : S.Exact m A) (q : S.Exact m B) :
    S.Exact m D :=
  ⟨h.right q.valid, (h.finite.mp q.fin).2, fun j => by
    simpa [q.van, p.van] using (S.les m h q.valid).right j⟩

theorem piece_van (p : S.Exact m A) (h : A.Valid b.s) (j) :
    m.ext (S.piece b A j) = 0 := by
  rw [←S.fExt_piece m h, p.van]

theorem co (p : S.Exact m A) (h : A.Valid b.s) (j) : S.Exact m (S.co b A j) :=
  S.exact_of_zero m (S.valid_co₀ h j) (p.piece_van h j)

end Exact

@[elab_as_elim]
theorem up_induction (lo : ℤ) {P : ℤ → Prop} (base : ∀ j < lo, P j)
    (step : ∀ j, P j → P (j+1)) (j) : P j := by
  refine Int.inductionOn' j (lo-1) (base _ (by omega)) (fun k _ => step k)
    (fun k hk _ => base _ (by omega))

omit [Uncountable I] [S.Bond C] in
theorem len_term (b X j) : m.ext (S.term b X j) = S.n b j * m.ext X := by
  rw [n, ←nsmul_eq_mul]; exact len_rows _ (S.row ..)

omit [Uncountable I] [S.Bond C] in
theorem mass_term (b X j) : m (S.term b X j) = S.n b j * m X :=
  m.rows (S.row ..)

omit [Uncountable I] [S.Bond C] in
theorem bd_below (b : Block I) (A : Act σ X) {j} (hj : j < S.lo b) :
    m.ext.size (S.bd b A j) = 0 := by
  have h := m.ext.size_le_len (S.bd b A j)
  simpa [S.len_term, S.n_below b hj] using h

namespace Exact

variable {S m}

theorem onBd (p : S.Exact m A) (h : A.Valid b.s) (j) : S.Exact m (S.onBd b A j) := by
  have v := fun j => (p.step b j).valid
  induction j using up_induction (S.lo b) with
  | base j hj =>
    exact S.exact_of_zero m ((v j).sub (S.inv_bd₀ h j)) (S.bd_below m b A hj)
  | step j ih =>
    have k := mid (S.short_co h j) ((v j).sub (S.inv_cyc₀ h j)) ih (p.co h j)
    exact right (S.short_next h j) k (p.step b j)

theorem onCyc (p : S.Exact m A) (h : A.Valid b.s) (j) : S.Exact m (S.onCyc b A j) :=
  mid (S.short_co h j) ((p.step b j).valid.sub (S.inv_cyc₀ h j)) (p.onBd h j) (p.co h j)

end Exact

/-- Alternating sum of preceding multiplicities. -/
def alt (b : Block I) (j : ℤ) : ℤ :=
  if _ : S.lo b < j then S.n b (j-1) - alt b (j-1) else 0
termination_by (j-S.lo b).toNat
decreasing_by omega

omit [Uncountable I] [S.Bond C] in
theorem alt_succ (b : Block I) (j) : S.alt b (j+1) = S.n b j - S.alt b j := by
  rw [alt]
  split
  · rw [add_sub_cancel_right]
  · rw [S.n_below b (by omega), alt, _root_.dite_eq_right (by omega)]
    simp

omit [Uncountable I] [S.Bond C] in
theorem size_next (h : A.Valid b.s) (hx : m.Finite X) (j) :
    m.size (S.cyc b A j) + m.size (S.bd b A (j+1)) = S.n b j * m X := by
  rw [←S.mass_term]
  exact ((S.short_next h j).mass (hx.rows (S.row ..))).symm

theorem size_cyc (h : A.Valid b.s) (hx : m.Finite X) (j) :
    m.size (S.cyc b A j) = m.size (S.bd b A j) + S.f m A j := by
  exact ((hx.rows (S.row b X j)).sub (S.cyc b A j)).val_eq_add (S.cyc_length m h j)

theorem van_iff (h : A.Valid b.s) (hx : m.Finite X) (j) :
    S.fExt m A j = 0 ↔ m.size (S.cyc b A j) = m.size (S.bd b A j) := by
  rw [m.size_eq, m.size_eq]
  have hf := hx.rows (S.row b X j)
  rw [ENNReal.toReal_eq_toReal_iff', S.cyc_length m h]
  swap; exact hf.sub _
  swap; exact hf.sub _
  rw [←ENNReal.add_right_inj (hf.sub (S.bd b A j)).ne_top, add_zero]; rfl

namespace Exact

variable {S m}

theorem size_cyc (p : S.Exact m A) (h : A.Valid b.s) (j) :
    m.size (S.cyc b A j) = m.size (S.bd b A j) :=
  (S.van_iff m h p.fin j).mp (p.van j)

theorem size_bd (p : S.Exact m A) (h : A.Valid b.s) (j) :
    m.size (S.bd b A j) = S.alt b j * m X := by
  induction j using up_induction (S.lo b) with
  | base j hj =>
    rw [m.size_eq, S.bd_below m b A hj, alt, _root_.dite_eq_right (by omega)]
    simp
  | step j ih =>
    have q := S.size_next m h p.fin j
    rw [p.size_cyc h, ih] at q
    rw [S.alt_succ]
    push_cast
    linarith

theorem size_probe (p : S.Exact m A) (h : A.Valid b.s) (j z) :
    m.size (S.probe b A j z) = S.alt b j * m X := by
  cases z
  · exact p.size_bd h j
  · exact (p.size_cyc h j).trans (p.size_bd h j)

end Exact

/-- The expected cycle or boundary proportion. Defined even for empty terms. -/
def frac (b : Block I) (j : ℤ) : ℝ := (S.alt b j : ℝ) / S.n b j

namespace Exact

variable {S m}

theorem size_frac (p : S.Exact m A) (h : A.Valid b.s) (j z) :
    m.size (S.probe b A j z) = S.frac b j * (S.n b j * m X) := by
  by_cases hn : S.n b j = 0
  · apply le_antisymm
    · apply ((p.fin.rows (S.row b X j)).size_le _).trans
      rw [m.rows (S.row b X j), ←n, hn]
      simp
    · simpa [hn] using m.size_nonneg (S.probe b A j z)
  · rw [p.size_probe h, frac, ←mul_assoc, div_mul_cancel₀ _ (by exact_mod_cast hn)]

theorem alt_mem (p : S.Exact m A) (hx : 0 < m X) (h : A.Valid b.s) (j) :
    (S.alt b j : ℝ) ∈ Set.Icc 0 (S.n b j : ℝ) := by
  constructor <;> rw [←mul_le_mul_iff_left₀ hx, ←p.size_bd h]
  · rw [zero_mul]
    exact m.size_nonneg _
  · rw [←S.mass_term]
    exact (p.fin.rows (S.row ..)).size_le _

theorem alt_frac (p : S.Exact m A) (hx : 0 < m X) (h : A.Valid b.s) (j) :
    (S.alt b j : ℝ) = S.frac b j * S.n b j := by
  apply mul_right_cancel₀ hx.ne'
  simpa [mul_assoc, probe, p.size_bd h] using p.size_frac h j .bd

theorem frac_mem (p : S.Exact m A) (hx : 0 < m X) (h : A.Valid b.s) (j) :
    S.frac b j ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨lo,hi⟩ := p.alt_mem hx h j
  exact ⟨div_nonneg lo (by positivity), div_le_one_of_le₀ hi (by positivity)⟩

end Exact

end Series

/-! ## Cuts for the independence induction -/
namespace Series

variable (S : Series σ) (m : Mass C)

/-- Good cuts for polarization. -/
structure Good (A : Act σ X) (T : Subobject X) : Prop where
  inv : A.Inv ∅ T
  ac : S.Exact m (A.sub T)

variable {S m} {T U : Subobject X}
variable [Uncountable I] [S.Bond C]

theorem Good.inf_iff (p : S.Good m A T) (q : S.Good m A U) :
    S.Good m A (T ⊓ U) ↔ S.Good m A (T ⊔ U) := by
  have h := p.inv.short_sub_lattice q.inv
  have g := p.ac.plus q.ac
  exact ⟨fun r => ⟨p.inv.sup q.inv, .right h r.ac g⟩,
    fun r => ⟨p.inv.inf q.inv, .left h g r.ac⟩⟩

theorem Good.push {f : X ⟶ Y} [Mono f] (p : S.Good m A T) (hf : A.Eqv B ∅ f) :
    S.Good m B (T.push f) := by
  have k := p.inv.push hf
  have t : Subobject.MapsTo f T (T.push f) := le_rfl
  have := t.epi_restrict_iff.mpr rfl
  have := isIso_of_mono_of_epi t.restrict
  exact ⟨k, p.ac.iso (i := asIso t.restrict) (hf.restrict p.inv k t)⟩

theorem Good.rows (p : S.Good m A T) {ι : Type} [Fintype ι] {r : Rows ι Y X}
    (v : B.Valid ∅) (h : r.Aligns B A ∅) : S.Good m B (r.cut T) :=
  ⟨h.cut p.inv, p.ac.rows (v.sub (h.cut p.inv)) (h.sub p.inv)⟩

theorem Good.smaller (p : S.Good m A T) (k : A.Inv ∅ U)
    (e : U ≤ T) (hm : m.size U = m.size T) : S.Good m A U := by
  have g := k.short_grade p.inv e
  refine ⟨k, .left g p.ac (S.exact_of_zero m (g.right p.ac.valid) ?_)⟩
  rw [← (g.finite.mp p.ac.fin).2.ofReal]
  change m U = m T at hm
  have a := g.mass p.ac.fin
  rw [show m (U.grade T) = 0 by linarith, ENNReal.ofReal_zero]

theorem Exact.probe_good (p : S.Exact m A) (h : A.Valid b.s) (j z) :
    S.Good m (S.step b A j) (S.probe b A j z) := by
  refine ⟨S.inv_probe₀ h j z, ?_⟩
  cases z
  · exact p.onBd h j
  · exact p.onCyc h j

end Series

end BSD.P3.Global

end OAI.NumberTheory.BirchSwinnertonDyer
