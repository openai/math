module

public import OAI.NumberTheory.BSD.C10.Local.Basic
public import OAI.NumberTheory.BSD.C10.Local.Readout
public import OAI.NumberTheory.BSD.C09.Chart.SubquotPi
public import OAI.NumberTheory.BSD.Cat.Exact
import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.Interval
import OAI.NumberTheory.BSD.Cat.TensPi
import OAI.NumberTheory.BSD.Cat.CutPi
import OAI.NumberTheory.BSD.Cat.Mat.Biproduct
import OAI.NumberTheory.BSD.C10.Local.Noise

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj HeckeWeil.AR

/-! ### Linear syntax testing columns -/

namespace Test

variable {C M : Stage} [M.Full] (F : AddFun C M)

/-- Columns: all coordinates in the given cuts. -/
def cols {ι : Type} [Finite ι] {E : ι → C.Obj}
    (U : ∀ j, (F.obj (E j)).Cut) : (F.obj (C.pi E)).Cut :=
  ⨅ j, (F.map (eval E j)).comap (U j)

/-- Columns meeting permuted columns. -/
def perm {row : Type} [Finite row] {E : row → C.Obj}
    {ι : Type} [Finite ι] (σ : row → Equiv.Perm ι)
    (U V : (F.obj (C.pi E)).Cut) : (F.obj (C.copies ι (C.pi E))).Cut :=
  cols F (fun _ => U) ⊓
    (F.map (ctrlReindex E σ).symm.hom).comap (cols F (fun _ => V))

end Test

variable {C M : Stage} [C.Tensor]

namespace Sites

variable {I : Type} [Finite I]

abbrev extFun (s : Sites C) (θ : I → Θ) : AddFun C C :=
  (s.host θ).tensLeft

namespace Adm

variable [C.Full] {s : Sites C} {ι : Type} [Finite ι]

lemma cols {E : ι → C.Obj} {U : ∀ j, s.Family I (E j)} (h : ∀ j, s.Adm (U j)) :
    s.Adm (fun θ => Test.cols (s.extFun θ) (fun j => U j θ)) :=
  pi_iInf (fun j => (h j).comap _)

lemma perm {row : Type} [Finite row] {E : row → C.Obj}
    {U V : s.Family I (C.pi E)} (h : s.Adm U) (k : s.Adm V) (σ : row → Equiv.Perm ι) :
    s.Adm (fun θ => Test.perm (s.extFun θ) σ (U θ) (V θ)) :=
  (cols (fun _ => h)).inf ((cols (fun _ => k)).comap _)

end Adm
end Sites

/-! ### Relation on cuts -/

structure Mirror (s : Sites C) (I : Type) [Fintype I] (F : AddFun C M) (scale : ℝ) where
  R : {E : C.Obj} → s.Family I E → (F.obj E).Cut → Prop
  bot {E} : R (E := E) ⊥ ⊥
  top {E} : R (E := E) ⊤ ⊤
  inf {E} {U V : s.Family I E} {u v} :
    R U u → R V v → R (U ⊓ V) (u ⊓ v)
  sup {E} {U V : s.Family I E} {u v} :
    R U u → R V v → R (U ⊔ V) (u ⊔ v)
  comap {E D} {U : s.Family I E} {u} (h : R U u) (f : D ⟶ₒ E) :
    R (fun θ => ((s.extFun θ).map f).comap (U θ)) ((F.map f).comap u)
  continuous_len {E} {U : s.Family I E} {u} (h : R U u) :
    Continuous (fun θ => len (U θ))
  len_eq {E} {U : s.Family I E} {u} (h : R U u) :
    len u = s.noise.E (fun θ => len (U θ)) * scale
  total {E} {U : s.Family I E} (h : s.Adm U) : ∃ u, R U u

namespace Mirror

variable {s : Sites C} {I : Type} [Fintype I] {F : AddFun C M} {scale : ℝ}
variable (m : Mirror s I F scale)
variable {E : C.Obj} {U V : s.Family I E} {u v : (F.obj E).Cut}

open MeasureTheory

lemma gap_eq (h : m.R U u) (k : m.R V v) :
    gap u v = s.noise.E (fun θ => gap (U θ) (V θ)) * scale := by
  simp only [HeckeWeil.AR.gap_eq, m.len_eq h, m.len_eq (m.inf h k), ← sub_mul,
    ← s.noise.E_sub (m.continuous_len h) (m.continuous_len (m.inf h k))]
  rfl

lemma integrable_gap (h : m.R U u) (k : m.R V v) :
    Integrable (fun θ => gap (U θ) (V θ)) (s.noise.prod I) :=
  s.noise.integrable ((m.continuous_len h).sub (m.continuous_len (m.inf h k)))

lemma ae_le [C.Strict] (h : m.R U u) (k : m.R V v) (hs : scale ≠ 0) (hle : u ≤ v) :
    ∀ᵐ θ ∂s.noise.prod I, U θ ≤ V θ := by
  have hz := (m.gap_eq h k).symm.trans (gap_of_le hle)
  have ha := (integral_eq_zero_iff_of_nonneg
    (fun _ => gap_nonneg _ _) (m.integrable_gap h k)).mp
    ((mul_eq_zero.mp hz).resolve_right hs)
  exact ha.mono fun _ e => le_of_gap e.le

lemma ae_eq [C.Strict] (h : m.R U u) (k : m.R V u) (hs : scale ≠ 0) :
    ∀ᵐ θ ∂s.noise.prod I, U θ = V θ :=
  ((m.ae_le h k hs le_rfl).and (m.ae_le k h hs le_rfl)).mono fun _ e => le_antisymm e.1 e.2

lemma D_eq [C.Strict] (h : m.R U u) (k : m.R V u) (hs : scale ≠ 0) (i : I) :
    s.noise.D i (fun θ => len (U θ)) = s.noise.D i (fun θ => len (V θ)) :=
  integral_congr_ae ((m.ae_eq h k hs).mono fun θ e =>
    congrArg (fun z => s.noise.score (θ i) * len z) e)

lemma mono [M.Strict] (h : m.R U u) (k : m.R V v) (hle : U ≤ V) : u ≤ v := by
  apply le_of_gap
  rw [m.gap_eq h k, show (fun θ => gap (U θ) (V θ)) = (fun _ => 0) from
    funext fun θ => gap_of_le (hle θ), Noise.E_const, zero_mul]

lemma unique [M.Strict] (h : m.R U u) (k : m.R U v) : u = v :=
  le_antisymm (m.mono h k le_rfl) (m.mono k h le_rfl)

variable [C.Full] [M.Full]

lemma iInf {α : Type*} [Finite α] {W : α → s.Family I E} {w : α → (F.obj E).Cut}
    (h : ∀ i, m.R (W i) (w i)) :
    m.R (fun θ => ⨅ i, W i θ) (⨅ i, w i) := by
  classical
  let := Fintype.ofFinite α
  rw [show (fun θ => ⨅ i, W i θ) = (⨅ i, W i) from funext fun θ => iInf_apply.symm,
    ← Finset.inf_univ_eq_iInf, ← Finset.inf_univ_eq_iInf]
  induction (Finset.univ : Finset α) using Finset.induction with
  | empty =>
      rw [Finset.inf_empty, Finset.inf_empty]
      exact m.top
  | insert i s _ ih =>
      rw [Finset.inf_insert, Finset.inf_insert]
      exact m.inf (h i) ih

lemma iSup {α : Type*} [Finite α] {W : α → s.Family I E} {w : α → (F.obj E).Cut}
    (h : ∀ i, m.R (W i) (w i)) :
    m.R (fun θ => ⨆ i, W i θ) (⨆ i, w i) := by
  classical
  let := Fintype.ofFinite α
  rw [show (fun θ => ⨆ i, W i θ) = (⨆ i, W i) from funext fun θ => iSup_apply.symm,
    ← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup]
  induction (Finset.univ : Finset α) using Finset.induction with
  | empty =>
      rw [Finset.sup_empty, Finset.sup_empty]
      exact m.bot
  | insert i s _ ih =>
      rw [Finset.sup_insert, Finset.sup_insert]
      exact m.sup (h i) ih

variable {ι : Type} [Finite ι]

lemma cols {E : ι → C.Obj} {U : ∀ j, s.Family I (E j)} {u : ∀ j, (F.obj (E j)).Cut}
    (h : ∀ j, m.R (U j) (u j)) :
    m.R (fun θ => Test.cols (s.extFun θ) (fun j => U j θ)) (Test.cols F u) :=
  m.iInf (fun j => m.comap (h j) _)

lemma perm {row : Type} [Finite row] {E : row → C.Obj}
    {U V : s.Family I (C.pi E)} {u v : (F.obj (C.pi E)).Cut}
    (h : m.R U u) (k : m.R V v) (σ : row → Equiv.Perm ι) :
    m.R (fun θ => Test.perm (s.extFun θ) σ (U θ) (V θ)) (Test.perm F σ u v) :=
  m.inf (m.cols (fun _ => h)) (m.comap (m.cols (fun _ => k)) _)

end Mirror
end OAI.NumberTheory.BSD.C10

/-! ### Reading a sheet as a table of subquotients -/

namespace OAI.NumberTheory.BSD.C10.Test

open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj HeckeWeil.AR

variable {C M : Stage} (F : AddFun C M)
variable {row : Type} [Finite row] {E : row → C.Obj} {b : row → M.Obj}
variable (q : ∀ r, (F.obj (E r)).Subquot (b r))

def table : (F.obj (C.pi E)).Subquot (M.pi b) :=
  (Subquot.pi q).along (F.piIso E) (.refl _)

lemma r_table (x : F.obj (C.pi E)) (y : M.pi b) :
    (table F q).r x y ↔ ∀ r, (q r).r (F.map (eval E r) x) (y r) := by
  rw [table, Subquot.r_along, Subquot.r_pi]
  rfl

private lemma map_comp_apply {X Y Z : C.Obj} (f : Y ⟶ₒ Z) (g : X ⟶ₒ Y) (x : F.obj X) :
    F.map f (F.map g x) = F.map (f.comp g) x := by rw [F.map_comp]; rfl

lemma table_sq_mask (S : Set row) :
    (table F q).Sq (table F q) (F.map (maskHom E S)) (maskHom b S) := by
  intro x y h
  have h' := (r_table ..).mp h
  refine (r_table ..).mpr (fun r => ?_)
  rw [map_comp_apply]
  by_cases e : r ∈ S
  · rw [maskHom_apply_of_mem b e,
      show (eval E r).comp (maskHom E S) = eval E r from
        Hom.ext fun t => maskHom_apply_of_mem E e t]
    exact h' r
  · rw [maskHom_apply_of_notMem b e,
      show (eval E r).comp (maskHom E S) = 0 from
        Hom.ext fun t => maskHom_apply_of_notMem E e t, F.map_zero]
    exact Corr.zeros _

variable {col : Type} [Finite col] (σ : row → Equiv.Perm col)

private abbrev tableCol :=
  table F (fun _ : col => table F q)

private lemma table_sq_perm :
    (tableCol F q).Sq (tableCol F q)
      (F.map (ctrlReindex E σ).hom) (ctrlReindex b σ).hom := by
  intro x y h
  simp only [tableCol, r_table, map_comp_apply] at h ⊢
  intro c r
  exact h ((σ r).symm c) r

private lemma pull_twist {X Y : M.Obj} (p : X.Subquot Y) {f : X ⟶ₒ X}
    (e : Y ≅ₒ Y) (h : p.Sq p f e.symm.hom) (U V : Y.Cut) :
    p.pull (U ⊓ e.hom.map V) = p.pull U ⊓ f.comap (p.pull V) := by
  refine Cut.ext fun x => ?_
  rw [Subquot.mem_pull, Cut.mem_inf, Hom.mem_comap, Subquot.mem_pull, Subquot.mem_pull]
  constructor
  · rintro ⟨_, hr, hu, z, hz, rfl⟩
    have hf : p.r (f x) (e.symm (e z)) := h hr
    rw [e.symm_apply_apply] at hf
    exact ⟨⟨_, hr, hu⟩, ⟨z, hf, hz⟩⟩
  · rintro ⟨⟨y, hr, hy⟩, z, hr', hz⟩
    have ez : z = e.symm y := p.cover.unique hr' (h hr)
    subst z
    exact ⟨y, hr, hy, _, hz, e.apply_symm_apply y⟩

variable [M.Full]

lemma comap_pi (W : ∀ r, (F.obj (E r)).Cut) :
    (F.piIso E).hom.comap (Cut.pi W) = cols F W := by
  rw [Cut.pi_eq_iInf, Hom.comap_iInf]
  rfl

lemma cols_eq_iSup [DecidableEq row] (W : ∀ r, (F.obj (E r)).Cut) :
    cols F W = ⨆ r, (F.map (single E r)).map (W r) := by
  apply (F.piIso E).cut.injective
  change (F.piIso E).hom.map _ = (F.piIso E).hom.map _
  rw [← comap_pi, Hom.map_comap_of_surjective (F.piIso E).surjective, Hom.map_iSup,
    Cut.pi_eq_iSup]
  exact iSup_congr fun r => by rw [← Hom.comp_map, AddFun.piIso_map_single]

lemma table_pull_pi (U : ∀ r, (b r).Cut) :
    (table F q).pull (Cut.pi U) = cols F (fun r => (q r).pull (U r)) := by
  rw [table, Subquot.pull_along, show (Iso.refl (M.pi b)).hom = (M.pi b).id from rfl,
    Hom.id_map, Subquot.pull_pi, comap_pi]

lemma table_pull_top :
    (table F q).pull ⊤ = cols F (fun r => (q r).pull ⊤) := by
  rw [← table_pull_pi, Cut.pi_top]

lemma table_pull_bot :
    (table F q).pull ⊥ = cols F (fun r => (q r).pull ⊥) := by
  rw [← table_pull_pi, Cut.pi_bot]

private lemma tableCol_pull (U V : (M.pi b).Cut) :
    (tableCol F q).pull
      (Cut.pi (fun _ => U) ⊓ (ctrlReindex b σ).hom.map (Cut.pi (fun _ => V))) =
    perm F σ ((table F q).pull U) ((table F q).pull V) := by
  have sq := table_sq_perm F q (fun r => (σ r).symm)
  rw [ctrlReindex_symm, ctrlReindex_symm] at sq
  rw [pull_twist _ _ sq]
  unfold tableCol
  rw [table_pull_pi, table_pull_pi]
  rfl

lemma permLen_eq (U V : (M.pi b).Cut) :
    permLen σ U V =
      len (perm F σ ((table F q).pull U) ((table F q).pull V)) -
      len (cols F (fun _ : col => (table F q).pull ⊥)) := by
  rw [← tableCol_pull, ← table_pull_bot]
  exact (Subquot.len_pull _ _).symm

end OAI.NumberTheory.BSD.C10.Test

/-! ### Application downstairs -/

namespace OAI.NumberTheory.BSD.C10.Letter

open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj HeckeWeil.AR

variable {C : Stage} [C.Tensor] [C.Full]
variable {pos row : Type} [Finite pos]
variable (L : Letter C pos row) (s : Sites C) (θ : pos × Bool → Θ)

def rowQ (r : row) : (s.ambient θ (L.coeff r)).Subquot (L.rowObj s θ r) :=
  Subquot.ofSpan _ _ (L.rowT s θ r).incl_injective
    ((L.rowK s θ r).cls_surjective (L.rowT s θ r))

private lemma rowQ_pull (r : row) (U : (L.rowObj s θ r).Cut) :
    (L.rowQ s θ r).pull U = (L.rowK s θ r).pre (L.rowT s θ r) U :=
  Subquot.ofSpan_pull ..

lemma rowQ_pull_bot (r : row) :
    (L.rowQ s θ r).pull ⊥ = L.rowK s θ r := by
  rw [rowQ_pull]
  unfold rowObj
  rw [Cut.pre_bot, inf_eq_right.mpr (L.rowK_le_rowT s θ r)]

lemma rowQ_pull_top (r : row) :
    (L.rowQ s θ r).pull ⊤ = L.rowT s θ r := by
  rw [rowQ_pull]
  unfold rowObj
  rw [Cut.pre_top]

section
variable [Finite row]

def total : (s.ambient θ (C.pi L.coeff)).Subquot (L.sumObj s θ) :=
  Test.table (s.extFun θ) (L.rowQ s θ)

lemma piIso_incl :
    ((s.extFun θ).piIso L.coeff).hom.comp (L.incl s θ) =
    Hom.piMap (fun r => (L.rowT s θ r).incl) := by
  classical
  refine Hom.pi_coext (fun i => ?_)
  rw [Hom.piMap_single, Hom.assoc, incl, Hom.descPi_comp_single]
  rw [← Hom.assoc,
    show (s.host θ).id ⊗ₕ single L.coeff i = (s.extFun θ).map _ from rfl,
    AddFun.piIso_map_single]
  rfl

lemma r_total (x y) :
    (L.total s θ).r x y ↔ ∃ z, L.incl s θ z = x ∧ L.proj s θ z = y := by
  rw [total, Test.table, Subquot.r_along, Subquot.r_pi]
  simp only [rowQ]
  constructor
  · intro h
    choose z hz hz' using h
    refine ⟨z, ((s.extFun θ).piIso L.coeff).injective ?_, funext hz'⟩
    change (((s.extFun θ).piIso L.coeff).hom.comp (L.incl s θ)) z = _
    rw [L.piIso_incl]
    exact funext hz
  · rintro ⟨z, rfl, rfl⟩ r
    refine ⟨z r, ?_, rfl⟩
    change _ = (((s.extFun θ).piIso L.coeff).hom.comp (L.incl s θ)) z r
    rw [L.piIso_incl]
    rfl

lemma pre_eq (U) : L.pre s θ U = (L.total s θ).pull U := by
  refine Cut.ext fun x => ?_
  simp only [pre, Hom.mem_map, Hom.mem_comap, Subquot.mem_pull, r_total]
  exact ⟨fun ⟨z, hz, e⟩ => ⟨_, ⟨z, e, rfl⟩, hz⟩, by rintro ⟨_, ⟨z, ez, rfl⟩, hy⟩; exact ⟨z, hy, ez⟩⟩

lemma part_eq (U) :
    (L.proj s θ).map ((L.incl s θ).comap U) = (L.total s θ).part U := by
  refine Cut.ext fun y => ?_
  simp only [Hom.mem_map, Hom.mem_comap, Subquot.mem_part_iff, r_total]
  exact ⟨fun ⟨z, hz, e⟩ => ⟨_, ⟨z, rfl, e⟩, hz⟩, by rintro ⟨_, ⟨z, rfl, ez⟩, hx⟩; exact ⟨z, hx, ez⟩⟩

lemma adm_iff (U) : L.Adm s U ↔ s.Adm (fun θ => (L.total s θ).pull (U θ)) := by
  simp only [Adm, pre_eq]

lemma Adm_bot : L.Adm s ⊥ := by
  rw [adm_iff]
  simp only [total, Pi.bot_apply, Test.table_pull_bot, rowQ_pull_bot]
  exact Sites.Adm.cols (L.Adm_rowK s)

lemma Adm_top : L.Adm s ⊤ := by
  rw [adm_iff]
  simp only [total, Pi.top_apply, Test.table_pull_top, rowQ_pull_top]
  exact Sites.Adm.cols (L.Adm_rowT s)

variable {L s} {U V : L.Family s}

lemma Adm.pull (h : L.Adm s U) :
    s.Adm (fun θ => (L.total s θ).pull (U θ)) :=
  (adm_iff ..).mp h

lemma Adm.inf (h : L.Adm s U) (k : L.Adm s V) : L.Adm s (U ⊓ V) :=
  (adm_iff ..).mpr ((h.pull.inf k.pull).congr fun _ => (Subquot.pull_inf ..).symm)

lemma Adm.sup (h : L.Adm s U) (k : L.Adm s V) : L.Adm s (U ⊔ V) :=
  (adm_iff ..).mpr ((h.pull.sup k.pull).congr fun _ => (Subquot.pull_sup ..).symm)

lemma Adm_of_grade {W : s.Family (pos × Bool) (C.pi L.coeff)}
    (hadm : s.Adm W) :
    L.Adm s (fun θ => (L.proj s θ).map ((L.incl s θ).comap (W θ))) := by
  rw [adm_iff]
  simp only [part_eq, Subquot.pull_part]
  exact (Adm_bot ..).pull.sup ((Adm_top ..).pull.inf hadm)

lemma Adm.continuous_len (h : L.Adm s U) (hs : s.Good) :
    Continuous (fun θ => len (U θ)) :=
  ((hs.continuous_len h.pull).sub (hs.continuous_len (L.Adm_bot s).pull)).congr
    (fun _ => Subquot.len_pull ..)

lemma Adm.continuous_permLen (h : L.Adm s U) (k : L.Adm s V) (hs : s.Good)
    {col : Type} [Finite col] (σ : row → Equiv.Perm col) :
    Continuous (fun θ => permLen σ (U θ) (V θ)) :=
  ((hs.continuous_len (h.pull.perm k.pull σ)).sub
    (hs.continuous_len (Sites.Adm.cols (fun _ : col => (L.Adm_bot s).pull)))).congr
    (fun _ => (Test.permLen_eq ..).symm)

end

lemma Adm_mask [Fintype row] (S : Set row) :
    L.Adm s (fun θ => (sectors (L.rowObj s θ)).mask S) := by
  classical
  rw [adm_iff]
  simp only [sectors_mask_pi, total, Test.table_pull_pi]
  refine Sites.Adm.cols ?_
  intro r
  by_cases h : r ∈ S
  · simp only [ite_eq_left h, rowQ_pull_top]
    exact L.Adm_rowT s r
  · simp only [ite_eq_right h, rowQ_pull_bot]
    exact L.Adm_rowK s r

end OAI.NumberTheory.BSD.C10.Letter

/-! ### Relative readout theorem -/

namespace OAI.NumberTheory.BSD.C10.Mirror

open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj HeckeWeil.AR

variable {C M : Stage} [C.Tensor] [C.Full] [M.Full]
variable {pos row : Type} [Fintype pos] [Fintype row]
variable {L : Letter C pos row} {s : Sites C}
variable {F : AddFun C M} (m : Mirror s (pos × Bool) F (L.mass s)⁻¹)
variable {b : row → M.Obj} (q : ∀ r, (F.obj (L.coeff r)).Subquot (b r))

/-- By reading out in each row the two endpoints, one gets a relative readout. -/
structure Fits : Prop where
  k (r) : m.R (fun θ => L.rowK s θ r) ((q r).pull ⊥)
  t (r) : m.R (fun θ => L.rowT s θ r) ((q r).pull ⊤)

/-- The relation restricted to the interval. -/
def reads (U : L.Family s) (u : (M.pi b).Cut) : Prop :=
  m.R (fun θ => (L.total s θ).pull (U θ)) ((Test.table F q).pull u)

variable {m q} {U V : L.Family s} {u v : (M.pi b).Cut}

lemma reads.unique (h : m.reads q U u) (k : m.reads q U v) : u = v :=
  (Test.table F q).pull_injective (m.unique h k)

omit [M.Full] in
lemma reads.inf (h : m.reads q U u) (k : m.reads q V v) :
    m.reads q (U ⊓ V) (u ⊓ v) := by
  simp only [reads, Pi.inf_apply, Subquot.pull_inf]
  exact m.inf h k

omit [M.Full] in
lemma reads.sup (h : m.reads q U u) (k : m.reads q V v) :
    m.reads q (U ⊔ V) (u ⊔ v) := by
  simp only [reads, Pi.sup_apply, Subquot.pull_sup]
  exact m.sup h k

namespace Fits

lemma bot (hm : m.Fits q) : m.reads q ⊥ ⊥ := by
  simp only [reads, Pi.bot_apply, Letter.total, Test.table_pull_bot, Letter.rowQ_pull_bot]
  exact m.cols hm.k

lemma top (hm : m.Fits q) : m.reads q ⊤ ⊤ := by
  simp only [reads, Pi.top_apply, Letter.total, Test.table_pull_top, Letter.rowQ_pull_top]
  exact m.cols hm.t

lemma mask (hm : m.Fits q) (S : Set row) :
    m.reads q (fun θ => (sectors (L.rowObj s θ)).mask S) ((sectors b).mask S) := by
  classical
  simp only [reads, sectors_mask_pi, Letter.total, Test.table_pull_pi]
  refine m.cols ?_
  intro r
  by_cases h : r ∈ S
  · simp only [ite_eq_left h, Letter.rowQ_pull_top]
    exact hm.t r
  · simp only [ite_eq_right h, Letter.rowQ_pull_bot]
    exact hm.k r

lemma total (hm : m.Fits q) (h : L.Adm s U) : ∃ u, m.reads q U u := by
  obtain ⟨z,hz⟩ := m.total h.pull
  have lo := m.mono hm.bot hz (fun _ => Subquot.pull_mono _ bot_le)
  have hi := m.mono hz hm.top (fun _ => Subquot.pull_mono _ le_top)
  refine ⟨(Test.table F q).part z, ?_⟩
  rw [reads, Subquot.pull_part_of _ lo hi]
  exact hz

omit [M.Full] in
private lemma rank_diff
    {E} {A B : s.Family (pos × Bool) E} {a b}
    (h : m.R A a) (k : m.R B b)
    {f : (pos × Bool → Θ) → ℝ} (e : ∀ θ, f θ = len (A θ) - len (B θ)) :
    len a - len b = s.noise.E f / L.mass s := by
  rw [m.len_eq h, m.len_eq k, funext e,
    s.noise.E_sub (m.continuous_len h) (m.continuous_len k), div_eq_mul_inv, sub_mul]

lemma len_reads (hm : m.Fits q) (h : m.reads q U u) :
    len u = s.noise.E (fun θ => len (U θ)) / L.mass s :=
  ((Test.table F q).len_pull u).symm.trans
    (rank_diff h hm.bot fun θ => ((L.total s θ).len_pull _).symm)

lemma permLen_reads (hm : m.Fits q) (h : m.reads q U u) (k : m.reads q V v)
    {col : Type} [Finite col] (σ : row → Equiv.Perm col) :
    permLen σ u v = s.noise.E (fun θ => permLen σ (U θ) (V θ)) / L.mass s :=
  (Test.permLen_eq F q σ u v).trans
    (rank_diff (m.perm h k σ) (m.cols (fun _ : col => hm.bot))
      (fun θ => Test.permLen_eq (s.extFun θ) (L.rowQ s θ) σ (U θ) (V θ)))

end Fits

open Classical in
def readCut (m : Mirror s (pos × Bool) F (L.mass s)⁻¹)
    (q : ∀ r, (F.obj (L.coeff r)).Subquot (b r)) (U : L.Family s) : (M.pi b).Cut :=
  epsilon (m.reads q U)

lemma reads.eq (h : m.reads q U u) : m.readCut q U = u :=
  reads.unique (Classical.epsilon_spec (Exists.intro u h)) h

namespace Fits

variable (hm : m.Fits q)
include hm

lemma reads (h : L.Adm s U) : m.reads q U (m.readCut q U) :=
  Classical.epsilon_spec (hm.total h)

def readout : Readout s L b where
  read := m.readCut q
  read_bot := hm.bot.eq
  read_top := hm.top.eq
  read_inf h k := ((hm.reads h).inf (hm.reads k)).eq
  read_sup h k := ((hm.reads h).sup (hm.reads k)).eq
  read_mask S := (hm.mask S).eq
  len_read h := hm.len_reads (hm.reads h)
  permLen_read h k := hm.permLen_reads (hm.reads h) (hm.reads k)

/-! ### Centering the degree -/

lemma der_eq (i : pos × Bool) (h : m.reads q U u) :
    L.der s i U =
      s.noise.D i (fun θ => len ((L.total s θ).pull (U θ))) / L.mass s -
      s.noise.D i (fun θ => len ((L.total s θ).pull ⊥)) / L.mass s := by
  have hb : Continuous (fun θ => len ((L.total s θ).pull ⊥)) := m.continuous_len hm.bot
  rw [← sub_div, ← s.noise.D_sub i (m.continuous_len h) hb]
  simp only [Subquot.len_pull]
  rfl

variable [M.Tensor] {g : M.Obj}

/-- To bound diagonal degrees for relative admissible cuts, it suffices to
have an ambient diagonal degree on the corresponding interval, satisfying:

* lower bound by noise derivative;
* equality at **both** endpoints;
* compatibility with interval degree (centered and origin-shifted).

Here `d i u` is the ambient diagonal degree at the lift of `u`.
-/
lemma estimates
    (D : QDegree (pos × Bool) ((M.pi b) ⊗ₒ g).Cut)
    (d : pos × Bool → (M.pi b).Cut → ℝ)
    (reg : ∀ ⦃U u⦄, m.reads q U u → D.reg (u ⊗ₛ ⊤))
    (lower : ∀ i ⦃U u⦄, m.reads q U u →
      s.noise.D i (fun θ => len ((L.total s θ).pull (U θ))) / L.mass s ≤ d i u)
    (bot : ∀ i,
      s.noise.D i (fun θ => len ((L.total s θ).pull ⊥)) / L.mass s = d i ⊥)
    (top : ∀ i,
      s.noise.D i (fun θ => len ((L.total s θ).pull ⊤)) / L.mass s = d i ⊤)
    (compat : ∀ i ⦃U u⦄, m.reads q U u →
      (D.d (u ⊗ₛ ⊤)).diag i = d i u - d i ⊥ - (d i ⊤ - d i ⊥) * len u) :
    hm.readout.Estimates g D where
  reg h := reg (hm.reads h)
  diag i {U} h := by
    have hu : m.reads q U (hm.readout.read U) := hm.reads h
    rw [hm.der_eq i hu, hm.der_eq i hm.top, bot, Readout.padded, compat i hu]
    simp only [Pi.top_apply]
    rw [top]
    exact sub_le_sub (sub_le_sub (lower i hu) le_rfl) le_rfl

end Fits
end OAI.NumberTheory.BSD.C10.Mirror
