module
public import OAI.NumberTheory.BSD.RADCOM.C03.Envelope.Livery
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor
import OAI.NumberTheory.BSD.RADCOM.C03.Envelope.Model
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Exact
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalReflection
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TensorLift
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Functors
import Mathlib.Algebra.Group.TransferInstance

/-!
# From labels to a regular model, with tensor

After the pretopology construction we have a model by a regular
Sheet `B` and faithful additive `Q : B → G`. We show `Q` preserves
kernels and covers. Given tensor on labels, we lift it to `B` and
show exactness.
-/

-- All statements for the regular, faithful model.
set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Envelope.Livery
open Sheet Sheet.Ob Sheet.Arr

variable {G B : Sheet} (L : Livery G)

/-- A tensor structure on labels, strictly associative and unital. -/
structure Weft [G.Tensor] [Monoid L.Obj] : Prop where
  one : L.η 1 = 1
  mul (A B) : L.η (A * B) = L.η A * L.η B
  adm {A B C D f g} :
    L.Adm A B f → L.Adm C D g → L.Adm (A * C) (B * D) (f * g)
  swap (A B) : L.Adm (A * B) (B * A) ((L.η A).swap (L.η B))
  tight {A B f} : L.Tight A B f → ∀ C, L.Tight (A * C) (B * C) (f * (L.η C).id)

namespace Model
variable {L} [B.Reg] {Q : B.Map G} [Q.Total] [Q.Faithful]
  (m : L.Model Q) {f g : B.Arr}

/-- Tight arrow. -/
abbrev Tight (f : B.Arr) :=
  L.Tight (m.label f.src) (m.label f.tgt) (Q.arr f)

private theorem im_ker (t : f.tgt = g.src) :
    (Q.arr f).im ≤ (Q.arr g).ker ↔ f.im ≤ g.ker := by
  rwₒ [← comp_eq_zero_iff, ← comp_eq_zero_iff, ← Q.arr_compT,
    Q.src_arr, Q.tgt_arr, ← Q.arr_zeroT, Q.arr_injT]

private theorem mono (h : (Q.arr f).Mono) : f.Mono := by
  let i := f.src.incl f.ker
  have t : i.tgt = f.src := tgt_incl ..
  have e : i.im = f.ker := im_incl f.ker_le_full
  have z := (im_ker (Q := Q) t).mpr e.le
  rw [h.ker] at z
  have v : i.im ≤ i.tgt.id.ker :=
    (im_ker (Q := Q) (by wt)).mp (z.trans bot_le)
  rwa [ker_id, e, le_bot_iff] at v

/-- Division by a tight mono, checked generically. -/
theorem im_le {i : B.Arr} (h : m.Tight i) (s : (Q.arr i).Mono)
    (t : f.tgt = i.tgt) (p : (Q.arr f).im ≤ (Q.arr i).im) : f.im ≤ i.im := by
  obtain ⟨g,hg,e⟩ := (exists_comp_eq_iff s (by wt)).mpr p
  rw [Q.src_arr, Q.src_arr, ← m.eta, ← m.eta i.src] at hg
  have a := L.drop_mono h s hg (by rw [e, ← t]; exact m.adm f)
  obtain ⟨k,hk,rfl⟩ := m.lift a
  refine (exists_comp_eq_iff (mono s) t).mp ⟨_,hk,?_⟩
  exact (Q.arr_injT (by wt)).mp ((Q.arr_compT hk.tgt).trans e)

/-- Generic kernel + tight mono gives actual kernel. -/
theorem exact {i : B.Arr} (h : m.Tight i) (s : (Q.arr i).Mono)
    (t : i.tgt = f.src) (e : Exact (Q.arr i) (Q.arr f)) : Exact i f := by
  refine ⟨t, le_antisymm ((im_ker t).mp e.eq.le) ?_⟩
  have k := im_incl f.ker_le_full
  refine k.ge.trans (m.im_le h s (by wt) ?_)
  rw [e.eq]
  exact (im_ker (by wt)).mpr k.le

theorem kernel (f : B.Arr) : ∃ i : B.Arr, m.Tight i ∧ (Q.arr i).Mono ∧ i.Mono ∧
    Exact (Q.arr i) (Q.arr f) ∧ Exact i f := by
  obtain ⟨K,k,h,s,e⟩ := L.kernel (m.adm f)
  obtain ⟨X,rfl⟩ := m.label.surjective K
  obtain ⟨i,hi,rfl⟩ := m.lift (L.adm h)
  have a : m.Tight i := by unfold Tight; rwa [hi.src, hi.tgt]
  exact ⟨i, a, s, mono s, e, m.exact a s hi.tgt e⟩

/-- Epis are covers. -/
theorem cover (e : f.Epi) : m.Tight f ∧ (Q.arr f).Epi := by
  obtain ⟨X,p,i,h,v,w,s,u⟩ := L.factor (m.adm f)
  obtain ⟨A,rfl⟩ := m.label.surjective X
  obtain ⟨k,hk,rfl⟩ := m.lift (L.adm h)
  obtain ⟨j,hj,rfl⟩ := m.lift w
  have z : j ⊚ k = f := (Q.arr_injT (by wt)).mp ((Q.arr_compT (by wt)).trans u)
  have iso : j.Iso := ⟨mono s, Epi.of_comp (z.symm ▸ e)⟩
  have gen := Q.iso_arrT iso
  have a := m.adm j.inv
  rw [src_inv, tgt_inv, hj.src, hj.tgt, Q.arr_invT iso] at a
  rw [Tight, ← u]
  exact ⟨L.comp_cover h v w gen a, gen.epi.comp v (by wt)⟩

include m in
theorem mid : Q.MidExact := by
  apply Q.midExact_of_kernel (fun _ _ _ e => (m.cover e).2)
  intro f _ _
  obtain ⟨i,_,_,h,e,k⟩ := m.kernel f
  exact ⟨i, Q.dom_all _, h, k, e⟩

include m in
theorem strictAdd [G.Ab] [G.StrictZero] : Q.StrictAdd where
  zero := StrictZero.eq_zero _ Q.full_ob_zero
  fst X Y _ _ := m.fst X Y
  snd X Y _ _ := m.snd X Y

/-! ## Tensor structure -/

variable [G.Tensor] [Monoid L.Obj] (w : L.Weft)

/-- Tensor compatibility of the labels. -/
structure Multiplicative [B.Tensor] : Prop where
  one : m.label 1 = 1
  mul (X Y) : m.label (X * Y) = m.label X * m.label Y

include w in
theorem tensor :
    ∃ (_ : B.Tensor) (_ : Q.Sym), m.Multiplicative ∧ Q.StrictMul := by
  let : Monoid B.Ob := m.label.monoid
  have o : m.label 1 = 1 := m.label.apply_symm_apply _
  have p (X Y) : m.label (X * Y) = m.label X * m.label Y :=
    m.label.apply_symm_apply _
  have u : Q.ob 1 = 1 := by rw [← m.eta, o, w.one]
  have v (X Y) : Q.ob (X * Y) = Q.ob X * Q.ob Y := by
    rw [← m.eta, p, w.mul, m.eta, m.eta]
  let s := Q.strictSplits u v
  have : s.Liftable := by
    apply Q.strictSplits_liftable
    · intro f g
      apply m.lift; rw [p,p]
      exact w.adm (m.adm f) (m.adm g)
    · intro X Y
      apply m.lift; rw [p,p,← m.eta, ← m.eta Y]
      exact w.swap _ _
  let := s.liftTensor
  exact ⟨s.liftTensor, s.liftSym, ⟨o,p⟩, Q.strictSplits_strictMul u v⟩

variable [B.Tensor] [Q.Sym] [Q.StrictMul]

include w

theorem tight_tensor (l : m.Multiplicative) (h : m.Tight f) (X : B.Ob) :
    m.Tight (f * X.id) := by
  rw [Tight, src_mul, tgt_mul, src_id, tgt_id, l.mul, l.mul, Q.arr_mulT,
    Q.arr_idT, ← m.eta]
  exact w.tight h _

theorem biexact [G.Biexact] (l : m.Multiplicative) : B.Biexact where
  flat X := by
    have b := Biexact.flat (Q.ob X)
    have : X.tensorRight.MidExact := by
      apply Map.midExact_of_kernel
      · intro f _ _ e
        obtain ⟨h,v⟩ := m.cover e
        apply m.epi (m.tight_tensor w l h X)
        rw [Q.arr_mulT, Q.arr_idT]
        exact b.epi_mul_id v
      · intro f _ _
        obtain ⟨i,h,s,t,e,k⟩ := m.kernel f
        refine ⟨i, by wt, t, k, ?_⟩
        apply m.exact (m.tight_tensor w l h X)
        · rw [Q.arr_mulT, Q.arr_idT]; exact b.mono_mul_id s
        · rw [tensorRight_arr, tgt_mul, src_mul, k.mid, tgt_id, src_id]
        · rw [tensorRight_arr, Q.arr_mulT, Q.arr_mulT, Q.arr_idT]; exact b e
    exact fun _ _ => X.tensorRight.exact_arrT

end Model

theorem realize [G.Ab] [G.StrictZero] [G.Tensor] [G.Biexact]
    [Monoid L.Obj] (w : L.Weft) :
    ∃ (B : Sheet) (_ : B.Reg) (_ : B.Tensor) (Q : B.Map G) (_ : Q.PP) (_ : Q.Sym)
      (m : L.Model Q),
      B.Biexact ∧ Q.Total ∧ Q.Faithful ∧ Q.StrictAdd ∧ Q.StrictMul ∧ m.Multiplicative := by
  obtain ⟨B, _, Q, _, _, ⟨m⟩⟩ := L.exists_model
  obtain ⟨_, _, mult, _⟩ := m.tensor w
  have := m.mid
  exact ⟨B, inferInstance, inferInstance, Q, Q.canonicalPP, inferInstance, m,
    m.biexact w mult, inferInstance, inferInstance, m.strictAdd, inferInstance, mult⟩

end OAI.NumberTheory.BSD.RADCOM.Envelope.Livery
