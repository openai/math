module

public import OAI.NumberTheory.Langlands.AG.Effective
public import OAI.NumberTheory.Langlands.AG.QC.Sec.Zeros
public import OAI.NumberTheory.Langlands.AG.SpaceRed
import OAI.NumberTheory.Langlands.AG.QC.FpqcGlue
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Vertical sections on spaces covered by reduced rings
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG
open _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {X Y : Space k} {G : GD X}

abbrev Space.FromReduced (X : Space k) := Reduced X

namespace QC.Sec

variable {M : QC X}

lemma eval_zero_of_fiber (s : M.Sec) (h : M.IsBundle)
    {A} [IsReduced A.carrier] (x : X A) (hx : ∀ p, point x p ∈ s.zeroSet) :
    s.eval x = 0 := by
  by_contra hy
  let : Module.Projective A (M.obj x) := (h x).2
  obtain ⟨t,ht⟩ := Module.Projective.exists_dual_ne_zero A hy
  obtain ⟨p,hp⟩ : ∃ p : PrimeSpectrum A, t (s.eval x) ∉ p.asIdeal := by
    by_contra! he
    apply ht
    apply IsNilpotent.eq_zero
    rwa [← mem_nilradical,PrimeSpectrum.nilradical_eq_iInf,Ideal.mem_iInf]
  exact zeroSet_subset s (hx p) ((s.point_mem_nonvanishing h x p).mpr ⟨t,hp⟩)

lemma zero_of_dense_zero (s : M.Sec) (h : M.IsBundle) (hr : X.FromReduced)
    (hd : Dense s.zeroSet) : s = 0 := by
  ext A x
  refine QC.eq_of_fLocal (((mem_red _).mp (hr x)).mono ?_)
  rintro _ φ ⟨B,_,y,_,f,e⟩
  have k := s.eval_zero_of_fiber h y (fun p =>
    by simpa only [(s.isClosed_zeroSet h).closure_eq] using hd (point y p))
  rw [s.naturality, ← s.naturality f e,k,eval_zero,M.map_zero',M.map_zero']

lemma ext_open {s t : M.Sec} (h : M.IsBundle) (hr : X.FromReduced)
    (b : (QC.unit X).Sec) (hd : Dense b.zeroSetᶜ)
    (he : ∀ ⦃A⦄ (x : X A), IsUnit (b.eval x : A) → s.eval x = t.eval x) :
    s = t := by
  apply sub_eq_zero.mp
  refine zero_of_dense_zero _ h hr (hd.mono ?_)
  intro p
  induction p using Pt.inductionField with | point K x =>
    rw [Set.mem_compl_iff,zeroSet_field,zeroSet_field,eval_sub,sub_eq_zero]
    exact fun hu => he x ((isUnit_iff_ne_zero (G₀ := K)).mpr hu)

end QC.Sec

/-- Reduced parameter with dense generic fiber. -/
structure Parameter.Regular (t : Parameter G) : Prop where
  reduced : X.FromReduced
  dense : Dense t.sec.zeroSetᶜ

structure Parameter.Good (t : Parameter G) : Prop extends t.Regular where
  reduced_arr : G.arr.FromReduced
  dense_arr : Dense (t.sec.pull G.src).zeroSetᶜ

variable {t : Parameter G}

namespace EQC

def moveSec (M : EQC G) (s : M.val.Sec) : ((QC.pull G.tgt).obj M.val).Sec where
  eval a := M.act (a := a) ⟨rfl,rfl⟩ (s.eval (G.src.app a))
  naturality {A B a b} φ e := (M.map_act φ _ _
    (by rw [← G.src.naturality,e]) _ e _).trans (congrArg _ (s.naturality ..))

lemma inv_iff (M : EQC G) (s : M.val.Sec) :
    M.Inv s ↔ M.moveSec s = s.pull G.tgt :=
  ⟨fun h => QC.Sec.ext fun _ a => h (a := a) ⟨rfl,rfl⟩, by
    rintro h _ _ _ a ⟨rfl,rfl⟩
    exact congrArg (·.eval a) h⟩

end EQC

namespace VLine

variable {L : VLine t} {s v : L.Sec}

lemma Extends.unique (hs : L.Extends s) (hv : L.Extends v) (ht : t.Regular) : s = v :=
  QC.Sec.ext_open L.line.isLine.isBundle ht.reduced t.sec ht.dense
    (fun _ x hx => (hs x hx).trans (hv x hx).symm)

lemma Extends.inv (hs : L.Extends s) (ht : t.Good) : L.line.sheaf.Inv s := by
  rw [EQC.inv_iff]
  refine QC.Sec.ext_open (L.line.isLine.isBundle.pull _) ht.reduced_arr _
    ht.dense_arr ?_
  intro A a hx
  have hy : IsUnit (t.val (G.tgt.app a)) :=
    (t.inv (a := a) ⟨rfl,rfl⟩) ▸ (show IsUnit (t.val (G.src.app a)) from hx)
  change L.line.sheaf.act (a := a) ⟨rfl,rfl⟩ (s.eval (G.src.app a)) = s.eval (G.tgt.app a)
  erw [hs _ hx, hs _ hy,L.act]

lemma Extends.supp (hs : L.Extends s) (ht : t.Regular) : L.div.supp = s.zeroSet := by
  ext p
  constructor
  · rintro ⟨M,h,r,hr,A,x,e,q,rfl⟩
    obtain ⟨i,hi⟩ := (M.div_eq_iff L).mp h
    rw [hs.unique (hr.map i.hom hi) ht]
    exact r.zeroSet_map _ (r.mem_zeroSet e q)
  · induction p using Pt.inductionField with | point K x =>
      rw [s.zeroSet_field]
      exact fun h => ⟨L,rfl,s,hs,_,x,h,⊥,rfl⟩

end VLine

open scoped TensorProduct

private lemma tmul_vanish {K M N : Type} [Field K]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] (m : M) (n : N) :
    m ⊗ₜ[K] n = 0 ↔ m = 0 ∨ n = 0 := by
  constructor
  · intro h
    refine or_iff_not_imp_left.mpr fun hm => ?_
    obtain ⟨t,ht⟩ := Module.Projective.exists_dual_ne_zero K hm
    have := congrArg (fun x => TensorProduct.lid K N (TensorProduct.map t .id x)) h
    simpa [ht] using this
  · rintro (rfl|rfl) <;> simp

lemma QC.Sec.zeroSet_product {M N : QC X} (s : M.Sec) (r : N.Sec) :
    (s.tensor r).zeroSet = s.zeroSet ∪ r.zeroSet := by
  ext p
  induction p using Pt.inductionField with | point K x =>
    rw [Set.mem_union, zeroSet_field,zeroSet_field,zeroSet_field]
    exact tmul_vanish (K := K) _ _

namespace VDiv

variable {a b : VDiv t}

lemma Effective.closed (ha : a.Effective) (ht : t.Regular) : IsClosed a.supp := by
  obtain ⟨L,rfl,s,hs⟩ := ha
  rw [hs.supp ht]
  exact s.isClosed_zeroSet L.line.isLine.isBundle

lemma Effective.supp_add (ha : a.Effective) (hb : b.Effective) (ht : t.Regular) :
    (a+b).supp = a.supp ∪ b.supp := by
  obtain ⟨_,rfl,s,hs⟩ := ha
  obtain ⟨_,rfl,r,hr⟩ := hb
  rw [← VLine.div_mul,(hs.mul hr).supp ht, hs.supp ht, hr.supp ht]
  exact s.zeroSet_product r

lemma Effective.supp_nsmul (ha : a.Effective) (ht : t.Regular) {n : ℕ} (hn : 0 < n) :
    (n • a).supp = a.supp := by
  induction n,hn using Nat.le_induction with
  | base => simp
  | succ n _ ih => rw [succ_nsmul,(ha.nsmul n).supp_add ha ht,ih,Set.union_self]

lemma supp_zero (ht : t.Regular) : (0 : VDiv t).supp = ∅ := by
  let e : (VLine.one t).Sec := QC.Sec.ofHom (𝟙 (QC.unit X))
  have h : (VLine.one t).Extends e := fun _ _ _ => rfl
  rw [← VLine.div_one,h.supp ht]
  ext p
  induction p using Pt.inductionField with | point K x =>
    rw [QC.Sec.zeroSet_field]
    exact iff_of_false (one_ne_zero (α := K)) id

lemma supp_scalar (ht : t.Regular) : (scalar t).supp = t.sec.zeroSet :=
  VLine.extends_scalar.supp ht

lemma Effective.subset (ha : a.Effective) (ht : t.Regular) :
    a.supp ⊆ t.sec.zeroSet := by
  obtain ⟨L,rfl,s,hs⟩ := ha
  rw [hs.supp ht]
  intro p
  induction p using Pt.inductionField with | point K x =>
    rw [QC.Sec.zeroSet_field,QC.Sec.zeroSet_field]
    intro h
    by_contra he
    let hx : IsUnit (t.val x) := (isUnit_iff_ne_zero (G₀ := K)).mpr he
    apply one_ne_zero (α := K)
    simpa [← hs x hx,h] using (L.frame x hx).coeff_vec.symm

lemma Effective.supp_pull {H : GD Y} {u : Parameter H} {f : Y ⟶ X} (ha : a.Effective)
    (ht : t.Regular) (hu : u.Regular) (g : GD.Map H G f) (h : u.Away t f) :
    (VDiv.pull g h a).supp = ptMap f ⁻¹' a.supp := by
  obtain ⟨_,rfl,s,hs⟩ := ha
  rw [pull_div,(hs.pull g h).supp hu, hs.supp ht]
  exact s.zeroSet_pull _

end VDiv

end OAI.NumberTheory.Langlands.AG
