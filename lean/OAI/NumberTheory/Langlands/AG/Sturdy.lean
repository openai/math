module

public import OAI.NumberTheory.Langlands.AG.Dense
public import OAI.NumberTheory.Langlands.AG.VDivBare
import OAI.NumberTheory.Langlands.AG.QC.IsIsoOf

/-! # Vanishing via support under density -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG
open _root_.CategoryTheory Space
variable {k : Type} [CommRing k] {X Y : Space k} {G : GD X}

namespace EQC
variable {M N : EQC G}

lemma isIso_of_isIso_hom (f : M ⟶ N) [IsIso f.hom] : IsIso f := by
  refine ⟨⟨⟨inv f.hom,?_⟩,hom_ext (IsIso.hom_inv_id f.hom),hom_ext (IsIso.inv_hom_id f.hom)⟩⟩
  intro A x y a h v
  apply (f.hom.app_bijective y).1
  rw [f.app_act]
  let e := asIso f.hom
  exact (QC.hom_inv_app e y _).trans (congrArg (N.act h) (QC.hom_inv_app e x _).symm)

lemma isIso_of_bijective (f : M ⟶ N) (h : ∀ ⦃A⦄ (x : X A), Function.Bijective (f.hom.app x)) :
    IsIso f :=
  letI := QC.isIso_of_app_bijective f.hom h
  isIso_of_isIso_hom f

def Inv.hom {s : M.val.Sec} (h : M.Inv s) : unit G ⟶ M where
  hom := s.hom
  app_act i a := by
    change a • s.eval _ = _
    rw [QC.Sec.hom_app, map_smul, h i]

end EQC

variable {t : Parameter G}

namespace VDiv
variable {a : VDiv t}

lemma Effective.of_empty (ha : a.Effective) (ht : t.Good) (h : a.supp = ∅) : a = 0 := by
  obtain ⟨L,rfl,s,hs⟩ := ha
  rw [hs.supp ht.toRegular] at h
  let f := (hs.inv ht).hom
  have : IsIso f := by
    apply EQC.isIso_of_bijective
    intro A x
    obtain ⟨e,he⟩ := (QC.Sec.away_mem_line (L := L.line.val) s x).mp (by
      intro p
      by_contra q
      apply Set.notMem_empty (point x p)
      rw [← h, s.zeroSet_eq]; exact q)
    change Function.Bijective (fun b : A => b • s.eval x)
    rw [← he]
    exact Function.bijective_iff_has_inverse.mpr ⟨e.coeff,
      fun b => by rw [e.coeff_smul,e.coeff_vec]; exact mul_one b,
      fun _ => e.coeff_smul_vec _⟩
  rw [eq_comm, ← VLine.div_one,VLine.div_eq_iff]
  let e := asIso f
  exact ⟨e,fun A x hx => (one_smul A (s.eval x)).trans (hs x hx)⟩

lemma Effective.salient (ha : a.Effective) (hb : (-a).Effective) (ht : t.Good) : a = 0 :=
  ha.of_empty ht (Set.subset_empty_iff.mp (by
    have h := ha.supp_add hb ht.toRegular
    rw [add_neg_cancel,supp_zero ht.toRegular] at h
    rw [h]; exact Set.subset_union_left))

lemma bare_injective (ht : t.Good) : Function.Injective (bare (t := t)) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  refine Effective.salient ?_ ?_ ht
  · rw [← effective_bare,ha]; exact effective_zero
  · rw [← effective_bare,map_neg,ha,neg_zero]; exact effective_zero

end VDiv

namespace VDivR

variable {x y : VDivR t}

lemma supp_eq (ht : t.Regular) {a : VDiv t} (ha : a.Effective) {n : ℕ}
    (hn : 0 < n) (e : n • x = RealCoeff.of a) :
    supp x = a.supp := by
  refine Set.Subset.antisymm ?_ (fun _ h => ⟨_,hn,_,ha,e,h⟩)
  rintro p ⟨m,hm,b,hb,f,h⟩
  have g : RealCoeff.of (m • a) = RealCoeff.of (n • b) := by
    rw [map_nsmul,map_nsmul,← e,← f,smul_comm]
  obtain ⟨k,hk,d⟩ := RealCoeff.of_eq_of.mp g
  rw [← ha.supp_nsmul ht hm, ← (ha.nsmul m).supp_nsmul ht hk, d,
      (hb.nsmul n).supp_nsmul ht hk,hb.supp_nsmul ht hn]
  exact h

lemma supp_of (ht : t.Regular) {a : VDiv t} (ha : a.Effective) :
    supp (RealCoeff.of a) = a.supp := supp_eq ht ha one_pos (one_smul ..)

lemma supp_zero (ht : t.Regular) : supp (0 : VDivR t) = ∅ := by
  rw [← map_zero (RealCoeff.of (M := VDiv t)), supp_of ht VDiv.effective_zero,VDiv.supp_zero ht]

lemma supp_scalar (ht : t.Regular) : supp (scalar t) = t.sec.zeroSet :=
  (supp_of ht (VDiv.effective_scalar _)).trans (VDiv.supp_scalar ht)

lemma Eff.closed (hx : Eff x) (ht : t.Regular) : IsClosed (supp x) :=
  let ⟨_,hn,_,ha,e⟩ := hx
  by rw [supp_eq ht ha hn e]; exact ha.closed ht

lemma Eff.subset (hx : Eff x) (ht : t.Regular) : supp x ⊆ t.sec.zeroSet :=
  let ⟨_,hn,_,ha,e⟩ := hx
  by rw [supp_eq ht ha hn e]; exact ha.subset ht

lemma Eff.supp_add (hx : Eff x) (hy : Eff y) (ht : t.Regular) :
    supp (x+y) = supp x ∪ supp y :=
  let ⟨n,hn,a,ha,e⟩ := hx
  let ⟨m,hm,b,hb,f⟩ := hy
  have g : (m*n) • (x+y) = RealCoeff.of (m • a + n • b) := by
    rw [smul_add,mul_smul,e,mul_comm,mul_smul,f,map_add,map_nsmul,map_nsmul]
  by rw [supp_eq ht ((ha.nsmul _).add (hb.nsmul _)) (mul_pos hm hn) g,
      (ha.nsmul _).supp_add (hb.nsmul _) ht,
      ha.supp_nsmul ht hm,hb.supp_nsmul ht hn,supp_eq ht ha hn e,supp_eq ht hb hm f]

lemma Eff.supp_nsmul (hx : Eff x) (ht : t.Regular) {n : ℕ} (hn : 0 < n) :
    supp (n • x) = supp x := by
  obtain ⟨m,hm,a,ha,e⟩ := hx
  exact (supp_eq ht (ha.nsmul n) hm (by rw [smul_comm,e,map_nsmul])).trans
    ((ha.supp_nsmul ht hn).trans (supp_eq ht ha hm e).symm)

lemma Eff.supp_pull {H : GD Y} {u : Parameter H} {f : Y ⟶ X} (hx : Eff x)
    (ht : t.Regular) (hu : u.Regular) (g : GD.Map H G f) (h : u.Away t f) :
    supp (VDivR.pull g h x) = ptMap f ⁻¹' supp x := by
  obtain ⟨_,hn,_,ha,e⟩ := hx
  rw [supp_eq ht ha hn e,supp_eq hu (ha.pull g h) hn (by rw [← map_nsmul, e,pull_of]),
    ha.supp_pull ht hu]

lemma Eff.of_empty (hx : Eff x) (ht : t.Good) (h : supp x = ∅) : x = 0 := by
  obtain ⟨n,hn,_,ha,e⟩ := hx
  rw [supp_eq ht.toRegular ha hn e] at h
  rw [ha.of_empty ht h,map_zero,← Nat.cast_smul_eq_nsmul ℝ] at e
  exact (smul_eq_zero.mp e).resolve_left (by positivity)

end VDivR
end OAI.NumberTheory.Langlands.AG
