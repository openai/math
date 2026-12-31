module

public import OAI.NumberTheory.Langlands.AG.WeakCone
public import OAI.NumberTheory.Langlands.AG.VDivReal
import OAI.NumberTheory.Langlands.AG.QC.AmpleLocus

/-!
# Opens cut by invariant sections, integrally or up to positive multiples
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open Set Function Filter _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {X Y : Space k} {G : GD X} {H : GD Y}

variable {U V : Set X.Pt} {l l' : EPic G} {f : Y ⟶ X} {L : ELine G}

def EPic.Cut (l : EPic G) (U : Set X.Pt) : Prop :=
  ∃ L : ELine G, L.cls = l ∧ ∃ s, L.sheaf.Inv s ∧ s.nonvanishing = U

/-- The rational cone analogue. -/
def EPicR.Shade (x : EPicR G) (U : Set X.Pt) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ l : EPic G, n • x = RealCoeff.of l ∧ l.Cut U

lemma EQC.Inv.stable {M : EQC G} {s : M.val.Sec} (hs : M.Inv s) (hm : M.val.IsBundle) :
    G.Stable s.nonvanishing := by
  intro p
  induction p using Pt.inductionField with
  | point K a =>
    have e : G.Edge a (G.src.app a) (G.tgt.app a) := ⟨rfl,rfl⟩
    rw [ptMap_point, ptMap_point, s.point_mem_nonvanishing_bot hm,
      s.point_mem_nonvanishing_bot hm, ← hs e, Ne, Ne, map_eq_zero_iff _ (M.act_bij e).1]

namespace EPic

lemma Cut.span (h : l.Cut U) (e : L.cls = l) : ∃ s, L.sheaf.Inv s ∧ s.nonvanishing = U := by
  obtain ⟨M,hm,s,hs,rfl⟩ := h
  obtain ⟨i⟩ := (ELine.cls_eq_iff M L).mp (hm.trans e.symm)
  exact ⟨_, hs.map i.hom, s.nonvanishing_map_iso ((EQC.forget G).mapIso i)⟩

lemma cut_cls : L.cls.Cut U ↔ ∃ s, L.sheaf.Inv s ∧ s.nonvanishing = U :=
  ⟨fun h => h.span rfl, fun h => ⟨_,rfl,h⟩⟩

namespace Cut

lemma isOpen (h : l.Cut U) : IsOpen U := by
  obtain ⟨M,_,s,_,rfl⟩ := h
  exact s.isOpen_nonvanishing M.isLine.isBundle

lemma stable (h : l.Cut U) : G.Stable U := by
  obtain ⟨M,_,_,hs,rfl⟩ := h
  exact hs.stable M.isLine.isBundle

lemma empty (l : EPic G) : l.Cut ∅ :=
  ⟨_, cls_rep _, 0, fun _ _ _ _ e => map_zero (l.rep.sheaf.act e), QC.Sec.nonvanishing_zero⟩

lemma zero : Cut (0 : EPic G) univ := by
  let s : (QC.unit X).Sec :=
    ⟨fun {A} _ => (1 : A), fun φ _ => φ.hom.map_one⟩
  refine ⟨ELine.one G,rfl,s,fun _ _ _ _ _ => rfl,eq_univ_iff_forall.mpr ?_⟩
  intro p
  induction p using Pt.inductionField with
  | point K x =>
    exact (s.point_mem_nonvanishing_bot (ELine.one G).isLine.isBundle x).mpr
      (show (1:K) ≠ 0 from one_ne_zero)

lemma add (h : l.Cut U) (h' : l'.Cut V) : Cut (l+l') (U ∩ V) := by
  obtain ⟨L,rfl,s,hs,rfl⟩ := h
  obtain ⟨M,rfl,t,ht,rfl⟩ := h'
  exact ⟨L.mul M,rfl,_,hs.tensor ht,s.nonvanishing_tensor t M.isLine.isBundle⟩

lemma smul (h : l.Cut U) {n : ℕ} (hn : 0 < n) : Cut (n • l) U := by
  induction n, hn using Nat.le_induction with
  | base => simpa using h
  | succ n _ ih =>
    rw [succ_nsmul]
    simpa only [inter_self] using ih.add h

lemma pull (h : l.Cut U) (F : GD.Map H G f) : (EPic.pull F l).Cut (ptMap f ⁻¹' U) := by
  obtain ⟨L,rfl,s,hs,rfl⟩ := h
  exact ⟨L.pull F,rfl,_,hs.pull F,s.nonvanishing_pull L.isLine.isBundle _⟩

lemma weakAt (h : l.Cut U) {p} (hp : p ∈ U) : RealCoeff.of l ∈ G.weakAt p := by
  obtain ⟨L,rfl,s,hs,rfl⟩ := h
  exact GD.weakAt_of_section L s hs hp

lemma shade (h : l.Cut U) : EPicR.Shade (RealCoeff.of l) U :=
  ⟨1,one_pos,_,one_smul ..,h⟩

end Cut
end EPic

namespace EPicR

lemma shade_of : Shade (RealCoeff.of l) U ↔ ∃ n : ℕ, 0 < n ∧ EPic.Cut (n • l) U := by
  constructor
  · rintro ⟨m,hm,l',he,h⟩
    rw [← map_nsmul] at he
    obtain ⟨n,hn,e⟩ := RealCoeff.of_eq_of.mp he
    exact ⟨_,mul_pos hn hm,by rw [mul_smul,e]; exact h.smul hn⟩
  · rintro ⟨n,hn,h⟩
    exact ⟨n,hn,_,(map_nsmul ..).symm,h⟩

lemma shade_cls : Shade (cls L) U ↔
    ∃ n : ℕ, 0 < n ∧ ∃ s, (L.pow n).sheaf.Inv s ∧ s.nonvanishing = U := by
  simp only [← EPic.cut_cls, ELine.cls_pow, natCast_zsmul]
  exact shade_of

namespace Shade

variable {x y : EPicR G}

lemma rational : Shade x U → RealCoeff.Rational x
  | ⟨_,hn,_,he,_⟩ => ⟨_,hn,_,he⟩

lemma empty : RealCoeff.Rational x → Shade x ∅
  | ⟨_,hn,_,he⟩ => ⟨_,hn,_,he,.empty _⟩

lemma isOpen : Shade x U → IsOpen U
  | ⟨_,_,_,_,h⟩ => h.isOpen

lemma stable : Shade x U → G.Stable U
  | ⟨_,_,_,_,h⟩ => h.stable

lemma zero : Shade (0 : EPicR G) univ := by
  rw [← map_zero RealCoeff.of]
  exact EPic.Cut.zero.shade

lemma add (h : Shade x U) (h' : Shade y V) : Shade (x+y) (U ∩ V) := by
  obtain ⟨n,hn,l,he,h⟩ := h
  obtain ⟨m,hm,l',he',h'⟩ := h'
  refine ⟨m*n,mul_pos hm hn,_,?_,(h.smul hm).add (h'.smul hn)⟩
  rw [smul_add, mul_smul, mul_comm, mul_smul, he, he', map_add, map_nsmul, map_nsmul]

lemma pull (h : Shade x U) (F : GD.Map H G f) : Shade (EPicR.pull F x) (ptMap f ⁻¹' U) := by
  obtain ⟨n,hn,l,e,h⟩ := h
  refine ⟨n,hn,_,?_,h.pull F⟩
  rw [← map_nsmul,e,pull_of]

lemma weakAt (h : Shade x U) {p} (hp : p ∈ U) : x ∈ G.weakAt p := by
  obtain ⟨n,hn,l,e,h⟩ := h
  intro b hb
  have hm : 0 ≤ b.eval (n • x) := by rw [e]; exact h.weakAt hp b hb
  rw [map_nsmul, nsmul_eq_mul] at hm
  exact nonneg_of_mul_nonneg_right hm (Nat.cast_pos.mpr hn)

lemma nsmul_iff {n : ℕ} (hn : 0 < n) : Shade (n • x) U ↔ Shade x U := by
  constructor
  · rintro ⟨m,hm,l,e,h⟩
    exact ⟨m*n,mul_pos hm hn,l,(mul_smul ..).trans e,h⟩
  · rintro ⟨m,hm,l,e,h⟩
    refine ⟨m,hm,_,?_,h.smul hn⟩
    rw [smul_comm m n,e,map_nsmul]

lemma smul_iff {q : ℚ} (hq : 0 < q) : Shade (q • x) U ↔ Shade x U := by
  have hn := Rat.num_pos.mpr hq
  have he : (q.num.toNat : ℚ) = q.num := by exact_mod_cast Int.toNat_of_nonneg hn.le
  rw [← nsmul_iff q.den_pos, ← Nat.cast_smul_eq_nsmul ℚ, ← mul_smul, Rat.den_mul_eq_num,
    ← he, Nat.cast_smul_eq_nsmul, nsmul_iff (by omega)]

lemma smul (h : Shade x U) {q : ℚ} (hq : 0 < q) : Shade (q • x) U :=
  (smul_iff hq).mpr h

end Shade
end EPicR

end OAI.NumberTheory.Langlands.AG
