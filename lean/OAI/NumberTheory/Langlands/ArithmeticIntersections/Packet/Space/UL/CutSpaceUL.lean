module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.SpaceUL
public import OAI.NumberTheory.Langlands.RankUL.CutUL
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutPiSym
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutZone
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ApartMore

/-!
# Nominality of UL cuts
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Space.UL

open Filter
open scoped Pointwise

variable {ι : Type} {U : UFrame ι} {S : ι → Space} {T : Space} (Q : Space.UL U S T)
variable {X Y : Cut (PP.pi (fun i => (S i).toPP))}
    {I J : Ivl (PP.pi (fun i => (S i).toPP))}
variable {g : Sym} {s : Set Wire}

theorem cut_smul (h : ∀ᶠ i in U.f, Y.ev i = g • X.ev i) :
    Q.cut Y = g • Q.cut X := by
  obtain ⟨Y',h'⟩ := X.exists_smul_ev g
  rw [Q.cut_congr (Y := Y') (h.mono fun i e => e.trans (h' i).symm)]
  exact Cut.map_smul_ev (fun p => Q.cls_smul g p) h'

theorem ivl_smul (h : ∀ᶠ i in U.f, J.ev i = g • I.ev i) :
    Q.ivl J = g • Q.ivl I :=
  Ivl.ext (Q.cut_smul (h.mono fun _ e => congrArg Ivl.lo e))
    (Q.cut_smul (h.mono fun _ e => congrArg Ivl.hi e))

theorem supports_cut (h : ∀ᶠ i in U.f, Supports s (X.ev i)) :
    Supports s (Q.cut X) :=
  fun g hg => (Q.cut_smul (h.mono fun _ hi => (hi g hg).symm)).symm

theorem supports_ivl (h : ∀ᶠ i in U.f, Supports s (I.ev i)) :
    Supports s (Q.ivl I) :=
  fun g hg => (Q.ivl_smul (h.mono fun _ hi => (hi g hg).symm)).symm

theorem apart_cut {Z : Type*} [SMul Sym Z] {z : Z}
    (h : Apart z (fun i => X.ev i)) : Apart z (Q.cut X) :=
  h.mono fun _ _ hs => Q.supports_cut (.of_forall (supports_pi.mp hs))

theorem apart_ivl {Z : Type*} [SMul Sym Z] {z : Z}
    (h : Apart z (fun i => I.ev i)) : Apart z (Q.ivl I) :=
  h.mono fun _ _ hs => Q.supports_ivl (.of_forall (supports_pi.mp hs))

include Q in
private theorem away_limit {Z : Type*} {A : ι → Type*}
    [SMul Sym Z] [∀ i, SMul Sym (A i)]
    {z : Z} (a : ∀ i, A i) (hs : Local s)
    (h : ∀ᶠ i in U.f, Apart s (a i))
    (hz : ∀ t, (∀ᶠ i in U.f, Supports t (a i)) → Supports t z) :
    Apart s z := by
  have he : ∀ i, ∃ t, Local t ∧ Disjoint t s ∧ (Apart s (a i) → Supports t (a i)) := by
    intro i
    by_cases hi : Apart s (a i)
    · obtain ⟨t,ht,ht',hd⟩ := hs.apart_set.mp hi.symm
      exact ⟨t,ht,hd,fun _ => ht'⟩
    · exact ⟨∅,.empty,by simp,fun h => (hi h).elim⟩
  choose t ht hd ht' using he
  exact (hs.apart_set.mpr ⟨_,Local.iUnion Q.small ht,hz _ (h.mono fun i hi =>
    (ht' i hi).mono (Set.subset_iUnion _ i)),Set.disjoint_iUnion_left.mpr hd⟩).symm

theorem away_cut (hs : Local s) (h : ∀ᶠ i in U.f, Apart s (X.ev i)) : Apart s (Q.cut X) :=
  away_limit Q _ hs h fun _ => Q.supports_cut

theorem away_ivl (hs : Local s) (h : ∀ᶠ i in U.f, Apart s (I.ev i)) : Apart s (Q.ivl I) :=
  away_limit Q _ hs h fun _ => Q.supports_ivl

/-- If z is apart from the class, can replace by representatives jointly apart from z,
through one relabeling. -/
theorem exists_cut_apart {Z : Type*} [MulAction Sym Z] {z : Z} (h : Apart z (Q.cut X)) :
    ∃ X', Q.cut X' = Q.cut X ∧ Apart z (fun i => X'.ev i) ∧
      ∃ g : Sym, ∀ i, X'.ev i = g • X.ev i := by
  have hx : Supported (fun i => X.ev i) :=
    (supported_pi Q.small).mpr fun _ => Cut.supported _
  obtain ⟨g,ha,he⟩ := hx.relocate_fix h
  obtain ⟨X',hx'⟩ := X.exists_smul_ev g
  refine ⟨X',(Q.cut_smul (.of_forall hx')).trans he,?_,g,hx'⟩
  rw [funext hx']
  exact ha.symm

end Space.UL
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
