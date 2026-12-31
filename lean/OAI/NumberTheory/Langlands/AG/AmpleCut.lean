module

public import OAI.NumberTheory.Langlands.AG.AmpleDefs
public import OAI.NumberTheory.Langlands.AG.QC.AmpleLocus
public import OAI.NumberTheory.Langlands.AG.LinePic

/-!
# Opens cut by sections of a line
-/

@[expose] public section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

open QC Space

variable {k : Type} [CommRing k] {X Y : Space k} {U V : Set X.Pt} {ξ η : Pic X} {L : Line X}

namespace Pic

/-- The open is a nonvanishing locus of a section of the class. -/
def Cut (ξ : Pic X) (U : Set X.Pt) : Prop :=
  ∃ (L : Line X) (s : L.sheaf.Sec), L.cls = ξ ∧ s.nonvanishing = U

lemma Cut.exists_of_eq (h : Cut ξ U) (e : L.cls = ξ) :
    ∃ s : L.sheaf.Sec, s.nonvanishing = U := by
  obtain ⟨M, s, hm, rfl⟩ := h
  obtain ⟨i⟩ := (Line.cls_eq_iff M L).mp (hm.trans e.symm)
  exact ⟨_, s.nonvanishing_map_iso i⟩

lemma cut_cls : Cut L.cls U ↔ ∃ s : L.sheaf.Sec, s.nonvanishing = U :=
  ⟨fun h ↦ h.exists_of_eq rfl, fun ⟨s, hs⟩ ↦ ⟨_, s, rfl, hs⟩⟩

namespace Cut

lemma empty (ξ : Pic X) : Cut ξ ∅ :=
  ⟨ξ.rep, 0, cls_rep _, Sec.nonvanishing_zero⟩

lemma isOpen (h : Cut ξ U) : IsOpen U := by
  obtain ⟨L, s, rfl, rfl⟩ := h
  exact s.isOpen_nonvanishing L.isLine.isBundle

lemma add (h : Cut ξ U) (h' : Cut η V) : Cut (ξ + η) (U ∩ V) := by
  obtain ⟨L, s, rfl, rfl⟩ := h
  obtain ⟨M, t, rfl, rfl⟩ := h'
  exact ⟨L.mul M, s.tensor t, rfl, s.nonvanishing_tensor t M.isLine.isBundle⟩

lemma pos (h : Cut ξ U) {n : ℤ} (hn : 0 < n) : Cut (n • ξ) U := by
  induction n, show 1 ≤ n by omega using Int.leInduction with
  | base => rwa [one_smul]
  | succ n hn ih =>
    rw [add_smul, one_smul]
    simpa only [Set.inter_self] using (ih (by omega)).add h

lemma dvd {m n : ℤ} (h : Cut (m • ξ) U) (hm : 0 < m) (hn : 0 < n) (d : m ∣ n) :
    Cut (n • ξ) U := by
  obtain ⟨r, rfl⟩ := d
  rw [mul_comm, mul_smul]
  exact h.pos (pos_of_mul_pos_right hn hm.le)

lemma pull (h : Cut ξ U) (f : Y ⟶ X) : Cut (Pic.pull f ξ) (ptMap f ⁻¹' U) := by
  obtain ⟨L, s, rfl, rfl⟩ := h
  exact ⟨L.pull f, s.pull f, rfl, s.nonvanishing_pull L.isLine.isBundle _⟩

lemma combine (h : Cut ξ U) (h' : Cut ξ V) :
    ∃ W, Cut ξ W ∧ W ⊆ U ∪ V ∧ U \ V ⊆ W ∧ V \ U ⊆ W := by
  obtain ⟨L, s, rfl, rfl⟩ := h
  obtain ⟨t, rfl⟩ := cut_cls.mp h'
  refine ⟨_, ⟨_, s + t, rfl, rfl⟩, s.nonvanishing_add_subset t,
    fun _ ⟨hs, ht⟩ ↦ (Sec.mem_nonvanishing_add_of_not ht).mpr hs, ?_⟩
  rw [add_comm]
  exact fun _ ⟨ht, hs⟩ ↦ (Sec.mem_nonvanishing_add_of_not hs).mpr ht

end Cut

/-- Cut by a positive power. -/
def PCut (ξ : Pic X) (U : Set X.Pt) : Prop :=
  ∃ n : ℤ, 0 < n ∧ Cut (n • ξ) U

lemma pCut_cls : PCut L.cls U ↔
    ∃ (n : ℤ) (s : (L.pow n).sheaf.Sec), 0 < n ∧ s.nonvanishing = U := by
  constructor
  · rintro ⟨n, hn, h⟩
    obtain ⟨s, hs⟩ := h.exists_of_eq (L.cls_pow n)
    exact ⟨n, s, hn, hs⟩
  · exact fun ⟨_, s, hn, hs⟩ ↦ ⟨_, hn, _, s, L.cls_pow _, hs⟩

lemma Cut.pCut (h : Cut ξ U) : PCut ξ U :=
  ⟨1, one_pos, by rwa [one_smul]⟩

namespace PCut

lemma empty (ξ : Pic X) : PCut ξ ∅ := (Cut.empty ξ).pCut

lemma isOpen (h : PCut ξ U) : IsOpen U := h.elim fun _ h ↦ h.2.isOpen

lemma pull (h : PCut ξ U) (f : Y ⟶ X) : PCut (Pic.pull f ξ) (ptMap f ⁻¹' U) := by
  obtain ⟨n, hn, h⟩ := h
  exact ⟨_, hn, by rw [← map_zsmul]; exact h.pull f⟩

lemma pos_iff {n : ℤ} (hn : 0 < n) : PCut (n • ξ) U ↔ PCut ξ U := by
  constructor
  · exact fun ⟨m, hm, h⟩ ↦ ⟨_, mul_pos hm hn, by rwa [mul_smul]⟩
  · exact fun ⟨m, hm, h⟩ ↦ ⟨_, hm, by rw [smul_comm]; exact h.pos hn⟩

lemma common (h : PCut ξ U) (h' : PCut η V) :
    ∃ n : ℤ, 0 < n ∧ Cut (n • ξ) U ∧ Cut (n • η) V := by
  obtain ⟨m, hm, h⟩ := h
  obtain ⟨n, hn, h'⟩ := h'
  have hn' := mul_pos hm hn
  exact ⟨_, hn', h.dvd hm hn' (dvd_mul_right ..), h'.dvd hn hn' (dvd_mul_left ..)⟩

lemma add (h : PCut ξ U) (h' : PCut η V) : PCut (ξ + η) (U ∩ V) := by
  obtain ⟨n, hn, h₁, h₂⟩ := h.common h'
  exact ⟨_, hn, by rw [smul_add]; exact h₁.add h₂⟩

lemma inter (h : PCut ξ U) (h' : PCut ξ V) : PCut ξ (U ∩ V) :=
  (pos_iff (n := 2) (by decide)).mp (by rw [two_smul]; exact h.add h')

lemma combine (h : PCut ξ U) (h' : PCut ξ V) :
    ∃ W, PCut ξ W ∧ W ⊆ U ∪ V ∧ U \ V ⊆ W ∧ V \ U ⊆ W := by
  obtain ⟨n, hn, h₁, h₂⟩ := h.common h'
  obtain ⟨W, h, hw⟩ := h₁.combine h₂
  exact ⟨_, ⟨_, hn, h⟩, hw⟩

variable {S : Set X.Pt}

private lemma avoid_one {p : X.Pt} (hs : S.Finite)
    (hp : ∃ V, PCut ξ V ∧ V ⊆ U ∧ p ∈ V)
    (h : ∀ q ∈ S, ∃ V, PCut ξ V ∧ p ∈ V ∧ q ∉ V) :
    ∃ V, PCut ξ V ∧ V ⊆ U ∧ p ∈ V ∧ ∀ q ∈ S, q ∉ V := by
  induction S, hs using Set.Finite.induction_on with
  | empty => simpa using hp
  | @insert a S _ _ ih =>
    obtain ⟨V, hv, hvu, hpv, hd⟩ := ih (fun q hq ↦ h q (.inr hq))
    obtain ⟨W, hw, hpw, ha⟩ := h a (.inl rfl)
    refine ⟨_, hv.inter hw, Set.inter_subset_left.trans hvu, ⟨hpv, hpw⟩, ?_⟩
    rintro q (rfl | hq) hq'
    · exact ha hq'.2
    · exact hd q hq hq'.1

/-- Homogeneous prime avoidance. -/
lemma avoid (hs : S.Finite) (h : ∀ p ∈ S, ∃ V, PCut ξ V ∧ V ⊆ U ∧ p ∈ V) :
    ∃ V, PCut ξ V ∧ V ⊆ U ∧ S ⊆ V := by
  induction S using (measure (Set.ncard (α := X.Pt))).wf.induction with
  | h S ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
    · exact ⟨_, empty _, Set.empty_subset _, subset_rfl⟩
    by_contra hno
    have cut (q) (hq : q ∈ S) :
        ∃ V, PCut ξ V ∧ V ⊆ U ∧ S \ {q} ⊆ V ∧ q ∉ V := by
      obtain ⟨V, hv, hvu, hsub⟩ := ih (S \ {q})
        (Set.ncard_lt_ncard (Set.sdiff_singleton_ssubset.mpr hq) hs) hs.sdiff
        (fun r hr ↦ h r hr.1)
      refine ⟨V, hv, hvu, hsub, fun hq ↦ hno ⟨V, hv, hvu, ?_⟩⟩
      intro r hr
      rcases eq_or_ne r q with rfl | ne
      · exact hq
      · exact hsub ⟨hr, ne⟩
    have hx (q) (hq : q ∈ S \ {p}) : ∃ V, PCut ξ V ∧ p ∈ V ∧ q ∉ V := by
      obtain ⟨V, hv, -, hsub, hqv⟩ := cut q hq.1
      exact ⟨V, hv, hsub ⟨hp, Ne.symm hq.2⟩, hqv⟩
    obtain ⟨W, hw, hwu, hpw, hd⟩ := avoid_one hs.sdiff (h p hp) hx
    obtain ⟨V, hv, hvu, hsub, hpv⟩ := cut p hp
    obtain ⟨T, ht, ht', hvt, hwt⟩ := hv.combine hw
    refine hno ⟨T, ht, ht'.trans (Set.union_subset hvu hwu), ?_⟩
    intro q hq
    rcases eq_or_ne q p with rfl | ne
    · exact hwt ⟨hpw, hpv⟩
    · exact hvt ⟨hsub ⟨hq, ne⟩, hd q ⟨hq, ne⟩⟩

end PCut
end Pic

lemma QC.Sec.cut (s : L.sheaf.Sec) : L.cls.Cut s.nonvanishing :=
  ⟨_, s, rfl, rfl⟩

end OAI.NumberTheory.Langlands.AG
