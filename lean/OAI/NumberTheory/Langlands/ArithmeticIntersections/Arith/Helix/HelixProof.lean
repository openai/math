module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HullAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Helix.HelixWind
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TokenSize
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.TokenExt

/-!
# Return by winding through hulls
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac


namespace Helix

open scoped Swing
open Stalks Token Filter Function Set

variable {I : Type} {l : Filter I} {T : I → Arith}
  {R S : Arith} {m : Map R S}

open Cardinal

variable {κ : Cardinal.{0}}

abbrev Batch (α : Type) (κ : Cardinal) := {s : Set α // #s ≤ κ}

variable {α : Type}

theorem fine (h : ℵ₀ < κ) :
    ∃ L : Filter (Batch α κ), L.NeBot ∧ CardinalInterFilter L κ ∧
      ∀ x, ∀ᶠ s in L, x ∈ s.val := by
  let g := {p : Set (Batch α κ) | ∃ s, ∀ t, s ≤ t → t ∈ p}
  have hh (S : Set (Set (Batch α κ))) (hs : #S < κ) (i : S ⊆ g) : ⋂₀ S ∈ g := by
    have k (p : S) : ∃ s, ∀ t, s ≤ t → t ∈ p.val := i p.property
    choose s vs using k
    have : #(⋃ p, (s p).val) ≤ κ :=
      (mk_iUnion_le _).trans (mul_le_of_le h.le hs.le (ciSup_le' fun p => (s p).property))
    refine ⟨⟨_,this⟩,fun t ht => mem_sInter.mpr fun p hp => vs ⟨p,hp⟩ t ?_⟩
    exact (subset_iUnion (fun p => (s p).val) _).trans ht
  let L := ofCardinalInter g ((by simp : 2 < ℵ₀).trans h) hh
    (fun _ _ ⟨s,hs⟩ i => ⟨s,fun t a => i (hs t a)⟩)
  refine ⟨L,neBot_iff.mpr fun hn => ?_,cardinalInter_ofCardinalInter .., fun x => ?_⟩
  · obtain ⟨s,hs⟩ := (show ∅ ∈ L by rw [hn]; trivial)
    exact hs s le_rfl
  · have hx : #({x} : Set α) ≤ κ := le_trans (by simp) h.le
    refine ⟨⟨_,hx⟩, fun t ht => ?_⟩
    exact (show {x} ⊆ t.val from ht) (mem_singleton x)

theorem bindInter [CardinalInterFilter l κ] (F : I → Filter α)
    [∀ i, CardinalInterFilter (F i) κ] :
    CardinalInterFilter (l.bind F) κ where
  cardinal_sInter_mem s hs h := by
    have t : ∀ᶠ i in l, ∀ p ∈ s, p ∈ F i :=
      (eventually_cardinal_ball hs).mpr fun p hp => h p hp
    exact t.mono fun _ a => (cardinal_sInter_mem hs).mpr a

namespace Spin

variable (l) (n : ∀ i, Map R (T i)) (F : ∀ i, ReturnFilter (n i) κ)

abbrev Ix := Σ i, Return (n i)

abbrev net : Filter (Ix n) :=
  l.bind fun i => (F i).l.map (Sigma.mk i)

theorem inter [CardinalInterFilter l κ] : CardinalInterFilter (net l n F) κ :=
  bindInter _

theorem often {p : Ix n → Prop} (h : ∀ i, ∀ᶠ r in (F i).l, p ⟨i,r⟩) :
    ∀ᶠ j in net l n F, p j :=
  show ∀ᶠ i in l, ∀ᶠ r in (F i).l, p ⟨i,r⟩ from .of_forall h

theorem ne [l.NeBot] : (net l n F).NeBot := by
  refine neBot_iff.mpr fun h => ?_
  have b : ∅ ∈ net l n F := by rw [h]; trivial
  change ∀ᶠ i in l, ∀ᶠ _ in (F i).l, False at b
  obtain ⟨_,h⟩ := b.exists
  exact h.exists.choose_spec

theorem back :
    point (fun i : Ix n => (n i.1).cT) ⋙ₜ push .c (fun i => i.2.toMap) ≋ₜ
      constant (net l n F) R.C := by
  let L := net l n F
  have iso (X) :
      (Stalks.mk (Y := constant L R.C X)
        (X := fun i => i.2.c ((n i.1).c X)) fun i => i.2.backC X).IsIso :=
    isIso_mk.mpr (often l n F fun i => (F i).isoC X)
  refine ⟨{ app X := (iso X).iso, natural := ?_, mul := ?_, unit := ?_ }⟩
  · intro X Y f
    exact G.eq.mpr (often l n F fun i => (F i).naturalC f)
  · intro X Y
    apply G.eq.mpr
    refine often l n F fun i => ((F i).mulC X Y).mono fun r h => ?_
    exact ((Mor.seq_assoc ..).trans h).trans (Mor.seq_aid _).symm
  · apply G.eq.mpr
    exact often l n F fun i =>
      (F i).unitC.mono fun r h => (Mor.seq_assoc ..).trans h

end Spin

variable [HullAPI] [Full S] [Trimmed S]

private theorem localHull (h : R.EC κ) (hm : m.Strong) (s : Batch S.Token κ) :
    ∃ (W : Arith) (j : Map W S) (n : Map R W), j.Strong ∧ Injective j.token ∧
      s.val ⊆ range j.token ∧ n.seq j = m ∧ Nonempty (ReturnFilter n κ.ord.cof) := by
  have hκ := (aleph0_lt_continuum.trans h.large.continuum_lt).le
  obtain ⟨W,w,wt,ws,j,hj,ij,hits,lifts⟩ := HullAPI.hull S κ h.large.continuum_lt.le
    h.large.power_aleph0 (s.val ∪ range m.token)
    ((mk_union_le ..).trans (add_le_of_le hκ s.property
      (mk_range_le.trans (h.size.token hκ))))
  obtain ⟨n,hn,e⟩ := lifts m hm (subset_union_right.trans hits)
  exact ⟨W,j,n,hj,ij,subset_union_left.trans hits,
    Map.token_ext fun t => (n.token_seq j t).trans (e t),
    h.returns n hn wt ws⟩

open Spin

theorem wind (h : R.EC κ) (hm : m.Strong) :
    ∃ (I : Type) (l : Filter I), l.NeBot ∧ CardinalInterFilter l κ.ord.cof ∧
      Nonempty (ERet l m) := by
  obtain ⟨l,ne,ci,hits⟩ := fine (α := S.Token) (aleph0_lt_continuum.trans h.large.continuum_lt)
  have ci' : CardinalInterFilter l κ.ord.cof :=
    CardinalInterFilter.of_cardinalInterFilter_of_le (c := κ) l
      (by simpa using κ.ord.cof_le_card)
  choose W j n hj ij cover e f using localHull h hm
  let F := fun i => (f i).some
  have cL := Spin.inter l n F
  let c : Coil (net l n F) (fun i => W i.1) S := {
    rise i := j i.1
    strong i := hj i.1
    inj i := ij i.1
    covers x := (hits x).mono fun i a => Eventually.of_forall fun _ => cover i a
  }
  have c₀ := CardinalInterFilter.toCountableInterFilter (net l n F)
    (aleph0_lt_continuum.trans h.large.cof_gt)
  have := h.full
  have := h.trimmed
  exact ⟨_,net l n F,Spin.ne l n F,cL,c.wind _ (fun i => e i.1) _
    (fun i => i.2.strong) (back l n F)⟩

theorem hasRet (h : R.EC κ) (m : Map R S) (hm : m.Strong) : m.HasRet :=
  let ⟨I,l,ne,_ci,q⟩ := wind h hm
  ⟨I,l,ne,CardinalInterFilter.toCountableInterFilter _
    (aleph0_lt_continuum.trans h.large.cof_gt),q⟩

end Helix

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
