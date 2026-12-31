module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.SleeveAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Clearing
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.MaskKit

/-!
# Filling along rays
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open ED ED.Torsion ED.Code Mirror Spindle Var Hull.Cross
open scoped Ac Space

variable [Division] [TorsionData] [Phases]


namespace Sleeve

variable {M : ModeAlg} {w : Spindle.Tree} {b : Grip M w} {J : Set (Ticket M w)}

omit [Division] [TorsionData] [Phases] in
/-- Each open patch of the cover has enough transverse directions. -/
lemma transverse_basis (h : J ∈ b.cover) :
    ∃ (I : Type) (_ : Fintype I) (p : Module.Basis I P (w.channel → P)),
      ∀ i, ∃ n : Channel w, vp n = p i ∧ n ≠ 0 ∧ ∃ j ∈ J, j.Transverse n := by
  classical
  let R := {u | ∃ n : Channel w, vp n = u ∧ ∃ j ∈ J, j.Transverse n}
  have span (i : w.pos) (k : Fin 2) :
      (Pi.single (i,k) 1 : w.channel → P) ∈ Submodule.span P R := by
    let u (k : Fin 2) : Channel w := Pi.single (i,k) 1
    have hx : b.x ∈ J → vp (u 1) ∈ Submodule.span P R := by
      intro e
      refine Submodule.subset_span ⟨_,rfl,b.x,e,fun z hz a => ?_⟩
      obtain ⟨x,-,rfl⟩ := List.mem_map.mp hz
      simp [u,Pi.single_apply,castRay_apply]
    have hy : b.y ∈ J → vp (u 0) ∈ Submodule.span P R := by
      intro e
      refine Submodule.subset_span ⟨_,rfl,b.y,e,fun z hz a => ?_⟩
      obtain ⟨x,-,rfl⟩ := List.mem_map.mp hz
      simp [u,Pi.single_apply,Fin.sum_univ_two,castRay_apply]
    have hz : b.z ∈ J → vp (u 0) - vp (u 1) ∈ Submodule.span P R := by
      intro e
      refine Submodule.subset_span ⟨_,vp_sub _ _,b.z,e,fun z hz a => ?_⟩
      obtain ⟨x,-,rfl⟩ := List.mem_map.mp hz
      simp [u,Pi.single_apply,Fin.sum_univ_two,castRay_apply]
    have both : vp (u 0) ∈ Submodule.span P R ∧ vp (u 1) ∈ Submodule.span P R := by
      simp only [Grip.cover, Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rcases h with h|h|h
      · exact ⟨hy (by simp [h]),hx (by simp [h])⟩
      · specialize hx (by simp [h])
        exact ⟨by simpa using Submodule.add_mem _ (hz (by simp [h])) hx, hx⟩
      · specialize hy (by simp [h])
        exact ⟨hy,by simpa using Submodule.sub_mem _ hy (hz (by simp [h]))⟩
    rw [show Pi.single (i,k) (1 : P) = vp (u k) by simp [u,vp_single]]
    fin_cases k
    · exact both.1
    · exact both.2
  obtain ⟨L,sub,e,li⟩ := exists_linearIndependent P R
  have := li.finite
  have cover : ⊤ ≤ Submodule.span P (Set.range (Subtype.val : L → _)) := by
    rw [Subtype.range_val,e]
    intro x _
    rw [show x = ∑ i, x i • Pi.single i (1 : P) by funext i; simp [Pi.single_apply]]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (span i.1 i.2))
  let p := Module.Basis.mk li cover
  refine ⟨L,Fintype.ofFinite _,p,fun i => ?_⟩
  obtain ⟨n,eq,h⟩ := sub (show p i ∈ L by simp [p])
  exact ⟨n,eq,fun e => p.ne_zero i (eq.symm.trans (by rw [e,vp_zero])),h⟩

variable [MaskKit]
  {G : Ac.{0}} [Abel G] {S : Atelier G (Ticket M w)}
  {A : Diagram w.channel G} {T : Target G} {r : S.M (A 0)}

structure Keys (A : Diagram w.channel G) (T : Target G) (r : S.M (A 0)) : Prop where
  pen : IsPencil T Set.univ A
  sound (a) : S.Sound r r (T.scalar a _)
  denom {n : Channel w} : n ≠ 0 → Denominators A (vp n)
  free {n : Channel w} (hn : n ≠ 0) {j : Ticket M w}
    (hj : j.Transverse n) (s) : S.Good j r r (ratio A (vp n) s 0)

namespace Keys

omit [MaskKit] in
lemma cover_basis (k : Keys A T r) (h : J ∈ b.cover) :
    ∃ (I : Type) (_ : Fintype I) (p : Module.Basis I P (w.channel → P)),
      (∀ i, Denominators A (p i)) ∧
      (∀ i s, ∃ j ∈ J, S.Good j r r (ratio A (p i) s 0)) := by
  obtain ⟨I,_,p,hp⟩ := transverse_basis h
  refine ⟨I,inferInstance,p,fun i => ?_,fun i s => ?_⟩
  · obtain ⟨n,e,hn,-⟩ := hp i
    rw [← e]
    exact k.denom hn
  · obtain ⟨n,e,hn,j,hj,t⟩ := hp i
    rw [← e]
    exact ⟨j,hj,k.free hn t s⟩

lemma filled (k : Keys A T r) (h : S.Stock r) :
    ∃ F : Cloth S A, F.m 0 = r := by
  obtain ⟨xs,hx⟩ := exists_rich w.pos
  let b : Grip M w := ⟨1,xs⟩
  have loc : ∀ J ∈ b.cover, ∃ p : Patch A, Laced r J p := by
    intro J hj
    obtain ⟨I,_,p,hd,hr⟩ := k.cover_basis hj
    exact (MaskKit.facts k.pen).laced p hd k.sound hr
  obtain ⟨p,-⟩ := loc _ (.inl rfl)
  obtain ⟨F,e,-⟩ := fill (h.clears (b := b) hx) p r loc
  exact ⟨F,e⟩

variable [Measured G] {F : Cloth S A}

lemma lock (k : Keys A T (F.m 0)) {a c}
    (h : {a,c} ∈ b.cover) :
    F.Locks a c := by
  obtain ⟨I,_,p,hd,hr⟩ := k.cover_basis h
  apply (MaskKit.facts k.pen).locks F p hd
  intro i s
  obtain ⟨j,e,g⟩ := hr i s
  simp at e
  rcases e with rfl|rfl
  · exact .inl g
  · exact .inr g

lemma weft (k : Keys A T (F.m 0)) : Weft F where
  left b := k.lock (b := b) (.inr (.inl rfl))
  right b := k.lock (b := b) (.inr (.inr rfl))
  across j n hj := by
    change F.val j (twice (vp n)) ⊤ = _
    by_cases hn : n = 0
    · rw [hn,vp_zero,twice]
      erw [Width.sq_zero,smul_zero]
    obtain ⟨_,-,e,-⟩ := (MaskKit.facts k.pen).transverse F (k.denom hn) (k.free hn hj) 0
    rwa [zero_add] at e

end Keys
end Sleeve

end OAI.NumberTheory.Langlands.FundamentalCurve.Down
