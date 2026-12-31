module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Capsule.Entry
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalDisp
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Capsule.Lens
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.ValidAt.Specialized
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Restriction
import OAI.NumberTheory.Langlands.ArithmeticIntersections.GenericPrep
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalSubrank
import OAI.NumberTheory.Langlands.PrimeBasic

/-! Even with duplicate points in the external evaluation space, the
returns descend uniquely. -/

public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Capsule

open MeasureTheory.Langlands

open Arith Filter _root_.MeasureTheory Set TimeGroup
open scoped Ac Topology

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
  {G : Type} [Group G] [MeasurableSpace G] [TopologicalSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

variable {p : Nat.Primes} {l : t.Label G}

private lemma pitch (p : Nat.Primes) (hL : 0 < L) :
    ∃ B C : Box L, ∃ b, Cross p 1 B C 0 b ∧ 0 < b := by
  let I : FBand L := ⟨0,L,hL,by simp⟩
  let B : Box L := ⟨I,2,by norm_num⟩
  let C : Box L := ⟨I.shift (logPrime p),1,by norm_num⟩
  have age : C.age < B.age := by change (1:ℝ) < 2; norm_num
  have d : 0 < crossDepth p B C :=
    mul_pos (mul_pos (sub_pos.mpr age) (logPrime_pos p))
      (lt_min (Real.exp_pos _) (Real.exp_pos _))
  exact ⟨B,C,_, ⟨by simp [B,C], age, d.le, by simp⟩, d⟩

private lemma join_zero {v : R.Place} (e : v.Eval)
    {Y : R.C} (hy : v.IsLocal Y) (A B T : Sb Y)
    (a : e.len (A ⊔ T).obj = e.len T.obj) (b : e.len (B ⊔ T).obj = e.len T.obj)
    (join : A ⊔ B = ⊤) :
    e.len (⊤ : Sb Y).obj ≤ e.len T.obj := by
  have h := (e.subrank hy).gap_sup_inf A T B T
  simp only [e.subrank_gap, sup_idem, inf_idem, join] at h
  have k := ((le_add_of_nonneg_right (e.gap_nonneg hy _ _)).trans h)
  simp only [e.gap_eq hy, a, b, sub_self, add_zero, top_sup_eq] at k
  exact sub_nonpos.mp k

variable [T2Space G] [EvalRank]

private lemma unique (ht : t.Valid) (hl : l.Valid) (hp : p ∈ t.uses)
    {m n : P.Eval p → G} (hm : l.LocalAt p m) (hn : l.LocalAt p n) : m = n := by
  funext e
  by_contra diff
  obtain ⟨U,V,oU,oV,u,v,disj⟩ := t2_separation (inv_injective.ne diff)
  let s := ((· * (m e)⁻¹) ⁻¹' U) ∩ ((· * (n e)⁻¹) ⁻¹' V)
  have os : IsOpen s := (oU.preimage (by fun_prop)).inter (oV.preimage (by fun_prop))
  have ms := os.measurableSet
  let a := ((· * m e) ⁻¹' s)ᶜ
  let b := ((· * n e) ⁻¹' s)ᶜ
  have ma : MeasurableSet a := (ms.preimage (by fun_prop)).compl
  have mb : MeasurableSet b := (ms.preimage (by fun_prop)).compl
  have sub : aᶜ ⊆ b := by
    rw [show aᶜ = _ from compl_compl _]
    exact fun x ha hb => Set.disjoint_left.mp disj
      (show x ∈ U by simpa using ha.1) (by simpa using hb.2)
  obtain ⟨B,C,d,c,pos⟩ := pitch p ht.pos
  have := ht.places.spec hp
  have loc := (P.place p).isLocal_reduce 0 d (t.S C 0).obj
  let A := l.spCell p B 0 0 d
  have ejoin : A a ⊔ A b = ⊤ := by
    have r : l.ValidAt p m := ⟨ht,hl,hp,hm⟩
    apply top_unique
    rw [← (r.cell_compl B 0 0 d ma).sup_eq_top]
    exact sup_le_sup le_rfl (ht.places.sp_mono hp _ _ _
      (hl.cell_mono B 0 ma.compl mb sub))
  let f := t.cross p B C 0 0 d
  have q := join_zero e loc (f.push (A a)) (f.push (A b)) (l.spCell p C 0 0 d sᶜ)
    (by simpa only [zpow_one, preimage_compl] using hm.cross 0 e c ms.compl)
    (by simpa only [zpow_one, preimage_compl] using hn.cross 0 e c ms.compl)
    (by rw [← Mor.push_sup, ejoin, Mor.push_top]; exact (ht.cross_epi hp c 0).range)
  rw [← ht.places.sp_top hp, Tape.Label.spCell, PrimePlaces.sp,
    e.len_sp, e.len_sp,
    show R.rank (⊤ : (t.S C 0).Cut).obj = (t.S C 0).rank from Sb.rk_top (t.S C 0).gen,
    hl.rank C 0 ms.compl] at q
  have hp' : 0 < (t.S C 0).rank := by rw [ht.rankS]; exact mul_pos ht.mult_pos C.mass_pos
  have one : (haarProb G).real sᶜ < 1 := by
    rw [measureReal_compl ms, probReal_univ, sub_lt_self_iff]
    exact ENNReal.toReal_pos (os.measure_pos _ ⟨1,by simpa [s] using And.intro u v⟩).ne'
      (measure_ne_top _ _)
  have pw : 0 < width 0 d := by simp [width,pos]
  exact (mul_lt_mul_of_pos_left (mul_lt_of_lt_one_right hp' one) pw).not_ge q

lemma descend [EvalSimplex] (ht : t.Valid) (hl : l.Valid) (hp : p ∈ t.uses)
    {D : Lens (P.place p)} {h : D.Ω → G} (r : Returns l p D h) :
    ∃ m : P.Eval p → G, l.LocalAt p m ∧ Continuous m ∧
      (P.law p).map m = D.law.map h ∧
      ∃ g : D.Ω → P.Eval p, Continuous g ∧ Function.Surjective g ∧
        MeasurePreserving g D.law (P.law p) ∧ (∀ e, (g e).len = D.len e) ∧ m ∘ g = h := by
  classical
  obtain ⟨g,c,s,pres,len⟩ := r.valid.induce
  have loc σ (k : Function.RightInverse σ g) : l.LocalAt p (h ∘ σ) := by
    refine ⟨r.direct,?_⟩
    intro j B C w a b t e cross ms
    have eq := r.crossing w (σ e) cross ms
    rw [← len (σ e), k e] at eq
    exact eq
  obtain ⟨σ,k⟩ := s.hasRightInverse
  have eq : (h ∘ σ) ∘ g = h := by
    funext x
    let τ e := if e = g x then x else σ e
    have k' : Function.RightInverse τ g := by
      intro e
      unfold τ; split
      · exact Eq.symm ‹_›
      · exact k e
    rw [unique ht hl hp (loc _ k) (loc _ k')]
    simp [τ]
  have cm : Continuous (h ∘ σ) := by
    rw [(c.isClosedMap.isQuotientMap c s).continuous_iff,eq]
    exact r.continuous
  refine ⟨_,loc _ k,cm,?_,g,c,s,pres,len,eq⟩
  rw [PrimePlaces.law, ← pres.map_eq,Measure.map_map cm.measurable c.measurable,eq]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Capsule
