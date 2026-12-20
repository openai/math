module

public import OAI.NumberTheory.BSD.RADCOM.C11.XY.Step

/-! Perfect evaluations imply avoidance. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11.XY

open CategoryTheory AG AG.Space C11EC

variable {C : Sheet} [C.Linear KB] {W : C.Ob} {I : Type} [Fintype I]
variable (P : GaugeOp W I) (a : I → Γ) (w : I → ℤ)

variable (d : ℕ)

local notation "Y" => P.aff
local notation "c" => Spec.coord KB P.A

/-- Actual section values (before gauge). -/
def Actual (v : Γ → P.A) : Prop :=
  ∃ f ∈ (actual P a w (d • theta)).sects, ∀ r,
    (atPoint (tor r)).comap f = P.base (pathT a w r) * c (v r)

def gauged (v : Γ → P.A) (r : Γ) : W.End :=
  P.gauge (pathT a w r) * P.act (v r)

/-- Observing algebra: reads all interpolation in this degree and path. -/
def Observes (S : Subalgebra KB W.End) : Prop :=
  ∀ (D : Finset Γ), D.card = d → ∀ t, ∃ h : D → W.End,
    (∀ i, h i ∈ S) ∧ ∀ v, Actual P a w d v →
      gauged P a w v t = ∑ i : D, h i * gauged P a w v i

variable {P a w d} {S : Subalgebra KB W.End}

lemma actual_eq [PathFacts] (hd : 1 ≤ d) {v} (hv : Actual P a w d v) :
    ∃ b, gauged P a w v = (P.secMat a w (d • theta) d).mulVec b := by
  obtain ⟨f,hf,e⟩ := hv
  obtain ⟨v',e',b,h⟩ := actual_eval P a w (twist_theta d) (by omega) hf
  obtain rfl : v = v' := funext fun r => Spec.coord_injective KB P.A
      ((P.base_spec _).unit.mul_left_cancel ((e r).symm.trans (e' r)))
  exact ⟨b,funext h⟩

lemma observes_of [PathFacts] (hd : 1 ≤ d)
    (h :
      let m := P.secMat a w (d • theta) d
      ∀ D : Finset Γ, D.card = d →
        ∃ n : Matrix (Fin (d : ℤ).toNat) D W.End,
          n * m.submatrix (fun i : D => i.val) id = 1 ∧ ∀ t j, (m * n) t j ∈ S) :
    Observes P a w d S := by
  intro D hD t
  obtain ⟨n,hn,h⟩ := h D hD
  refine ⟨_,h t,?_⟩
  intro v hv
  obtain ⟨b,hb⟩ := actual_eq hd hv
  rw [hb]
  let m := P.secMat a w (d • theta) d
  change _ = (m * n).mulVec ((m.submatrix (fun i : D => i.val) id).mulVec b) t
  rw [Matrix.mulVec_mulVec,Matrix.mul_assoc,hn,Matrix.mul_one]

lemma Observes.single (obs : Observes P a w d S)
    {D : Finset Γ} (hD : D.card = d) {r} (hr : r ∈ D) {v}
    (hv : Actual P a w d v) (z : ∀ i ∈ D, i ≠ r → v i = 0)
    (t) :
    ∃ m ∈ S, gauged P a w v t = m * gauged P a w v r := by
  obtain ⟨h,mem,e⟩ := obs D hD t
  refine ⟨_,mem ⟨r,hr⟩,?_⟩
  classical
  rw [e v hv, Finset.sum_eq_single (⟨r,hr⟩ : D)]
  · intro i _ hi
    have hn : i.val ≠ r := fun e => hi (Subtype.ext e)
    rw [gauged, z _ i.property hn, map_zero,mul_zero,mul_zero]
  · simp

lemma coprime_fields {A : Type} [CommRing A] [Algebra KB A] {x y : A}
    (h : ∀ (F : Type) [Field F] [Algebra KB F] (p : A →ₐ[KB] F), p x = 0 → p y ≠ 0) :
    IsCoprime x y := by
  rw [← Ideal.isCoprime_span_singleton_iff,Ideal.isCoprime_iff_add, Ideal.one_eq_top]
  by_contra hn
  obtain ⟨m,hm,hle⟩ := Ideal.exists_le_maximal (Ideal.span {x} + Ideal.span {y}) hn
  have hle' : Ideal.span {x} ≤ m ∧ Ideal.span {y} ≤ m := sup_le_iff.mp hle
  let := Ideal.Quotient.field m
  exact h _ (Ideal.Quotient.mkₐ KB m)
    (Ideal.Quotient.eq_zero_iff_mem.mpr (hle'.1 (Ideal.subset_span (Set.mem_singleton _))))
    (Ideal.Quotient.eq_zero_iff_mem.mpr (hle'.2 (Ideal.subset_span (Set.mem_singleton _))))

lemma Observes.unimod [IsDedekindFiniteMonoid W.End] (obs : Observes P a w d S)
    (hp : P.Reflects)
    {D : Finset Γ} (hD : D.card = d) {r} (hr : r ∈ D) {v}
    (hv : Actual P a w d v) (z : ∀ i ∈ D, i ≠ r → v i = 0)
    {t} (hu : IsCoprime (v r) (v t)) :
    IsUnit (v r) := by
  obtain ⟨m,_,e⟩ := obs.single hD hr hv z t
  let k : W.End := ↑((P.gauge (pathT a w t))⁻¹) * (m * P.gauge (pathT a w r))
  unfold gauged at e
  have h : P.act (v t) = k * P.act (v r) := by
    unfold k
    rw [mul_assoc,mul_assoc,←e,Units.inv_mul_cancel_left]
  obtain ⟨x,y,hu⟩ := hu
  have e' := congrArg P.act hu
  rw [map_add,map_mul,map_mul,map_one,h,← mul_assoc,← add_mul] at e'
  exact hp _ ⟨⟨_,_,mul_eq_one_comm.mp e',e'⟩,rfl⟩

lemma tor_separate {Z : Space KB} {R : LR KB} (p : Z R) {r t : Γ}
    (h : tor r p = tor t p) : r = t := by
  by_contra hn
  have e := congrArg (fun x => pointS t x) h
  have a i : pointS t (tor i p) = algebraMap KB R (evalT (pointS t) i) :=
    congrArg (Fn.eval p) ((isTwist_pointL t).comap_tor (pointS_mem t) i)
  rw [a,a,evalT_pointS_one hn,(evalT_pointS_zero t t).mpr rfl,map_one,map_zero] at e
  exact one_ne_zero e

lemma Observes.avoids [CodeFacts] [CubeLaw] [PathFacts] [IsDedekindFiniteMonoid W.End]
    (obs : Observes P a w d S)
    (hp : P.Reflects) (hd : 4 ≤ d) :
    Avoids (walk P w) := by
  intro r
  classical
  obtain ⟨t,ne⟩ := exists_ne r
  obtain ⟨D,hD,dis,b,mem,zero⟩ :=
    CodeFacts.boost (twist_theta (d-1)) (by omega) {r,t}
  obtain ⟨s,hs⟩ := bridge P a w
  have m := canon_mul mem (sectionOne_mem (z := walk P w))
  rw [show 1 + (d-1) = d by omega] at m
  have m' := Line.mul_mem (hs d).mem m
  rw [sub_add_cancel] at m'
  obtain ⟨v,e,_⟩ := actual_eval P a w (twist_theta d) (by omega) m'
  have hv : Actual P a w d v := ⟨_,m',e⟩
  simp only [map_mul,sectionOne,comap_chain,atPoint_fst,at_shifted,
    (twist_theta _).comap_tor mem] at e
  have nr : r ∉ D := fun h => Finset.disjoint_left.mp dis h (by simp)
  have nt : t ∉ D := fun h => Finset.disjoint_left.mp dis h (by simp)
  have cp : IsCoprime (v r) (v t) := by
    refine coprime_fields ?_
    intro F _ _ p zr zt
    let : Curve.aux.Smooth F := Curve.aux.smooth_map (algebraMap KB F)
    let q : (Y) (LR.of KB F) := p
    have hz (i) (hi : i ∉ D) (zi : p (v i) = 0) :
        tor i q = -(walk P w q) := by
      rw [eq_neg_iff_add_eq_zero, ← Curve.Proj.z_eq_zero]
      have z : Fn.eval q (c (v i)) = 0 := zi
      have nz1 := (((hs d).unit.map (atPoint (tor i)).comap).map (Fn.eval q)).ne_zero
      have nz2 := (((isUnit_iff_ne_zero.mpr ((zero i).not.mpr hi)).map
        (algebraMap KB (Y).Fn)).map (Fn.eval q)).ne_zero
      have k := congrArg (Fn.eval q) (e i)
      rw [map_mul,map_mul,map_mul,z,mul_zero,mul_eq_zero,or_iff_right nz1,mul_eq_zero,
        or_iff_right nz2] at k
      exact k
    exact ne (tor_separate q ((hz t nt zt).trans (hz r nr zr).symm))
  have u := obs.unimod hp
    (D := insert r D) (by rw [Finset.card_insert_of_notMem nr]; omega)
    (Finset.mem_insert_self r D) hv (by
      intro i hi hne
      apply Spec.coord_injective KB P.A
      apply (P.base_spec (pathT a w i)).unit.mul_left_cancel
      rw [←e, (zero i).mpr ((Finset.mem_insert.mp hi).resolve_left hne),
        map_zero,zero_mul,mul_zero,map_zero,mul_zero]) cp
  have vu := (P.base_spec (pathT a w r)).unit.mul (u.map c)
  rw [←e] at vu
  intro R p
  exact (isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_right vu)).map (Fn.eval p)

end OAI.NumberTheory.BSD.RADCOM.C11.XY
