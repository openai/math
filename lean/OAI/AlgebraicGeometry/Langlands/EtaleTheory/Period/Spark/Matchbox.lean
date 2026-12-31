module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period.Spark
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.RZAPI

/-! Local Kummer quasi-isomorphism on the proper site. -/

public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period

open CategoryTheory Function Inf

variable {n : ℕ} {X Y : Spc}

namespace Spark

variable (s : Spark X n) (u : Y ⟶ X)

/-- Exactness of the first two terms. -/
private def Full : Prop :=
  Injective (s.angle.app u) ∧ ∀ x : Gm.Section Y, n • x = 0 → x ∈ (s.angle.app u).range

private lemma hit (h : s.Full u) :
    Bijective ((s.kink.app u).H 0) := by
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
    induction x using Cx.induction with
    | cls x cx =>
      rw [Cx.Hom.H_cls] at hx
      have he : x = 0 := h.1 ((congrArg Prod.fst (Cx.eq_zero_of_cls _ hx)).trans (map_zero _).symm)
      exact he ▸ Cx.cls_zero _
  · intro y
    induction y using Cx.induction with
    | cls y cy =>
      have hk : n • y.1 = 0 := by
        have e := congrArg Prod.snd cy
        change _ + n • y.1 = 0 at e
        simpa using e
      obtain ⟨x,hx⟩ := h.2 _ hk
      refine ⟨Cx.cls _ x rfl,?_⟩
      rw [Cx.Hom.H_cls]
      exact Cx.cls_congr _ (Prod.ext hx rfl)

private lemma one_pos (M : Ab) (i) (x : (Cx.one M).H (i+1)) : x = 0 :=
  Subsingleton.elim ..

private lemma situ (h : s.Full u) (i) (z : (s.kink.fiber.val u).H i) :
    ∃ a : Gm.Section Y, ∀ {Z} (v : Z ⟶ Y) (b : Gm.Section Z)
      (_ : n • b = Gm.res v a), ((s.kink.fiber.r u v).H i) z = 0 := by
  let g := s.kink
  let f := km X n
  change (((g.app u).fiber).H i).carrier at z
  rcases i with _|i
  · have hz : z = 0 := by
      apply (g.app u).out_injective
      rw [map_zero]
      apply (s.hit u h).1
      rw [map_zero]
      exact ((g.app u).exact_out 0).apply_apply_eq_zero z
    exact ⟨0, fun v b _ => by rw [hz,map_zero]⟩
  obtain ⟨y,rfl⟩ := ((g.app u).exact_fiber i z).mp (one_pos ..)
  rcases i with _|i
  · have hz : (g.app u).loop 0 y = 0 :=
      ((g.app u).exact_loop 0 y).mpr ((s.hit u h).2 y)
    exact ⟨0, fun v b _ => by rw [hz,map_zero]⟩
  obtain ⟨x,rfl⟩ := ((f.app u).exact_fiber i y).mp (one_pos ..)
  cases i with
  | succ i =>
    have e : x = 0 := one_pos ..
    exact ⟨0, fun v b _ => by rw [e,map_zero,map_zero,map_zero]⟩
  | zero =>
    induction x using Cx.induction with
    | cls x cx =>
      refine ⟨x, fun v b hb => ?_⟩
      change (((g.app u).mapFiber _ _ _ (fun _ _ => (g.natural _ v ..).symm)).H _) _ = _
      rw [Cx.Hom.map_loop]
      refine Eq.trans ?_ (map_zero ((g.app (v ≫ u)).loop 1))
      congr 1
      change (((f.app u).mapFiber _ _ _ (fun _ _ => (f.natural _ v ..).symm)).H _) _ = _
      rw [Cx.Hom.map_loop]
      refine ((f.app _).exact_loop 0 _).mpr ⟨Cx.cls _ b rfl,?_⟩
      rw [Cx.Hom.H_cls,Cx.Hom.H_cls]
      exact Cx.cls_congr _ hb

private lemma vroot {R Ω : Type} [CommRing R] [Field Ω] [IsAlgClosed Ω] [Algebra R Ω]
    (hn : 0 < n) (D : Subalgebra R Ω) (hD : D.FG) (v : ValuationSubring Ω)
    (h : ∀ x ∈ D, x ∈ v) (a : Gm.Section (spec D)) :
    ∃ (E : Subalgebra R Ω) (l : D ≤ E), E.FG ∧ (∀ x ∈ E, x ∈ v) ∧
      ∃ b, n • b = Gm.res (sp (Subalgebra.inclusion l).toRingHom) a := by
  classical
  let A := (Gm.test (𝟙 _) a).toMul
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq A.val.val hn
  have hxv : x ∈ v := by
    by_cases hz : x = 0
    · exact hz ▸ zero_mem _
    rcases v.mem_or_inv_mem x with q|q
    · exact q
    obtain _|n := n
    · omega
    have t := mul_mem (h _ A.val.property) (pow_mem q n)
    rw [← hx,pow_succ',mul_assoc,inv_pow,mul_inv_cancel₀ (pow_ne_zero _ hz),mul_one] at t
    exact t
  let E := D ⊔ Algebra.adjoin R {x}
  have l : D ≤ E := le_sup_left
  let V : Subalgebra R Ω := {
    v.toSubring with algebraMap_mem' := fun _ => h _ (D.algebraMap_mem _) }
  have hV : E ≤ V :=
    sup_le (fun _ hy => h _ hy) (Algebra.adjoin_le (Set.singleton_subset_iff.mpr hxv))
  let i := (Subalgebra.inclusion l).toRingHom
  have hr : Algebra.adjoin R {x} ≤ E := le_sup_right
  let y : E := ⟨x,hr (Algebra.subset_adjoin rfl)⟩
  have hy : y^n = i A.val := Subtype.ext hx
  have yu : IsUnit y :=
    (isUnit_pow_iff hn.ne').mp (hy.symm ▸ A.isUnit.map i)
  obtain ⟨b,hb⟩ := (Gm.test_id_bijective E).2 (Additive.ofMul yu.unit)
  refine ⟨E,l,hD.sup ⟨{x},by simp⟩,fun _ hy => hV hy,b,(Gm.test_id_bijective _).1 ?_⟩
  rw [map_nsmul,hb]
  apply Additive.toMul.injective
  exact Units.ext (hy.trans (Gm.test_sp i (𝟙 _) a))

private lemma killed {R : Type} [CommRing R] (s : Spark (spec R) n) (hn : 0 < n)
    (h : ∀ {D : Type} [CommRing D] [IsDomain D] [CharZero D]
      (u : R →+* D), s.Full (sp u)) : ValKill s.kink.fiber := by
  intro Ω _ _ _ _ D hD v hv i z
  obtain ⟨a,hz⟩ := s.situ _ (h _) i z
  obtain ⟨E,l,hE,e,b,hb⟩ := vroot hn D hD v hv a
  exact ⟨E,l,hE,e,hz _ b hb⟩

variable [NeZero n]

private lemma full {D : Type} [CommRing D] [IsDomain D] (u : spec D ⟶ X)
    (h : IsPrimitiveRoot (Gm.test u s.root).toMul.val n) : s.Full u := by
  let t := Gm.test (𝟙 (spec D))
  let a : Ab.residue n →+ Gm.Section (spec D) := s.angle.app u
  change Injective a ∧ ∀ x, n • x = 0 → x ∈ a.range
  have e (i : ℕ) : (t (a (i • 1))).toMul.val = (Gm.test u s.root).toMul.val^i := by
    rw [map_nsmul,map_nsmul]
    have q : a 1 = Gm.res u s.root :=
      congrArg (Gm.res u) (angle_one s)
    rw [q]
    rfl
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
    let i := x.down.val
    have xi : i • (1 : Ab.residue n) = x := by
      apply ULift.ext
      change i • (1 : ZMod n) = x.down
      rw [nsmul_one,ZMod.natCast_zmod_val]
    suffices j : i • (1 : Ab.residue n) = 0 from xi.symm.trans j
    apply ULift.ext
    change i • (1 : ZMod n) = 0
    rw [nsmul_one,ZMod.natCast_eq_zero_iff]
    apply h.dvd_of_pow_eq_one
    rw [← e,xi,hx,map_zero]
    rfl
  · intro x hx
    have pow : (t x).toMul.val ^ n = 1 :=
      congrArg (fun a => a.toMul.val) (show n • t x = 0 by rw [← map_nsmul,hx,map_zero])
    obtain ⟨i,_,q⟩ := h.eq_pow_of_pow_eq_one pow
    exact ⟨i • 1, (Gm.test_id_bijective _).1
      (Additive.toMul.injective (Units.ext ((e i).trans q)))⟩

lemma ignite (rz : RZAPI) {R : Type} [CommRing R] (s : Spark (spec R) n)
    (h : ∀ {D : Type} [CommRing D] [IsDomain D] [CharZero D]
      (u : R →+* D), IsPrimitiveRoot (Gm.test (sp u) s.root).toMul.val n)
    (c : Rigid (cache (spec R) (.residue n)))
    {v : X ⟶ spec R} (hv : properSite.Chart v) (z) :
    ∃ x, (s.pull v).Lit x z := by
  have hit := rz s.kink c (s.killed (NeZero.pos _) (fun u => s.full _ (h u)))
  unfold Lit Matches
  rw [← s.kink_pull v]
  exact ((hit.pull hv).qi 2).2 _

end Spark
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period
