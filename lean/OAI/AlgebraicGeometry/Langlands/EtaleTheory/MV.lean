module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Cx.MV
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Image
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.SheafSupport

/-! # Mayer–Vietoris for a binary cover -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory Function

variable {S : Site} {X U V W : Spc}

/-- Cover by two chart subobjects. -/
structure Site.Binary (S : Site) (u : U ⟶ X) (v : V ⟶ X) : Prop where
  left : S.Chart u
  right : S.Chart v
  mono_left : Mono u
  mono_right : Mono v
  cover : ∀ p : S.Pt X, p.Hit u ∨ p.Hit v

variable {u : U ⟶ X} {v : V ⟶ X} {l : W ⟶ U} {r : W ⟶ V}

lemma Site.Binary.flip (h : S.Binary u v) : S.Binary v u :=
  ⟨h.right,h.left,h.mono_right,h.mono_left, fun p => (h.cover p).symm⟩

namespace Psh.Display

variable {F : Psh X} (D : F.Display S)
include D

lemma coord_ρ (hu : S.Chart u) (x p) :
    D.coord hu (F.ρ u x) p = D.coord (S.id X) x (p.map u) :=
  D.natural u (S.id X) hu x p

lemma ρ_zero (hu : S.Chart u) (x) :
    F.ρ u x = 0 ↔ ∀ p, p.Hit u → D.coord (S.id X) x p = 0 := by
  rw [← (D.bij hu).1.eq_iff, map_zero, funext_iff]
  simp only [coord_ρ]
  exact ⟨by rintro h _ ⟨p,rfl⟩; exact h p,fun h p => h _ (p.hit u)⟩

lemma surjective (hu : S.Chart u) [Mono u] : Surjective (F.ρ u) := by
  intro y
  have h (p : S.Pt X) : ∃ z : D.pt p, ∀ q, q.map u = p → HEq z (D.coord hu y q) := by
    by_cases hp : p.Hit u
    · obtain ⟨q,rfl⟩ := hp
      refine ⟨D.coord hu y q,fun r e => ?_⟩
      cases Site.Pt.map_inj_mono S u e
      rfl
    · exact ⟨0,fun q e => (hp ⟨q,e⟩).elim⟩
  choose z hz using h
  obtain ⟨x,hx⟩ := (D.bij (S.id X)).2 z
  exact ⟨x,(D.bij hu).1 (funext fun q => by rw [coord_ρ,hx]; exact eq_of_heq (hz _ _ rfl))⟩

variable (h : S.Binary u v)
include h

lemma inj {x y} (a : F.ρ u x = F.ρ u y) (b : F.ρ v x = F.ρ v y) : x = y := by
  rw [← sub_eq_zero, ← map_sub,D.ρ_zero h.left] at a
  rw [← sub_eq_zero, ← map_sub,D.ρ_zero h.right] at b
  rw [← sub_eq_zero, ← (D.bij (S.id X)).1.eq_iff, map_zero]
  exact funext fun p => (h.cover p).elim (a p) (b p)

lemma glue (sq : IsPullback l r u v) {y z}
    (e : F.r u l y = F.res r sq.w.symm z) :
    ∃ x, F.ρ u x = y ∧ F.ρ v x = z := by
  classical
  have := h.mono_left
  have := h.mono_right
  obtain ⟨y,rfl⟩ := D.surjective h.left y
  obtain ⟨z,rfl⟩ := D.surjective h.right z
  let c := D.coord (S.id X)
  have hw := S.comp (S.base_change sq h.right) h.left
  rw [F.r_ρ,F.res_ρ,← sub_eq_zero, ← map_sub,D.ρ_zero hw] at e
  obtain ⟨x,hx⟩ := (D.bij (S.id X)).2 fun p => if p.Hit u then c y p else c z p
  refine ⟨x,(D.bij h.left).1 (funext fun p => ?_),
    (D.bij h.right).1 (funext fun q => ?_)⟩
  · rw [coord_ρ,coord_ρ,hx]
    exact ite_eq_left (p.hit u)
  · rw [coord_ρ,coord_ρ,hx]
    beta_reduce
    split
    · rename_i hq
      obtain ⟨t,rfl⟩ := (Site.Pt.hit_base sq q).mpr hq
      specialize e ((t.map r).map v) (by
        change (t.map (r ≫ v)).Hit _
        rw [← sq.w]; exact t.hit _)
      rw [map_sub,Pi.sub_apply,sub_eq_zero] at e
      exact e
    · rfl

end Psh.Display

namespace Site.Binary

variable (h : S.Binary u v)
include h

lemma mv (sq : IsPullback l r u v) (A : Coeff X) (d : ∀ i, (A.term i).Discontinuous S) :
    Cx.MV (A.ρ u) (A.ρ v) (A.r u l) (A.res r sq.w.symm) := by
  intro i
  let D := (d i).some
  constructor
  · intro x y e
    exact D.inj h (congrArg Prod.fst e) (congrArg Prod.snd e)
  · intro w
    change (A.r u l).f i w.1 - (A.res r sq.w.symm).f i w.2 = 0 ↔ _
    rw [sub_eq_zero]
    constructor
    · intro e
      obtain ⟨x,a,b⟩ := D.glue h sq e
      exact ⟨x, Prod.ext a b⟩
    · rintro ⟨x,rfl⟩
      exact (A.r_ρ ..).trans (A.res_ρ r _ i x).symm
  · have hw := S.comp (S.base_change sq h.right) h.left
    have := h.mono_left
    have := h.mono_right
    have := sq.mono_fst_of_mono
    intro y
    obtain ⟨x,e⟩ := D.surjective hw y
    refine ⟨((A.ρ u).f i x,0), ?_⟩
    change (A.r u l).f i ((A.ρ u).f i x) - (A.res r sq.w.symm).f i 0 = y
    rw [A.r_ρ,map_zero,sub_zero]
    exact e

lemma coeff (sq : IsPullback l r u v) (A : Coeff X) :
    Cx.MV (A.pullR S u) (A.pullR S v) ((A.pull u).pullR S l)
      ((A.derived S).res r sq.w.symm) :=
  h.mv sq _ (A.discontinuous_derived S)

lemma sh (sq : IsPullback l r u v) (A : Sh S X) :
    Cx.MV (A.pullR u) (A.pullR v) ((A.pull u).pullR l)
      (A.resolved.res r sq.w.symm) := by
  have d : ∀ i, (A.resolved.term i).Discontinuous S := by
    rw [Sh.resolved_eq]
    exact A.psh.one.discontinuous_derived S
  exact h.mv sq _ d

end Site.Binary

namespace Coeff

lemma res_congr_mono (A : Coeff X) [Mono u]
    {a b : V ⟶ U} {e : a ≫ u = v} {d : b ≫ u = v} :
    A.res a e = A.res b d :=
  A.res_congr ((cancel_mono u).mp (e.trans d.symm))

variable {U' V' W' : Spc} {u' : U' ⟶ X} {v' : V' ⟶ X} {l' : W' ⟶ U'} {r' : W' ⟶ V'}

/--
Compatibility with refinements. Apply e.g. to `A := F.resolved` and the
`Cx.MV` proofs from `Site.Binary.sh`.
-/
lemma mv_refine (A : Coeff X) [Mono u] [Mono v]
    (e : r ≫ v = l ≫ u) (e' : r' ≫ v' = l' ≫ u')
    (s : Cx.MV (A.ρ u) (A.ρ v) (A.r u l) (A.res r e))
    (s' : Cx.MV (A.ρ u') (A.ρ v') (A.r u' l') (A.res r' e'))
    (a : U' ⟶ U) (ea : a ≫ u = u') (b : V' ⟶ V) (eb : b ≫ v = v')
    (c : W' ⟶ W) (ec : c ≫ l ≫ u = l' ≫ u')
    (i x) :
    s'.δ i ((A.res c ec).H i x) = s.δ i x := by
  rw [s.naturality s' A.Ob.id (A.res a ea) (A.res b eb), Cx.Hom.id_H]
  · rfl
  · exact fun _ _ => (A.res_ρ ..).symm
  · exact fun _ _ => (A.res_ρ ..).symm
  · intro j y
    rw [← res_rfl,← res_rfl _ l,A.res_res,A.res_res]
    congr 2
    exact A.res_congr_mono
  · intro j y
    rw [A.res_res,A.res_res]
    congr 2
    exact A.res_congr_mono

end Coeff
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
