module

public import OAI.AlgebraicGeometry.ZilberPink.Conclusions
public import OAI.AlgebraicGeometry.ZilberPink.Listing.Projective
public import OAI.AlgebraicGeometry.ZilberPink.Listing.Refine
import OAI.AlgebraicGeometry.ZilberPink.Transfer.AlgebraicOptima
import OAI.NumberTheory.Transcendence.Eff.StandardCode

/-!
# Output coding task
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Listing

open OAI.NumberTheory.Transcendence Effective Geo
open AG Set Classical

open OAI.NumberTheory.Transcendence.Analytic

variable {S : Type} [Var S] [QForm S] (special : Set S → Prop)
  {n : ℕ} (j : S → CP (Fin n))

def triples (l : Finset (Set S × ℕ)) :=
  l.image fun p => (j '' p.1, p.2, j '' specialClosure special p.1)

variable {special j} (hs : SpecialSpec special) (hd : ∀ W, special W → Defined W) (q : QMorph j)
include hs hd q

lemma triple_output {X : Set S} (hx : Coded X)
    {l : Finset (Set S × ℕ)} (h : ExactList special X l) :
    ∃ o : ListCode, (o.projective n).Nodup ∧
      (o.projective n).toFinset = triples special j l := by
  let f (x : FormulaCode × ℕ × FormulaCode) :=
    (x.1.projective n, x.2.1, x.2.2.projective n)
  let r := triples special j l
  let o : ListCode := r.toList.map (Function.invFun f)
  have e : o.projective n = r.toList := by
    change (r.toList.map _).map f = _
    rw [List.map_map]
    refine (List.map_congr_left (g := id) fun t ht => Function.invFun_eq ?_).trans (List.map_id _)
    obtain ⟨⟨Z,d⟩,hz,rfl⟩ := Finset.mem_image.mp (Finset.mem_toList.mp ht)
    have opt := ((h Z d).mp hz).1
    have sp := hs.sp opt.irr
    have cZ : Coded Z :=
      ⟨opt.closed ▸ (zc_zcl.zk.inter hx.zk), Optimal.defined opt hs hd hx.defined⟩
    have cW : Coded (specialClosure special Z) := ⟨(hs.closed _ sp).zk, hd _ sp⟩
    obtain ⟨a,ha⟩ := (cZ.image q).exists_projective
    obtain ⟨b,hb⟩ := (cW.image q).exists_projective
    exact ⟨(a,d,b), Prod.ext ha (Prod.ext rfl hb)⟩
  exact ⟨o,by simp [e,r, Finset.nodup_toList]⟩

variable [Code S] (h : Can (exactTask special))
include h

lemma can_triples : Can (ALL X, INPUT l, ALL _ : ExactList special X l,
    getE (triples special j l)) := by
  have := eff_image q
  eff_intro X l hl
  eff_apply can_finset_image_on
  · eff
  · eff
  · eff_intro p hp
    have ho := (hl p.1 p.2).mp hp
    eff_have := (can_specialClosure hs hd h) _ _ ho.1.irr ho.2
    · eff
    · eff
    eff

def Result (sp : Set S → Prop) (g : S → CP (Fin n)) (p : FormulaCode) (o : ListCode) : Prop :=
  ZLC (g ⁻¹' p.projective n) → (o.projective n).Nodup ∧
    ∀ t, t ∈ o.projective n ↔
      ∃ Z, Optimal sp (g ⁻¹' p.projective n) Z ∧
        t = (g '' Z, defect sp Z, g '' specialClosure sp Z)

lemma output : Algorithm special j := by
  apply (can_iff_computable (Spec := Result special j)).mp
  have : Eff (ListCode.projective n) := by
    eff_intro o
    eff_via o.map fun x => (x.1.projective n, x.2.1, x.2.2.projective n)
    · eff
    · rfl
  have := eff_preimage q
  eff_intro p
  let X := j ⁻¹' p.projective n
  eff_have hx : getE X
  · unfold X; eff
  eff_cases lc : ZLC X
  · eff
  · eff_obtain l hl := h X lc
    · eff
    eff_have := (can_triples hs hd q h) X l hl
    · eff
    eff_obtain o ho : FIND o : ListCode, (o.projective n).Nodup ∧
        (o.projective n).toFinset = triples special j l
    · eff_search
      · exact triple_output hs hd q (coded hx) hl
      · eff
      · eff
    eff_use o
    · eff
    · refine fun _ => ⟨ho.1, fun t => ?_⟩
      rw [← List.mem_toFinset, ho.2, triples, Finset.mem_image]
      constructor
      · rintro ⟨⟨Z,d⟩,hz,rfl⟩
        obtain ⟨opt,rfl⟩ := (hl Z d).mp hz
        exact ⟨Z,opt,rfl⟩
      · rintro ⟨Z,opt,rfl⟩
        exact ⟨_, (hl Z _).mpr ⟨opt,rfl⟩, rfl⟩
  · eff_use []
    · eff
    · exact fun e => (lc e).elim

end OAI.AlgebraicGeometry.ZilberPink.Listing
