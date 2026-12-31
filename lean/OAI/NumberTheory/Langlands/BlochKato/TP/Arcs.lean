module

public import OAI.NumberTheory.Langlands.BlochKato.TP.PRep
public import OAI.NumberTheory.Langlands.BlochKato.TP.Triple
public import OAI.GroupTheory.Langlands.GS
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spots
public import OAI.NumberTheory.Langlands.SelmerGlobal
public import OAI.NumberTheory.Langlands.FRep.H0
import OAI.NumberTheory.Langlands.FRep.Invariants

/-!
# Arithmetic coefficients for the slope computation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open FRep Module _root_.Matrix

/-- Integral arithmetic coefficients: action and auxiliary width. -/
structure Arcs (p : ℕ) [Fact p.Prime] (I J : Type) [Fintype I] [DecidableEq I] where
  ρ : AbsGal ℚ →* Matrix I I ℤ_[p]
  D : AbsGal (pSpot p).Comp → Matrix I J ℤ_[p]

namespace Arcs

open GroupTheory.Langlands

variable {p : ℕ} [Fact p.Prime] {I J : Type} [Fintype I] [DecidableEq I] (s : Arcs p I J)

abbrev X := pRep s.ρ

abbrev plus := (s.X.galRes archSpot.loc).h0

open scoped Classical in
def δ (v : Place ℚ) : AbsGal v.Comp → Matrix I J ℤ_[p] :=
  if h : (pSpot p).toPlace = v then h ▸ s.D else fun _ => 0

@[simp] lemma δ_here : s.δ (pSpot p).toPlace = s.D := dite_eq_left rfl
lemma δ_there {v} (h : (pSpot p).toPlace ≠ v) : s.δ v = fun _ => 0 := dite_eq_right h

def triple (S : Finset (Place ℚ)) :
    Triple p (AbsGal ℚ) (GS S) I J (↥S) (fun v => AbsGal v.val.Comp) where
  π := GS.pi S
  act := s.ρ
  loc v := v.val.loc.galMap
  δ v := s.δ v.val

variable [Fintype J]

abbrev space (S : Finset (Place ℚ)) :=
  (s.triple S).space PadicInt.Coe.ringHom

section
variable [PeriodRings]

abbrev sel := s.X.selmerOver p ∅
abbrev height := finrank ℚ_[p] s.sel

/-- Arithmetic checks needed in the slope argument. -/
structure On : Prop where
  finite : FiniteDimensional ℚ_[p] s.sel
  vanishes (v : FinPlace ℚ) : (s.X.loc v).h0 = 0
  columns (t : J → ℚ_[p]) :
    let P := s.X.loc (pSpot p)
    ∃ z : P.Z1, (∀ g, z g = ((s.D g).map PadicInt.Coe.ringHom) *ᵥ t) ∧
      P.mkH1 z ∈ P.localCondition p .f ∧
      (P.mkH1 z = 0 → t = 0)

end

variable {S : Finset (Place ℚ)}

private lemma works (x : s.space S) :
    (s.triple S).Works PadicInt.Coe.ringHom x.val :=
  ((s.triple S).mem_space _ _).mp x.property

private def coc (x : s.space S) : s.X.Z1 :=
  .mk (fun g => x.val.2.1 (GS.pi S g)) (by
    intro g h
    rw [map_mul, add_comm]
    exact (s.works x).cocycle g _)
    (fun (f : (I → ℚ_[p]) →ₗ[ℚ_[p]] ℚ_[p]) =>
      f.continuous_of_finiteDimensional.comp ((s.works x).cont.comp (GS.pi S).continuous))

private lemma prim (x : s.space S) (v : Place ℚ) (h : v ∈ S) g :
    s.coc x (v.loc.galMap g) =
      s.X.ρ (v.loc.galMap g) (x.val.2.2 ⟨v,h⟩) - x.val.2.2 ⟨v,h⟩ +
      ((s.δ v g).map PadicInt.Coe.ringHom) *ᵥ x.val.1 :=
  (s.works x).primitive ⟨v,h⟩ g

variable [PeriodRings]

private lemma spot (hs : s.On) (hp : (pSpot p).toPlace ∈ S) (x : s.space S) :
    s.X.locH1 (pSpot p) (s.X.mkH1 (s.coc x)) ∈ (s.X.loc (pSpot p)).localCondition p .f ∧
      (s.X.mkH1 (s.coc x) = 0 → x.val.1 = 0) := by
  obtain ⟨z,hz,hm,ht⟩ := hs.columns x.val.1
  have h : s.X.locH1 (pSpot p) (s.X.mkH1 (s.coc x)) =
      (s.X.loc (pSpot p)).mkH1 z := by
    rw [locH1_mkH1, mkH1_eq_mkH1]
    refine ⟨x.val.2.2 ⟨_,hp⟩, fun g => ?_⟩
    rw [sub_eq_iff_eq_add, hz]
    simpa only [δ_here] using! s.prim x _ hp g
  rw [h]
  refine ⟨hm, fun hh => ht ?_⟩
  rw [← h, hh, map_zero]

set_option backward.isDefEq.respectTransparency.types false in
private lemma sel_mem (hs : s.On) (hp : (pSpot p).toPlace ∈ S) (x : s.space S) :
    s.X.mkH1 (s.coc x) ∈ s.sel := by
  apply (s.X.mem_selmerOver p ∅ _).mpr
  intro v
  rw [BK.gOn_empty]
  by_cases hv : v = pSpot p
  · subst v
    exact (s.spot hs hp x).1
  rw [localCondition_away, awayCondition_f, locH1_mkH1, mkH1_mem_unramH1]
  · by_cases h : v.toPlace ∈ S
    · refine ⟨x.val.2.2 ⟨_,h⟩, fun g _ => ?_⟩
      have h' : (pSpot p).toPlace ≠ v.toPlace := by simpa using Ne.symm hv
      simpa [s.δ_there h'] using! s.prim x _ h g
    · refine ⟨0, fun g hg => ?_⟩
      rw [map_zero, sub_zero]
      have e : GS.loc S v g = GS.pi S 1 := by rw [GS.loc_inertia S v h hg, map_one]
      change x.val.2.1 (GS.loc S v g) = _
      rw [e]
      exact (s.coc x).map_one
  · rw [v.resChar_comp]
    refine fun e => hv (FinPlace.p_injective (Subtype.ext ?_))
    simpa [pSpot] using e

private abbrev invs (v : Place ℚ) : Submodule ℚ_[p] s.X :=
  (s.X.galRes v.loc).ρ.invariants

private lemma kernel (hs : s.On) (hp : (pSpot p).toPlace ∈ S)
    (ha : archSpot ∈ S)
    (pr : s.X →ₗ[ℚ_[p]] s.invs archSpot)
    (hpr : pr ∘ₗ (s.invs archSpot).subtype = .id)
    (x : s.space S)
    (hc : s.X.mkH1 (s.coc x) = 0)
    (hy : x.val.2.2 ⟨_,hp⟩ = 0)
    (hz : pr (x.val.2.2 ⟨_,ha⟩) = 0) :
    x = 0 := by
  have ht := (s.spot hs hp x).2 hc
  obtain ⟨w,hw⟩ := (mkH1_eq_zero _).mp hc
  have hi (v : Place ℚ) (h : v ∈ S) : x.val.2.2 ⟨v,h⟩ - w ∈ s.invs v := by
    apply (Representation.mem_invariants _ _).mpr
    intro g
    change s.X.ρ (v.loc.galMap g) _ = _
    rw [map_sub, sub_eq_sub_iff_sub_eq_sub, ← hw]
    simpa [ht] using (s.prim x v h g).symm
  have hf (v : FinPlace ℚ) (h : v.toPlace ∈ S) : x.val.2.2 ⟨v,h⟩ = w := by
    have hb : s.invs v = ⊥ := by
      rw [← Submodule.finrank_eq_zero]
      exact ((s.X.loc v).homDim_one.symm.trans (hs.vanishes v))
    exact sub_eq_zero.mp (show _ ∈ (⊥ : Submodule ℚ_[p] s.X) from hb ▸ hi v h)
  obtain rfl : w = 0 := (hf (pSpot p) hp).symm.trans hy
  apply Subtype.ext
  refine Prod.ext ht (Prod.ext (funext fun g => ?_) (funext ?_))
  · obtain ⟨g,rfl⟩ := GS.surjective S g
    simpa only [map_zero, sub_zero] using! hw g
  · rintro ⟨v,h⟩
    cases v with
    | finite v => exact hf v h
    | infinite v =>
      obtain rfl : v = default := Subsingleton.elim ..
      have hm := hi archSpot ha
      rw [sub_zero] at hm
      have e := DFunLike.congr_fun hpr (⟨_,hm⟩ : s.invs archSpot)
      exact congrArg Subtype.val (e.symm.trans hz)

theorem bound (hs : s.On) (hp : (pSpot p).toPlace ∈ S) (ha : archSpot ∈ S) :
    finrank ℚ_[p] (s.space S) ≤ s.height + (Fintype.card I + s.plus) := by
  have := hs.finite
  obtain ⟨pr,hpr⟩ := (LinearMap.id : s.invs archSpot →ₗ[ℚ_[p]] _).exists_extend
  let c : s.space S →ₗ[ℚ_[p]] s.X.Z1 := {
    toFun := s.coc
    map_add' _ _ := Z1.ext _ _ (fun _ => rfl)
    map_smul' _ _ := Z1.ext _ _ (fun _ => rfl)
  }
  let y (v : ↥S) : s.space S →ₗ[ℚ_[p]] s.X := {
    toFun x := x.val.2.2 v
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
  }
  let f := ((s.X.mkH1 ∘ₗ c).codRestrict _ (s.sel_mem hs hp)).prod
    ((y ⟨_,hp⟩).prod (pr ∘ₗ y ⟨_,ha⟩))
  have hf := f.finrank_le_finrank_of_injective (injective_iff_map_eq_zero f |>.mpr fun x h =>
    s.kernel hs hp ha pr hpr x (congrArg Subtype.val (congrArg Prod.fst h))
      (congrArg Prod.fst (congrArg Prod.snd h)) (congrArg Prod.snd (congrArg Prod.snd h)))
  have hi : finrank ℚ_[p] s.X = Fintype.card I := finrank_pi _
  have hj : s.plus = finrank ℚ_[p] (s.invs archSpot) := (s.X.galRes archSpot.loc).homDim_one
  rwa [finrank_prod, finrank_prod, hi, ← hj] at hf

end Arcs
end OAI.NumberTheory.Langlands.BlochKato.TP
