module

public import OAI.NumberTheory.BSD.RADCOM.EC.C11.CodeFacts
public import OAI.NumberTheory.BSD.RADCOM.EC.RR.API
public import OAI.NumberTheory.BSD.RADCOM.EC.Unary.RR
public import OAI.NumberTheory.BSD.RADCOM.EC.Unary.Deck
public import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Division
public import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Positive
public import OAI.NumberTheory.BSD.RADCOM.EC.H.Higher
public import OAI.NumberTheory.BSD.RADCOM.EC.Unary.Sections
import OAI.NumberTheory.BSD.RADCOM.EC.C11.Sample
import OAI.NumberTheory.BSD.RADCOM.EC.C11.Wide
import OAI.NumberTheory.BSD.RADCOM.EC.C11.Gauge
import OAI.NumberTheory.BSD.RADCOM.EC.H.KoszulSections
import OAI.NumberTheory.BSD.RADCOM.EC.H.Zero

/-! Section and code results. -/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11EC

open CategoryTheory AG AG.Space

variable {I J K : Type} {X Y : Space KB} {R : LR KB}

section

variable [JetDivision] [CubeLaw] [Unary] {L : Line M} {d : ℤ}

lemma code_detect (h : IsTwist L d) {u} (hu : u ∈ code L)
    {S : Finset Γ} (hS : d < S.card) (hz : ∀ x ∈ S, u x = 0) : u = 0 := by
  obtain ⟨s,hs,rfl⟩ := mem_code.mp hu
  obtain ⟨_,ha⟩ := h.hasDiv
  have hd : Degree (.id KB) L d := ⟨_,ha⟩
  have e : (⟨s,hs⟩ : L.sects) = 0 :=
    hd.detect hS (funext fun x => by
      change s (value (tor x)) = 0
      rw [value_tor]; exact hz _ x.2)
  rw [show s = 0 from congrArg Subtype.val e, map_zero]

lemma code_surj (h : IsTwist L d) {S : Finset Γ} (hS : (S.card : ℤ) < d) (v : S → KB) :
    ∃ u ∈ code L, ∀ x : S, u x = v x := by
  obtain ⟨_,ha⟩ := h.hasDiv
  have hd : Degree (.id KB) L d := ⟨_,ha⟩
  obtain ⟨s,hs⟩ := hd.surj hS v
  refine ⟨_,evalT_mem s.property, fun x => ?_⟩
  rw [evalT_apply, ← value_tor]
  exact congrFun hs x

omit [CubeLaw] [Unary] in
lemma divide_divS {s : M.Fn} (hs : s ∈ L.sects) {D : Finset Γ}
    (hz : ∀ x ∈ D, evalT s x = 0) :
    ∃ a ∈ (L - divL D).sects, s = divS D * a := by
  simpa only [divL, divS, pointL_eq, pointS_eq, pow_one, one_smul] using
    Curve.divide_many_field torpt torpt_injective (fun _ => 1) D hs
      (fun _ hx => (Curve.van_one_iff_eval _ hs).mpr (hz _ hx))

lemma code_div (h : IsTwist L d) {D : Finset Γ} (hD : (D.card : ℤ) = d)
    {u} (hu : u ∈ code L) (hz : ∀ x, u x = 0 ↔ x ∈ D)
    {G : Line M} {v} (hv : v ∈ code (L+G)) (hzv : ∀ x ∈ D, v x = 0) :
    ∃ w ∈ code G, u * w = v := by
  obtain ⟨s,hs,rfl⟩ := mem_code.mp hu
  obtain ⟨t,ht,rfl⟩ := mem_code.mp hv
  obtain ⟨a,ha,rfl⟩ := divide_divS hs (fun _ => (hz _).mpr)
  obtain ⟨b,hb,rfl⟩ := divide_divS ht hzv
  have htw := h.sub (isTwist_divL D)
  rw [hD, sub_self] at htw
  have un : IsUnit a := htw.isUnit ha (by
    obtain ⟨x,hx⟩ := Infinite.exists_notMem_finset D
    intro e
    exact hx ((hz x).mp (by rw [e, mul_zero, map_zero]; rfl)))
  have ha' : a ∈ (L+G-divL D-G).sects := by rwa [sub_right_comm, add_sub_cancel_right]
  obtain ⟨w,hw⟩ := (Line.Γequiv ha' un).surjective ⟨b,hb⟩
  refine ⟨_,evalT_mem w.property,?_⟩
  have : a * w.val = b := congrArg Subtype.val hw
  rw [← map_mul, mul_assoc, this]

end

public theorem provide_codeFacts
    [Cohigher] [Curve.ThetaPositive] [Curve.RR]
    [CubeLaw] [UnaryRR] [Unary] [JetDivision] [UnaryDeck] : CodeFacts where
  evalT_injective L := (evalTLin_bijective L).1
  evalTs_injective L := (evalTsLin_bijective L).1
  code_detect := code_detect
  code_surj := code_surj
  code_finite {L _} h :=
    let := h.finite
    Module.Finite.of_surjective _ (evalTLin_surjective L)
  code_finrank {L _} h hd :=
    (LinearEquiv.ofBijective _ (evalTLin_bijective L)).finrank_eq.symm.trans (h.finrank_sects hd)
  code_div := code_div
  boost := IsTwist.boost
  codeP_finite {_} _ {L _} _ :=
    let := Line.GoodBaseChange.finite_sects (Cohigher.field L.bundle)
    Module.Finite.of_surjective _ (evalTsLin_surjective L)
  surf_finrank {L _} h hp :=
    (LinearEquiv.ofBijective _ (evalTsLin_bijective L)).finrank_eq.symm.trans
      (L.equivH0.finrank_eq.trans (h.pos hp).2)
  code_deck n := code_deck n
  sections_pencil {_ _ _} h hd {_ _ _} hp hq hpq hs :=
    Line.pencil_surj hp hq hpq (h.hasDiv.choose_spec.acyclic hd 1 (by decide)) hs
  surf_pencil {_ _ _} h hd {_ _ _} hp hq hpq hs :=
    Line.pencil_surj hp hq hpq ((h.pos hd).1 1 (by decide)) hs

end OAI.NumberTheory.BSD.RADCOM.C11EC
