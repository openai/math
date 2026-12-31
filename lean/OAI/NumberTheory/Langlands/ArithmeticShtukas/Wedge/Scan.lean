module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge.Picture.Crop
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge.Portal
public import OAI.NumberTheory.Langlands.DG.Graph.Dap
public import OAI.NumberTheory.Langlands.BUP.Issue
import OAI.NumberTheory.Langlands.DG.DMap.DMapExact
import OAI.NumberTheory.Langlands.DG.Exact
import OAI.NumberTheory.Langlands.DG.DMap.DMapBasic

/-!
# Ticket propagation through samples

Tickets reindex through a partially defined Dap when missing vertices and
arrows are zero-filled as in sample clips. The BUP Issues semantics on
generators transports to tickets by exactness (formulas evaluate compatibly
before quotient).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge.Picture

open _root_.CategoryTheory DG CategoryTheory.Langlands.Form Filter
open scoped Classical

set_option backward.isDefEq.lazyProjDelta false

variable {G H K : Graph} {J : Type*}

section Dap

variable (d : G.Dap H)

lemma fill_ticket (a : Ticket G) {D : J → TriCat} (Z : ∀ j, H.Rep (D j)) :
    ∃ b : Ticket H, ∀ j, Nonempty (a.eval (d.fill (Z j)) ≅ b.eval (Z j)) := by
  let M j : Stage G ⥤q D j := model (d.fill (Z j))
  let N j : Stage H ⥤q D j := model (Z j)
  let v j := a.eval (C := D j) (d.fill (Z j))
  have c : Cloud M v := ⟨_,_,a.proof,fun j => a.cone ..⟩
  suffices w : Cloud N v by
    obtain ⟨x,y,e,t⟩ := w
    let b : Ticket H := ⟨x,y,e⟩
    exact ⟨b,fun j => (t j).iso (b.cone _)⟩
  let r (x : Stage G) :
      Σ u : Term (Stage H), ∀ j, (M j).obj x ≅ u.eval (N j) :=
    if h : d.ok x then ⟨.var (d.obj x h), fun j => d.iso (Z j) x h⟩
    else ⟨.zero,fun j => eqToIso (dite_eq_right h)⟩
  refine c.map N (fun _ => 𝟭 _) (fun j => TriCat.exact_id (D j))
    (fun x => (r x).1) (fun j x => (r x).2 j) ?_
  intro x y e
  by_cases h : d.ok x ∧ d.ok y ∧ d.has e
  · unfold r
    rw [dite_eq_left h.1, dite_eq_left h.2.1]
    refine (Fraction.edge N (x := d.obj x h.1) (y := d.obj y h.2.1)
      (d.map e h.2.2 h.1 h.2.1)).congr fun j => ?_
    exact ((Iso.inv_comp_eq _).mpr (d.nat (Z j) e h.2.2 h.1 h.2.1)).symm
  · refine (Fraction.zero N _ _).congr fun j => ?_
    have he : (M j).map e = 0 := dite_eq_right h
    rw [he,Functor.map_zero,Limits.zero_comp,Limits.comp_zero]

end Dap

lemma eval_post {C D : DGCat.{0}} [Stable C] [Stable D] (f : C ⟶ D)
    {X : G.Rep C.Obj} {Y : G.Rep D.Obj} (e : Nonempty (X.post f.h ≅ Y)) (a : Ticket G) :
    Nonempty (f.obj (a.eval (C := C.triCat) X) ≅ a.eval (C := D.triCat) Y) :=
  ⟨(a.eval_post _ _ f.exact).some ≪≫ (a.eval_iso e.some).some⟩

/-- Forward criterion via graph map. -/
lemma pass_map {X : J → Picture G} {Y : J → Picture H}
    {f : ∀ j, (X j).C ⟶ (Y j).C} (u : G.Map H)
    (e : ∀ j, Nonempty ((X j).gen.post (f j).h ≅ (Y j).gen.pre u)) :
    Pass X Y f := by
  intro a
  let d := Graph.Dap.ofMap u
  obtain ⟨b,r⟩ := fill_ticket d a (D := fun j => (Y j).C.triCat) (fun j => (Y j).gen)
  refine ⟨b,fun j => ?_⟩
  have p : d.fill (Y j).gen ≅ (Y j).gen.pre u :=
    Graph.Rep.isoMk (fun v => d.iso _ v trivial) (fun g => d.nat _ g trivial trivial trivial)
  exact ⟨(eval_post (f j) ⟨(e j).some ≪≫ p.symm⟩ a).some ≪≫ (r j).some⟩


variable {I : Type} {U : UFrame I} {T : I → Graph}
  {X : J → Picture G} {Y : J → ∀ i, Picture (T i)}
  {p : ∀ j, Portal U (X j).C (fun i => (Y j i).C)}

/-- Sample criterion: the clip crop supplies all tickets, and generators issue
Dap-fill. -/
lemma scan_issues {u : H.Map G} (h : Crops X u) (d : ∀ i, H.Dap (T i))
    (valid : ∀ j, (p j).L.Valid)
    (issues : ∀ j, (p j).L.Issues (fun i => (d i).fill (Y j i).gen)
      (((X j).gen.pre u).post (p j).f.h)) :
    Scan X Y p := by
  intro v
  obtain ⟨a,m⟩ := h v
  choose b r using fun i => fill_ticket (d i) a (D := fun j => (Y j i).C.triCat)
    (fun j => (Y j i).gen)
  refine ⟨b,fun j => ?_⟩
  let L := (p j).L
  have : Stable L.pre := (valid j).pre_stable
  obtain ⟨z,k,e⟩ := issues j
  refine ⟨a.eval (C := L.pre.triCat) z, ?_, .of_forall fun i => ?_⟩
  · exact ⟨(a.eval_post _ _ (DGCat.Obj.exact L.q)).some ≪≫
      (a.eval_iso (C := L.cat.triCat) e.some).some ≪≫
      (a.eval_post _ _ (p j).f.exact).some.symm ≪≫
      (p j).f.h.mapIso (m j).some.symm⟩
  · exact ⟨(a.eval_post _ _ (L.eval i).exact).some ≪≫
      (a.eval_iso (C := (Y j i).C.triCat) (k i).some).some ≪≫ (r i j).some⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge.Picture

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge
open _root_.CategoryTheory DG Filter

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {U : UFrame I}

namespace Portal

variable {A B : DGCat.{0}} {C : I → DGCat.{0}} [∀ i, Stable (C i)]

/-- Pre-compose a portal, e.g. bronze then ride then sample. -/
abbrev pre (p : Portal U B C) (f : A ⟶ B) : Portal U A C :=
  ⟨p.L, f ≫ p.f⟩

variable [Stable A] [Stable B] {P : Price A.triCat} {Q : Price B.triCat}
  {R : ∀ i, Price (C i).triCat} {r s : ℝ} {p : Portal U B C} {f : A ⟶ B}

lemma Fits.pre (h : p.Fits Q R s) (hf : f.Shows P Q r) :
    (p.pre f).Fits P R (r * s) :=
  ⟨h.matchesNow,hf.trans h.shows⟩

end Portal

namespace Picture

variable {J : Type*} {G H : Graph} {T : I → Graph}
  {X : J → Picture G} {Y : J → Picture H} {Z : J → ∀ i, Picture (T i)}
  {p : ∀ j, Portal U (Y j).C (fun i => (Z j i).C)}

lemma Scan.comp {f} (s : Scan Y Z p) (e : Pass X Y f) :
    Scan X Z (fun j => (p j).pre (f j)) := by
  intro a
  obtain ⟨b,r⟩ := e a
  obtain ⟨c,w⟩ := s b
  refine ⟨c,fun j => ?_⟩
  obtain ⟨z,⟨i⟩,k⟩ := w j
  exact ⟨z,⟨i ≪≫ (p j).f.h.mapIso (r j).some.symm ≪≫ ((f j).objComp ..).symm⟩,k⟩

lemma Scan.reindex (s : Scan Y Z p) {K : Type*} (g : K → J) :
    Scan (Y ∘ g) (Z ∘ g) (fun k => p (g k)) := by
  intro a
  obtain ⟨c,r⟩ := s a
  exact ⟨c,fun k => r (g k)⟩

end Picture
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge
