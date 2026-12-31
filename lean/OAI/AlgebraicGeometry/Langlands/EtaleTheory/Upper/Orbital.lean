module

import OAI.NumberTheory.Langlands.FRep.FRepOp
import OAI.NumberTheory.Langlands.FRep.Basic
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.Analysis.Complex.Polynomial.Basic
import OAI.NumberTheory.Langlands.FRep.Continuous
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper.Orbit
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper.Scene.EtaleTransfer
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper.Spectrum
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Adic.Journey
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper.Parseval
import OAI.NumberTheory.Langlands.FRep.ScalarBasic
import Mathlib.NumberTheory.Padics.Complex

/-! Orbital mean-square improvement. -/

set_option autoImplicit false

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper

open NumberTheory.Langlands

open _root_.CategoryTheory AG Space Site

universe v

variable {ℓ : ℕ} [Fact ℓ.Prime]

namespace Scene
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

private theorem rational_improve {s : Scene G} {r : ℚ_[ℓ]} (ι : ℚ_[ℓ] →+* ℂ)
    (h : Rational.{_,v} s r) (hr : ι r = s.q)
    {X Y : FRep ℚ_[ℓ] G} (cx : X.IsContinuous) (cy : Y.IsContinuous)
    (real : ∀ n : ℕ, 0 < n → ∀ g ∈ s.obs n, (ι (X.char g) + ι (Y.char g)).im = 0)
    {B C : ℝ} (hB : 0 ≤ B)
    (mean : ∀ n, 0 < n → s.square ι X n ≤ C * (s.q * B^2)^n)
    (n : ℕ) (hn : 0 < n) (g : G) (hg : g ∈ s.obs n) :
    ∀ z ∈ spectrum ι (X.ρ g), ‖z‖ ≤ B ^ n := by
  let L := PadicAlgCl ℓ
  have : ∃ σ : L →+* ℂ, ∀ a, σ (algebraMap _ L a) = ι a := by
    let := ι.toAlgebra
    let f : L →ₐ[ℚ_[ℓ]] ℂ := IsAlgClosed.lift
    exact ⟨f.toRingHom, f.commutes⟩
  obtain ⟨σ,eq⟩ := this
  have v := h.valid σ (by rw [eq, hr])
  have c := (cx.baseChange (continuous_algebraMap _ L)).prod
    (cy.baseChange (continuous_algebraMap _ L))
  have e : spectrum ι (X.ρ g) = ((X.baseChange L).roots g).map σ := by
    rw [spectrum_def, ← show σ.comp (algebraMap _ L) = ι from RingHom.ext eq, ← Polynomial.map_map,
      (IsAlgClosed.splits _).roots_map, ← LinearMap.charpoly_baseChange, ← FRep.ρ_baseChange]
    rfl
  rw [e]
  intro z hz
  obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp hz
  refine parseval v (X.baseChange L) _ ?_ c ?_ B C hB ?_ n hn g hg a ha
  · exact ⟨FRep.inl _ _, fun _ _ h => congrArg Prod.fst h⟩
  · intro m hm g hg
    simpa only [FRep.char_prod, Pi.add_apply, map_add, FRep.char_baseChange, eq] using real m hm g hg
  · simpa [square, eq] using mean

omit [IsTopologicalGroup G] [CompactSpace G] in
private lemma shrink {V : Type*} [AddCommGroup V] [Module ℚ_[ℓ] V] [FiniteDimensional ℚ_[ℓ] V]
    (ι : ℚ_[ℓ] →+* ℂ) (ρ : G →* Module.End ℚ_[ℓ] V)
    (c : ∀ x (y : V →ₗ[ℚ_[ℓ]] ℚ_[ℓ]), Continuous (fun g => y (ρ g x))) :
    ∃ X : FRep ℚ_[ℓ] G, X.IsContinuous ∧ ∀ g, spectrum ι (ρ g) = spectrum ι (X.ρ g) := by
  let e := (Module.finBasis ℚ_[ℓ] V).equivFun
  let X : FRep ℚ_[ℓ] G := ⟨_, {
    toFun := fun g => e.conj (ρ g)
    map_one' := by ext; simp
    map_mul' := by intros; ext; simp
  }⟩
  refine ⟨X, ?_, fun g => spectrum_congr ι e (fun x => ?_)⟩
  · let b := Module.finBasis ℚ_[ℓ] X
    refine (FRep.isContinuous_iff_matrix_coeff b).mpr (fun i j => ?_)
    exact c (e.symm (b j)) ((b.coord i).comp e.toLinearMap)
  · change e _ = e (ρ g (e.symm (e x)))
    rw [e.symm_apply_apply]

end Scene

section

variable {X : Spc} {A : Adic ℓ etale X} (l : A.Lisse)

omit [Fact ℓ.Prime] in
/-- Loops from geometric Frobenius act as gf on a lisse system. -/
public lemma via_frob {Ω : Type} [Field Ω] [IsAlgClosed Ω] {p : ℕ}
    [Fact p.Prime] [CharP Ω p] {n : ℕ} {x : spec Ω ⟶ X} (h : GFFixed p n x) :
    l.via h.step.journey = A.gf h := by
  ext k y
  exact Pt.Step.journey_map (l k) _ _

public lemma via_square {p q : etale.Pt X}
    (a : Journey p q) {g : Loop p} {b : Loop q}
    (e : g.trans a = a.trans b) (x) :
    (l.via a).Q ((l.via g).Q x) = (l.via b).Q ((l.via a).Q x) := by
  have h := congrArg (fun r => (l.via r).Q x) e
  simpa only [l.via_trans, Tower.Hom.comp_Q] using! h

public lemma via_there {Ω : Type} [Field Ω] [IsAlgClosed Ω] {p : ℕ}
    [Fact p.Prime] [CharP Ω p] {n : ℕ} {x : spec Ω ⟶ X} (h : GFFixed p n x)
    {q : etale.Pt X} (a : Journey q (geoPt x)) (v) :
    (l.via a).Q (l.rep q (there a h.step.journey) v) = (A.gf h).Q ((l.via a).Q v) := by
  rw [← via_frob l]
  exact via_square l a (there_spec ..) v

end

namespace Orbit

variable {s : Disk} {X : Spc} {j : X ⟶ s.line} {p : etale.Pt X}
  (o : Orbit s j p) (ι : ℚ_[ℓ] →+* ℂ)

@[expose] public def Realizes (G : Leaf s) : Prop :=
  ∃ A : Adic ℓ etale X, A.Lisse ∧ (A.pt p).FG ∧
    ∀ n (u : s.E n) h, G.pt n u = spectrum ι (A.gf (o.fixed u h)).Q

variable {o ι} {G G' : Leaf s}

private lemma small (h : o.Realizes ι G) :
    ∃ V : FRep ℚ_[ℓ] (Loop p), V.IsContinuous ∧
      ∀ n (u : s.E n), u ∈ points j n →
        G.pt n u = spectrum ι (V.ρ (o.letter u)) ∧
        (G.pt n u).sum = ι (V.char (o.letter u)) := by
  obtain ⟨A,l,fg,h⟩ := h
  have := fg.Q
  obtain ⟨V,c,hV⟩ := Scene.shrink ι (l.rep p) (l.continuous_rep fg)
  refine ⟨V,c,?_⟩
  intro n u hu
  have e : G.pt n u = spectrum ι (V.ρ (o.letter u)) := by
    have hx := (mem u).mp hu
    let a := o.path u hx
    have := (l.fg_via a fg).Q
    rw [h n u hx, ← hV, o.letter_eq u hx]
    exact (spectrum_congr _ (LinearEquiv.ofBijective _ (l.via_bijective a).Q)
      (via_there l _ _)).symm
  exact ⟨e, by rw [e, spectrum_sum]; rfl⟩

public lemma improve (rat : Scene.Rational.{_,v} o.scene ((s.p : ℚ_[ℓ])^s.d))
    (h : o.Realizes ι G) (h' : o.Realizes ι G')
    {B : ℝ} (hB : 0 ≤ B) {S : Set s.Ω} (real : G.RealPair G' S)
    (m : G.Mean S B)
    (hs : ∀ n (u : s.E n), spot (s.z u) ∈ Set.range (ptMap j) → u.val ∈ S) :
    G.Bound (s.values (Set.range (ptMap j))) B := by
  obtain ⟨V,c,hv⟩ := small h
  obtain ⟨V',c',hv'⟩ := small h'
  obtain ⟨C,m⟩ := m
  have obs (n) (hn : 0 < n) : o.scene.obs n =
      (points j ⟨n,hn⟩).val.map o.letter := o.observations ⟨_,hn⟩
  intro n u hu z hz
  have hp := (mem (j := j) u).mpr hu
  rw [(hv n u hp).1] at hz
  refine Scene.rational_improve ι rat ?_ c c' ?_ (C := C) hB ?_ n n.pos _ ?_ _ hz
  · rw [rate, map_pow, map_natCast]
    simp [Disk.q]
  · intro k hk g hg
    rw [obs k hk, Multiset.mem_map] at hg
    obtain ⟨a,ha,rfl⟩ := hg
    rw [← (hv _ a ha).2, ← (hv' _ a ha).2]
    exact real _ _ (hs _ _ ((mem _).mp ha))
  · intro k hk
    rw [Scene.square, obs k hk, Multiset.map_map, rate]
    let b : ℕ+ := ⟨k,hk⟩
    apply le_trans _ (m b (points j b) (fun a ha => hs _ _ ((mem _).mp ha)))
    change ∑ a ∈ points j b, ‖ι (V.char (o.letter a))‖^2 ≤ _
    exact Finset.sum_le_sum fun a ha => by rw [(hv _ a ha).2]
  · rw [observations, Multiset.mem_map]
    exact ⟨_,hp,rfl⟩

end Orbit
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper
