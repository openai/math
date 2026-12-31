module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Double.Parry
public import OAI.NumberTheory.Langlands.Price.Scan
public import OAI.NumberTheory.Langlands.LatticeModifications.Part
import OAI.NumberTheory.Langlands.Probe.Show

/-!
# Blade: the single common image comparison

Two candidate seed edges matching on the coefficient readings,
tested through an arbitrary old-section arrow.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Double
open _root_.CategoryTheory Filter DG LatticeModifications Emission Signal Probe

set_option backward.isDefEq.lazyProjDelta false

private theorem compare
    {A B C : DGCat.{0}} [Stable A] [Stable B] [Stable C]
    {P : Price A.triCat} {Q : Price B.triCat} {R : Price C.triCat}
    {F : A ⟶ C} {G : B ⟶ C} {r : ℝ}
    (p : F.Shows P R 1) (q : G.Shows Q R r)
    (b : ℝ)
    {X Y : A.Obj} {X' Y' : B.Obj} {f : X ⟶ Y} {g : X' ⟶ Y'}
    (u : F.h.obj X ≅ G.h.obj X') (v : F.h.obj Y ≅ G.h.obj Y')
    (sq : F.h.map f ≫ v.hom = u.hom ≫ G.h.map g) :
    P.readIm P.Z b f = r * Q.readIm Q.Z b g := by
  have e := R.readIm_iso R.isCharge b u v sq
  rw [Price.readIm_Z_map F.exact p.high p.low p.charge,
    Price.readIm_Z_map G.exact q.high q.low q.charge, Complex.ofReal_one, one_mul] at e
  exact e

variable {ι σ : Type} [Fintype σ] {d : σ → ℕ}
    {L : Lab ι} {s : Lab.Stencil σ ι}
    [PricingAPI] [ComparisonAPI] [PrismLaw] [MintLaw]
    {D : DGCat.{0}} [Stable D]
    {p : (ι → ℂ) → Price D.triCat}
    {G H : Graph} {S : Signal G H}
    {I K : Heart} {r₀ r rF : ℝ}
    [SealLaw] {A : Scene L} {m : Seal.Mode} {key : G.Map A.seed}
    {F : (A.sec m).C ⟶ D}
    {y : H.Rep D.Obj}
    {Y : Roll H (Line ℚ d) K.C}
    (cover : s.Covers L)
    (ready : A.Ready) (dense : A.Dense m key)
    (hF : A.Runs m p rF F) (hs : S.Full)
    (c : S.Carry (((A.gen m).pre key).post F.h) y)
    (tgt : Sheen L s p y K Y r)
    {a b : G.Obj}

include cover ready dense hF hs tgt

private theorem strike
    {Z : Roll (Plus a b) (Line ℚ d) I.C}
    (lz : ∀ i, ∀ᶠ t in probeHigh d, Z.live i t)
    {z : (Plus a b).Rep (I.mint.metal.probe d).Obj}
    (dz : (I.mint.metal.portrait d).Draws (Z.post I.mint.up) z)
    {j : Light (A.sec m).C I.mint.metal d}
    (hj : Light.Shines j L s (A.sec m).P.price r₀)
    (u : z.pre (core a b) ≅ ((A.gen m).pre key).post j.h)
    {W} (t : (A.gen m).obj (key.obj b) ⟶ W)
    {v} (hv : v ∈ (Lab.orthant σ).tube) (lv : s.route v ∈ L.tube)
    (cut : ℝ)
    {E : AF I.C K.C} (he : E.Scales 1)
    {g : H.edge (S.v a) (S.v b)}
    (yk : (S.plus a b g).Yoke (Z.post (view E)) Y) :
    let q := I.mint.metal.tariff I.master.metal d v
    q.readIm q.Z cut (z.map .cut ≫ u.hom.app b ≫ j.h.map t) =
      r * (p (s.route v)).readIm (p (s.route v)).Z cut
          (y.map g ≫ (c.iso b).inv ≫ F.h.map t) := by
  obtain ⟨N,n,f,k,hf,hk,⟨b'⟩⟩ := parry cover hs.plus lz dz he yk tgt
  obtain ⟨pN,cp,l⟩ := lamp_prices cover n d
  have den := Across.post
    (dense.iso_small ready (p := pN) (fun w _ => m.complete (cp w))
      (l (hj.post I.master.metal hf)) (l (hk.comp hF)))
    (DMap.hComp _ _) (DMap.hComp _ _)
  obtain ⟨l',r',sq⟩ := spliceCut hs ((A.gen m).pre key) y z F.h j.h
    _ k.h den c u b' t
  have hq := shows_diag d I.master.metal.complete n.complete hf hv
  have hp := (hk hv lv).shows n
  exact compare hq hp cut l' r' sq

/-- Sword criterion. -/
theorem sword [GenerationAPI] {X : Roll G (Line ℚ d) I.C}
    (src : Sheen L s (A.sec m).P.price ((A.gen m).pre key) I X r₀)
    {E : AF I.C K.C} (he : E.Scales 1) (yk : S.Yoke (X.post (view E)) Y)
    (e e' : H.edge (S.v a) (S.v b))
    (P : AF.Pairs E E)
    (h : ∀ t u v w z, P.rel (Keen.blade yk e t u v w z) (Keen.blade yk e' t u v w z))
    {W} (t : (A.gen m).obj (key.obj b) ⟶ W)
    {w} (hw : w ∈ L.tube) (cut : ℝ) :
    (p w).readIm (p w).Z cut (y.map e ≫ (c.iso b).inv ≫ F.h.map t) =
    (p w).readIm (p w).Z cut (y.map e' ≫ (c.iso b).inv ≫ F.h.map t) := by
  obtain ⟨v,hv,rfl⟩ := cover hw
  obtain ⟨J,Z,sZ,nZ,Lift⟩ := both src tgt.natural tgt.live hs he yk e e' P h
  obtain ⟨j,z,hj,dz,⟨u⟩⟩ := realize sZ nZ
  obtain ⟨_,hL,_⟩ := tgt.beam K.master.toGood
  have pos := ((hL hv hw).shows K.master.metal).pos
  obtain ⟨_,he₁,⟨y₁⟩⟩ := Lift e (.inl rfl)
  obtain ⟨_,he₂,⟨y₂⟩⟩ := Lift e' (.inr rfl)
  exact mul_left_cancel₀ (show (r : ℂ) ≠ 0 by exact_mod_cast pos.ne')
    (((strike cover ready dense hF hs c tgt (Z := Z) sZ.live dz hj u t hv hw cut he₁ y₁)).symm.trans
      (strike cover ready dense hF hs c tgt (Z := Z) sZ.live dz hj u t hv hw cut he₂ y₂))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Double
