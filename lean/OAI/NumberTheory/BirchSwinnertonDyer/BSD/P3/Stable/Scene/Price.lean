module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Scene.Plan.Pay
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Coast.Detect.Detect
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Beach.Fair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Stencil

/-!
# Detecting the local Laurent contribution
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable

open _root_.CategoryTheory CategoryTheory Limits SharedCat Stars

open Common P4 Raw Formal _root_.HomologicalComplex HomologicalComplex
open scoped Formal.Lengths

variable {C : Context} {S : Finset Nat.Primes}

open Filter Topology

namespace Scene
open Push Beach
theorem price (C : Context) (M : FRep (GalS ℚ S)) (q : SPlace ℚ S)
    (P : Pulse) (fit : 2*P.U < Node.reach S)
    (J : Finset ℝ) (axes : ↑J ⊆ C.model.axes)
    (k : ℕ) (many : k+3 ≤ J.card) :
    ∃ T : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ (D : Sheet C) (X : PIP C)
      (ρ : ((((rational S).M M).complexYC .b D J).homology (k-1 : ℤ)) ⟶ X),
      FinLen X ∧
      flen X ≤ D.volume * Real.log (Nat.card M.obj) * P.bill k T ε ∧
      kernelSubobject ρ ≤ imageSubobject (homologyMap
        ((rational_partitions S).quotAtWeak .b D J M q) (k-1 : ℤ)) := by
  obtain ⟨I,ax,dj,card⟩ := fresh_axes C J (k+1)
  obtain ⟨r,p⟩ : ∃ r, Pivot I r :=
    ⟨I.min' (Finset.card_pos.mp (by omega)), I.min'_mem _, I.min'_le⟩
  obtain ⟨f⟩ := exists_tester (G := Raw.G) P p.mem p.least
  let s : Scene C S P I r := ⟨f,p,ax,fit⟩
  obtain ⟨d⟩ := s.feasible M q
  refine ⟨d.billOffset,?_⟩
  filter_upwards [slim P] with ε sm
  obtain ⟨D,w⟩ := s.choose_sheet J axes sm
  have h := fair D M
  obtain ⟨c,rad,ht,hp,lg,un⟩ := s.tile sm.pos sm.tiny w
  obtain ⟨m,hm,fm⟩ := exists_firm (hub C S) J axes (Node.reach_pos S) D.width
  let B : Sample (hub C S).Valid := ⟨J,m,fun t => (hm t).1⟩
  obtain ⟨ρ,incl⟩ := Coast.Detect.detect k (faces D M .b) q (localFaces D M q) h
    (d.cut D) c hp lg
    (fun i h => Fits.short (fun _ => c.fits i h) (rad.symm ▸ fit)) un
    (by
      intro v hv
      erw [rad,ht]
      exact fun σ => WithTop.coe_le_coe.mpr (d.deep v hv (first σ)))
    (by change _ ≤ (I.card : ℤ); omega)
    B fm dj.symm (by change _ ≤ (J.card : ℤ); omega)
  have fin := h.calm.finite _ (d.real D)
  refine ⟨D, _, ρ, fin _, ?_, ?_⟩
  · have pay := d.pay D sm w (fin _)
    rwa [Finset.card_erase_of_mem p.mem,card,Nat.add_sub_cancel] at pay
  · unfold Coast.Detect.contribution at incl
    erw [faces_arrow] at incl
    exact incl

end Scene
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable
