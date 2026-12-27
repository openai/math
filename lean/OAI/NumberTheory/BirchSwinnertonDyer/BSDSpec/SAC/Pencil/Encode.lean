module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Encoding
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Pencil.Transition
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GPencilData.GeoBaseChange
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PencilBG.Construction

/-! Encoding every pencil. -/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Pencil

open BSD Common
open scoped PowerSeries ENat

variable {S : Type} [CommRing S]
variable {P : Pencil}

variable (G : P.Encoding)

private def gens : P.Generators where
  Gen := G.P.Gen
  start := G.P.start
  sectionOf g := P.read (G.split g)

private def equiv (d) : G.P.HMon d ≃ (gens G).Mon d where
  toFun | ⟨⟨g,x,y⟩,h⟩ => ⟨⟨g,x,y⟩,h⟩
  invFun | ⟨⟨g,x,y⟩,h⟩ => ⟨⟨g,x,y⟩,h⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma row (f : Qbar →+* S) (u : P.line.Total f) {d} (m : G.P.HMon d) :
    (gens G).row f (P.geo f u) (equiv G d m) = u.read (G.basis d m) := by
  rw [G.read_basis,Generators.row,P.geo_coord,P.geo_coord]
  change (P.read (G.split m.1.gen)).val _ _ * _ * _ = _
  rw [P.read_geo]
  rfl

private lemma evaluate_eq (f : Qbar →+* S) (u : P.line.Total f) {d}
    (a : (gens G).Mon d → Qbar) :
    evaluate (gens G) f (P.geo f u) (f ∘ a) =
      u.read (G.sections d (a ∘ equiv G d)) := by
  rw [Generators.eval,← Equiv.sum_comp (equiv G d),
    G.sections_apply,map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [row,LineBundle.Total.read_smul]
  rfl

private lemma basis_iff {d : ℕ} (s : (P.line ^ d).Section) (a : (gens G).Mon d → Qbar) :
    (∀ {S : Type} [CommRing S] (f : Qbar →+* S) (u : P.Frame (f.comp P.j)),
      (P.read s).val f u = evaluate (gens G) f u (f ∘ a)) ↔
    s = G.sections d (a ∘ equiv G d) := by
  constructor
  · intro h
    apply LineBundle.Section.ext_read
    intro S _ _ f u
    rw [← P.read_geo, h, evaluate_eq]
  · rintro rfl S _ f u
    obtain ⟨u,rfl⟩ := (P.geo f).surjective u
    rw [P.read_geo,evaluate_eq]

public def Encoding.splitting : P.Splitting where
  toGenerators := gens G
  basis d s := by
    obtain ⟨s,rfl⟩ := (P.read_bijective d).2 s
    simp_rw [basis_iff]
    let e := (Equiv.arrowCongr (equiv G d).symm (Equiv.refl Qbar)).trans
      (G.sections d).toEquiv
    exact ⟨e.symm s,(e.apply_symm_apply s).symm,
      fun _ h => e.injective (h.symm.trans (e.apply_symm_apply s).symm)⟩


private lemma taylor_iff {d} (a : (gens G).Mon d → Qbar) (x : P.Point) (r : ℕ) :
    P.Vanishes G.splitting x r a ↔
      (G.P.taylor (G.points x) d r).mulVec (a ∘ equiv G d) = 0 := by
  let s := G.sections d (a ∘ equiv G d)
  rw [P2.Pencil.taylor_mulVec_eq_zero_iff, ← G.order_sections]
  change _ ↔ ↑r ≤ s.order x
  constructor
  · intro h
    rw [G.order_eq]
    let u : P.line.Total PowerSeries.C := ⟨(G.param x).arc,G.frame x⟩
    have hx := h (P.geo _ u) (G.param x).center
    change ↑r ≤ (evaluate (gens G) PowerSeries.C (P.geo _ u) (PowerSeries.C ∘ a)).order at hx
    rw [evaluate_eq] at hx
    exact hx
  · intro h u hu
    obtain ⟨u,rfl⟩ := (P.geo PowerSeries.C).surjective u
    change ↑r ≤ (evaluate (gens G) PowerSeries.C (P.geo _ u) (PowerSeries.C ∘ a)).order
    rw [evaluate_eq]
    exact h.trans (s.order_le u.point hu (u.frame.pow d))

public def Encoding.equiv (d) : G.model.HMon d ≃ G.splitting.Mon d :=
  Pencil.equiv G d

public lemma Encoding.taylor_iff {d} (a : G.splitting.Mon d → Qbar) (x : P.Point) (r : ℕ) :
    P.Vanishes G.splitting x r a ↔
      (G.model.taylor (G.points x) d r).mulVec (a ∘ G.equiv d) = 0 :=
  Pencil.taylor_iff G a x r

public theorem encoding_exists (P : Pencil) :
    ∃ G : P.Encoding, G.splitting.Over (Set.range P.j) := by
  let S (n : ℕ) : Set ((P.line ^ n).Section) :=
    Set.range ((P.baseLine ^ n).bcSection P.j)
  have pair : P2.PencilBG.Pair (P.z 0) (P.z 1) :=
    ⟨P.degree_pos,P.generate⟩
  obtain ⟨G,hG⟩ := P2.PencilBG.exists_geo pair (S := S)
    (fun n => (P.baseLine ^ n).span_bc P.j) ⟨.one,rfl⟩ (by
      rintro n _ ⟨s,rfl⟩ m
      exact ⟨m • s,map_zsmul _ _ _⟩)
  refine ⟨G,?_⟩
  intro g
  change P.Homogeneous _ (Set.range P.j) (P.read (G.split g)).val
  obtain ⟨s,e⟩ := hG g
  rw [← e]
  exact P.read_over s

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Pencil
