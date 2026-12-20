module
public import OAI.NumberTheory.EllipticRank.Apex.Gas.Vapor
public import OAI.NumberTheory.RankCircuits.Aero.Sector

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open MvPolynomial
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor ScoreSector Chip Bose Bose.Device

variable {S σ K I : Type} [Fintype σ] [Field K]
variable {W : Finset S → ℝ} {v : AbsoluteValue K ℝ}

namespace Gas

open Aero

variable {P : Price W v} {A : Type} [CommRing A] [Algebra K A]
variable {stock : Asset (sectorMarket P) A}

lemma port_one (s : S) : port P ⟨s,0⟩ (1 : A) ≤ 0 := by
  refine via (here_le (here_tap ..) (here_pure s _) (fun _ => ()) ?_ ?_)
  · simp
  · simp

lemma port_zero (s : S) (c : ℝ) : port P ⟨s,c⟩ (0 : A) ≤ 0 := by
  refine via (here_le_mul (here_tap ..) (here_pure s _) (fun _ => ())
    (fun n => (0 : K) ^ n) ?_ ?_)
  · rintro (_|n) <;> simp
  · rintro (_|n) <;> simp

/-- A port supplied by stock counts as a fueled element; sum at common
score, product adds scores. -/
def furnace (site : S) (h : Aero.Stock stock) : Fuel A where
  ok c x := port P ⟨site,c⟩ x ≤ stock
  zero c := (port_zero ..).trans h.pos
  one := (port_one ..).trans h.pos
  neg hx := by rwa [port_neg]
  add hx hy := by
    refine le_trans ?_ (h.combine hx hy)
    unfold port; rw [←mint_prod]
    exact via (tap_add ..)
  mul hx hy := by
    refine le_trans ?_ (h.combine hx hy)
    unfold port; rw [←mint_prod]
    exact via (tap_mul ..)

lemma fire_fin [Fintype I] {site : S} (h : Aero.Stock stock)
    (b : I → ℝ) (p : I → A)
    (fuel : ∀ i, port P ⟨site,b i⟩ (p i) ≤ stock) :
    mint (sectorMarket P) (atom site b p) ≤ stock := by
  refine le_trans ?_ (h.gather (s := Finset.univ) (fun i _ => fuel i))
  unfold port; rw [←mint_pi]
  refine via (here_le (here_atom ..) (here_pi fun _ => here_tap ..)
    (fun i j => if j = i then 1 else 0) ?_ ?_)
  · intro i
    simp
  · simp

/-- Thus stock supplies even an infinite list of columns.
Reduce to finite list by cofinality; select single factors in product
of taps. -/
lemma fire {site : S} (h : Aero.Stock stock)
    (b : I → ℝ) (p : I → A)
    (fuel : ∀ i, port P ⟨site,b i⟩ (p i) ≤ stock) :
    mint (sectorMarket P) (atom site b p) ≤ stock := by
  refine asset_le fun R => ?_
  rw [run_mint]
  refine P.sector_le_of_cofinal fun s hs _ => ?_
  let u : Set I := Prod.snd '' s
  let := (hs.image Prod.snd).fintype
  refine ⟨R.X × u, R.loc.prod (Layout.atom site _),
    fun z => (z.1,z.2.val),
    fun _ _ _ e => ⟨e.1,fun he => congrArg Subtype.val (e.2 he)⟩,
    fun _ hx => ⟨(_,⟨_,⟨_,hx,rfl⟩⟩),rfl⟩, ?_⟩
  have test := run_le_run R (fire_fin h (fun i : u => b i) (fun i => p i) (fun i => fuel i))
  rw [run_mint] at test
  exact test

variable (g : Gas S σ) (P)

/-- Facet asset. -/
def walls : Asset (sectorMarket P) (MvPolynomial σ K) :=
  ∑ i, bank P (g.facets i) (X i)

lemma walls_eq : g.walls P = mint (sectorMarket P) (g.facet K) := (mint_pi ..).symm

lemma walls_stock : Aero.Stock (g.walls P) := stock_sum fun _ _ => stock_bank ..

/-- Supplies each facet tap. -/
lemma wall (i : σ) (u : Pair S) (mem : u ∈ g.facets i) :
    port P u (X i) ≤ g.walls P :=
  (port_le_bank mem).trans
    (Finset.single_le_sum (fun _ _ => (stock_bank ..).pos) (Finset.mem_univ i))

/-- Gas price: add devices as assets, then read coefficients. -/
lemma scene_price (p : I → MvPolynomial σ K) (b : I → ℝ) :
    (g.scene p b).price P = run (g.out K) (g.walls P + mint _ (atom g.core b p)) := by
  rw [g.walls_eq,←mint_prod,run_mint]; rfl

lemma bill_flip (D : Device S A) (R : Reader S K A) :
    bill P R D = bill P (D.map fun a => LinearMap.flip (LinearMap.id) a) R := by
  unfold bill
  exact price_eq P (.prodComm ..) (fun _ _ _ h => ⟨h.2,h.1⟩)
    (fun _ => rfl) (fun _ => add_comm ..)

/-- Reader monotonicity. -/
lemma run_reader {R Q : Reader S K A} (le : Device.Le P R Q)
    (x : Asset (sectorMarket P) A) : run R x ≤ run Q x := by
  obtain ⟨D,rfl⟩ := mint_surj _ x
  rw [run_mint,run_mint]
  change bill P R D ≤ bill P Q D
  rw [bill_flip P D R,bill_flip P D Q]
  exact le.test _

end Gas
end OAI.NumberTheory.EllipticRank.Apex
