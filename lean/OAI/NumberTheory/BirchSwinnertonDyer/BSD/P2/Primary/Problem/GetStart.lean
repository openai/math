module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Package
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Register
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Fit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Reads
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.FitGeo
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GeoFull
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.RadicalArith
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Prepare.Equipped.Band
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Prepare.Equipped.Swap

/-!
# Apply restriction: first register and start transport
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter
open scoped Classical

namespace BSD.P2.Primary.Problem

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count SharedCat

variable {ι : Type} [Fintype ι]

def Kickoff [DecidableEq ι] (p : Problem ι) (a : Addenda) (r : Option Level → ℝ) : Prop :=
  ∃ (reg : ℕ → Register p),
    Tendsto (fun n ↦ (reg n).F) atTop atTop ∧
    (∀ n, a.tests r (reg n).world (reg n).coords p.W) ∧
    ∃ (u : Ultrafilter ℕ), (u : Filter ℕ) ≤ atTop ∧
    ∃ (Y : Type) (_ : CompleteLattice Y) (_ : MetricSpace Y) (_ : LengthLattice Y)
      (_ : CompleteSpace Y) (tr : Transport u (fun n ↦ (reg n).L) Y),
      a.support (fun n ↦ (reg n).world) (fun n ↦ (reg n).coords) p.W u Y tr ∧
      (∀ i x, tr.Rec (fun n ↦ (reg n).jet i x)) ∧
      (∀ {d : Pole}, d.IsAnchor → 0 < d → tr.Rec (fun n ↦ (reg n).depth d))


private lemma cap_ok [DecidableEq ι] (p : Problem ι) (F : Level) : cap F (p.coords F) = 1 := by
  have h : p.a⁺ = p.a := posPart_of_nonneg (show 0 ≤ p.a from fun i ↦ (p.a_pos i).le)
  rw [cap, coords, Canvas.volume_coords,h]
  change Canvas.volume p.a / (F.degree * Canvas.volume p.a) * _ = _
  rw [mul_comm (F.degree : ℝ), ← div_div, div_self p.vol_pos.ne',
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr F.degree_pos.ne')]

variable [Nonempty ι]

private lemma fitted (p : Problem ι) (F : Level) : Fitted (p.scale F) := by
  refine ⟨p.u,Nat.card ι,F.degree * ∏ i, p.a i,Nat.card_pos,?_,?_⟩
  · exact mul_pos (by exact_mod_cast F.degree_pos) (Finset.prod_pos (fun i _ ↦ p.a_pos i))
  · have eq : ((F.degree * ∏ i, p.a i : ℚ):ℝ) = F.degree * Canvas.volume p.a := by
      simp [Canvas.volume,finprod_eq_prod_of_fintype]
    rw [eq]
    rfl

omit [Nonempty ι] in
private lemma prepared [LinearOrder ι] (p : Problem ι) (hp : ∀ i, (p.P i).IsGeom)
    (r : Option Level → ℝ) (hr : 0 ≤ r) (k : ℕ) : Preparation p r k := by
  have : ∀ i, (p.P i).IsArith := fun i ↦ (hp i).radical.isArith
  refine Prepare.sufficient (fun i ↦ (hp i).isFull) (fun A ↦ ?_) r hr k
  filter_upwards [A.stocked] with N h
  obtain ⟨s⟩ := h
  obtain ⟨D⟩ := s.stage
  apply D.prep
  intro w e de g th
  let q : Prepare.Equipped D := ⟨w,e,g,de,th⟩
  exact
    { zone := D.late
      bandM_pos := mul_pos (Real.exp_pos _) p.W_pos
      M_pos i := mul_pos (Real.exp_pos _) (D.step i).pos
      tests := D.tests
      all := D.all
      star := D.frac
      qty_lo i := (s.qty_lo i).trans_eq (D.qty i).symm
      qty_hi i := (D.qty i).trans_le (s.qty_hi i)
      inj_low _ := D.inj_low _
      high_low _ := D.high_low _
      midnight := q.midnight
      launch := q.launch
      fresh := q.fresh
      echo_low := q.echo_low
      echo_test := q.echo_test
      old i := q.old i
      new i := q.new i
      echo_swap _ := q.echo_swap }


private lemma kickoff_sorted [LinearOrder ι] (p : Problem ι) (hp : ∀ i, (p.P i).IsGeom)
    (a : Addenda) (r : Option Level → ℝ) (hr : 0 ≤ r) (ha : a.At r p.W) :
    Kickoff p a r := by
  have : ∀ i, (p.P i).IsArith := fun i ↦ (hp i).radical.isArith
  obtain ⟨k,hk⟩ := ha
  obtain ⟨C,D,δ,hD,hδ,ready⟩ := prepared p hp r hr k
  obtain ⟨w,e,hw,crit⟩ := hk (fun n ↦ (D n).scale) (fun n ↦ (D n).F)
    (fun n ↦ (D n).coords) (fun n ↦ p.fitted _) hD.grows (fun _ ↦ p.cap_ok _)
  choose g thread using fun n ↦ (hw n).2.1.stencil (D n).μ.good
  let E (n) : Scene p C := { toPrep := D n, world := w n, good := (hw n).1,
                              r := r, num := k, e := e n, g := g n, thread := thread n }
  have good : ∀ᶠ n in atTop, (g n).Good p.W ∧ (D n).s.Good (g n) (e n) p.W n δ := by
    filter_upwards [ready] with n hn
    exact ⟨(thread n).good,hn _ (hw n).2.1 (thread n)⟩
  obtain ⟨u,le,Y,lat,met,ll,cp,tr,supp,reaches⟩ :=
    crit g (fun n ↦ (D n).s) δ hδ (fun n ↦ (E n).reg.size_top) good
  have y : Yields E tr := ⟨hD,le,reaches⟩
  exact ⟨fun n ↦ (E n).reg,hD.grows,fun n ↦ (hw n).2.2,u,le,Y,lat,met,ll,cp,tr,
    supp,fun i x ↦ y.jet i x,y.anchor⟩

lemma kickoff [dec : DecidableEq ι] (p : Problem ι) (hp : ∀ i, (p.P i).Fit)
    (a : Addenda) (r : Option Level → ℝ) (hr : 0 ≤ r) (ha : a.At r p.W) :
    Kickoff p a r := by
  let ord : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  have eq : dec = ord.toDecidableEq := Subsingleton.elim ..
  rw [eq]
  exact kickoff_sorted p (fun i ↦ (hp i).toGeom) a r hr ha

end BSD.P2.Primary.Problem

end OAI.NumberTheory.BirchSwinnertonDyer
