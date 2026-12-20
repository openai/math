module
public import OAI.NumberTheory.BSD.RADCOM.C08.Extension.Slide.Normalize
public import OAI.NumberTheory.BSD.RADCOM.C08.Extension.Pad
import OAI.NumberTheory.BSD.RADCOM.C08.Extension.Slide.Boost
import OAI.NumberTheory.BSD.RADCOM.C08.Extension.Boost
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Law
import OAI.NumberTheory.BSD.RADCOM.C03.Slice.Basic
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Countable

/-!
Preparation service.
-/

noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM

namespace Renew
open Sheet Coh Diag Filter Topology
universe u

/-- One final shift for all the lower endpoint tests.
At each index impose finitely many puts by going far enough into
each individual tail. -/
theorem commonShift {W : Coh} {ι : Type u} {U : Ultrafilter ι} [FreeUl U]
    {α : Type} [Countable α] [Nonempty α]
    (s : α → ι → W.C.Slice) (c : ι → ℝ) :
    ∃ d : ι → ℝ, (∀ i, 0 ≤ d i) ∧ Tendsto (c+d) U atTop ∧
      ∀ w, Boosted U (c+d) (s w) := by
  obtain ⟨n,hn⟩ := FreeUl.exists_tendsto (U := U)
  obtain ⟨f,sur⟩ := exists_surjective_nat α
  let μ w i := W.slope (W.pre (s w i).host (W.η.slice (s w i)).lo)
  have each i : ∃ D : ℝ, 0 ≤ D ∧ (n i : ℝ) ≤ c i + D ∧
      ∀ k ∈ Finset.range (n i),
        (μ (f k) i).put (n i - (c i + D)) ≤ 1 / ((n i : ℝ) + 1) := by
    have h : Tendsto (fun D => c i + D) atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_id
    have h' : Tendsto (fun D => (n i : ℝ) - (c i + D)) atTop atBot :=
      by
        rw [show (fun D => (n i : ℝ) - (c i + D)) = (fun D => (n i : ℝ) + -(c i + D)) from
          funext fun _ => sub_eq_add_neg ..]
        exact tendsto_atBot_add_const_left _ _ (tendsto_neg_atTop_atBot.comp h)
    apply Eventually.exists (f := atTop)
    refine (eventually_ge_atTop _).and ((h.eventually (eventually_ge_atTop _)).and ?_)
    rw [eventually_all_finset]
    intro k _
    exact ((μ (f k) i).put_tail.comp h').eventually (ge_mem_nhds (by positivity))
  choose d hd big small using each
  have l : Tendsto (fun i => (n i : ℝ)) U atTop := tendsto_natCast_atTop_atTop.comp hn
  refine ⟨d, hd, tendsto_atTop_mono big l, ?_⟩
  intro w t
  obtain ⟨k,rfl⟩ := sur w
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hn)
    (.of_forall fun i => (μ (f k) i).put_nonneg _) ?_
  filter_upwards [l.eventually (eventually_ge_atTop t), hn.eventually (eventually_gt_atTop k)]
    with i hi ki
  exact le_trans ((μ (f k) i).put_monotone (sub_le_sub hi le_rfl))
    (small i k (Finset.mem_range.mpr ki))

section

variable [UPTheory] {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι} [FreeUl U]
    {W D : Coh} [W.Here] [D.Here] [D.Linear KB]
    {G : QGroup} {T : Tower} [T.Laws]
    {L : Joint U W D} [Shifted L]
    {Φ : CoreAction W G} [Φ.Optimal]
    {x : ℕ} {K : ZSeq G ι → Pen T D.C}
    [BareTheory.{u}] [Pen.FamilyService] [Pen.Laws]

theorem prepare [PadTheory.{u}] (pad : Φ.PadSupply) (h : VerticalInput L Φ x K) :
    ∃ K' : ZSeq G ι → Pen T D.C, ∃ A : HMat ℕ → Part L,
      Anchor x K' A ∧
      (∃ c : ι → ℝ, Tendsto c U atTop ∧
        ∀ {u : HMat ℕ}, u.Width {x} → Boost Φ c (A u) (fun z => (K' z).obj u)) ∧
      ∀ {y H g}, PairInput L x K y H g → PairInput L x K' y H g := by
  obtain ⟨K₀,A,c,anc,bare,pairs⟩ := normalized h
  let α := { u : HMat ℕ // u.Width {x} }
  have : Nonempty α := ⟨0,.zero⟩
  choose s hs using fun u : α => (bare u.property).exists_slide
  obtain ⟨d,nd,lim,shift⟩ := commonShift (U := U) (fun u => (s u).slice 1) c
  obtain ⟨Q,hQ⟩ := PadTheory.exists_pads (Strong.id W) L Φ pad
  obtain ⟨B,p,k,nb⟩ := hQ.at_shift d nd
  obtain ⟨a,b⟩ := anc.pad k.toPlaced nb hQ.rank
  refine ⟨_, _, a, ⟨_, lim, ?_⟩, fun h => b (pairs h)⟩
  intro u hu
  let w : α := ⟨u,hu⟩
  have show' := (hs w).boost k
  refine ⟨show'.bare, _, show', ?_⟩
  intro t
  refine (shift w t).congr' ?_
  filter_upwards [(hs w).sat 1, k.dancing.code 1, hQ.term_rank, Pack.ae Q]
    with i xi yi ri ni
  change _ = (W.slope (W.pre (((s w).slice 1 i).host * Q.n i)
    (W.η.slice (boostSlice ((s w).slice 1 i) (Q.n i) (p.cut 1 i))).lo)).put _
  rw [loBoost xi yi.reg, put_mul_full xi.reg_lo ni.1, ri, one_mul]

end

public theorem providePrep [BareTheory.{u}] [Pen.FamilyService] [Pen.Laws]
    [PadTheory.{u}] : PrepTheory.{u} where
  prepare pad _ _ h := prepare pad h

end Renew

end OAI.NumberTheory.BSD.RADCOM
