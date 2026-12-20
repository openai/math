module
public import OAI.NumberTheory.BSD.RADCOM.C06.Label.LimTensor
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkSub
public import OAI.NumberTheory.BSD.RADCOM.Cat.FreeUl
import OAI.NumberTheory.BSD.RADCOM.C06.Label.Restrict

/-!
# Label limits: restriction and event lifting

Label convergence persists on corresponding subobjects and quotients.
Over a countably incomplete ultrafilter, all limit event projectors
(vs just continuity sets) lift to internal sequences of event projectors,
by diagonalization. This uses length-preservation but needs no surjectivity.
In particular we do not assume arbitrary limit arrows lift to arrows.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map.UPLink

open Filter MeasureTheory TopologicalSpace
open scoped Topology

variable {ι : Type*} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
variable {C : ι → Sheet} [∀ i, (C i).Length] [∀ i, (C i).Ranked]
variable {D : Sheet} [D.Length] [D.Ranked] {F : (UP U C).Map D}
variable [F.PP]

section Diagonal
variable [F.LengthPreserving] {l m : F.UPLink}

omit [∀ (i : ι), (C i).Ranked] [D.Ranked] in
lemma Arr.tendsto_dist {a b : ∀ i, (C i).Arr} {x y : D.Arr}
    (ha : l.Arr m a x) (hb : l.Arr m b y) :
    Tendsto (fun i => dist (a i) (b i)) U (𝓝 (dist x y)) := by
  rw [Sheet.Arr.dist_eq (ha.on.par hb.on)]
  exact (ha.sub hb).len.congr' ((ha.host.and hb.host).mono fun _ hi =>
    (Sheet.Arr.dist_eq (hi.1.par hi.2)).symm)

omit [∀ (i : ι), (C i).Ranked] in
theorem Arr.diagonal [FreeUl U] {a : ℕ → ∀ i, (C i).Arr}
    {x : ℕ → D.Arr} {y : D.Arr}
    (ha : ∀ n, l.Arr m (a n) (x n)) (h : Tendsto x atTop (𝓝 y)) :
    ∃ d : ι → ℕ, Tendsto d U atTop ∧ l.Arr m (fun i => a (d i) i) y := by
  obtain ⟨e, -, he, he0⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have hs (n : ℕ) : ∀ᶠ i in (U : Filter ι),
      (a n i :ₒ l.src i ⟶ m.src i) ∧ ∀ k ≤ n,
        dist (a n i) (a k i) ≤ dist (x n) (x k) + e n := by
    refine (ha n).host.and ?_
    apply (eventually_all_finite (Set.finite_Iic n)).mpr
    intro k _
    exact ((ha n).tendsto_dist (ha k)).eventually_lt_const (by linarith [he n]) |>.mono
      fun _ hi => hi.le
  obtain ⟨d, hd, hd'⟩ := FreeUl.diagonal hs
  let z := l.arr m fun i => a (d i) i
  have hz : l.Arr m (fun i => a (d i) i) z := l.arr_self m (hd'.mono fun _ hi => hi.1)
  suffices z = y from ⟨d, hd, this ▸ hz⟩
  have hzy : dist z y ≤ dist y y := by
    refine le_of_tendsto_of_tendsto' (tendsto_const_nhds.dist h)
      (tendsto_const_nhds.dist h) fun k => ?_
    rw [← add_zero (dist y (x k))]
    refine le_of_tendsto_of_tendsto (hz.tendsto_dist (ha k))
      (((h.dist tendsto_const_nhds).add he0).comp hd) ?_
    filter_upwards [hd', hd.eventually (eventually_ge_atTop k)] with i hi hki
    exact hi.2 k hki
  simpa using hzy

end Diagonal

namespace Lim
variable {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
variable [PseudoMetrizableSpace α] [BorelSpace α]
variable {X : ∀ i, (C i).Ob} {Y : D.Ob}
variable {l : F.UPLink} {L : ∀ i, Label (X i).End α} {M : Label Y.End α}

/-- Every event projection lifts to a sequence of event projections.
The varying events can all be taken continuity sets for the **limit** law. -/
theorem lift_proj [F.LengthPreserving] [FreeUl U]
    (h : l.Lim L M) (s : Set α) :
    ∃ a : ι → Set α, (∀ i, ContinuitySet M.law (a i)) ∧
      l.Arr l (fun i => (L i).proj (a i)) (M.proj s) := by
  obtain rfl := h.tgt
  refine M.event_induction (ContinuitySet.generate M.law).symm
    (fun x => ∃ a : ι → Set α, (∀ i, ContinuitySet M.law (a i)) ∧
      l.Arr l (fun i => (L i).proj (a i)) x.arr)
    ?_ ?_ ?_ ?_ (fun _ hs => ⟨fun _ => _, fun _ => hs, h.proj hs⟩) s
  · rw [← isSeqClosed_iff_isClosed]
    intro x y hx hy
    simp only [Set.mem_ofPred] at hx
    choose a ha hl using hx
    obtain ⟨d, -, hd⟩ := Arr.diagonal hl ((Ob.Hom.continuous_arr.tendsto y).comp hy)
    exact ⟨fun i => a (d i) i, fun i => ha _ i, hd⟩
  · refine ⟨fun _ => ∅, fun _ => .empty, ?_⟩
    simpa using h.proj .empty
  · rintro _ ⟨a,ha,hl⟩
    refine ⟨fun i => (a i)ᶜ, fun i => (ha i).compl, ?_⟩
    exact ((Arr.id_of l h.src).sub hl).congr (Eventually.of_forall fun i =>
      ((L i).proj_compl (ha i).measurableSet).symm)
  · rintro _ _ ⟨a,ha,hl⟩ ⟨b,hb,hk⟩
    refine ⟨fun i => a i ∩ b i, fun i => (ha i).inter (hb i), ?_⟩
    exact (hl.comp hk).congr (Eventually.of_forall fun i =>
      ((L i).proj_inter (ha i).measurableSet (hb i).measurableSet).symm)

variable [F.Total] [Nonempty α] {u : ∀ i, (C i).Cut} {v : D.Cut}

theorem sub [∀ i, (C i).Reg] [D.Reg]
    (h : l.Lim L M) (hc : l.Cut u v) (hs : ∀ᶠ i in U, (L i).Stable (u i)) :
    (l.sub u).Lim (fun i => (L i).sub (u i)) (M.sub v) := by
  obtain rfl := h.tgt
  obtain rfl := hc.eq
  apply h.of_mono (Arr.incl l u) _ (h.stable hc hs).incl (Ob.mono_incl ..)
  filter_upwards [hs, h.src] with i hi he
  rw [he]
  exact hi.incl

theorem quot [∀ i, (C i).Coker] [D.Coker]
    (h : l.Lim L M) (hc : l.Cut u v) (hs : ∀ᶠ i in U, (L i).Stable (u i)) :
    (l.quot u).Lim (fun i => (L i).quot (u i)) (M.quot v) := by
  obtain rfl := h.tgt
  obtain rfl := hc.eq
  apply h.of_epi (Arr.proj l u) _ (h.stable hc hs).proj (Ob.epi_proj ..)
  filter_upwards [hs, h.src] with i hi he
  rw [he]
  exact hi.proj

end Lim
end OAI.NumberTheory.BSD.RADCOM.Sheet.Map.UPLink
