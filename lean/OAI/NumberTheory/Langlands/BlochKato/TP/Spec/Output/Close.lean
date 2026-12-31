module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Engine
public import OAI.NumberTheory.Langlands.BlochKato.TP.Profiles
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Length
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Stone
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Regularizing boxes of an output

When plain charges are cofinal we can arrange closedness in charges,
by intersecting padded boxes. Nothing changes on positive plain wires.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Output

open Filter Topology

variable {ι C T : Type} [AddCommGroup C] [Lattice C] [Module ℝ C] [Fintype ι]
    {F : Frame ι C} {charge : T → C} {eqs : Set (Word T)} {bits : Prop}
    (O : Output F charge eqs bits)

private def diag : Plain ι := fun _ => (1,1)

private def box (p : C) : AddSubgroup O.X :=
  ⨅ ε : ℝ, ⨅ _ : 0 < ε, O.M.B.box (p + ε • F.j diag)

private theorem compact_box (p) : O.E.Compact (O.box p : Set O.X) := by
  simp only [box,AddSubgroup.coe_iInf]
  exact O.stone.iInter (fun _ => O.stone.iInter (fun _ => O.compact _))

private theorem mem_box {p x} :
    x ∈ O.box p ↔ ∀ ε : ℝ, 0 < ε → x ∈ O.M.B.box (p + ε • F.j diag) := by
  simp only [box,AddSubgroup.mem_iInf]

omit [Fintype ι] in
private theorem widthLimit (p : C) (i) :
    Tendsto (fun ε : ℝ => F.width i (p + ε • F.j diag)) (𝓝[>] 0) (𝓝 (F.width i p)) := by
  simp only [map_add,map_smul,smul_eq_mul]
  have t : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  simpa only [id_eq,zero_mul,add_zero] using tendsto_const_nhds (x := F.width i p) |>.add
    (t.mul_const (F.width i (F.j diag)))

private theorem kill_box (i) (p) (h : F.width i p < 0) :
    ∀ x ∈ O.box p, x = 0 := by
  obtain ⟨ε,hε,neg⟩ := (eventually_mem_nhdsWithin.and ((widthLimit p i).eventually_lt_const h)).exists
  exact fun x hx => O.valid.kill _ _ neg _ (O.mem_box.mp hx ε hε)

private theorem priceLimit (p : C) (m : ℝ) :
    Tendsto (fun ε : ℝ => ENNReal.ofReal (F.vol (p + ε • F.j diag) * m))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal (F.vol p * m))) := by
  apply ENNReal.tendsto_ofReal
  exact (tendsto_finsetProd _ fun i _ => (widthLimit p i).max tendsto_const_nhds).mul_const m

variable [IsOrderedAddMonoid C] [PosSMulMono ℝ C]

private theorem le_box (p) : O.M.B.box p ≤ O.box p := by
  have h : 0 ≤ F.j diag := (map_zero F.j).symm.le.trans (F.mono (fun _ => ⟨zero_le_one,zero_le_one⟩))
  exact le_iInf₂ (fun ε hε => O.M.B.box_mono (le_add_of_nonneg_right (smul_nonneg hε.le h)))

private def budget : Budget O.X C where
  toSpectrum := O.M.B.toSpectrum
  box := O.box
  box_inf _ _ := by simp only [box,inf_add,O.M.B.box_inf,iInf_inf_eq]
  one_mem := O.le_box _ O.M.B.one_mem
  cut_mem _ hx := O.mem_box.mpr fun ε hε => O.M.B.cut_mem _ (O.mem_box.mp hx ε hε)
  mul_mem hx hy := O.mem_box.mpr fun ε hε => by
    simpa only [add_add_add_comm _ (_ • _),← add_smul,add_halves] using
      O.M.B.mul_mem (O.mem_box.mp hx _ (half_pos hε)) (O.mem_box.mp hy _ (half_pos hε))

private theorem wire {I : Band} (hI : I.Pos) (q : Plain ι) :
    O.budget.wire I (F.j q) = O.M.B.wire I (F.j q) := by
  let p := F.j q
  let S := O.budget.wire I p
  let W := O.M.B.wire I p
  have sub : W ≤ S := fun _ hx => ⟨hx.1,O.le_box _ hx.2⟩
  refine le_antisymm (le_inf inf_le_left (show S ≤ O.M.B.box p from ?_)) sub
  have hle : O.E.h (S : Set O.X) {0} ≤ O.E.h (W : Set O.X) {0} := by
    refine le_trans ?_ (O.price_plain I hI q).ge
    apply ge_of_tendsto (priceLimit p _)
    filter_upwards [eventually_mem_nhdsWithin] with ε hε
    have eq := O.price_plain I hI (q + ε • diag)
    rw [map_add,map_smul] at eq
    refine le_trans ?_ eq.le
    exact O.E.h_mono (fun _ hx => ⟨hx.1,O.mem_box.mp hx.2 _ hε⟩) Set.Subset.rfl
  have fin : O.E.h (W : Set O.X) {0} ≠ ⊤ := (O.price_plain I hI q).trans_ne ENNReal.ofReal_ne_top
  have st : O.E.Stable (O.M.B.part I : Set O.X) := by
    intro m x h
    change O.M.B.slice I x = x at h
    change O.M.B.slice I (m • x) = _
    rw [Spectrum.slice_apply,O.cut_equivar _ m,O.cut_equivar _ m,← smul_sub,← Spectrum.slice_apply,h]
  have sw : O.E.Stable (W : Set O.X) := st.inter (O.compact p).stable
  have ss : O.E.Stable (S : Set O.X) := st.inter (O.compact_box p).stable
  apply O.stone.reflect (O.compact p)
  apply nonpos_iff_eq_zero.mp
  apply le_trans (O.E.h_mono Set.Subset.rfl (show W ≤ _ from inf_le_right))
  apply ENNReal.le_of_add_le_add_right fin
  rw [zero_add]
  exact le_trans (ss.le_h_diff sw ⟨_,S.zero_mem⟩ ⟨_,W.zero_mem⟩
    (ne_top_of_le_ne_top fin hle) (fun _ hx _ hy => S.sub_mem hx (sub hy))) hle

private def regular : Output F charge eqs bits := {
  O with
  M := ⟨O.budget,O.M.actor⟩
  valid := {
    O.valid with
    actor_mem := fun _ => O.le_box _ (O.valid.actor_mem _)
    kill := O.kill_box
  }
  compact := O.compact_box
  price_plain := by
    intro I h q
    change O.E.h (O.budget.wire I _ : Set O.X) _ = _
    rw [O.wire h]
    exact O.price_plain I h q
  lift := by
    intro h p q hq le x hx
    obtain ⟨y,below,bit,hi,cone⟩ := O.lift h p q hq le x (by rwa [← O.wire Band.high_pos])
    exact ⟨y,below,bit,hi,fun _ hp hu => O.le_box _ (cone _ hp hu)⟩
}

omit [IsOrderedAddMonoid C] in
private theorem small_piece (cofinal : ∀ p, ∃ q, p ≤ F.j q) (e : C)
    {b : ℝ} (hb : 0 < b) : ∃ t : ℝ, 0 < t ∧ t • e ≤ b • F.j diag := by
  obtain ⟨q,he⟩ := cofinal e
  have h : ∀ᶠ t : ℝ in 𝓝[>] 0, t • q ≤ b • diag := by
    have f (x : ℝ) : ∀ᶠ t : ℝ in 𝓝[>] 0, t*x ≤ b*1 := by
      have k : Tendsto (fun t => t*x) (𝓝[>] 0) (𝓝 (0*x)) :=
        tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.mul_const x)
      exact (k.eventually_lt_const (by simpa)).mono fun _ ht => ht.le
    exact eventually_all.mpr fun i => (f _).and (f _)
  obtain ⟨t,ht,hq⟩ := (eventually_mem_nhdsWithin.and h).exists
  change 0 < t at ht
  exact ⟨t,ht,(smul_le_smul_of_nonneg_left he ht.le).trans (by simpa only [map_smul] using F.mono hq)⟩

private theorem closed (cofinal : ∀ p, ∃ q, p ≤ F.j q) : O.regular.M.B.Closed := by
  intro I p e x _ hx
  refine ⟨(hx 1 one_pos).1,O.mem_box.mpr (fun ε hε => ?_)⟩
  obtain ⟨t,ht,hle⟩ := small_piece cofinal e (half_pos hε)
  exact O.M.B.box_mono (by
    rw [add_assoc]; refine add_le_add le_rfl ((add_le_add hle le_rfl).trans ?_)
    rw [← add_smul,add_halves]) (O.mem_box.mp (hx _ ht).2 _ (half_pos hε))

/-- Can arrange closed budgets if plain charges are cofinal. -/
public theorem close (O : Output F charge eqs bits) (cofinal : ∀ p, ∃ q, p ≤ F.j q) :
    ∃ O : Output F charge eqs bits, O.M.B.Closed :=
  ⟨_,O.closed cofinal⟩

omit [IsOrderedAddMonoid C] [PosSMulMono ℝ C] in
/-- To upgrade preliminary outputs, it suffices to consider closed budgets. -/
public theorem upgrade_of_closed {b : T → Plain ι}
    (h : ∀ O : Output (Frame.plain ι) b eqs False,
      O.M.B.Closed → Nonempty (Upgrade F charge O))
    (O : Output (Frame.plain ι) b eqs False) :
    Nonempty (Upgrade F charge O) := by
  obtain ⟨u⟩ := h O.regular (O.closed (fun p => ⟨p,le_rfl⟩))
  refine ⟨{ u with plain := ?_ }⟩
  intro I pos x hx p
  refine (u.plain I pos x hx p).trans ?_
  constructor
  · intro ha
    have hw : x ∈ O.budget.wire I ((Frame.plain ι).j p) := ⟨hx,ha⟩
    rw [O.wire pos] at hw
    exact hw.2
  · exact fun ha => O.le_box p ha

end OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Output
