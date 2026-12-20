module

public import OAI.NumberTheory.BSD.RADCOM.C09.Base.Raw
public import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.PriceTask
import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Price
import OAI.NumberTheory.BSD.RADCOM.Pressure.Cap
import OAI.NumberTheory.BSD.RADCOM.C09.Volume.CostProfile

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C09.Weaver.Formula
open Sheet OAI.NumberTheory.HeckeWeil.AR Filter Topology
open scoped Classical

variable {ι : Type} {G : QGroup} {W : Coh} [W.Core] [W.Scaled]
variable [C08.StarTheory.{0}] [C08.PriceTheory]
variable {R : Rotor W G} [R.Law] [R.HasTapes]

section Deletion

variable [Finite ι]

private lemma exchange_net {N : KNet W G ι} (hN : N.Input R)
    {T T' : Kernel W G} (hT : T.Normal R) (hT' : T'.Normal R)
    {Q Q' : Profile G} (hQ : R.price.Regular Q) (hQ' : R.price.Regular Q')
    (he : len (T.ker Q) = len (T'.ker Q'))
    {P : ι → Profile G} (hP : ∀ i, (P i).Lsc) :
    len (N.diag T (T.ker Q) P) = len (N.diag T' (T'.ker Q') P) := by
  have h := hT.star_spec.late hQ.lsc (hT.toInput.reg hQ) hN hP
  rw [he] at h
  exact tendsto_nhds_unique h (hT'.star_spec.late hQ'.lsc (hT'.toInput.reg hQ') hN hP)

variable {L : Weaver W G} [L.Ready] {E : Edges ι (Profile G)}

private lemma exchange (h : L.Normal R) (hE : E.Lsc) (i : ι) {c c' : L.Cloth ι}
    (hc : c.erase i = c'.erase i) {F F' : ι → Profile G}
    (hf : verase F i = verase F' i)
    (hr : ∀ j, R.price.Regular (F j)) (hr' : R.price.Regular (F' i))
    (hw : c.width i - (F i).mass = c'.width i - (F' i).mass) :
    len (c.sec E ⊓ c.kernels F) = len (c'.sec E ⊓ c'.kernels F') := by
  let f : {j // j ≠ i} ↪ ι := Function.Embedding.subtype _
  change c.pull f = c'.pull f at hc
  change F ∘ f = F' ∘ f at hf
  have hd : Removes i f := removesSubtype i
  rw [c.sec_kernels_peel hd, c'.sec_kernels_peel hd, ← hc, ← hf]
  apply exchange_net _ (c.normal h i) (c'.normal h i) (hr i) hr' _ (fun j => hE i (f j))
  · apply (c.pull f).input_net h
    refine (Cloth.reg_sec ..).inf ((c.pull f).reg_kernels_of ?_)
    exact fun j => ((c.pull f).normal h j).toInput.reg (hr _)
  · rw [Cloth.len_slot_ker, Cloth.len_slot_ker, hw]

private lemma deletion_aux (h : L.Normal R) (hE : E.Lsc) (s : Finset ι)
    (c : L.Cloth ι) (F : ι → Profile G)
    (hr : ∀ j, R.price.Regular (F j)) (hz : ∀ j ∉ s, F j = 0) :
    len (c.sec E ⊓ c.kernels F) = raw L E (fun j => c.width j - (F j).mass) := by
  induction s using Finset.induction_on generalizing c F with
  | empty =>
    have hf : F = 0 := funext fun j => hz j (Finset.notMem_empty _)
    rw [hf, c.kernels_zero, inf_eq_left.mpr (c.sec_le E), len_sec]
    simp
  | @insert i s _ ih =>
    let F' (j) := if j = i then 0 else F j
    let c' : L.Cloth ι :=
      ⟨c.color, fun j => if j = i then c.width j - (F j).mass else c.width j⟩
    have hc : c.erase i = c'.erase i :=
      Cloth.ext rfl (funext fun j => (ite_eq_right j.2).symm)
    have hf : verase F i = verase F' i :=
      funext fun j => (ite_eq_right j.2).symm
    have hr' (j) : R.price.Regular (F' j) := by
      dsimp [F']
      split
      · exact R.price.regular_zero
      · exact hr j
    have hz' (j) (hj : j ∉ s) : F' j = 0 := by
      by_cases he : j = i
      · exact ite_eq_left he
      rw [show F' j = F j from ite_eq_right he]
      exact hz j (by simp [he, hj])
    have hw (j) : c.width j - (F j).mass = c'.width j - (F' j).mass := by
      by_cases he : j = i <;> simp [c', F', he]
    rw [exchange h hE i hc hf hr (hr' i) (hw i), ih c' F' hr' hz', funext hw]

/-- Ordinary deletion for arbitrary profile kernels. -/
lemma deletion (h : L.Normal R) (hE : E.Lsc) (c : L.Cloth ι) (F : ι → Profile G) :
    len (c.sec E ⊓ c.kernels F) = raw L E (fun j => c.width j - (F j).mass) := by
  have hd : Dense (Set.univ.pi fun _ : ι => {P | R.price.Regular P}) :=
    dense_pi _ (fun _ _ => R.price.dense_regular)
  revert F
  refine hd.induction ?_ (isClosed_eq ?_ ?_)
  · intro F hf
    apply deletion_aux h hE (indices ι) c F (fun j => hf j (Set.mem_univ _))
    intro j hj
    exact absurd (mem_indices j) hj
  · exact continuous_len.comp (continuous_const.inf c.continuous_kernels)
  · exact (raw_widthFn h hE).continuous.comp
      (continuous_pi fun j =>
        continuous_const.sub (Profile.continuous_mass.comp (continuous_apply j)))

/-- Opposite rank keeps effective widths. -/
lemma len_opp (h : L.Normal R) (hE : E.Lsc) (k) (i : ι) (z : Z G) :
    len (opp L E i (verase (k + E.cost) i) z) = vol L (E.erase i) (verase k i) := by
  rw [opp, deletion h (hE.erase i), vol]
  congr 1
  funext j
  change k j + E.cost j - ((E i j).rt z).mass = k j + (E.erase i).cost j
  rw [Edges.cost_erase, Profile.mass_rt, add_sub_assoc]

end Deletion

/-! ### Effective widths -/

variable {L : Weaver W G} [L.Ready]

lemma vol_secant [Finite ι] (h : L.Normal R) {E : Edges ι (Profile G)} (hE : E.Lsc)
    (k) (i : ι) {s : ℝ} (hs : 0 ≤ s) :
    vol L E (k + atOne i s) - vol L E k ∈ Set.Icc 0 (s * vol L (E.erase i) (verase k i)) := by
  rw [vol.eq_def L E (k + _), add_right_comm, ← len_opp h hE _ i 1]
  exact raw_secant h hE _ i hs

lemma vol_vanish (h : L.Normal R) [Fintype ι] {E : Edges ι (Profile G)} (hE : E.Lsc)
    (k : ι → ℝ) (i : ι) (hk : k i ≤ 0) : vol L E k = 0 := by
  induction hn : Fintype.card ι using Nat.strong_induction_on generalizing ι with
  | h n ih =>
    cases subsingleton_or_nontrivial ι
    · have hz : E.cost i = 0 := by
        rw [Edges.cost_eq]
        apply Finset.sum_eq_zero
        intro j _
        rw [Subsingleton.elim j i, E.diag, Profile.mass_zero]
      exact raw_vanish L E (i := i) (by simpa only [Pi.add_apply, hz, add_zero])
    -- Apply integration at a different vertex; the opposite has
    -- zero rank by deletion and induction.
    obtain ⟨j, hj⟩ := exists_ne i
    have hl : Fintype.card {u // u ≠ j} < n :=
      hn ▸ Fintype.card_subtype_lt (x := j) (not_not_intro rfl)
    have h0 := ih _ hl (hE.erase j) (verase k j) ⟨i, hj.symm⟩ hk rfl
    refine le_antisymm ?_ (vol_nonneg ..)
    rw [vol, integrate_one h hE j]
    refine ((leaves L j _).neutral.cap_le ..).trans_eq ?_
    rw [len_opp h hE, h0, mul_zero]

lemma vol_le_mul [Fintype ι] (h : L.Normal R) {E : Edges ι (Profile G)} (hE : E.Lsc)
    (k) (i : ι) :
    vol L E k ≤ max (k i) 0 * vol L (E.erase i) (verase k i) := by
  let s := max (k i) 0
  let k' := k - atOne i s
  have hi : k' i ≤ 0 := by
    rw [show k' i = k i - s by simp [k']]
    exact sub_nonpos.mpr (le_max_left ..)
  have hu : verase k' i = verase k i := by funext j; simp [k', j.2]
  have hb := (vol_secant h hE k' i (show 0 ≤ s from le_max_right ..)).2
  rwa [vol_vanish h hE k' i hi, hu, sub_zero, show k' + atOne i s = k from sub_add_cancel ..] at hb

lemma vol_bound (h : L.Normal R) [Fintype ι] {E : Edges ι (Profile G)} (hE : E.Lsc) (k) :
    vol L E k ≤ ∏ i, max (k i) 0 := by
  induction hn : Fintype.card ι using Nat.strong_induction_on generalizing ι with
  | h n ih =>
    rcases isEmpty_or_nonempty ι with hem|⟨⟨i⟩⟩
    · simpa [vol] using raw_bound L E (k + E.cost)
    have hl : Fintype.card {u // u ≠ i} < n :=
      hn ▸ Fintype.card_subtype_lt (x := i) (not_not_intro rfl)
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ i]
    exact (vol_le_mul h hE k i).trans (mul_le_mul_of_nonneg_left
      (ih _ hl (hE.erase i) (verase k i) rfl) (le_max_right ..))

/-! ### Scaling -/

omit [C08.PriceTheory]
variable [Fintype ι]

/-- Scaling actual width and translating incident profiles.
The opposite keeps all actual widths; compare its capacities with
and without a translation. -/
lemma raw_scale_one (h : L.Normal R) {E F : Edges ι (Profile G)} (hE : E.Lsc) (hF : F.Lsc)
    (i : ι) (z : Z G)
    (hoff : E.erase i = F.erase i)
    (htr : ∀ j, j ≠ i → (E i j).rt z = F i j)
    (w w' : ι → ℝ) (hout : verase w i = verase w' i)
    (hw : w' i = z.R * w i) :
    raw L F w' = z.R * raw L E w := by
  have ho (v) : opp L E i v z = opp L F i v 1 := by
    rw [opp, opp, hoff]
    congr 2
    funext j
    rw [Profile.rt_one]
    exact htr j j.2
  rw [integrate_one h hF i, integrate h hE i w z, hout, ho, hw, W.mul_capAt z.R_pos.ne']

private def stretch (r w : ι → ℝ) (i : ι) : ℝ := Real.exp (r i) * w i

private lemma raw_scale_packet (h : L.Normal R)
    (B : Edges ι Packet) (i : ι) (s : ℝ) (w : ι → ℝ) :
    raw L ((B.rescale (atOne i s)).profile G) (stretch (atOne i s) w) =
      Real.exp s * raw L (B.profile G) w := by
  apply raw_scale_one h (B.profile_lsc G) ((B.rescale _).profile_lsc G) i (Z.tau s)
  · apply Edges.ext
    intro j k
    simp [j.2, k.2]
  · intro j hj
    simp [hj, Packet.biscale_zero_right _ _ G, Packet.profile_rt]
  · funext j
    simp [stretch, j.2]
  · rw [stretch, atOne_self]; rfl

private lemma raw_scale (h : L.Normal R)
    (B : Edges ι Packet) (r w : ι → ℝ) :
    raw L ((B.rescale r).profile G) (stretch r w) =
      Real.exp (∑ i, r i) * raw L (B.profile G) w := by
  let f (s : Finset ι) := ∑ i ∈ s, atOne i (r i)
  have hs (s : Finset ι) :
      raw L ((B.rescale (f s)).profile G) (stretch (f s) w) =
        Real.exp (∑ i ∈ s, r i) * raw L (B.profile G) w := by
    induction s using Finset.induction_on with
    | empty =>
      have e : stretch 0 w = w := by funext i; simp [stretch]
      simp [f, e]
    | @insert i s hi ih =>
      have e : f (insert i s) = f s + atOne i (r i) := by
        rw [add_comm]; exact Finset.sum_insert hi
      have add (u v) : stretch (u + v) w = stretch v (stretch u w) := by
        funext j
        rw [add_comm u v]
        simp [stretch, Real.exp_add, mul_assoc]
      rw [e, ← Edges.rescale_rescale, add, raw_scale_packet h, ih, Finset.sum_insert hi,
        Real.exp_add, mul_assoc]
  simpa only [f, sum_atOne] using hs Finset.univ

lemma vol_scale (hG : G.Full) (h : L.Normal R) (B : Edges ι Packet) (k r : ι → ℝ) :
    vol L ((B.rescale r).profile G) (fun i => Real.exp (r i) * k i) =
      Real.exp (∑ i, r i) * vol L (B.profile G) k := by
  rw [vol, vol, ← raw_scale h]
  congr 1
  rw [Edges.cost_profile _ hG, Edges.cost_profile _ hG]
  funext i
  simp [stretch, mul_add]

end OAI.NumberTheory.BSD.RADCOM.C09.Weaver.Formula
