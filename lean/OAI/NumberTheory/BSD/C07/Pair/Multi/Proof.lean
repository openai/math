module
public import OAI.NumberTheory.BSD.C07.Pair.Multi.Results
import OAI.NumberTheory.BSD.C07.Pair.Multi.Step
import OAI.NumberTheory.RankCircuits.Cash

noncomputable section
open OAI.NumberTheory.HeckeWeil.AR Set MeasureTheory
namespace OAI.NumberTheory.BSD.C07.Multi

variable {ι G : Type*} {L : Type*} [RankLat L]
variable {p : ι → Coupling L G} {a : Age L} {ν r l e : ℝ}

section Tuple

variable {α : Type*} (i : ι)

abbrev Off := {j // j ≠ i}

def rest (f : ι → α) (j : Off i) : α := f j

variable [DecidableEq ι]

def put (x : α) (g : Off i → α) (j : ι) : α :=
  if h : j = i then x else g ⟨j,h⟩

lemma put_here (x : α) (g : Off i → α) : put i x g i = x :=
  dite_eq_left rfl

lemma put_off (x : α) (g : Off i → α) (j : Off i) : put i x g j = g j :=
  dite_eq_right j.2

lemma rest_put (x : α) (g : Off i → α) : rest i (put i x g) = g :=
  funext (put_off i x g)

lemma forall_put {x : α} {g : Off i → α} (P : ι → α → Prop)
    (hx : P i x) (hg : ∀ j : Off i, P j (g j)) (j : ι) :
    P j (put i x g j) := by
  unfold put
  split
  · subst j
    exact hx
  · exact hg ⟨j, ‹_›⟩

lemma put_nn {x : ℝ} {g : Off i → ℝ}
    (hx : 0 ≤ x) (hg : ∀ j, 0 ≤ g j) (j : ι) :
    0 ≤ put i x g j :=
  forall_put i (fun _ v => 0 ≤ v) hx hg j

lemma split_card [Fintype ι] :
    Fintype.card ι = Fintype.card (Off i) + 1 := by
  have : Nonempty ι := ⟨i⟩
  simp [Nat.sub_add_cancel (show 1 ≤ Fintype.card ι from Fintype.card_pos)]

end Tuple

lemma split_meet (i : ι) (u : L) (f : ι → L) :
    u ⊓ (⨅ j, f j) = f i ⊓ (u ⊓ (⨅ j : Off i, f j)) := by
  rw [inf_left_comm (f i)]
  congr 1
  apply le_antisymm
  · exact le_inf (iInf_le _ _) (le_iInf fun _ => iInf_le _ _)
  · refine le_iInf fun j => ?_
    by_cases h : j = i
    · rw [h]
      exact inf_le_left
    · exact inf_le_right.trans (iInf_le (fun j : Off i => f j) ⟨j,h⟩)

lemma split_rect (i : ι) (u : L) (g : ι → G) (d k : ι → ℝ) :
    u ⊓ multiRect p g d k =
      (p i).rect (g i) (d i) (k i) ⊓
        (u ⊓ multiRect (rest i p) (rest i g) (rest i d) (rest i k)) :=
  split_meet i u (fun j => (p j).rect (g j) (d j) (k j))

variable [Fintype ι]

section Inner

def inner (p : ι → Coupling L G) (a : Age L) (r l e : ℝ) (W : L) : L :=
  ⨆ j : MultiIdx ι G r l e, (a.boxlet j.u ⊓ multiRect p j.g j.d j.k) ⊓ W

lemma le_inner {W : L} {u : ℝ} {g : ι → G} {d k : ι → ℝ}
    (hu : u ∈ Icc 0 r) (hd : ∀ i, 0 ≤ d i) (hk : ∀ i, 0 ≤ k i)
    (h : l * u + ∑ i, (d i + k i) ≤ e) :
    (a.boxlet u ⊓ multiRect p g d k) ⊓ W ≤ inner p a r l e W :=
  le_iSup_of_le (⟨u, hu, g, d, k, hd, hk, h⟩ : MultiIdx ι G r l e) le_rfl

lemma inner_top : inner p a r l e ⊤ = multi p a r l e := by
  simp only [inner, multi, inf_top_eq]

end Inner

section Empty

variable [IsEmpty ι]

lemma empty_inner (hr : 0 ≤ r) (hl : 0 < l) (W : L) :
    inner p a r l e W = a.boxlet (cap r l e) ⊓ W := by
  apply le_antisymm
  · refine iSup_le fun j => inf_le_inf
      (inf_le_left.trans (a.mono (le_cap hl j.hu.2 ?_))) le_rfl
    simpa using j.bound
  rcases cap_spec (r := r) (e := e) hl with h0|hle
  · rw [a.boxlet_of_nonpos h0, bot_inf_eq]
    exact bot_le
  apply le_trans _ (le_inner (g := fun i => isEmptyElim i)
    (d := fun _ => 0) (k := fun _ => 0)
    (cap_mem hr) (fun _ => le_rfl) (fun _ => le_rfl) (by simpa using hle))
  simp [multiRect]

lemma empty (hr : 0 ≤ r) (hl : 0 < l) :
    MultiOutput p a r l e := by
  have h : multi p a r l e = a.boxlet (cap r l e) := by
    rw [← inner_top, empty_inner hr hl, inf_top_eq]
  constructor
  · intro W _ μ _ hμ
    rw [h, hμ _ (cap_mem hr)]
    simpa [cap] using (integral_age_zero μ e l r hl).symm
  · intro W _
    rw [h]
    exact (empty_inner hr hl W).symm
  · intro _ S d _ _ _
    apply multi_le
    intro j
    apply le_iSup_of_le (⟨j.u,j.hu,j.g,fun i => isEmptyElim i,
      j.k,j.hk,by simpa using j.bound⟩ : MultiGridIdx S d r l e)
    simp [multiRect]
  · intro _ u g d k D hu hd hk _ bound
    rcases le_total D 0 with hD|hD
    · apply le_trans _ le_sup_right
      apply le_iSup_of_le (⟨d,hd,fun _ => le_rfl,by simpa using hD⟩ : DropIdx d D)
      simp [multiRect]
    · apply le_trans _ le_sup_left
      apply le_multi hu hd hk
      simp at bound ⊢
      cash

end Empty

lemma pulls [Infinite G] (h : MultiInput p a ν) (g : ι → G) (d k : ι → ℝ) :
    PullsOn (multiRect p g d k) (fun x => ∀ i, (p i).Stable x) := by
  refine PullsOn.iInf (fun i => (p i).pulls_rect (h.vh i) _ _ _) ?_
  intro i j hij x hx
  exact ((h.comm hij).stable_rect ..).inf hx

section Err

def err (p : ι → Coupling L G) (A : L) (g : ι → G) (d : ι → ℝ) (D : ℝ) : L :=
  ⨆ j : DropIdx d D, A ⊓ (⨅ i, (p i).v.pkt (g i) (j.z i))

lemma err_anti (A : L) (g : ι → G) (d : ι → ℝ) : Antitone (err p A g d) :=
  fun D _ h => iSup_le fun j => le_iSup_of_le
    (⟨j.z, j.nonneg, j.le, h.trans j.bound⟩ : DropIdx d D) le_rfl

end Err

section

variable [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
lemma rest_input (i : ι) (h : MultiInput p a ν) : MultiInput (rest i p) a ν where
  pos := h.pos
  vh _ := h.vh _
  stable _ := h.stable _
  good _ := h.good _
  comm _ _ hne := h.comm (fun he => hne (Subtype.ext he))

/-- Context for induction step. -/
structure Peel (i : ι) (p : ι → Coupling L G) (a : Age L) (ν r l e : ℝ) : Prop where
  input : MultiInput p a ν
  r_mem : r ∈ Icc 0 a.height
  slope : ν ≤ l
  head : e ≤ harm (p i).v.width (p i).h.width
  ih (q : ℝ) (hq : 0 ≤ q) : MultiOutput (rest i p) a r l (e-q)

namespace Peel

variable {i : ι} (h : Peel i p a ν r l e)
include h

lemma stable_rect (g : Off i → G) (d k : Off i → ℝ) :
    (p i).Stable (multiRect (rest i p) g d k) :=
  Coupling.Stable.iInf fun j => (h.input.comm (Ne.symm j.2)).stable_rect ..

lemma stable_gen (u : ℝ) (g : Off i → G) (d k : Off i → ℝ) :
    (p i).Stable (a.boxlet u ⊓ multiRect (rest i p) g d k) :=
  (h.input.stable i u).inf (h.stable_rect ..)

lemma stable_v (u : ℝ) (g : Off i → G) (d : Off i → ℝ) :
    (p i).Stable (a.boxlet u ⊓ (⨅ j : Off i, (rest i p j).v.pkt (g j) (d j))) :=
  (h.input.stable i u).inf
    (Coupling.Stable.iInf fun j => (h.input.comm (Ne.symm j.2)).stable_v ..)

lemma stable_err (u : ℝ) (g : Off i → G) (d : Off i → ℝ) (D : ℝ) :
    (p i).Stable (err (rest i p) (a.boxlet u) g d D) :=
  Coupling.Stable.iSup fun _ => h.stable_v ..

variable [Infinite G]

lemma adm (g : Off i → G) (d k : Off i → ℝ)
    (hd : ∀ j, 0 ≤ d j) (hk : ∀ j, 0 ≤ k j) :
    Adm (p i) a r l e
      (fun q => multi (rest i p) a r l (e-q))
      (e - ∑ j, (d j + k j))
      (multiRect (rest i p) g d k) where
  bound := sub_le_self _ (Finset.sum_nonneg fun j _ => add_nonneg (hd j) (hk j))
  stable := h.stable_rect ..
  pulls := by
    apply (pulls (rest_input i h.input) g d k).mono
    intro x hx j
    cases hx with
    | pkt => exact (h.input.comm j.2).stable_v ..
    | gen => exact (h.input.stable _ _).inf ((h.input.comm j.2).stable_rect ..)
  le hu _ := le_multi hu hd hk (by cash)

lemma step :
    Step (p i) a ν r l e (fun q => multi (rest i p) a r l (e-q)) where
  r_mem := h.r_mem
  pos := h.input.pos.trans_le h.slope
  slope := h.slope
  vh := h.input.vh i
  stable := h.input.stable i
  good := h.input.good i
  tail := ⟨fun _ _ hq => multi_mono (sub_le_sub_left hq _),
    fun _ => Coupling.Stable.iSup fun _ => h.stable_gen ..⟩
  gen q x hx := multi_le fun j =>
    hx _ _ (h.adm j.g j.d j.k j.hd j.hk) j.u j.hu (by cash [j.bound])

/-- The splitting identity. -/
lemma split_inner {W : L} (hW : (p i).Stable W) :
    inner p a r l e W =
      shell (p i) (fun q => inner (rest i p) a r l (e-q) W) := by
  apply le_antisymm
  · refine iSup_le fun j => ?_
    rw [split_rect i, inf_assoc]
    apply le_trans _ (le_shell (j.g i) (j.hd i) (j.hk i))
    refine inf_le_inf le_rfl (le_inner j.hu (fun _ => j.hd _) (fun _ => j.hk _) ?_)
    have hb := j.bound
    rw [Fintype.sum_eq_add_sum_subtype_ne _ i] at hb
    unfold rest
    cash
  · refine shell_le fun g b hb c hc =>
      ((p i).pulls_rect h.step.vh g b c).apply fun y hy =>
        iSup_le fun j => hy _ ((h.stable_gen ..).inf hW) ?_
    apply le_trans _ (le_inner (g := put i g j.g)
      j.hu (put_nn i hb j.hd) (put_nn i hc j.hk) ?_)
    · rw [split_rect i]
      simp only [put_here, rest_put, inf_assoc, le_refl]
    · rw [Fintype.sum_eq_add_sum_subtype_ne _ i]
      simp only [put_here, put_off]
      cash [j.bound]

lemma split :
    multi p a r l e = shell (p i) (fun q => multi (rest i p) a r l (e-q)) := by
  simpa only [inner_top] using h.split_inner (p i).stable_top

lemma gen (W : L) (hW : ∀ j, (p j).Stable W) :
    multi p a r l e ⊓ W = inner p a r l e W := by
  rw [h.split_inner (hW i), h.split, (h.step.law h.head (hW i)).2]
  unfold shell
  refine iSup_congr fun _ => iSup_congr fun b => iSup_congr fun hb =>
    iSup_congr fun c => iSup_congr fun hc => ?_
  dsimp only
  rw [(h.ih (b+c) (add_nonneg hb hc)).gen W (fun _ => hW _)]
  rfl

lemma law (W : L) (hW : ∀ j, (p j).Stable W) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hμ : ∀ u ∈ Icc 0 r, len (a.boxlet u ⊓ W) = μ.real (Ioc 0 u)) :
    len (multi p a r l e ⊓ W) =
      ∫ u in Ioc 0 r, simplex (Fintype.card ι) (e - l*u) /
        (∏ j, harm (p j).v.width (p j).h.width) ∂μ := by
  let H (j : ι) := harm (p j).v.width (p j).h.width
  let D := ∏ j : Off i, H j
  let n := Fintype.card (Off i)
  have h0 : 0 ≤ H i := (harm_pos (p i).v.pos (p i).h.pos).le
  have hval :
      (∫ q in 0..H i, len (multi (rest i p) a r l (e-q) ⊓ W)) =
        ∫ q in 0..H i, (∫ u in Ioc 0 r, simplex n (e-q-l*u) ∂μ) / D := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le h0]
    intro q hq
    dsimp only
    rw [← integral_div]
    exact (h.ih q hq.1).law W (fun _ => hW _) μ hμ
  rw [h.split, (h.step.law h.head (hW i)).1, integral_div,
    Fintype.prod_eq_mul_prod_subtype_ne _ i, split_card i]
  rw [hval, intervalIntegral.integral_div, integral_age_step μ n e l r (H i) h.step.pos.le h0 h.head,
    ← div_mul_eq_div_div, mul_comm D]

lemma grid
    (he : ∀ j, e ≤ harm (p j).v.width (p j).h.width / 4)
    (S : ι → Finset G) (d : ι → ℝ)
    (pos : ∀ j, 0 < d j)
    (fine : ∀ j, d j ≤ harm (p j).v.width (p j).h.width / 4)
    (size : ∀ j, (p j).v.width + (p j).h.width ≤ (S j).card * d j) :
    multi p a r l e ≤
      ⨆ j : MultiGridIdx S d r l e, a.boxlet j.u ⊓ multiRect p j.g d j.k := by
  rw [h.split]
  apply h.step.grid (he i) (S i) (pos i).le (fine i) (size i)
  intro g hg q hq
  refine ((p i).pulls_rect h.step.vh g _ _).apply fun y hy => ?_
  apply ((h.ih q hq).grid (fun _ => (sub_le_self _ hq).trans (he _))
    (rest i S) (rest i d) (fun _ => pos _) (fun _ => fine _) (fun _ => size _)).trans
  refine iSup_le fun j => hy _ (h.stable_gen ..) ?_
  apply le_iSup_of_le (⟨j.u,j.hu,put i g j.g,
    forall_put i (fun x v => v ∈ S x) hg j.mem, put i (q+d i) j.k,
    put_nn i (add_nonneg hq (pos i).le) j.hk, ?_⟩ : MultiGridIdx S d r l e)
  · rw [split_rect i]
    simp only [put_here, rest_put, le_refl]
  · rw [Fintype.sum_eq_add_sum_subtype_ne _ i]
    simp only [put_here, put_off, add_sub_cancel_right, max_eq_left hq]
    rw [add_comm q, ← add_assoc, ← le_sub_iff_add_le]
    exact j.bound

/-- Combine error rectangles. -/
lemma err_step (u : ℝ) (g : ι → G) (d : ι → ℝ) {s D D' : ℝ}
    (hs : s ∈ Icc 0 (d i)) (hD : D ≤ d i - s + D') :
    (p i).v.pkt (g i) s ⊓
        err (rest i p) (a.boxlet u) (rest i g) (rest i d) D' ≤
      err p (a.boxlet u) g d D := by
  refine (pulls_pkt (p i).v (g i) s).apply fun y hy =>
    iSup_le fun j => hy _ (h.stable_v ..).1 ?_
  apply le_iSup_of_le (⟨put i s j.z,
    put_nn i hs.1 j.nonneg,
    forall_put i (fun x v => v ≤ d x) hs.2 j.le,
    ?_⟩ : DropIdx d D)
  · refine le_inf (inf_le_right.trans inf_le_left) (le_iInf ?_)
    intro x
    dsimp only
    by_cases hxi : x = i
    · rw [hxi, put_here]
      exact inf_le_left
    · rw [put, dite_eq_right hxi]
      exact inf_le_right.trans (inf_le_right.trans
        (iInf_le (fun z => (rest i p z).v.pkt (rest i g z) (j.z z)) ⟨x,hxi⟩))
  · rw [Fintype.sum_eq_add_sum_subtype_ne _ i]
    simp only [put_here, put_off]
    exact hD.trans (add_le_add le_rfl j.bound)

lemma drop
    (he : ∀ j, e ≤ harm (p j).v.width (p j).h.width / 4)
    (u : ℝ) (g : ι → G) (d k : ι → ℝ) (D : ℝ) (hu : u ∈ Icc 0 r)
    (hd : ∀ j, 0 ≤ d j) (hk : ∀ j, 0 ≤ k j)
    (small : ∀ j, d j ≤ (p j).v.width / 4)
    (bound : l * u + (∑ j, k j) + D < e) :
    a.boxlet u ⊓ multiRect p g d k ≤
      multi p a r l e ⊔ err p (a.boxlet u) g d D := by
  obtain ⟨D', hDD, bound'⟩ := exists_between
    (by cash : D < e - (l * u + ∑ j, k j))
  rw [Fintype.sum_eq_add_sum_subtype_ne _ i] at bound'
  let Z (q : ℝ) := multi (rest i p) a r l (e-q)
  let C := shell (p i) Z
  let v (t : ℝ) := D' - (d i - t)
  let U (t : ℝ) := err (rest i p) (a.boxlet u) (rest i g) (rest i d) (v t)
  have ustable (t) : (p i).Stable (U t) := h.stable_err ..
  have uanti : Antitone U := fun _ _ ht =>
    err_anti _ _ _ (sub_le_sub_left (sub_le_sub_left ht _) _)
  rw [h.split, split_rect i]
  apply flag_sweep _ _ (fun t => C ⊔ (p i).v.pkt (g i) t) (fun t => C ⊔ U t)
    (hd i) (sub_pos.mpr hDD)
    (fun _ _ ht => sup_le_sup le_rfl ((p i).v.mono _ ht))
    (fun _ _ ht => sup_le_sup le_rfl (uanti ht))
  · intro t ht
    let q := d i + k i - t
    have hq : 0 ≤ q := by cash [ht.2, hk i]
    have htail :
        a.boxlet u ⊓ multiRect (rest i p) (rest i g) (rest i d) (rest i k) ≤ Z q ⊔ U t := by
      apply (h.ih q hq).drop (fun _ => (sub_le_self _ hq).trans (he _))
        u _ _ _ (v t) hu (fun _ => hd _) (fun _ => hk _) (fun _ => small _)
      unfold v q
      cash
    apply (inf_le_inf le_rfl htail).trans
    rw [(p i).rect_inf_sup h.step.vh (show (p i).Stable (Z q) from h.step.tail.stable q)
      (ustable t)]
    exact sup_le_sup
      (h.step.shiftY (he i) _ (hd i) (hk i) ⟨ht.1, ht.2.trans (small i)⟩)
      (inf_le_right.trans le_sup_right)
  · rw [Panel.pkt_zero, sup_bot_eq]
    exact le_sup_left
  · exact inf_le_left.trans (inf_le_left.trans le_sup_right)
  · intro t s ht hts hs hnear
    rw [h.step.cross (he i) (g i)
      ⟨ht.trans hts, hs.trans (small i)⟩ (ustable t)]
    apply sup_le_sup le_rfl
    apply h.err_step u g d ⟨ht.trans hts, hs⟩
    unfold v
    cash

lemma out : MultiOutput p a r l e :=
  ⟨h.law, h.gen, h.grid, h.drop⟩

end Peel
end

lemma output [Infinite G] (n : ℕ) (hn : Fintype.card ι = n)
    (h : MultiInput p a ν) (hr : r ∈ Icc 0 a.height) (hl : ν ≤ l)
    (he : ∀ i, e ≤ harm (p i).v.width (p i).h.width) :
    MultiOutput p a r l e := by
  classical
  induction n generalizing ι e with
  | zero =>
    have := Fintype.card_eq_zero_iff.mp hn
    exact empty hr.1 (h.pos.trans_le hl)
  | succ n ih =>
    obtain ⟨i⟩ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    rw [split_card i] at hn
    exact Peel.out (i := i) ⟨h, hr, hl, he i, fun q hq =>
      ih (Nat.succ.inj hn) (rest_input i h) (fun _ => (sub_le_self _ hq).trans (he _))⟩

end OAI.NumberTheory.BSD.C07.Multi

namespace OAI.NumberTheory.BSD.C07

public theorem multiLaw : MultiLaw :=
  ⟨fun h hr hl he => Multi.output _ rfl h hr hl he⟩

end OAI.NumberTheory.BSD.C07
