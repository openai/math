module
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.Execute
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.Correct
import OAI.NumberTheory.BSD.RADCOM.C08.Split.PatchLabel
import OAI.NumberTheory.BSD.RADCOM.C08.Split.PairVenue
import OAI.NumberTheory.BSD.RADCOM.C08.Split.Placed
import OAI.NumberTheory.BSD.RADCOM.C06.Label.LimTensor
import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkSub

/-!
# Applying test correction to split the limit
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Split
open Sheet Filter MeasureTheory Label
open scoped Topology

namespace Exec

variable {D : Sheet} [D.Tensor] [D.Rectangle] [D.Length] [D.ProductLength] [D.Ab] [D.Complete]
  {K : Type} [Group K] [MetricSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

set_option linter.unusedSectionVars false

/-! ## Exact link identities -/

variable {X Y : D.Ob}

theorem div_right {L M N : Label X.End K} (p : IsProd L M N) :
    (N.pair M).map (fun x => x.1 * x.2⁻¹) = L := by
  obtain ⟨J,rfl,rfl,rfl⟩ := p
  have h : (J.map (fun x => x.1 * x.2)).pair J.snd =
      J.map (fun x => (x.1 * x.2, x.2)) :=
    pair_eq (J.map_map measurable_fst (by fun_prop)) (J.map_map measurable_snd (by fun_prop))
  rw [h,map_map _ (by fun_prop) (by fun_prop)]
  simp [Function.comp_def,Label.fst]

open Venue in
theorem link_right [VenueTask] (hx : 0 < X.rk) (hy : 0 < Y.rk)
    {L : Label (X*X).End K} (p : L.IsCocycle) :
    link ((Slot.right _ Y).lab L) = (Slot.right _ (colHost X Y)).lab L := by
  unfold link colHost
  apply div_right
  obtain ⟨V,x,y,d⟩ := twoColors (p := 3) (q := 3) hx hy
  have := fin3
  rwₒ [← (x 0 ⋈ x 1 ⋈ (x 2 ⋈ (y 0 ⋈ y 1))).incl.lab_prod_iff V.pos,
    ← Slot.comp_lab, Patch.right, ← Slot.comp_lab, Patch.test₂,
    ← Slot.comp_lab, Patch.right, ← Slot.comp_lab, Patch.test₁,
    ← Slot.comp_lab, Patch.right, ← Patch.triangle]
  exact p

open Venue in
theorem copy [VenueTask] (hx : 0 < X.rk) (hy : 0 < Y.rk)
    (L : Label X.End K) :
    (Slot.right _ Y).lab ((Slot.right _ Y).lab L) =
    (Slot.mid X Y Y).lab ((Slot.right _ Y).lab L) := by
  obtain ⟨V,x,y,d⟩ := twoColors (p := 3) (q := 3) hx hy
  have := fin3
  apply (x 0 ⋈ y 0 ⋈ y 1).incl.lab_inj V.pos
  rwₒ [← Slot.comp_lab, Patch.right, ← Slot.comp_lab, Patch.right,
    ← Slot.comp_lab, Patch.mid, ← Slot.comp_lab, Patch.right]

theorem meanDist_zero {L M : Label X.End K} (h : L.Commutes M) :
    meanDist L M = 0 ↔ L = M := by
  have eq : (L.pair M).map Prod.fst = (L.pair M).map Prod.snd ↔ L = M := by
    rw [← Label.fst, ← Label.snd, fst_pair h, snd_pair h]
  rw [meanDist, integral_eq_zero_iff_of_nonneg (fun _ => dist_nonneg), ae_prob,
    ← eq, map_eq_map _ measurable_fst measurable_snd]
  · simp [EventuallyEq]
  · exact (continuous_fst.dist continuous_snd).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

/-! ## Label limits -/

variable [UPTheory]
  {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length] [C.ProductLength] [C.Ab] [C.Complete]
  {ι : Type*} [Small.{1} ι] {U : Ultrafilter ι} [FreeUl U]
  {F : (UP U (fun _ => C)).Map D} [F.Total] [F.PP] [F.LengthPreserving] [F.Sym]

section convergence
variable {x y : F.UPLink} {l m n : ∀ i, Label (x.src i).End K} {L M N : Label x.tgt.End K}

lemma place {s t} (p : Placed x y s t) (a : x.Lim l L) :
    y.Lim (fun i => (s i).lab (l i)) (t.lab L) := by
  refine .of_cut_closed (.of_forall fun _ => rfl) rfl (fun A h => ?_)
  simp only [Slot.cut_lab]
  rw [(p.cut (x.cut_self (.of_forall fun i => (l i).cut_le_full A))).eq]
  exact t.cut_mono (a.cut_closed h)

lemma prod (a : x.Lim l L) (b : x.Lim m M) (c : x.Lim n N)
    (p : ∀ᶠ i in U, IsProd (l i) (m i) (n i)) : IsProd L M N := by
  have q := p.mono fun _ h => h.commutes
  have r := a.commutes b q
  refine ⟨_, fst_pair r, snd_pair r, ?_⟩
  exact ((((a.pair b q).map continuous_mul).congr (p.mono fun i h =>
    .of_eq (h.map_eq (fst_pair h.commutes) (snd_pair h.commutes))) (.refl _)).same c).eq

lemma dist_lim {X : ι → C.Ob} {l m : ∀ i, Label (X i).End K}
    (hx : 0 < x.tgt.rk) (a : x.Lim l L) (b : x.Lim m M)
    (p : ∀ᶠ i in U, (l i).Commutes (m i)) :
    Tendsto (fun i => meanDist (l i) (m i)) U (𝓝 (meanDist L M)) := by
  have w := (a.pair b p).weakLimit.integral_compact (continuous_fst.dist continuous_snd)
  simp only [meanDist, Label.prob, Label.law_univ, Ob.Hom.rr_one, integral_smul_measure,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal (Ob.rk_nonneg _), smul_eq_mul]
  have rk : Tendsto (fun i => (X i).rk) U (𝓝 x.tgt.rk) :=
    x.rk.congr' (a.src.mono fun _ h => congrArg _ h)
  exact (rk.inv₀ hx.ne').mul w

lemma dist_lim_zero {X : ι → C.Ob} {l m : ∀ i, Label (X i).End K}
    (hx : 0 < x.tgt.rk) (a : x.Lim l L) (b : x.Lim m M)
    (p : ∀ᶠ i in U, (l i).Commutes (m i)) (e : L = M) :
    Tendsto (fun i => meanDist (l i) (m i)) U (𝓝 0) := by
  rw [← (meanDist_zero (a.commutes b p)).mpr e]
  exact dist_lim hx a b p

lemma splits (a : x.Lim l L)
    {z : ∀ i, Label (x.src i * x.src i).End K} {Z : Label (x.tgt*x.tgt).End K}
    (b : (x*x).Lim z Z) (p : ∀ᶠ i in U, (z i).Splits (l i)) : Z.Splits L := by
  simp only [Slot.splits] at p ⊢
  exact prod (place (Placed.right x x) a) b (place (Placed.left x x) a) p

end convergence

/-! ## Good summands -/

variable [Splitting C]

open OAI.NumberTheory.HeckeWeil.AR Map.UPLink in
lemma via_summand {ε : ι → ℝ} (he : Tendsto ε U (𝓝 0))
    (x : F.UPLink) (hx : 0 < x.tgt.rk)
    {l : ∀ i, Label (x.src i * x.src i).End K} {L : Label (x.tgt*x.tgt).End K}
    (a : (x*x).Lim l L)
    (Y : ι → C.Ob) (f : ι → C.Arr) (z : ∀ i, Label (Y i * Y i).End K)
    (h : ∀ᶠ i in U, (f i :ₒ Y i ⟶ x.src i) ∧ (f i).Mono ∧
      (1-ε i)*(x.src i).rk ≤ (Y i).rk ∧ (z i).Intertwines (l i) (f i * f i) ∧
      (z i).IsCocycle) :
    ∃ M, L.Splits M := by
  have cut := x.cut_self (A := fun i => (f i).im) (h.mono fun i t => t.1.tgt ▸ (f i).im_le_full)
  have full : x.cut (fun i => (f i).im) = x.tgt.id.im := by
    have le := le_of_tendsto_of_tendsto ((he.const_sub 1).mul x.rk) cut.len (by
      filter_upwards [h] with i hi
      change _ ≤ len (f i)
      rw [hi.2.1.len_eq, hi.1.src]
      exact hi.2.2.1)
    rw [sub_zero, one_mul] at le
    rw [Ob.im_id]
    exact eq_of_len cut.le_full le

  have e : ∃ y : F.UPLink, y.src = Y ∧ y.tgt = x.tgt ∧ y.Arr x f x.tgt.id :=
    x.exists_mono (h.mono fun _ t => t.1) (by wt) (h.mono fun _ t => t.2.1) (by wt) full
  let y := select e
  have t : y.Arr x f x.tgt.id := select_spec e
  have b : (y*y).Lim z L := by
    have u := t.mul t
    rw [← Ob.id_mul] at u
    exact a.of_mono u (h.mono fun _ t => t.2.2.2.1) L.intertwines_id (by wt)
  let m := fun i => Classical.epsilon fun M => (z i).Splits M
  have p : ∀ᶠ i in U, (z i).Splits (m i) := by
    filter_upwards [h, y.rk.eventually_const_lt hx] with i hi pos
    exact Classical.epsilon_spec (Splitting.splits pos _ hi.2.2.2.2)
  exact ⟨_, splits (y.lim_label (.of_forall fun _ => rfl) m) b p⟩

lemma pick_ae {α : ι → Type*} [∀ i, Nonempty (α i)] {p : ∀ i, α i → Prop}
    (h : ∀ᶠ i in U, ∃ x, p i x) : ∃ x : ∀ i, α i, ∀ᶠ i in U, p i (x i) :=
  ⟨fun i => Classical.epsilon (p i), h.mono fun _ => Classical.epsilon_spec⟩

lemma use_corrected {ε : ι → ℝ} (he : Tendsto ε U (𝓝 0))
    (b h : F.UPLink) (hb : 0 < b.tgt.rk) (hh : 0 < h.tgt.rk)
    {l : ∀ i, Label (pairHost (b.src i) (h.src i)).End K}
    {L : Label (b.tgt*b.tgt).End K}
    (lim : (b*b*(b*(h*h))).Lim l ((Slot.right _ (colHost b.tgt h.tgt)).lab L))
    (p : ∀ᶠ i in U, Corrected (ε i) (l i)) :
    ∃ M, L.Splits M := by
  unfold Corrected at p
  -- Select labels and summands on a large set of indices.

  obtain ⟨z,p⟩ := pick_ae p
  rw [eventually_and,eventually_and] at p
  obtain ⟨comm,q,g⟩ := p
  obtain ⟨Y,g⟩ := pick_ae g
  obtain ⟨f,g⟩ := pick_ae g
  obtain ⟨w,g⟩ := pick_ae g
  obtain ⟨Z,a⟩ := (b*b).exists_lim_compact (.of_forall fun _ => rfl) z
  have pos : 0 < (b*b*(b*(h*h))).tgt.rk := by
    simp only [Map.UPLink.tgt_mul, Ob.rk_mul]
    positivity
  have t := place (Placed.right _ (b*(h*h))) a
  have d := le_of_tendsto_of_tendsto (dist_lim pos t lim comm) he q
  have e : Z = L := (Slot.right _ _).lab_inj pos <|
    (meanDist_zero (t.commutes lim comm)).mp (le_antisymm d (integral_nonneg fun _ => dist_nonneg))
  rw [e] at a
  exact via_summand he b hb a Y f w g

/-- For limiting link the row pair cocycle, rectangle defect tends to zero. -/
lemma defect_lim [VenueTask]
    (b h : F.UPLink) (hb : 0 < b.tgt.rk) (hh : 0 < h.tgt.rk)
    {l : ∀ i, Label (pairHost (b.src i) (h.src i)).End K}
    {L : Label (b.tgt*b.tgt).End K}
    (lim : (b*b*(b*(h*h))).Lim l ((Slot.right _ (colHost b.tgt h.tgt)).lab L))
    (p : ∀ᶠ i in U, rectComm (l i)) :
    Tendsto (fun i => defect (l i)) U (𝓝 0) := by
  let y := b*(h*h)
  have hx : 0 < (b*b).tgt.rk := by simpa [Ob.rk_mul] using mul_pos hb hb
  have hy : 0 < y.tgt.rk := by simpa [y,Ob.rk_mul] using mul_pos hb (mul_pos hh hh)
  have pos : 0 < (b*b*y*y).tgt.rk := by simpa [Ob.rk_mul] using mul_pos (mul_pos hx hy) hy
  have r := place (Placed.right _ y) lim
  have s := place (Placed.mid (b*b) y y) lim
  simp only [defect]
  exact dist_lim_zero
    (l := fun i => (Slot.right _ (colHost (b.src i) (h.src i))).lab (l i))
    (m := fun i => (Slot.mid _ (colHost (b.src i) (h.src i)) _).lab (l i))
    pos r s p (copy hx hy L)

end Exec

open Exec

public theorem executeTask [UPTheory] [CorrectTask] [VenueTask] : ExecuteTask where
  execute := by
    intro C _ _ _ _ _ _ ι _ U _ D _ _ _ _ _ _ F _ _ _ _ split tail
      K _ _ _ _ _ _ align b h hb hh L hL T hT lim

    have lim' : (b*b*(b*(h*h))).Lim (fun i => link (T i))
        ((Slot.right _ (colHost b.tgt h.tgt)).lab L) := by
      rw [← link_right hb hh hL]
      have a := place (Placed.test₁ b h) lim
      have c := place (Placed.test₂ b h) lim
      exact (a.pair c (.of_forall fun i => (hT i).col)).map
        (continuous_fst.mul continuous_snd.inv)
    have each (ε : ℝ) (hε : 0 < ε) : ∀ᶠ i in U, Corrected ε (link (T i)) := by
      obtain ⟨δ,d,k⟩ := CorrectTask.correct C tail K align ε hε
      have ok := ((b.rk.eventually_const_lt hb).and (h.rk.eventually_const_lt hh)).mono
        (fun i t => k t.1 t.2 (T i) (hT i))
      rw [eventually_and] at ok
      have small := (defect_lim b h hb hh lim' ok.1).eventually_le_const d
      filter_upwards [small,ok.2] with i e g using g e
    obtain ⟨n,hn,p⟩ := FreeUl.diagonal fun m => each (1 / ((m:ℝ)+1)) (by positivity)
    exact use_corrected (tendsto_one_div_add_atTop_nhds_zero_nat.comp hn) b h hb hh lim' p

end OAI.NumberTheory.BSD.RADCOM.Split
