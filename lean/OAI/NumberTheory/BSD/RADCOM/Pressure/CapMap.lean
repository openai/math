module
public import OAI.NumberTheory.BSD.RADCOM.Pressure.Cap
public import OAI.NumberTheory.BSD.RADCOM.Pressure.Hard
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.IntervalIntegral

/-!
# Capacity: semicontinuity and functoriality
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet OAI.NumberTheory.HeckeWeil.AR Set Filter
open scoped Topology

namespace Deg.Good
variable {L : Type*} [ValLat L] [OrderBot L] [LenZero L]
  [MetricSpace L] [DistRank L] [IicComplete L]
  {D : Deg L ℝ} (h : D.Good)
include h

lemma usc_cap : UpperSemicontinuous fun p : L × ℝ => D.cap p.1 p.2 := by
  simp_rw [cap_eq_P]
  exact h.closedLaw.usc_P_le (fun _ => ⟨_,h.bot,bot_le⟩)
    (fun _ => Pens.empty_nonneg) continuous_const continuous_fst continuous_snd

lemma tendsto_cap {ι : Type*} {l : Filter ι}
    {f : ι → L} {g : ι → ℝ} {x : L} {t : ℝ}
    (tx : Tendsto f l (𝓝 x)) (le : ∀ᶠ i in l, x ≤ f i) (tt : Tendsto g l (𝓝 t)) :
    Tendsto (fun i => D.cap (f i) (g i)) l (𝓝 (D.cap x t)) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    filter_upwards [((h.continuous_cap x).continuousAt.tendsto.comp tt).eventually
      (lt_mem_nhds hb), le] with i hb le
    exact hb.trans_le (h.cap_mono le _)
  · intro b hb
    exact (tx.prodMk_nhds tt).eventually (h.usc_cap (x,t) b hb)

end Deg.Good

namespace Coh
variable {W : Coh} {A B : W.C.Ob} {f : W.G.Arr} {x y z : W.G.Cut}

section
variable [W.Metric]

lemma Bundle.usc_cap (hA : W.Bundle A) :
    UpperSemicontinuous fun p : W.G.Cut × ℝ => W.cap A p.1 p.2 :=
  hA.good.usc_cap

lemma Bundle.tendsto_cap (hA : W.Bundle A) {ι : Type*} {l : Filter ι}
    {p : ι → W.G.Cut} {g : ι → ℝ} {t : ℝ}
    (tx : Tendsto p l (𝓝 x)) (le : ∀ᶠ i in l, x ≤ p i) (tt : Tendsto g l (𝓝 t)) :
    Tendsto (fun i => W.cap A (p i) (g i)) l (𝓝 (W.cap A x t)) :=
  hA.good.tendsto_cap tx le tt

namespace Integral
variable (h : W.Integral A B f)
include h

lemma cap_supermod (x y : W.G.Cut) (t : ℝ) :
    W.cap A x t + W.cap B y t ≤
      W.cap A (x ⊓ f.comap y) t + W.cap B (y ⊔ f.map x) t := by
  obtain ⟨a,ha,la,ea⟩ := h.left.exists_cap x t
  obtain ⟨b,hb,lb,eb⟩ := h.right.exists_cap y t
  rw [← ea, ← eb]
  apply le_trans _ (add_le_add
    ((ha.inf (h.reg_comap hb)).le_cap (inf_le_inf la (f.comap_mono lb)) t)
    ((hb.sup (h.reg_map ha)).le_cap (sup_le_sup lb (f.map_mono la)) t))
  have eg := f.gap_map (U := a) (by rw [h.on.src]; exact ha.le) b
  rw [gap_eq_sup, sup_comm, gap] at eg
  obtain ⟨j,hj,rfl⟩ := h.lift
  linear_combination W.map_supermod hj ha hb - t * eg

lemma cap_loss (l : f.map x ≤ z) (ly : y ≤ z) (t : ℝ) :
    W.cap A x t - W.cap A (x ⊓ f.comap y) t ≤ W.cap B z t - W.cap B y t := by
  linarith [h.cap_supermod x y t, h.right.cap_mono (sup_le ly l) t]

lemma cap_le (x : W.G.Cut) (t : ℝ) :
    W.cap A x t ≤ W.cap A (x ⊓ f.ker) t + W.cap B (f.map x) t := by
  simpa [h.right.cap_bot] using h.cap_supermod x ⊥ t

lemma cap_le_map (m : f.Mono) (x : W.G.Cut) (t : ℝ) :
    W.cap A x t ≤ W.cap B (f.map x) t := by
  simpa [m.ker,h.left.cap_bot] using h.cap_le x t

end Integral

lemma Below.cap (h : W.Below A B) (x : W.G.Cut) (t : ℝ) :
    W.cap A x t ≤ W.cap B x t := by
  obtain ⟨_,hr,l,e⟩ := h.left.exists_cap x t
  rw [← e]
  exact (add_le_add (h.deg_le hr) le_rfl).trans ((h.reg_iff.mp hr).le_cap l t)

end

/-- Saturated mono, using only consequences relevant to pressure. -/
structure CapMono (W : Coh) (A B : W.C.Ob) (f : W.G.Arr) : Prop
    extends W.Integral A B f where
  mono : f.Mono
  deg {x : W.G.Cut} : W.Reg A x → W.deg B (f.map x) = W.deg A x

lemma Isom.capMono (h : W.Isom A B f) : W.CapMono A B f where
  toIntegral := h.toIntegral
  mono := h.iso.mono
  deg := h.deg_map

lemma Bundle.capMono {j : W.C.Arr} (hB : W.Bundle B)
    (hj : j :ₒ A ⟶ B) (m : j.Mono) (sat : W.Saturated B j.im) :
    W.CapMono A B (W.η.arr j) where
  toIntegral := W.integral_eta (hB.of_mono hj m) hB hj
  mono := W.η.mono_arrT m
  deg hx := hx.deg_map_of_mono hj m sat

variable {ι : Type*} [Fintype ι]

namespace CapMono
variable (h : W.CapMono A B f)
include h

lemma pObj_comap (hx : W.Reg A x) (q : Pens ι W.G.Cut) (t : ℝ) :
    (W.D B).pObj q t (f.map x) = (W.D A).pObj (q.map f.comap) t x := by
  have l : x ≤ f.src.full := by rw [h.on.src]; exact hx.le
  simp only [Deg.pObj,D_deg,h.deg hx,h.mono.len_map l,Pens.loss_eq,f.gap_map l]
  rfl

lemma P_le_comap (x : W.G.Cut) (q : Pens ι W.G.Cut) (t : ℝ) :
    ((W.D B).restrict (· ≤ f.map x)).P q t =
      ((W.D A).restrict (· ≤ x)).P (q.map f.comap) t := by
  rw [Deg.P_eq_sSup,Deg.P_eq_sSup]
  apply congrArg sSup
  ext
  simp only [mem_image,mem_ofPred_eq,Deg.reg_restrict,D_Reg,Deg.pObj_restrict]
  constructor
  · rintro ⟨y, ⟨hy,l⟩, rfl⟩
    have hr := h.reg_comap hy
    have lx := f.comap_mono l
    rw [f.comap_map,h.mono.ker,bot_sup_eq] at lx
    refine ⟨_,⟨hr,lx.trans inf_le_left⟩,?_⟩
    rw [← h.pObj_comap hr,f.map_comap,
      inf_eq_right.mpr (l.trans (f.map_le_im x))]
  · rintro ⟨y, ⟨hy,l⟩, rfl⟩
    exact ⟨_,⟨h.reg_map hy,f.map_mono l⟩,h.pObj_comap hy q t⟩

lemma P_le (x : W.G.Cut) (p : Pens ι W.G.Cut) (t : ℝ) :
    ((W.D B).restrict (· ≤ f.map x)).P (p.map f.map) t =
      ((W.D A).restrict (· ≤ x)).P p t := by
  rw [h.P_le_comap,p.map_map]
  simp only [f.comap_map,h.mono.ker,bot_sup_eq,h.on.src]
  exact ((W.D A).restrict (· ≤ x)).P_map_inf _
    (fun _ hx => (show W.Reg _ _ from hx.1).le) _

lemma cap (x : W.G.Cut) (t : ℝ) :
    W.cap B (f.map x) t = W.cap A x t := by
  simpa [Coh.cap,Deg.cap] using h.P_le x .empty t

end CapMono

lemma Bundle.cap_map {j : W.C.Arr} (hB : W.Bundle B)
    (hj : j :ₒ A ⟶ B) (m : j.Mono) (sat : W.Saturated B j.im)
    (x : W.G.Cut) (t : ℝ) :
    W.cap B ((W.η.arr j).map x) t = W.cap A x t :=
  (hB.capMono hj m sat).cap x t

lemma restrict_le_full (W : Coh) (A : W.C.Ob) :
    (W.D A).restrict (· ≤ (W.η.ob A).full) = W.D A :=
  Deg.ext (fun _ => and_iff_left_of_imp (fun hx => (show W.Reg _ _ from hx).le))
    (fun _ => rfl)

namespace Isom
variable (h : W.Isom A B f)
include h

lemma cap (x : W.G.Cut) (t : ℝ) :
    W.cap B (f.map x) t = W.cap A x t := h.capMono.cap x t

lemma P (p : Pens ι W.G.Cut) (t : ℝ) :
    (W.D B).P (p.map f.map) t = (W.D A).P p t := by
  have e := h.capMono.P_le (W.η.ob A).full p t
  rwa [Arr.map_full h.on.src,h.iso.epi.im,h.on.tgt,
    restrict_le_full,restrict_le_full] at e

lemma P_comap (q : Pens ι W.G.Cut) (t : ℝ) :
    (W.D A).P (q.map f.comap) t = (W.D B).P q t := by
  have e := (h.capMono.P_le_comap (W.η.ob A).full q t).symm
  rwa [Arr.map_full h.on.src,h.iso.epi.im,h.on.tgt,
    restrict_le_full,restrict_le_full] at e

lemma cap_comap (y : W.G.Cut) (t : ℝ) :
    W.cap A (f.comap y) t = W.cap B y t := by
  rw [← h.cap,f.map_comap,h.iso.epi.im,h.on.tgt,inf_comm,cap_inf_full]

lemma pinCost (hx : x ≤ (W.η.ob A).full) (t s : ℝ) :
    (W.D B).pinCost (f.map x) t s = (W.D A).pinCost x t s := by
  have l : x ≤ f.src.full := by rwa [h.on.src]
  rw [Deg.pinCost, Deg.pinCost, h.iso.mono.len_map l, ← h.P (.single _ x)]
  rfl

end Isom
end Coh
end OAI.NumberTheory.BSD.RADCOM
