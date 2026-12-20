module
public import OAI.NumberTheory.HeckeWeil.G.DupWeb
public import OAI.NumberTheory.HeckeWeil.AR.Ultra

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

/-! # Geometry on the spectator web -/

namespace Dup
open OAI.NumberTheory.HeckeWeil.AR Web Filter
open scoped Topology

variable {F : Frame} {A T : F} {W : Web F}

open OAI.NumberTheory.Transcendence.Schanuel.CAT UL

-- Embed into an ultralimit over sufficiently big tapes.
instance [Curved W] : Curved (web W) where
  ambient A := by
    let U := Ultrafilter.of (atTop ×ˢ atTop : Filter (F × ℕ))
    have : Free U := ⟨⟨Prod.snd, tendsto_snd.mono_left (Ultrafilter.of_le _)⟩⟩
    have g : Tendsto (Prod.fst : F × ℕ → F) U atTop := tendsto_fst.mono_left (Ultrafilter.of_le _)
    choose X c f h using fun i : F × ℕ => Curved.ambient (W := W) (A ▣ i.1)
    let o := fun i => f i 0
    let l (a : web W A) := fun i => f i (view a i.1)
    refine ⟨UL U o, inferInstance, fun a => point U o (l a), Isometry.of_dist_eq ?_⟩
    have lim (a : web W A) : Lim (l a) (point U o (l a)) := by
      apply Near.lim_point
      refine ⟨size a, ?_⟩
      filter_upwards [g.eventually (ev a)] with i hi
      unfold l o
      rw [(h i).dist_eq, hi.size]; exact le_rfl
    intro a b
    refine tendsto_nhds_unique_of_eventuallyEq ((lim a).dist (lim b)) tendsto_const_nhds ?_
    filter_upwards [g.eventually (ev a), g.eventually (ev b)] with i ha hb
    exact ((h i).dist_eq ..).trans (ha.dist hb).symm

lemma Rep.tendsto_iff {x : W (A ▣ T)} {a : web W A} (hx : Rep x a)
    {ι : Type*} {l : Filter ι} {y : ι → W (A ▣ T)} {b : ι → web W A}
    (hy : ∀ i, Rep (y i) (b i)) :
    Tendsto b l (𝓝 a) ↔ Tendsto y l (𝓝 x) := by
  conv => rhs; rw [tendsto_iff_dist_tendsto_zero]
  rw [tendsto_iff_dist_tendsto_zero]
  simp_rw [fun i => (hy i).dist hx]

variable [CompleteCat W]

variable {x y : W (A ▣ T)} {a b : web W A}

private lemma segment (hx : Rep x a) (hy : Rep y b) (t) :
    Rep (chord x y t) (read fun T => chord (view a T) (view b T) t) :=
  rep_read fun U p => by
    rw [← hx.run p, ← hy.run p]
    exact (p.after A).isometry.map_chord ..

variable [Rich F]

instance : CompleteCat (web W) where
  comparison A := ⟨by
    intro a b t
    refine ⟨read (fun T => chord (view a T) (view b T) t), fun c => ?_⟩
    obtain ⟨_, x, y, z, h, k, l⟩ := three a b c
    rw [l.dist (segment h k t), l.dist h, l.dist k, h.dist k]
    exact cn ..⟩
  complete A := Metric.complete_of_cauchySeq_tendsto (by
    intro a ha
    obtain ⟨T, h⟩ := (ev_seq a).exists
    have k : CauchySeq fun n => view (a n) T := by
      rw [Metric.cauchySeq_iff] at *
      simpa only [fun n m => (h n).dist (h m)] using ha
    obtain ⟨x, g⟩ := cauchySeq_tendsto_of_complete k
    have hx : Mobile x := isClosed_mobile.mem_of_tendsto g (.of_forall fun n => (h n).mobile)
    exact ⟨_, ((rep_put x hx).tendsto_iff h).mpr g⟩)

lemma Rep.chord (hx : Rep x a) (hy : Rep y b) (t) :
    Rep (chord x y t) (chord (X := web W A) a b t) := by
  have h := segment hx hy t
  suffices read (fun T => AR.chord (Dup.view a T) (Dup.view b T) t) =
      AR.chord (X := web W A) a b t from
    this ▸ h
  apply eq_chord (X := web W A)
  · rw [h.dist hx, hx.dist hy, dist_chord_left]
  · rw [h.dist hy, hx.dist hy, dist_chord_right]

end OAI.NumberTheory.HeckeWeil.G.Dup
