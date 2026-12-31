module

public import OAI.Geometry.PlaneColoring.Cover.CarrierBuild.Middle
public import OAI.Geometry.PlaneColoring.Cover.CarrierBuild.Topology
public import OAI.Geometry.PlaneColoring.Cover.CarrierBuild.DiskResolution
public import OAI.Geometry.PlaneColoring.RadialBlowup

/-!
# The final palette

Put together the middle stage with the resolution of every corner.
-/

@[expose] public section
noncomputable section
open Set Filter _root_.Topology
namespace OAI.Geometry.PlaneColoring.Cover.CarrierBuild

variable {H : Cover} {P : Post}

/-- Ingredients of the final carrier. Projection is the composite of
the earlier projection with the radial blow-down. -/
structure Final (G : H.Surgery P) (δ : ℝ) where
  middle : Middle G δ
  radial : Radial (corners H) δ
  disk {v} : v ∈ corners H → Resolution H v (radial.r v)
  focus (W : Wheel H) {v} (hv : v ∈ corners H) : v ∈ W.K → (disk hv).south = W.center

namespace Final

variable {G : H.Surgery P} {δ : ℝ}
  (F : Final G δ) {x v : ℂ} {s : P.Token}

def proj : ℂ → ℂ := F.middle.proj ∘ F.radial.proj

lemma close (x) : dist x (F.proj x) < δ+δ :=
  (dist_triangle _ (F.radial.proj x) _).trans_lt
    (add_lt_add (F.radial.close x) (F.middle.close _))

lemma proper : IsProperMap F.proj :=
  proper_of_close (F.middle.continuous.comp F.radial.continuous) F.close

/-- Palette contributed by one disk (empty outside). -/
def patch (hv : v ∈ corners H) (x : ℂ) : Set P.Token :=
  G.corner v '' ((F.disk hv).pal x : Set Color)

lemma closed_patch (hv : v ∈ corners H) :
    IsClosed {p : ℂ × P.Token | p.2 ∈ F.patch hv p.1} := by
  change IsClosed {p : ℂ × P.Token | ∃ a ∈ (F.disk hv).pal p.1, G.corner v a = p.2}
  exact closed_union_finite fun a =>
    (((F.disk hv).closed a).preimage continuous_fst).inter
      (isClosed_eq continuous_const continuous_snd)

lemma hit (hv : v ∈ corners H) : ((F.disk hv).pal x).Nonempty ↔ F.radial.proj x = v :=
  (F.disk hv).occupied.trans (F.radial.disk_iff hv)

lemma patch_nonempty (hv : v ∈ corners H) :
    (F.patch hv x).Nonempty ↔ F.radial.proj x = v :=
  image_nonempty.trans (F.hit hv)

open Classical in
def pal (x : ℂ) : Set P.Token :=
  if h : F.radial.proj x ∈ corners H then F.patch h x
    else F.middle.pal (F.radial.proj x)

lemma off (hx : F.radial.proj x ∉ corners H) :
    F.pal x = F.middle.pal (F.radial.proj x) :=
  dite_eq_right hx

lemma on_disk (hv : v ∈ corners H) (e : F.radial.proj x = v) :
    F.pal x = F.patch hv x := by subst v; exact dite_eq_left hv

lemma proj_disk (hv : v ∈ corners H) (e : F.radial.proj x = v) :
    F.proj x = v := by subst v; exact F.middle.corner_fixed hv

lemma nonempty (x) : (F.pal x).Nonempty := by
  by_cases hx : F.radial.proj x ∈ corners H
  · rw [F.on_disk hx rfl]
    exact (F.patch_nonempty hx).mpr rfl
  · rw [F.off hx]
    exact F.middle.nonempty _

lemma position (hs : s ∈ F.pal x) : P.Pos s (F.proj x) := by
  by_cases hx : F.radial.proj x ∈ corners H
  · rw [F.on_disk hx rfl] at hs
    rw [F.proj_disk hx rfl]
    obtain ⟨_,ha,rfl⟩ := hs
    exact G.corner_pos hx.2 hx.1 _ (((F.disk hx).legal x).subset ha)
  · rw [F.off hx] at hs
    exact F.middle.position hs

lemma eventually_off (hx : F.radial.proj x ∉ corners H) :
    ∀ᶠ y in 𝓝 x, F.radial.proj y ∉ corners H :=
  ((Radial.closed_sparse F.radial.sparse).isOpen_compl.preimage
    F.radial.continuous).eventually_mem hx

lemma eventually_local (hv : v ∈ corners H) (e : F.radial.proj x = v) :
    ∀ᶠ y in 𝓝 x, F.radial.proj y ∈ corners H → F.radial.proj y = v := by
  have h : ∀ᶠ y in 𝓝 x, F.radial.proj y ∈ F.radial.zone v :=
    (F.radial.continuous.tendsto x).eventually
      (Metric.isOpen_ball.eventually_mem (by rw [e]; exact F.radial.zone_center hv))
  exact h.mono fun y hy hy' =>
    F.radial.zone_unique hy' hv (F.radial.zone_center hy') hy

lemma closed : IsClosed {p : ℂ × P.Token | p.2 ∈ F.pal p.1} := by
  apply IsSeqClosed.isClosed
  rintro u ⟨x,s⟩ hu ht
  change s ∈ F.pal x
  have hx : Tendsto (fun n => (u n).1) atTop (𝓝 x) := ht.fst_nhds
  by_cases hv : F.radial.proj x ∈ corners H
  · generalize e : F.radial.proj x = v at hv
    rw [F.on_disk hv e]
    by_cases h : ∃ᶠ n in atTop, F.radial.proj (u n).1 = v
    · exact (F.closed_patch hv).mem_of_frequently_of_tendsto
        (h.mono fun n hn => (F.on_disk hv hn).subset (hu n)) ht
    rw [not_frequently] at h
    obtain ⟨t,eq,ht'⟩ := F.radial.rim hv ((F.radial.disk_iff hv).mpr e) hx h
    have hm : ∀ᶠ n in atTop, (u n).2 ∈ F.middle.pal (F.radial.proj (u n).1) := by
      filter_upwards [h,hx.eventually (F.eventually_local hv e)] with n hn hn'
      rw [← F.off (mt hn' hn)]
      exact hu n
    obtain ⟨a,ha,hh,hs⟩ := F.middle.rim_limit hv ht' ht.snd_nhds hm.frequently
    rw [eq]
    exact ⟨a,(F.disk hv).rim ha hh,hs.symm⟩
  · rw [F.off hv]
    refine F.middle.closed.mem_of_tendsto
      (((F.radial.continuous.tendsto x).comp hx).prodMk_nhds ht.snd_nhds) ?_
    filter_upwards [hx.eventually (F.eventually_off hv)] with n hn
    exact (F.off hn).subset (hu n)

end Final
end OAI.Geometry.PlaneColoring.Cover.CarrierBuild
