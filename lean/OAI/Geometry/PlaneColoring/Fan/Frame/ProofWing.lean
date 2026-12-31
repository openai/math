module

public import OAI.Geometry.PlaneColoring.Fan.RailBonds
public import OAI.Geometry.PlaneColoring.Fan.Schema

/-! # Grouping by strict sign -/

open OAI.Tactic

@[expose] public section
noncomputable section
namespace OAI.Geometry.PlaneColoring.Fan
open Set Filter _root_.Topology
open scoped InnerProductSpace

open FiniteModel Schema

variable {H : Cover} {l : Lot} {d e : D}

namespace Frame

variable (f : Frame H l)

/-- The side filter relative to the neighbor in direction d. -/
def wing (x : ℂ) (d : D) (u : Bool) := side x (x + ray (f.angle d)) u

lemma center_flip (hd : d.ok l) (x t) :
    Cut.center x (f.angle (d.flip t)) t = x + ray (f.angle d) := by
  rw [Cut.center,f.ray_flip hd]
  split <;> simp

variable {x : ℂ} {t u : Bool} {θ : ℝ} {k : Bin}

lemma wing_le (x d u) : f.wing x d u ≤ 𝓝[≠] x := side_le (dist_add_ray ..) _

lemma wing_seen {a} (d) :
    a ∈ H.M x ↔ Seen H (f.wing x d false) a ∨ Seen H (f.wing x d true) a :=
  ⟨fun h => side_seen h _,fun h =>
    h.elim (fun hs => hs.mem (f.wing_le ..)) (fun hs => hs.mem (f.wing_le ..))⟩

lemma half_wing (hd : d.ok l) (x t u) :
    Cut.half x (f.angle (d.flip t)) t u ≤ f.wing x d u := by
  rw [Cut.half,Cut.side,f.center_flip hd]
  exact inf_le_inf_right _ (beam_le_nhds _ _)

lemma beam_wing (hd : d.ok l)
    (neg : ⟪ray θ, ray (f.angle (back d u))⟫_ℝ < 0) (x) :
    beam x θ ≤ f.wing x d u := by
  apply project_side (dist_add_ray ..)
  rw [add_sub_cancel_left]
  rw [f.ray_back hd] at neg
  cases u
  · rw [ite_eq_right (by decide),inner_neg_right,neg_neg_iff_pos] at neg; exact neg
  · exact neg

lemma wedge_wing (hd : d.ok l) (hk : k.ok l) (hin : (back d u).even.inner k) (x) :
    wedge x (f.bin k) ≤ f.wing x d u :=
  iSup_le fun θ => f.beam_wing hd (f.inner_neg_of_bin (hd.back u) hk hin θ.prop) x

lemma even_wing (hd : d.ok l) (he : e.ok l)
    (hin : (back d u).even.inner e.even) (x) :
    beam x (f.angle e + 3/2) ≤ f.wing x d u := by
  simpa only [bin_even,wedge_singleton] using f.wedge_wing hd he.even hin x

lemma thin_wing (hd : d.ok l) (he : e.ok l)
    (g : (back d u).even.inner e.even ∨ (u = true ∧ (e = d ∨ e = d.opp))) (x) :
    Cut.thin x (f.angle e) ≤ f.wing x d u := by
  rcases g with hin|⟨rfl,rfl|rfl⟩
  · exact (Cut.thin_le ..).trans (f.even_wing hd he hin x)
  · exact (Cut.thin_le_half ..).trans (f.half_wing hd x false true)
  · exact (Cut.thin_le_half ..).trans (f.half_wing hd x true true)

private lemma bins (hd : d.ok l) (u : Bool) (k : Bin) :
    (back d u).even.inner k ∨ (back d (!u)).even.inner k ∨
      k = d.even ∨ k = d.opp.even := by
  have h := hd.even.cases k
  rw [D.even_opp] at h
  cases u <;> simp only [back,D.flip,Bool.not_false,Bool.not_true,Bool.false_eq_true,
    ↓reduceIte] <;> tauto

private lemma incompatible (hd : d.ok l) (hk : k.ok l)
    (hin : (back d (!u)).even.inner k) (hθ : θ ∈ f.bin k) :
    ∀ᶠ z in beam x θ, ¬ Sign u z (x + ray (f.angle d)) := by
  have le := (beam_le_wedge x hθ).trans (f.wedge_wing hd hk hin _)
  have he : ∀ᶠ z in beam x θ, Sign (!u) z (x + ray (f.angle d)) :=
    le (sign_side ..)
  exact he.mono fun _ s s' => s'.not_opposite s

lemma freq_wing (hd : d.ok l) (x u) (P : ℂ → Prop) :
    (∃ᶠ z in f.wing x d u, P z) ↔
      f.InInner (back d u).even (fun t => ∃ᶠ z in beam x t, P z) ∨
      (∃ᶠ z in Cut.half x (f.angle d) false u, P z) ∨
      (∃ᶠ z in Cut.half x (f.angle d.opp) true u, P z) := by
  constructor
  · intro h
    have hs := (h.and_eventually (sign_side ..)).filter_mono (f.wing_le ..)
    obtain ⟨θ,hθ⟩ := Cover.freq_beam_of_nhdsNE hs
    obtain ⟨k,hk,t,ht,e⟩ := f.exists_bin hd.hpos θ
    rw [← beam_congr_ray e] at hθ
    have hh (v : Bool) (hv : k = (d.flip v).even) :
        ∃ᶠ z in Cut.half x (f.angle (d.flip v)) v u, P z := by
      rw [hv,bin_even,mem_singleton_iff] at ht
      rw [Cut.half,Cut.side,f.center_flip hd,← ht,frequently_inf_principal]
      exact hθ.mono fun _ hz => ⟨hz.2,hz.1⟩
    rcases bins hd u k with hi | hi | eq | eq
    · exact .inl ⟨k,hk,hi,t,ht,hθ.mono fun _ hz => hz.1⟩
    · obtain ⟨_,⟨-,s⟩,n⟩ := (hθ.and_eventually (f.incompatible hd hk hi ht)).exists
      exact False.elim (n s)
    · exact .inr (.inl (hh false eq))
    · exact .inr (.inr (hh true eq))
  · rintro (⟨k,hk,hi,t,ht,h⟩|h|h)
    · exact h.filter_mono ((beam_le_wedge x ht).trans (f.wedge_wing hd hk hi _))
    · exact h.filter_mono (f.half_wing hd x false _)
    · exact h.filter_mono (f.half_wing hd x true _)

lemma solid_runs (hd : d.ok l) {a} (hs : H.Solid x a) :
    Runs H x (f.wing x d false) a ∨ Runs H x (f.wing x d true) a := by
  rcases f.solid_cover hd hs with hi|hi
  · exact .inr ((f.freq_wing hd _ _ _).mpr (.inl hi))
  · exact .inl ((f.freq_wing hd _ _ _).mpr (.inl hi))

lemma arrival (he : e.ok l) (x t) :
    Arrives (x + ray (f.angle e)) (f.angle e.opp) t x (f.angle (e.flip t)) :=
  ⟨by rw [f.ray_angle_opp he]; abel,(f.center_flip he x t).symm⟩

private lemma outer_eq (d e t) :
    outer d e t = true ↔ e = d.opp ∨ d.even.inner (e.flip t).even := by
  simp only [outer,Bool.or_eq_true,beq_iff_eq,Bin.inner]
  split <;> rw [decide_eq_true_eq]

private lemma outer_inner (hd : d.ok l) (he : e.ok l) (ne : e ≠ d) (no : e ≠ d.opp)
    (t) :
    (back d (outer d e t)).even.inner (e.flip t).even := by
  have dif (a : D) (n : e ≠ a) (n' : e ≠ a.opp) :
      (e.flip t).even ≠ a.even := by
    intro h
    have eq : e.flip t = a := by simpa using congrArg Bin.dir h
    cases t
    · exact n eq
    · exact n' (by rw [← eq]; exact he.opp_opp.symm)
  cases ho : outer d e t
  · rcases bins hd false (e.flip t).even with h|h|h|h
    · exact h
    · have h' := (outer_eq d e t).mpr (.inr h)
      simp [ho] at h'
    · exact (dif _ ne no h).elim
    · exact (dif _ no (by rwa [hd.opp_opp]) h).elim
  · exact ((outer_eq d e t).mp ho).resolve_left no

lemma approach_wing (hd : d.ok l) (he : e.ok l) (ne : e ≠ d) (x t) :
    approach (x + ray (f.angle e)) (f.angle e.opp) t ≤ f.wing x d (outer d e t) := by
  by_cases eq : e = d.opp
  · rw [(outer_eq ..).mpr (.inl eq)]
    have hf : d.flip (!t) = e.flip t := by
      rw [eq]; cases t
      · rfl
      · exact hd.opp_opp.symm
    have le := f.half_wing hd x (!t) true
    rw [hf] at le
    exact le_trans (f.arrival he x t).tends_resplit le
  · exact le_trans (f.arrival he x t).tends
      (f.even_wing hd (he.flip _) (outer_inner hd he ne eq t) x)

private lemma axial_project (hd : d.ok l) (x t u) :
    ∀ᶠ y in approach x (f.angle d) t,
      Project (t ^^ u) (f.angle (d.flip u) + 3/2) (y-x) := by
  apply eventually_map.mpr
  simp only [walk,add_sub_cancel_left]
  cases u
  · cases t
    · exact shift_perp_neg _
    · exact shift_perp_pos _
  · have e : ray (f.angle (d.flip true)+3/2) = -ray (f.angle d+3/2) := by
      rw [ray_add_three_halves,ray_add_three_halves,f.ray_flip hd]
      simp
    cases t
    · filter_upwards [shift_perp_neg (f.angle d)] with ε h
      rw [Project,e,inner_neg_left]
      exact neg_pos.mpr h
    · filter_upwards [shift_perp_pos (f.angle d)] with ε h
      rw [Project,e,inner_neg_left]
      exact neg_neg_of_pos h

lemma axial (hd : d.ok l) (x t u) :
    Twist (Cut.half x (f.angle (d.flip u)) u (t ^^ u)) (approach x (f.angle d) t) := by
  refine ⟨t ^^ u, ?_, ?_⟩
  · apply Filter.Eventually.filter_mono (f.half_wing hd x u _)
    exact (sign_side ..).mono fun _ hs => tendsto_walk x _ _ hs.eventually_right
  · have ed : ∀ᶠ y in approach x (f.angle d) t, dist x y = 1 :=
      eventually_map.mpr (.of_forall fun _ => (dist_comm ..).trans (dist_walk ..))
    filter_upwards [f.axial_project hd x t u,ed] with y hp e
    have le : beam x (f.angle (d.flip u)+3/2) ≤ side x y (!(t ^^ u)) :=
      project_side e (by simpa)
    apply Filter.Eventually.filter_mono ((Cut.half_le ..).trans le)
    exact (sign_side ..).mono fun _ h => h.symm

end Frame
end OAI.Geometry.PlaneColoring.Fan
