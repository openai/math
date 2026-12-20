module
public import OAI.NumberTheory.EllipticRank.Low.Ticker

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

open Obj Cable
namespace Shoot

variable {r : Reel} {q : Cold r.C} (s : Shoot q) {a b : r.sig.Wire}

open Classical

def Rising (U : Film s.hall a) :=
  ∀ ⦃i j⦄, tick i ≤ tick j → U.frame i ≤ U.frame j

def lag (U : Film s.hall a) : Film s.hall a :=
  ⟨fun j => if tick j = 0 then ⊥ else U.still (prev j), by legal⟩

theorem still_lag (U : Film s.hall a) (j) :
    (s.lag U).still j = if tick j = 0 then ⊥ else U.still (prev j) := rfl

theorem frame_lag (U : Film s.hall a) (j) :
    (s.lag U).frame j = if tick j = 0 then (bay a).den else U.frame (prev j) := by
  rw [Film.frame,still_lag]
  split <;> rfl

variable {U : Film s.hall a}

theorem rise_lag (h : s.Rising U) : s.Rising (s.lag U) := by
  intro i j le
  rw [frame_lag,frame_lag]
  split
  · split; exact le_rfl
    exact U.lo _
  · rename_i hi
    have hj : tick j ≠ 0 := ne_of_gt ((lt_of_le_of_ne (bounds i).1 (Ne.symm hi)).trans_le le)
    rw [ite_eq_right hj]
    apply h; linarith [tick_prev hi,tick_prev hj]

theorem delay (h : s.Rising U) : (s.lag U).Same s.meter U := by
  have e : (s.lag U).montage ⊆[s.meter.zoom ⊤] U.montage := by
    apply LeAt.of_le
    rw [← Sub.zone_le,Film.montage_zone,Film.montage_zone]
    refine Zone.pi_mono ?_
    intro j; rw [frame_lag]
    split
    · exact U.lo _
    · rename_i w; apply h; linarith [tick_prev w]
  refine ⟨e,(Film.detect e _).mpr ?_⟩
  rw [vanish_top,sub_eq_zero]
  obtain ⟨k,w⟩ := s.lag_sum (f := fun j => (U.still j).dim)
    (g := fun j => ((s.lag U).still j).dim) (by legal) (by legal)
    (fun j => by rw [still_lag]; split; exact Sub.dim_bot; rfl)
  have sl := s.thin_slice ((s.bay_size a).of_le (U.still k).dim_nonneg (Sub.dim_mono le_top))
  rw [← add_zero ((s.lag U).len s.meter)]
  apply U.span_dim.eq ((s.lag U).span_dim.add sl)
  rw [Film.montage,Film.montage,Sub.dim_pi U.still,Sub.dim_pi (s.lag U).still]
  exact w.symm

def spool : Spool s.hall where
  compiler := q.toCompiler
  budget := s.budget
  cap := s.start + 16 + 64 * (s.n : ℝˢ)
  pos := s.pos_budget
  capped j := by unfold budget; linarith [(bounds j).2]
  cap_nonneg := by
    have : 0 ≤ (s.n : ℝˢ) := by generalize s.n = n; standardize; positivity
    linarith [s.nonneg]
  wall := s.wall
  Script := s.Rising
  bot := by intro _ i j _; exact le_rfl
  top := by intro _ i j _; exact le_rfl
  image f h _ _ le := by
    rw [Film.frame_image,Film.frame_image]
    exact sup_le_sup (Zone.image_mono _ (h le)) le_rfl
  ker f h _ _ le := by
    rw [Film.frame_ker,Film.frame_ker]
    intro z x; simp only [Zone.mem_whereIn]
    exact fun k => ⟨h le k.1,k.2⟩
  prod h k _ _ le := by
    rw [Film.frame_prod,Film.frame_prod]
    intro z x w; have hx := Zone.mem_prod.mp w
    exact Zone.mem_prod.mpr ⟨h le hx.1,k le hx.2⟩
  pi hA hU h _ _ le := by
    rw [Film.frame_pi hA hU,Film.frame_pi hA hU]
    exact Zone.pi_mono fun i => h i le
  lag := s.lag
  lag_script := s.rise_lag
  lag_rush b run _ g hg j hj := by
    obtain ⟨j,rfl⟩ := hj
    refine q.piece (fun k => tick (j k) = 0) (by is_internal) ?_ ?_
      (b g hg _ (isInternal_arr j)) (run g hg (fun k => prev (j k)) (by is_internal))
    · intro k h; rw [frame_lag,ite_eq_left h]; exact ⟨rfl,le_rfl⟩

    · intro k h; rw [frame_lag,ite_eq_right h]; refine ⟨rfl,?_⟩
      unfold budget; linarith [tick_prev h]

end Shoot
