module

public import OAI.Geometry.PlaneColoring.Cover.JointAlignment

/-!
# No vertically separated continua paired by exceptional joints

By reflection there is a strict far comparison for each point; straddling gives a
weak far comparison for even nearby occurrences against the entire opposite continuum.
Vertically aligning a nearby occurrence with a continuum point completes the proof.
-/

@[expose] public section

noncomputable section

open Filter Function Set _root_.Topology TopologicalSpace

namespace OAI.Geometry.PlaneColoring.Cover

namespace Joint

variable {H : Cover} {x y z : ℂ} {p q : Palette} {a b c : Color}
variable {X Y : Set ℂ} {n : ℂ} {r : ℝ}

def ht (n z : ℂ) := (z / n).re
def span (n z : ℂ) := (z / n).im

theorem continuous_ht (n : ℂ) : Continuous (ht n) :=
  Complex.continuous_re.comp (continuous_id.div_const n)

theorem ht_sub (n x y : ℂ) : ht n (x - y) = ht n x - ht n y := by
  unfold ht; rw [sub_div]; rfl

private theorem dist_le (hn : ‖n‖ = 1) (hx : ht n x ≤ ht n z) (hy : ht n y ≤ ht n z)
    (h : span n x = span n y) :
    dist x z ≤ dist y z ↔ ht n y ≤ ht n x := by
  have d (w : ℂ) : dist w z ^ 2 =
      (ht n z - ht n w)^2 + (span n z - span n w)^2 := by
    rw [dist_comm, dist_eq_norm, ← div_one ‖z-w‖, ← hn, ← norm_div, sub_div, Complex.sq_norm,
      Complex.normSq_apply, pow_two, pow_two]
    rfl
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg, d, d, h, add_le_add_iff_right,
    sq_le_sq₀ (sub_nonneg.mpr hx) (sub_nonneg.mpr hy), sub_le_sub_iff_left]

/-- Every point of the nontrivial connected set `X` has multiplicity at most three
and has an exceptional partner in `Y`. -/
structure HasExceptionalPartners (H : Cover) (p : Palette) (X Y : Set ℂ) : Prop where
  conn : IsPreconnected X
  nt : X.Nontrivial
  low : ∀ ⦃x⦄, x ∈ X → (H.M x).card ≤ 3
  mate : ∀ ⦃x⦄, x ∈ X → ∃ y ∈ Y, H.Exceptional p x y

namespace HasExceptionalPartners
variable (A : HasExceptionalPartners H p X Y) (B : HasExceptionalPartners H p Y X)
include A

private theorem live (hx : x ∈ X) : H.Live x p := by
  obtain ⟨_,_,j⟩ := A.mate hx
  exact j.left

variable [H.Good] [H.HasParity] [H.Knots]
include B

private theorem local_far (hx : x ∈ X) :
    ∀ᶠ u in 𝓝 x, ∀ a ∈ p, u ∈ H a → ∀ v ∈ Y, 1 ≤ dist u v := by
  obtain ⟨y,hy,j⟩ := A.mate hx
  obtain ⟨z,⟨ne,hz⟩,h⟩ := ((accPt_iff_frequently.mp
    (B.conn.preperfect_of_nontrivial B.nt y hy)).and_eventually
      (j.far (A.low hx) (B.low hy))).exists
  filter_upwards [(continuous_id.dist continuous_const).continuousAt.eventually_const_lt
    (h (B.live hz) ne)] with u hd a ha hu v hv
  exact le_of_not_gt fun lt => H.straddle B.conn
    (fun _ hw => H.mem_M.mp ((B.live hw).subset ha)) ⟨_,hv,lt⟩ ⟨_,hz,hd⟩ hu

variable (hn : ‖n‖ = 1) (hX : ∀ x ∈ X, ht n x < r) (hY : ∀ y ∈ Y, r < ht n y)
include hn hX hY

private theorem interior_span : ∃ x ∈ X, span n '' X ∈ 𝓝 (span n x) := by
  have ord {x y} (hx : x ∈ X) (hy : y ∈ X) (e : span n x = span n y) :
      ht n y ≤ ht n x := by
    obtain ⟨z,hz,j⟩ := A.mate hx
    obtain ⟨a,ha⟩ := Finset.card_pos.mp ((by decide : 0 < 2).trans_le j.pair.ge)
    have d := (A.local_far B hy).self_of_nhds a ha
      (H.mem_M.mp ((A.live hy).subset ha)) z hz
    exact (dist_le hn ((hX _ hx).trans (hY _ hz)).le ((hX _ hy).trans (hY _ hz)).le e).mp
      (j.unit.trans_le d)
  have nt : (span n '' X).Nontrivial := by
    obtain ⟨x,hx,y,hy,ne⟩ := A.nt
    exact ⟨_,⟨_,hx,rfl⟩,_,⟨_,hy,rfl⟩,fun e => ne ((div_left_inj' (norm_ne_zero_iff.mp
      (hn.trans_ne one_ne_zero))).mp (Complex.ext ((ord hy hx e.symm).antisymm (ord hx hy e)) e))⟩
  obtain ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,lt⟩ := nt.exists_lt
  have sub := A.conn.intermediate_value hx hy
    (show Continuous (span n) from
      Complex.continuous_im.comp (continuous_id.div_const n)).continuousOn
  obtain ⟨_,t,u⟩ := exists_between lt
  obtain ⟨z,hz,rfl⟩ := sub ⟨t.le,u.le⟩
  exact ⟨z,hz,mem_of_superset (Icc_mem_nhds t u) sub⟩

theorem impossible : False := by
  obtain ⟨x,hx,hs⟩ := A.interior_span B hn hX hY
  obtain ⟨y,hy,j⟩ := A.mate hx
  have reason := (j.reason.resolve_left (not_le.mpr (Nat.lt_succ_of_le (A.low hx)))).resolve_left
    (not_le.mpr (Nat.lt_succ_of_le (B.low hy)))
  apply mem_closure_iff_frequently.mp reason
  have cs : Continuous (span n) := Complex.continuous_im.comp (continuous_id.div_const n)
  filter_upwards [continuous_fst.continuousAt.eventually (A.local_far B hx),
    continuous_snd.continuousAt.eventually (B.local_far A hy),
    ((continuous_ht n).comp continuous_fst).continuousAt.eventually_lt_const (hX _ hx),
    ((continuous_ht n).comp continuous_snd).continuousAt.eventually_const_lt (hY _ hy),
    (cs.comp continuous_fst).continuousAt hs]
  rintro ⟨u,v⟩ fu fv (hu : ht n u < r) (hv : r < ht n v) ⟨w,hw,(e : span n w = span n u)⟩
    ⟨a,ha,mu,mv,d⟩
  -- Comparing u against w's partner z shows u is below w; then measuring against v
  -- gives the needed inequality.
  obtain ⟨z,hz,jz⟩ := A.mate hw
  have iff {q} (hq : r < ht n q) :=
    dist_le hn ((hX _ hw).trans hq).le (hu.trans hq).le e
  have le := (iff (hY _ hz)).mp (jz.unit.trans_le (fu _ ha mu z hz))
  exact (fv _ ha mv w hw).not_gt
    ((dist_comm ..).trans_lt (((iff hv).mpr le).trans_lt d))

end HasExceptionalPartners
end Joint
end OAI.Geometry.PlaneColoring.Cover
