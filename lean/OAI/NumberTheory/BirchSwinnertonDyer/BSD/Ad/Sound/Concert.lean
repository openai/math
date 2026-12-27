module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sound.Beam
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sound.Echo

/-!
# Hole interpolation by positive subsolutions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sound
open _root_.Filter Filter H.Row Mat
open scoped Topology

open Cloud H2 RS Note Set
open scoped Classical

variable {e : Env} {A P : Slot} [Live A]
variable {X : Type} [MetricSpace X] [Surface X]
variable {ι : Type} {H : Config X ι} {g : Note.Graph ι}

variable [CompactSpace X] [ConnectedSpace X]
variable [Fintype ι] [Nonempty ι]

variable {p : Pane H g} {N B : Run e} {x : ι → Cloud e A}
variable {α δ r : ℝ}

def ask (I : Instrument p α δ) (B : Run e) : Bow X B.slot :=
  fun n i z => I.ask (B n) z i

def page (I : Instrument p α δ) (B : Run e) (z : Point H) : Letters ι B :=
  letters I B (fun n => (z n : X))

omit [CompactSpace X] [ConnectedSpace X] [Fintype ι] [Nonempty ι] in
lemma aim_ask (I : Instrument p α δ) (B : Run e) : Aim p (ask I B) δ :=
  ⟨fun n i => I.hol (B n) i, fun _ i z hz => (I.near _ z hz i).1,
    fun _ i z hz => (I.near _ z hz i).2⟩

omit [CompactSpace X] [ConnectedSpace X] [Nonempty ι] in
lemma op_page (I : Instrument p α δ) (N B : Run e) :
    OpHol (plot H.outside) (fun z => echo N (page I B z)) := by
  rintro n ⟨i,k⟩ j
  have hh := I.hol_echo (B n) j i k
  exact ⟨_,plot_hol hh.continuousOn (hh.mono interior_subset),fun _ => rfl⟩

omit [CompactSpace X] [ConnectedSpace X] in
lemma tame_page (I : Instrument p α δ) (N B : Run e) (z : Point H) :
    e.Tame (echo N (page I B z)) :=
  tame_echo I (fun n => (z n).property)

/-- Pitch bounded throughout by its harmonic majorant. -/
lemma pitch_bound (I : Instrument p α δ) (B : Run e) (hx : ∀ i, Box r (x i))
    (deep : 2*r ≤ α*N.w) (hδ : 0 ≤ δ) (z : Point H) :
    pitch g N (page I B z) x (shift r 0) ≤
      r - tint H x (st e z) + δ * (2*N.w) := by
  let a := batch B.slot (shift r (0 : Cloud e A))
  let b := coil g N N.double x
  let w := width e (N.double.lab ι)
  have wp : 0 < w := Span.pos
  let q z := a.extend (air (echo N (page I B z))) b
  have eq (z) (t : ℝ) : pitch g N (page I B z) x (shift r 0) ≤ t ↔
      vol (q z) ≤ w⁻¹ * (B.w * t + cash b) := by
    rw [pitch,div_le_iff₀ B.wp,bill_extend,sub_le_iff_le_add,
      ← div_eq_inv_mul, le_div_iff₀' wp,mul_comm t]
    rfl

  have pos : Positive (plot H.outside) q :=
    (Positive.const _).extend (.const _) (opHol_air A (op_page I N B))
      (fun _ => admits (tame_page ..))
  have hg := ((((Glint.const r).sub (tint_glint H x) |>.add (.const (δ * (2*N.w)))).mul B.w).add
    (.const (cash b))).mul w⁻¹
  rw [eq]
  refine (venue_outside H).maximum pos hg.cont hg.harm ?_ z
  intro y hy
  obtain ⟨i,hi⟩ := onEdge_exists e hy
  rw [← eq, hi.tint_eq]
  exact pitch_edge I deep hδ hx i hi

lemma peak_many {κ : Type} [Fintype κ] {v : κ → Point H → Cloud e A}
    {ε : ℝ} (hε : 0 ≤ ε) (hx : ∀ i, Box r (x i))
    (h : ∀ k, Shuttle H x ε (v k))
    (high : ∀ z, ∃ k, tint H x (st e z) ≤ vol (v k z) + ε) :
    ∃ q, Peak H x r ε q := by
  let u (k : Option κ) := k.elim (fun _ => shift (-r) 0) v
  have pu (k) : Shuttle H x ε (u k) := by
    cases k with
    | none => exact .const (fun i => (hx i).1) hε
    | some k => exact h k
  have hi : Shuttle H x ε (joint u) :=
    joint_induction (r:=Shuttle H x ε) (fun _ _ => Shuttle.sup) pu
  refine peak_of_shuttle hx hi hε (fun z => ?_)
  obtain ⟨k,hk⟩ := high z
  exact hk.trans (add_le_add (vol_mono (le_joint u (some k) z)) le_rfl)

variable {c d b C ε : ℝ}

lemma Reach.play {k : ℕ} (hr : Reach p N.double N r c d b)
    (hx : ∀ i, Box r (x i)) (deep : 2*r ≤ α*N.w)
    (hδ : 0 ≤ δ) (hd : δ ≤ b/2)
    (I : Fin k → Instrument p α δ)
    (good : ∀ p' N' : ℕ, 0 < p' → C*p' < N' → ∀ z ∈ H.outside, ∃ j,
      Transposes p N' ((I j).ask p' z) ((I j).echo p' z) (Real.exp (C*p')))
    (fresh : C*B.w < N.w)

    (hε : 0 ≤ ε)
    (fare : c + δ*(2*N.w) + 2*(C*B.w) ≤ ε) :
    ∃ q, Peak H (batch B.slot ∘ x) r ε q := by
  have box (i) : Box r ((batch B.slot ∘ x) i) := by
    constructor
    · simpa [batch_shift] using batch_mono (P:=B.slot) (hx i).1
    · simpa [batch_shift] using batch_mono (P:=B.slot) (hx i).2
  have aim j := (aim_ask (I j) B).mono hd
  refine peak_many hε box (fun j => hr.shuttle hx (aim j) hε) ?_
  intro z
  have tg : ∀ᶠ n in e.u, ∃ j,
      Transposes p (N n) (dest (ask (I j) B) z n) (page (I j) B z n)
        (Real.exp (C * (B n))) := by
    filter_upwards [(B.limit.const_mul C).eventually_lt N.limit fresh] with n hn
    rw [mul_left_comm] at hn
    exact good _ _ (B.pos n) ((mul_lt_mul_iff_right₀ (e.pos n)).mp hn) _ (z n).property
  obtain ⟨j,hj⟩ := Ultrafilter.eventually_exists_iff.mp tg
  refine ⟨j,?_⟩
  rw [show tint H (batch B.slot ∘ x) = tint H x by simp [tint,Function.comp_def]]
  have hu := pitch_bound (I j) B hx deep hδ z
  have hl := pitch_lower (B.pays_growth C) (tame_page ..) hj
    ((aim j).send_beam x r c z) (shift r 0)
  simp only [vol_shift,mass_eq,vol_zero,mul_one,zero_add] at hl
  linarith

variable [GoodMetric X]

/-- Interpolation of bounded data. -/
lemma track_boxed (score : Score) (hr : 0 ≤ r) (hx : ∀ i, Box r (x i)) :
    ∃ u, Track H (fun i => (x i).amp (studio e)) u := by
  obtain ⟨g,-,p,α,hα,plays⟩ := score.plays H
  obtain ⟨β,hβ⟩ := accuracy p
  obtain ⟨W,hW,wa,wb⟩ : ∃ W > 0, 2*r ≤ α*W ∧ 2*r ≤ β*W := by
    obtain ⟨W,h⟩ := exists_gt (max 0 (max (2*r/α) (2*r/β)))
    rw [max_lt_iff,max_lt_iff,div_lt_iff₀' hα,div_lt_iff₀' hβ.1] at h
    exact ⟨_,h.1,h.2.1.le,h.2.2.le⟩
  let N := atWidth e hW
  have a : 2*r ≤ α*N.w := by simpa [N]
  have b : 2*r ≤ β*N.w := by simpa [N]
  refine track_of_peaks hr (fun ε hε => ?_)
  obtain ⟨d,b,Hr⟩ := hβ.reach (score.slides H) N.double N b
    (show 0 < ε/3 by positivity)
  have wp := N.wp
  obtain ⟨δ,hδ,hδ'⟩ := exists_between
    (lt_min (half_pos Hr.pos) (show 0 < ε/3 / (2*N.w) by positivity))
  rw [lt_min_iff, lt_div_iff₀ (show 0 < 2*N.w by positivity)] at hδ'
  obtain ⟨C,k,I,hI⟩ := plays δ hδ

  obtain ⟨t,ht,ht1,hct⟩ : ∃ t > 0, t ≤ 1 ∧ C*t < min N.w (ε/6) := by
    have h : C*0 < min N.w (ε/6) := by rw [mul_zero]; positivity
    have ev : ∀ᶠ t in 𝓝[>] (0:ℝ), t ≤ 1 ∧ C*t < min N.w (ε/6) :=
      eventually_nhdsWithin_of_eventually_nhds
        ((ge_mem_nhds one_pos).and ((continuousAt_const.mul continuousAt_id).eventually
          (gt_mem_nhds h)))
    exact (eventually_mem_nhdsWithin.and ev).exists
  rw [lt_min_iff] at hct
  refine peak_studio (ht:=ht) ht1
    (Hr.play hx a hδ.le hδ'.1.le I hI ?_ hε.le ?_)
  · simpa using hct.1
  · rw [atWidth_w e ht]
    linarith [hct.2,hδ'.2]

/-- Interpolation of all boundary data with a single auxiliary slot.
Here are the native hole flows promised in C. -/
lemma track_exists (score : Score) (H : Config X ι) (x : ι → Cloud e A) :
    ∃ u, Track H (fun i => (x i).amp (studio e)) u := by
  let x' (n : ℕ) i := crop 0 n (x i)
  have h (n : ℕ) := track_boxed (H:=H) (x:=x' n) score (Nat.cast_nonneg n)
    (fun i => crop_bounds _ _ (Nat.cast_nonneg n))
  choose U hU using h
  have ht : Tendsto (fun n i => (x' n i).amp (studio e)) atTop
      (𝓝 (fun i => (x i).amp (studio e))) :=
    tendsto_pi_nhds.mpr (fun i => tendsto_ten
      ((near 0 (x i)).tendsto_crop.comp tendsto_natCast_atTop_atTop)
      tendsto_const_nhds)
  obtain ⟨u,hu,-⟩ := Track.limit ht hU
  exact ⟨u,hu⟩

/-- Lifted data. -/
def dub (x : Cloud e A) : Cloud e (A * studio e) :=
  x.amp (studio e)

lemma dub_dist (x y : Cloud e A) : dist (dub x) (dub y) = dist x y := dist_ten_right ..

lemma dub_shift (s : ℝ) (x : Cloud e A) : dub (shift s x) = shift s (dub x) := shift_ten _

lemma dub_vol (x : Cloud e A) : vol (dub x) = vol x := by simp [dub,amp]

lemma dub_zero : dub (0 : Cloud e A) = 0 := by simp [dub,amp]

lemma dub_mix (s : ℝ) (x y : Cloud e A) :
    dub (CAT.mix s x y) = CAT.mix s (dub x) (dub y) := mix_ten ..

lemma dub_mono : Monotone (dub : Cloud e A → _) :=
  fun _ _ h => ten_mono h le_rfl

lemma dub_box {x : Cloud e A} (h : Box r x) : Box r (dub x) :=
  ⟨by simpa [dub_shift,dub_zero] using dub_mono h.1,
   by simpa [dub_shift,dub_zero] using dub_mono h.2⟩

lemma dub_continuous : Continuous (dub : Cloud e A → _) :=
  (Isometry.of_dist_eq dub_dist).continuous

/-- Distinguished amplified flow. -/
def perform (H : Config X ι) (x : ι → Cloud e A) :=
  Classical.epsilon (Track H (dub ∘ x))

lemma track (score : Score) (H : Config X ι) (x : ι → Cloud e A) :
    Track H (dub ∘ x) (perform H x) :=
  Classical.epsilon_spec (track_exists score H x)

lemma Track.perform_eq {u : X → Cloud e A} (hu : Track H x u) (score : Score) :
    perform H x = dub ∘ u :=
  (track score H x).unique (hu.amp _)

lemma perform_bound (score : Score) (H : Config X ι) (x y : ι → Cloud e A)
    {d : ℝ} (h : ∀ i, dist (x i) (y i) ≤ d) (z : X) :
    dist (perform H x z) (perform H y z) ≤ d :=
  (track score H x).bound (track score H y) d
    (fun i => by simpa [dub_dist] using h i) z

lemma tendsto_perform (score : Score) (H : Config X ι)
    {I : Type} {l : Filter I} {y : I → ι → Cloud e A} {w : I → X} {z : X}
    (hx : Tendsto y l (𝓝 x)) (hz : Tendsto w l (𝓝 z)) :
    Tendsto (fun i => perform H (y i) (w i)) l (𝓝 (perform H x z)) := by
  have h := ((track score H x).cont.tendsto z).comp hz
  rw [tendsto_iff_dist_tendsto_zero] at h hx ⊢
  exact squeeze_zero (fun _ => dist_nonneg)
    (fun i => (dist_triangle _ (perform H x (w i)) _).trans
      (add_le_add (perform_bound score H (y i) x (dist_le_pi_dist _ _) (w i)) le_rfl))
    (by simpa using hx.add h)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sound
