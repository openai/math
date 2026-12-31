module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Show.Hush
import OAI.NumberTheory.Langlands.BlochKato.Eye.Readings

/-!
Pointwise response conditions for the peak test.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR.Show

open EN Lab Cal _root_.MeasureTheory Filter
open scoped Topology GroupTheory.Langlands.FastLie

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K}
  {T : Screen B S} {a : T.R}


abbrev stage (r : Render a) (u : T.Rep a) (x : r.V) :
    TrackState T (fun i => (r.full i).lab) :=
  fun i => r.ins i (u i) x.ofLp

abbrev Travels (T : Screen B S) :=
  ∀ {a : T.R} (r : Render a) (u : T.Rep a) (x : r.V),
    Apart T (stage r u 0) (stage r u x) ‖x‖

namespace Bus

variable {A : Venue T} (b : Bus A)

def Sings (r : Render a) (t : b.Probe fun i => (r.full i).lab)
    (w : b.Spot) (u : T.Rep a) (g : r.V) : Prop :=
  ∀ x : r.V,
    let f := fun s : ℝ => b.heard t w (stage r u 0) (stage r u (s • x))
    ConcaveOn ℝ Set.univ f ∧ HasDerivAt f (inner ℝ g x) 0

variable {b}

lemma Regular.tag {r : Render a} {t : Paint T a b.Ω}
    (q : b.Regular) {c} (tt : Badge t c) j w u :
    b.Sings r (expand t r j) w u
      (EuclideanSpace.single j (b.beat t w u (r.meter j))) := by
  intro x
  have e (z : r.V) :
      b.heard (expand t r j) w (stage r u 0) (stage r u z) =
      b.heard t w (dial u (r.meter j)) (dial u (warmBy (r.meter j) (z j))) := by
    apply congrArg (b.val w)
    funext i phase
    simp [strike,stage,q.peel r j (tt.tour q.venue.toRunning),dial,warm_zero]
  simp only [e, EuclideanSpace.inner_single_left]
  exact q.play tt w u _ (x j)

lemma Good.mixed (v : b.Good)
    {Y} {t₁ t₂ : b.Probe Y}
    (t : Tour T t₁) (u : Tour T t₂) {D}
    (gap : ∀ i z, dist ((t₁ i z).state (T.E i).X) ((t₂ i z).state (T.E i).X) ≤ D)
    w {x y : TrackState T Y} {d} (sep : Apart T x y d) :
    b.heard t₁ w x y - b.heard t₂ w x y ≤ D * d := by
  refine le_of_tendsto_of_tendsto'
    ((v.heard t sep w).sub (v.heard u sep w)) ((sep.comp w.fst).const_mul D) ?_
  rintro ⟨i,z⟩
  have := v.cone i
  have h := le_of_abs_le ((v.law i).J_mixed (y i) (x i) (t₁ i z) (t₂ i z) z)
  have h := h.trans (mul_le_mul_of_nonneg_left (gap i z) dist_nonneg)
  rw [dist_comm, mul_comm] at h
  rw [sub_sub_sub_comm] at h
  exact h

lemma Good.mixed_rate (v : b.Good) (tr : Travels T)
    {r : Render a} {t₁ t₂ : b.Probe fun i => (r.full i).lab}
    (tt : Tour T t₁) (tt' : Tour T t₂) {D}
    (gap : ∀ i z, dist ((t₁ i z).state (T.E i).X) ((t₂ i z).state (T.E i).X) ≤ D)
    {w u g h}
    (c : b.Sings r t₁ w u g) (d : b.Sings r t₂ w u h) j :
    g j - h j ≤ D := by
  let x : r.V := EuclideanSpace.single j 1
  have lim := ((c x).2.sub (d x).2).tendsto_slope_zero_right
  simp [v.heard_self tt,v.heard_self tt',x,EuclideanSpace.inner_single_right] at lim
  refine le_of_tendsto lim ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  rw [inv_mul_le_iff₀ hs,mul_comm]
  simpa [x,norm_smul,abs_of_pos hs] using v.mixed tt tt' gap w (tr r u (s • x))
end Bus

lemma cheers {r : Render a} (v : r.A.Good) {R s} (hs : 0 < s) (fits : r.A.fits (some R))
    (h : Measured T) {t : r.Ray} (tt : Tour T t)
    {u} {g : _ → r.V}
    (sing : ∀ w, (face r.A r.o s R).Sings r t w u (g w)) :
    r.Loud R s t u ∧ ∀ j, Pic (fun w => g w j) ((r.shout R s t).grad u j) := by
  obtain ⟨aud,response⟩ :=
    (shout_drum r v hs fits t tt).play (u := u) (h.flat_bound r u) (g := g) sing
  refine ⟨⟨aud,tt.meas,?_⟩,?_⟩
  · obtain ⟨c,_,k⟩ := tt.cool
    exact fun i => ⟨c,fun z => (k i z).temp⟩
  · have e (w : (face r.A r.o s R).Spot) : w.eval (fun _ _ => (1:ℝ)) = 1 :=
      w.eval_eq tendsto_const_nhds
    simpa [e] using response


namespace Recital

open Analysis.Langlands

variable (s : Solo T)

abbrev hall j := face s.A.toVenue s.o s.ray (s.h.core j)
abbrev booth j := tape s.A.toVenue s.o (s.h.core j)
abbrev seat := Show.seat s.A (s.A.g.o s.kit)
abbrev heat j w := (booth s j).val w (sizeLeg s.h j)
abbrev bpm j w r :=
  (booth s j).beat (noteLeg s.poster j) w (seat s) (atLog s.poster.meter r)

/-- Two pointwise response conditions. -/
structure Tune (δ r : ℝ) : Prop where
  cold j w : bpm s j w r ≤ heat s j w * (δ / (4*s.α))
  hot N j w u : ∃ g, (hall s j).Sings (s.r N) (s.target N j) w u g ∧
    2*s.α - δ/2 ≤ g (s.ν N j) ∧ ∀ k, g ((s.r N).stake true k) = 0

abbrev gap (a b : ℝ) := √(2*(2*a)^2+(b-2*a)^2)

structure Setlist (R δ r : ℝ) : Prop extends Warmup s.A where
  tr : Travels T
  α : 0 < s.α
  rayPos : 0 < s.ray
  budget : 0 < δ
  room : s.A.toVenue.HasRoom s.h
  contact j z : z ∈ (s.h.core j).band → s.ray * Age.u z ≤ 1
  penalty x : dist x (s.A.g.o _) ≤ 2*R → s.tax x ≤ δ
  applause : Plain.Applauds s.A s.o s.kit s.ray s.auxLog s.h (2*R) (δ/2)
  gap_ok : gap s.α (s.ray * T.d) ≤ s.ray * T.d - 2*s.α + δ/2
  cold_far : s.privateLog < r
  cold_cost : s.α * (4*R) ≤ (r-s.privateLog) * (δ/4)
  tune : Tune s δ r

namespace Setlist

variable {s} {R δ r} (p : Setlist s R δ r) (N : ℕ+)
include p

lemma hall_good j : (hall s j).Regular :=
  p.rayBus s.o p.rayPos (p.room.fits_core j)
lemma bill : Bill s.poster := Launch.bill s p.toRunning p.α.le
lemma tour : ∀ j, Tour T (s.target N j) := Launch.tour s p.toGood p.α.le p.room N

lemma aux_spot j w u g
    (h : (hall s j).Sings (s.r N) (s.target N j) w u g) :
    Plain.spotBeat s.A s.o s.ray u s.auxLog (s.h.core j) w - g (s.C N) ≤
      s.ray*T.d - 2*s.α + δ/2 := by
  let t := Plain.gauge s.A.toVenue s.o s.kit s.ray
  have b := Plain.badge p.toGood s.o s.kit p.rayPos.le
  have v := p.hall_good j
  have gap0 i z :
      dist (((expand t (s.r N) (s.C N)) i z).state (T.E i).X)
        ((s.target N j i z).state (T.E i).X) ≤ gap s.α (s.ray*T.d) := by
    have e : expand t (s.r N) (s.C N) i z =
        hit T i ((s.r N).full i) (s.cRow N i z) (s.ray*s.A.s.d) := by
      unfold expand t Plain.gauge stakeTone Venue.stake
      rw [Plain.smul_single]
      rfl
    rw [dist_comm,e,← p.temp]
    apply Real.le_sqrt_of_sq_le
    exact ((Launch.trio s N j).speed p.toRunning (by have := p.α; positivity)
      (mul_nonneg p.rayPos.le s.A.s.dpos.le) i z).2.le
  have e := v.mixed_rate p.tr
    (b.big p.toRunning ..) (p.tour N j) gap0
    (v.tag b _ w u) h (s.C N)
  simpa using! e.trans p.gap_ok

lemma weight j (w : (booth s j).Spot) :
    (booth s j).val w (patchWeight T (listen T s.ray)) * Recital.heat s j w = s.α := by
  apply tendsto_nhds_unique (((patchLight _ _ _ (listen_cont T s.ray)).tame.tendsto w).mul
    ((p.bill.badge j).light.tame.tendsto w))
  refine tendsto_const_nhds.congr' (w.of_ae (Eventually.of_forall fun i => ?_))
  filter_upwards [ae_restrict_mem ((s.A.light i).meas_times (s.h.core j))] with z hz
  let y := T.blur i z
  have t : Age.u y * (s.h.pod j).f y = s.t := (s.h.pod j).plateau _ hz
  change s.α = min 1 _ * (s.h.pod j).f y
  rw [min_eq_right (p.contact j y hz), mul_assoc, t]
  exact (div_mul_cancel₀ _ s.h.pos.ne').symm

omit p in
private lemma num {w h x y d α b : ℝ} (a : 0 < α) (h0 : 0 ≤ h) (hw : w*h = α)
    (pos : 0 < b) (hx : x ≤ h * (δ/(4*α))) (hy : y*b ≤ x*b + 2*(h*d))
    (hd : d ≤ 2*R) (cost : α * (4*R) ≤ b * (δ/4)) :
    w*y ≤ δ/2 := by
  have w0 : 0 ≤ w := le_of_not_gt fun hn =>
    (not_le.mpr (hw.trans_gt a)) (mul_nonpos_of_nonpos_of_nonneg hn.le h0)
  have t : w*x ≤ δ/4 := by
    refine (mul_le_mul_of_nonneg_left hx w0).trans ?_
    rw [← mul_assoc,hw]
    apply le_of_eq
    field_simp
  have c : w * (2 * (h*d)) ≤ b * (δ/4) := by
    refine le_trans ?_ cost
    rw [show w * (2*(h*d)) = (w*h)*(2*d) by ring, hw]
    exact mul_le_mul_of_nonneg_left (by linarith) a.le
  apply le_of_mul_le_mul_right _ pos
  linarith only [c, mul_le_mul_of_nonneg_left hy w0, mul_le_mul_of_nonneg_right t pos.le]

lemma echo j {x : s.A.g.X s.kit} (hd : dist x (s.A.g.o _) ≤ 2*R)
    {u} (hu : s.A.Sees x u) :
    (s.echo N j).grad u (s.ν N j) ≤ (s.h.core j).area * (δ/2) := by
  have sep : Apart T (seat s) u (dist x (s.A.g.o _)) := by
    apply apart_flip
    apply (p.dist_rep ..).congr_dist
    exact squeeze_zero (fun _ => dist_nonneg) (fun i => by
      rw [Real.dist_eq]
      exact (abs_dist_sub_le ..).trans_eq (dist_comm ..)) hu
  have b := p.bill.badge j
  have g := p.leg s.o (s.h.core j)
  refine (p.bill.echo_pic p.toWarmup N s.ray j u).mono (g.const _) fun w => ?_
  exact num p.α (b.val_nonneg w) (p.weight j w) (sub_pos.mpr p.cold_far) (p.tune.cold j w)
    (b.compare_beat g w sep s.poster.meter r s.privateLog) hd p.cold_cost

lemma concert : s.Concert R δ := by
  refine ⟨p.room,p.contact,p.penalty,?_⟩
  intro _ N x hd u hu
  choose g sing h z using fun j w => p.tune.hot N j w u
  have praise j := cheers p.toGood p.rayPos (p.room.fits_core j)
    p.toWarmup.measured (p.tour N j) (sing j)
  refine ⟨p.bill.plays p.toWarmup N _ hu, fun j => (praise j).1, ?_, ?_, ?_⟩
  · intro j
    have le : (s.h.core j).area * (2*s.α-δ/2) ≤ (s.voice N j).grad u (s.ν N j) :=
      ((p.hall_good j).const _).mono ((praise j).2 _) (h j)
    linarith only [le, p.echo N j hd hu]
  · obtain ⟨f, response, total⟩ := p.applause x hd u hu
    have e (j) : f j - (s.voice N j).grad u (s.C N) ≤
        (s.h.core j).area * (s.ray*T.d - 2*s.α + δ/2) :=
      ((response j).sub ((praise j).2 _)).mono ((p.hall_good j).const _)
        (fun w => p.aux_spot N j w u _ (sing j w))
    have sum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => e j)
    rw [Finset.sum_sub_distrib,← Finset.sum_mul] at sum
    change _ ≤ s.h.yield * _ at sum
    linarith only [sum,total]
  · intro j k
    exact ((praise j).2 _).uniq (Pic.zero (p.hall_good j).thick) (fun w => z j w k)

end Setlist

/-- Pointwise analysis needed: cold at some log r; hot arbitrarily
far out given meter heights. -/
def Start (Y : Sky T) : Prop :=
  ∀ δ, 0 < δ → ∀ α, 0 < α → ∃ r, ∀ b c, ∃ M,
    ∀ p (s : Solo T), s.A = Y.A p → s.A.toVenue.HasRoom s.h →
      s.α = α → s.privateLog = b → s.auxLog = c →
      s.h.belt.hi ≤ -M → Tune s δ r

private lemma pick {α d δ : ℝ} (ha : 0 < α) (h : 0 < d) (hd : 0 < δ) :
    ∃ t, 0 < t ∧ gap α (α/t*d) ≤ α/t*d - 2*α + δ/2 := by
  let x := 2*α + 2*(2*α)^2/δ
  have : 0 < x := by unfold x; positivity
  refine ⟨α*d/x, by positivity, ?_⟩
  rw [show α/(α*d/x)*d = x by field_simp]
  have n : 0 ≤ x - 2*α := by unfold x; simp; positivity
  have w : (x - 2*α)*δ = 2*(2*α)^2 := by
    rw [show x - 2*α = _ from add_sub_cancel_left ..,div_mul_cancel₀ _ hd.ne']
  apply Real.sqrt_le_iff.mpr
  exact ⟨by positivity, by nlinarith only [w,sq_nonneg δ]⟩

lemma cue {Y : Sky T} (e : Entree Y) (tr : Travels T) (start : Start Y) : Y.Cue := by
  intro o l α ha R hR δ hδ
  have d := e.running.d_pos
  obtain ⟨t,ht,gap⟩ := pick ha d hδ
  let y := α/t
  have hy : 0 < y := by unfold y; positivity
  have d2 : 0 < (y*T.d)^2 := by positivity
  let a := T.spotlight o l
  obtain ⟨c,L,ps⟩ := Plain.applause e o a hy (2*R) (half_pos hδ)
  obtain ⟨r,hr⟩ := start δ hδ α ha
  let b := r - α*(4*R)/(δ/4)
  have br : b < r := sub_lt_self _ (by positivity)
  have cost : α*(4*R) ≤ (r-b)*(δ/4) := by
    rw [show r-b = _ from sub_sub_cancel ..,div_mul_cancel₀ _ (by positivity)]
  obtain ⟨M,tune⟩ := hr b c
  refine ⟨t,ht,max M (Real.log y),L,fun h far wide => ⟨b,c,?_⟩⟩
  filter_upwards [ps h wide, Y.fits e.toStable (some h.belt),
    e.hush a (2*R) (div_pos hδ d2)] with p loud room tax
  intro fill
  let s : Solo T := ⟨Y.A p, o, l, α, t, h, b, c, fill⟩
  suffices Setlist s R δ r from this.concert
  exact { toWarmup := e.intro p
          tr := tr
          α := ha
          rayPos := hy
          budget := hδ
          room := room
          contact := by
            intro j z hz
            have hz := h.belt_sub j hz
            have l : z.1.toAdd ≤ -Real.log y :=
              hz.1.2.le.trans (far.trans (neg_le_neg (le_max_right ..)))
            calc
              y * Age.u z ≤ y * Real.exp (-Real.log y) :=
                mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr l) hy.le
              _ = 1 := by rw [Real.exp_neg,Real.exp_log hy,mul_inv_cancel₀ hy.ne']
          applause := loud
          gap_ok := gap
          cold_far := br
          cold_cost := cost
          tune := tune p s rfl room rfl rfl rfl
            (far.trans (neg_le_neg (le_max_left ..)))
          penalty := by
            intro x hx
            have eq : s.A.s.d = T.d := (e.intro p).temp
            rw [Solo.tax,eq]
            exact (le_div_iff₀' d2).mp (tax _ _ hx) }

end Recital
end OAI.NumberTheory.Langlands.BlochKato.SR.Show
