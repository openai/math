module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Show.Recital
public import OAI.NumberTheory.Langlands.BlochKato.SR.Red
import OAI.NumberTheory.Langlands.BlochKato.SR.EditTap
import OAI.Analysis.Langlands.Age.Score.Kernel

/-!
Duet auditions from pointwise response conditions.

Activation transfers: small leakage on probe legs
→ favorable spectral balance and bounded edited slope.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR.Show

open EN Lab Cal _root_.MeasureTheory Filter
open scoped Topology GroupTheory.Langlands.FastLie

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K}
  {T : Screen B S} {a : T.R}

namespace Chorale

open Analysis.Langlands

variable (s : Duet T)
abbrev bus (j) := tape s.A.toVenue s.o (s.h.pod j).coat

abbrev f j := (s.h.pod j).f
abbrev start := seat s.A s.seat

variable (j : s.h.I)
abbrev heat w := (bus s j).val w (sizeLeg s.h j)
abbrev sample (φ : T.music.Time → ℝ) w := (bus s j).val w (patchWeight T φ)
abbrev beat := Bill.legBeat s.poster (s.h.pod j).coat j (start s)
abbrev leak w := heat s j w - beat s j w

def Awaits (δ : ℝ) : Prop := ∃ x, Pic (leak s j) x ∧ x ≤ δ

variable (q : Warmup s.A)
include q


lemma ready : (bus s j).Regular := q.leg ..

lemma sample_heat {φ} (hc : Continuous φ) :
    Pic (fun w => sample s j φ w * heat s j w)
      (∫ z, φ z * f s j z ∂TimeGroup.kappa T.music.G) := by
  let b := bus s j
  let g z := φ z * f s j z
  let v : b.Weight := fun i z => g (T.blur i z)
  have gc : Continuous g := hc.mul (s.h.pod j).tile.continuous
  have p := (ready s j q).thick
  have t : b.tame v := (patchLight _ _ _ gc).tame
  have e i : ∫ z, v i z ∂b.μ i = ∫ z, g z ∂TimeGroup.kappa T.music.G := by
    let C := s.A.light i
    have l := TimeGroup.kappa_preserving C.tr C.onto
    let R := (s.h.pod j).coat
    have off : (C.times R).indicator (v i) = v i := by
      apply Set.indicator_eq_self.mpr
      intro z nz
      by_contra hz
      apply nz
      change T.blur i z ∉ (s.h.pod j).coat.band at hz
      simp only [v,g,f,not_not.mp (mt ((s.h.pod j).supp _) hz),mul_zero]
    change (∫ z in C.times R, v i z ∂C.clock) = _
    rw [← integral_indicator (C.meas_times R),off]
    exact (integral_map l.measurable.aemeasurable gc.aestronglyMeasurable).symm.trans
      (congrArg (fun μ => ∫ z, g z ∂μ) l.map_eq)
  have id := tendsto_nhds_unique (t.tendsto_mean p)
    (tendsto_const_nhds.congr (fun i => (e i).symm))
  change Pic _ (∫ z, g z ∂_)
  rw [← id]
  exact Pic.mean p t fun w => w.eval_eq (((patchLight _ _ _ hc).tame.tendsto w).mul
    (((Probe.bill s).badge j).light.tame.tendsto w))

abbrev wave := tuneK T (f s j)

lemma wave_heat :
    Pic (fun w => sample s j (wave s j) w * heat s j w)
      (‖T.music.M.vec (f s j)‖^2) := by
  rw [← real_inner_self_eq_norm_sq,(s.h.pod j).tile.test.inner]
  convert sample_heat s j q (tune_cont T (f s j)) using 1
  simp [Age.sig_apply,tuneK,mul_right_comm]

lemma air_heat side :
    Pic (fun w => sample s j (air side) w * heat s j w) (bill side (f s j)) := by
  have t := sample_heat s j q (air_cont T side)
  cases side
  · simpa [air] using! t
  · exact t

omit q in
lemma sample_le {φ} (hc : Continuous φ) {L}
    (bd : ∀ z ∈ (s.h.pod j).coat.band, φ z ≤ L) w :
    sample s j φ w ≤ L :=
  le_of_tendsto ((patchLight _ _ _ hc).tame.tendsto w) (w.of_ae (Eventually.of_forall
    fun i => (ae_restrict_mem ((s.A.light i).meas_times _)).mono (fun _ => bd _)))


lemma leak_nonneg w : 0 ≤ leak s j w :=
  sub_nonneg.mpr (((Probe.bill s).badge j).beat_le (ready s j q) ..)

lemma spectral {δ L} (wait : Awaits s j δ) (L0 : 0 ≤ L)
    (bd : ∀ z ∈ (s.h.pod j).coat.band, wave s j z ≤ L)
    N u (hu : s.A.Sees s.seat u) :
    ‖T.music.M.vec (f s j)‖^2 - (s.solo N j).grad u (s.ν N j) ≤ L * δ := by
  obtain ⟨_,p,l⟩ := wait
  refine le_trans ?_ (mul_le_mul_of_nonneg_left l L0)
  have b := Probe.bill s
  refine ((wave_heat s j q).sub (b.song_pic q N _ j u)).mono (p.mul L) (fun w => ?_)
  have e : beat s j w = Bill.legBeat s.poster (s.h.pod j).coat j u w :=
    (ready s j q).beat_close (b.badge j) u _ hu w
  rw [← e]
  change _ - sample s j (wave s j) w * _ ≤ _
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_right (sample_le s j (tune_cont T _) bd w)
    (leak_nonneg s j q w)


abbrev leg := noteLeg s.poster j
abbrev pin (x : s.A.g.X T.nil) := dial (seat s.A x) s.poster.meter
abbrev echo w x := (bus s j).heard (leg s j) w (pin s s.seat) (pin s x)

lemma relative_pic side x :
    Pic (fun w => sample s j (air side) w * echo s j w x)
      (s.A.relativeM s.o side (f s j) s.poster.leg s.poster.meter x) := by
  have t := ((Probe.bill s).badge j).tour q.toRunning
  have v := ready s j q
  let b := bus s j
  let weight := patchWeight T (air side)
  have h : b.Light weight := patchLight _ _ _ (air_cont T side)
  have e i y : T.relative s.o i side (f s j) (s.poster.leg i) y =
      ∫ z, weight i z * b.J (leg s j) i y z ∂b.μ i :=
    (slotExtend _ _ _ i _ (fun z hz => by
      rw [Bus.J,note_off s.poster j i z hz,(v.basic i).zero_right,mul_zero])
      (v.int t h i y)).2
  have d : Apart T (pin s s.seat) (pin s x) (dist s.seat x) :=
    v.metric.base (q.dist_rep s.seat x) _
  unfold Arena.relativeM Arena.collect
  simp_rw [e]
  rw [(v.weighted t d h).limUnder_eq]
  exact v.paid t d h.tame

lemma echo_le w x {k : ℝ} (kp : 0 < k) :
    echo s j w x ≤ dist s.seat x * (k * leak s j w + k⁻¹ * heat s j w) := by
  have b := (Probe.bill s).badge j
  have g := ready s j q
  have t := b.tour q.toRunning
  let d := dist s.seat x
  let M := s.poster.meter
  let z := -(k*d)
  let y := dial (start s) (warmBy M z)
  have d1 : Apart T (pin s s.seat) y |z| := g.metric.warm ..
  have d2 : Apart T y (pin s x) (√(d^2+(k*d)^2)) := by
    convert g.metric.dial_dist (q.dist_rep s.seat x) M (M.r-z) M.r using 2
    simp [d,z]
  have bound : √(d^2+(k*d)^2) ≤ k*d+k⁻¹*d := by
    have d0 : 0 ≤ d := dist_nonneg
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    field_simp
    nlinarith only [sq_nonneg d, sq_nonneg (k*d)]
  have first := g.secant b (start s) M w z
  have second := (le_of_abs_le (b.limit g d2 w)).trans
    (mul_le_mul_of_nonneg_left bound (b.val_nonneg w))
  exact (g.heard_add t w d1 d2).le.trans ((add_le_add first second).trans (by
    change beat s j w * -(k*d) + heat s j w * _ ≤ d * _
    unfold leak
    apply le_of_eq
    ring))


lemma relative_le side x {k δ L} (wait : Awaits s j δ) (kp : 0 < k) (L0 : 0 ≤ L)
    (bd : ∀ z ∈ (s.h.pod j).coat.band, air side z ≤ L) :
    s.A.relativeM s.o side (f s j) s.poster.leg s.poster.meter x ≤
      dist s.seat x * (k * (L*δ) + k⁻¹ * bill side (f s j)) := by
  obtain ⟨m,p,l⟩ := wait
  apply le_trans ((relative_pic s j q side x).mono
      ((((p.mul L).mul k).add ((air_heat s j q side).mul k⁻¹)).mul (dist s.seat x)) (fun w => ?_))
  · gcongr
  have h : 0 ≤ sample s j (air side) w :=
    ge_of_tendsto' ((patchLight _ _ _ (air_cont T side)).tame.tendsto w)
      (fun _ => by unfold patchWeight air; split; exact (Real.exp_pos _).le; simp)
  refine (mul_le_mul_of_nonneg_left (echo_le s j q w x kp) h).trans ?_
  rw [mul_left_comm _ (dist ..), mul_add, mul_left_comm _ k, mul_left_comm _ k⁻¹]
  have := leak_nonneg s j q w
  gcongr
  exact sample_le s j (air_cont T side) bd w


abbrev Concertina (T : Screen B S) := Harvest T.music false (refrain T.d)

abbrev fee (h : Concertina T) : ℝ := (1/2)/(Fintype.card h.I + 1 : ℝ)

omit q in
lemma fees (h : Concertina T) : ∑ _ : h.I, fee h ≤ 1/2 := by
  simp [fee]
  field_simp
  linarith

def Trim (h : Concertina T) (j : h.I) (δ : ℝ) : Prop :=
  ∃ L k, 0 ≤ L ∧ 0 < k ∧
    (∀ z ∈ (h.pod j).coat.band, tuneK T (h.pod j).f z ≤ L) ∧
    (∀ side z, z ∈ (h.pod j).coat.band → air side z ≤ L) ∧
    L*δ ≤ fee h ∧
    ∀ b, k * (L*δ) + k⁻¹ * bill b (h.pod j).f ≤ fee h

omit q in
lemma trim (h : Concertina T) (j : h.I) : ∃ δ, 0 < δ ∧ Trim h j δ := by
  let pod := h.pod j
  have ep : 0 < fee h := by unfold fee; positivity
  obtain ⟨x,_,bx⟩ := ribbon_bound T pod.coat (tune_cont T pod.f)
  obtain ⟨y,_,by'⟩ := ribbon_bound T pod.coat (air_cont T true)
  let L := max 1 (max x y)
  have Lp : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  have small b : ∀ᶠ k in atTop, k⁻¹ * bill b pod.f ≤ fee h / 2 := by
    have t := tendsto_inv_atTop_zero.mul_const (bill b pod.f)
    rw [zero_mul] at t
    exact t.eventually_le_const (half_pos ep)
  obtain ⟨k,k1,small⟩ := ((eventually_ge_atTop (1:ℝ)).and
    (eventually_all.mpr small)).exists
  have kp := lt_of_lt_of_le zero_lt_one k1
  let δ := fee h / 2 / k / L
  have d : 0 < δ := by unfold δ; positivity
  have e : k * (L*δ) = fee h / 2 := by unfold δ; field_simp
  refine ⟨δ,d,L,k,Lp.le,kp,
    fun z ez => (le_of_abs_le (bx z ez)).trans ((le_max_left ..).trans (le_max_right ..)),
    ?_,?_,fun b => ?_⟩
  · rintro (_|_) z ez
    · exact le_max_left ..
    · exact (le_of_abs_le (by' z ez)).trans ((le_max_right ..).trans (le_max_right ..))
  · exact (le_mul_of_one_le_left (mul_pos Lp d).le k1).trans
      (e.trans_le (half_le_self ep.le))
  · rw [e]
    exact (add_le_add le_rfl (small b)).trans_eq (add_halves _)

def Plays : Prop :=
  ∀ j, ∃ δ, Trim s.h j δ ∧ Awaits s j δ

lemma spectral_ok (ok : Plays s) N u (hu : s.A.Sees s.seat u) :
    ∑ j, (‖T.music.M.vec (f s j)‖^2 - (s.solo N j).grad u (s.ν N j)) ≤ 1 := by
  refine le_trans (Finset.sum_le_sum fun j _ => ?_) ((fees s.h).trans (by norm_num))
  obtain ⟨_,⟨_,_,l,_,bd,_,h,_⟩,w⟩ := ok j
  exact (spectral s j q w l bd N u hu).trans h



lemma slope (cap : s.A.Capital) (ok : Plays s) (v : s.poster.edit.Valid) :
    ((s.A.edited s.o s.poster.edit).mix 1 1).SlopeLe s.seat (2 * bound n m + 1) := by
  have base (o) : (s.A.G o).Capped (bound n m) := by
    cases o
    · exact q.capped
    · exact q.capped.flip
  refine ⟨(base s.o).mem _, by unfold bound mass; positivity, fun x hx => ?_⟩
  have h (b) : side (s.A.edited s.o s.poster.edit) b x -
      side (s.A.edited s.o s.poster.edit) b s.seat ≤ (bound n m + 1/2) * dist s.seat x := by
    have center : s.A.delta s.o s.poster.edit b s.seat = 0 := by
      simp [Duet.seat, Arena.delta, Arena.axis, Arena.relative, Arena.relativeM, Arena.collect,
        show limUnder T.U.f (fun _ => (0:ℝ)) = 0 from tendsto_const_nhds.limUnder_eq]
    have eqn : s.A.relative s.o b s.poster.edit.age s.poster.edit.rel x = 0 :=
      cap.relative_zero _ _ le_rfl zero_short _
    have fill : (s.poster.edit.fill : ℝ) = 0 := rfl
    have z : side ((s.A.G s.o).d _) b s.seat = 0 := (base s.o).zero _ _
    rw [cap.cost _ v, cap.cost _ v, center,z,add_zero,sub_zero,Arena.delta,
      eqn,fill,zero_mul,zero_mul,zero_mul,ite_self,add_zero,zero_add,add_mul]
    refine add_le_add ?_ ?_
    · rw [dist_comm]
      apply (base s.o).upper
      cases b
      · exact hx.1
      · exact hx.2
    · rw [mul_comm]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (fees s.h) dist_nonneg)
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      obtain ⟨_,⟨_,_,l,k,_,bd,_,fee⟩,w⟩ := ok j
      exact (relative_le s j q b x w k l (bd b)).trans
        (mul_le_mul_of_nonneg_left (fee b) dist_nonneg)
  rw [DegreePair.mix_one_one, DegreePair.mix_one_one,add_sub_add_comm]
  exact (add_le_add (h false) (h true)).trans_eq (by ring)


lemma awaits {δ} (hd : s.deficit j ≤ δ) : Awaits s j δ := by
  have b := (Probe.bill s).badge j
  have t := b.tour q.toRunning
  have r := ready s j q
  let x := start s
  let M := s.poster.meter
  have h := r.pic b.light.tame
  obtain ⟨_,_,pay⟩ := r.beat_total b x M
  have e := r.metric.warm x M 1
  refine ⟨_,h.sub pay,le_trans ?_ hd⟩
  change _ ≤ T.U.mean (bus s j).μ (fun i z =>
    sizeLeg s.h j i z -
    (bus s j).strike (leg s j) (dial x M) (dial x (warmBy M 1)) i z)
  rw [b.light.tame.mean_sub (r.strike t e) r.thick]
  exact sub_le_sub_left ((r.cost t e).mono pay
    (fun w => by simpa using r.secant b x M w 1)) _

omit q in
lemma plays {Y : Sky T} (e : Entree Y) (priv : Y.Private) o (h : Concertina T) :
    ∃ τ, ∀ᶠ p in Y.U.f, Plays (T := T) ⟨Y.A p,o,h,τ⟩ := by
  choose δ d td using trim h
  have ev : ∀ᶠ x in 𝓝[>] (0 : ℝ), ∀ j, x ≤ δ j :=
    eventually_all.mpr (fun j => mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (d j)))
  obtain ⟨x,xh,x0⟩ := (ev.and self_mem_nhdsWithin).exists
  obtain ⟨τ,small⟩ := priv o h x x0
  exact ⟨τ,small.mono fun p hx j => ⟨_,td j,
    awaits ⟨Y.A p,o,h,τ⟩ j (e.intro p) ((hx j).trans (xh j))⟩⟩

abbrev hall := face s.A.toVenue s.o (1/2) (s.h.core j)

def Tune (C : ℝ) : Prop :=
  ∀ N j d c w u, ∃ g,
    (hall s j).Sings (s.r N) (s.target N j d c) w u g ∧
    (∀ k, g k ≤ refrain T.d) ∧
    (d.1.val ≤ c.1.val + 1 →
      refrain T.d - g (s.C N c) ≤ 1000⁻¹ * (refrain T.d - g (s.D N d)) +
        C * Real.exp (-10 * c.1.val))

lemma concert (cap : s.A.Capital) (room : s.A.toVenue.HasRoom s.h)
    (far : Real.log 2 ≤ s.h.belt.lo) (ok : Plays s) {C} (tune : Tune s C) :
    s.Concert C := by
  refine ⟨room,?_,slope s q cap ok,?_⟩
  · intro j z hz
    have x : 2 ≤ Age.u z :=
      (Real.log_le_iff_le_exp (by norm_num)).mp (far.trans (s.h.belt_sub j hz).1.1.le)
    linarith
  intro _ N u hu
  choose g sing le hot using fun j d c w => tune N j d c w u
  have ready (j) : (hall s j).Regular := q.rayBus _ (by norm_num) (room.fits_core j)
  have praise j d c := cheers q.toGood (by norm_num : (0:ℝ) < 1/2) (room.fits_core j)
    q.measured (Probe.tour s q.toGood room N j d c) (sing j d c)
  have pay j d c (b : Bool) :
      Pic (fun w => refrain T.d - g j d c w (if b then s.C N c else s.D N d))
        (s.loss N u j d c b) :=
    ((ready j).const _).sub ((praise j d c).2 _)
  refine ⟨(Probe.bill s).plays q N _ hu, fun j d c => (praise j d c).1,
    spectral_ok s q ok N u hu,?_,?_⟩
  · intro j d c b
    exact (Pic.zero (ready j).thick).mono (pay j d c b)
      (fun w => sub_nonneg.mpr (le j d c w _))
  · intro j d c h
    rw [div_eq_inv_mul,mul_assoc _ C]
    exact (pay j d c true).mono (((pay j d c false).mul _).add ((ready j).const _))
      (fun w => hot j d c w h)

def Start (Y : Sky T) : Prop :=
  ∃ cut, ∀ o (h : Concertina T), cut ≤ h.belt.lo →
    ∀ τ, ∃ C, 0 ≤ C ∧ ∀ p, (Y.A p).toVenue.HasRoom h →
      Tune (T := T) ⟨Y.A p,o,h,τ⟩ C


omit q in
lemma chorus {Y : Sky T} (e : Entree Y) (priv : Y.Private) (start : Start Y) :
    Y.Chorus := by
  refine ⟨fun p o r => ((e.intro p).screen o _ r).1,
    fun p => fun o r => (e.intro p).leak_nn o _ r,?_⟩
  obtain ⟨cut,h⟩ := start
  refine ⟨max cut (Real.log 2),fun o v far => ?_⟩
  obtain ⟨τ,t⟩ := plays e priv o v
  obtain ⟨C,c,z⟩ := h o v (le_of_max_le_left far) τ
  refine ⟨τ,C,c,?_⟩
  filter_upwards [t,Y.fits e.toStable (some v.belt)] with p ok room
  exact concert _ (e.intro p) (e.capital p) room (le_of_max_le_right far) ok (z p room)

end Chorale
end OAI.NumberTheory.Langlands.BlochKato.SR.Show
