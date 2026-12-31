module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.PitchAPI
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import OAI.NumberTheory.Langlands.EN.GeoBasic
import OAI.NumberTheory.Langlands.EN.Solar
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.CubeOps
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Pad
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Sheet.Parts
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Screen
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Size
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Vocals

/-!
# From harmony to existence at monitors
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open EN Lab ArithmeticIntersections Meters LatticeModifications Period
open Real MeasureTheory _root_.Filter Topology

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {E : GField}
  {A : Lab finiteKit} {s : Scene ι E κ} {z : Watch s.Λ A}

namespace Arena

open Langlands

variable {V : Finset (Post E)} {D : Arena E} {J : Finset κ} {a : κ} {K C : ℝ}

def Sings (D : Arena E) (s : Scene ι E κ) (z : Watch s.Λ A) (x : State D.gen A)
    (j : Post E) :=
  ∀ t, 0 < t → D.send j t x = D.voice s z t j

variable [Panel] [D.Good] (ms : ∀ j ∈ V, s.Monitor z j.2) (nv : V.Nonempty)
include ms nv

def SingsTo (D : Arena E) (s : Scene ι E κ) (z : Watch s.Λ A)
    (V : Finset (Post E)) (x : State D.gen A) :=
  ∀ j ∈ V, D.Sings s z x j

lemma sings_closure :
    IsClosed {r | ∃ x, D.SingsTo (s.cube J r) z V x} := by
  apply IsSeqClosed.isClosed
  intro r b h hb
  choose x hx using h
  have c : CauchySeq x := by
    obtain ⟨j,hj⟩ := nv
    rw [Metric.cauchySeq_iff]
    intro ε he
    obtain ⟨δ,p,l⟩ := small_edge κ D.w he
    obtain ⟨n,hn⟩ := Metric.cauchySeq_iff.mp hb.cauchySeq δ p
    refine ⟨n,fun k hk m hm => lt_of_le_of_lt (Good.recognize j _ _ _ fun t ht => ?_) l⟩
    change dist (D.send j t (x k)) (D.send j t (x m)) ≤ _
    rw [hx k j hj t ht, hx m j hj t ht]
    exact D.voice_cube_dist _ (ms j hj) ht.le _ (hn _ hk _ hm).le
  obtain ⟨u,hu⟩ := cauchySeq_tendsto_of_complete c
  exact ⟨u, fun j hj t ht => tendsto_nhds_unique_of_eventuallyEq
    (((D.W.sun j).continuous A).continuousAt.tendsto.comp (tendsto_const_nhds.dilate hu))
    ((D.voice_cube_cont _ (ms j hj) ht J).continuousAt.tendsto.comp hb)
    (Eventually.of_forall fun n => hx n j hj t ht)⟩

omit nv in
lemma sing_zero (e : D.radius s = 0) : D.SingsTo s z V 0 ∧ D.price (0 : State D.gen A) = 0 := by
  refine ⟨fun j hj t ht => ?_, by simp [price, WorldLaw.height_zero]⟩
  have l := D.voice_size j (ms j hj) ht.le
  simpa [send,e] using (dist_comm _ _).trans l

variable [D.MinorLaw]

/-- The expected value of the fee bounds the cost of singing. -/
lemma sings_ensemble (σ M : ℝ) (he : D.radius s = σ) (hp : 0 < σ)
    (hm : ∀ t > 0, ∫ r, D.score (s.cube J r) z V t ≤ M) :
    ∃ x : Dice κ → State D.gen A, (∀ r, D.SingsTo (s.cube J r) z V (x r)) ∧
      ∫⁻ r, D.price (x r) ≤ ENNReal.ofReal (2*σ*M) := by
  have fan (r) : Fan (W := D.minor V) (D.vocals (s.cube J r) z V) σ := by
    rw [← he, ← D.radius_cube s J r]
    exact D.vocals_fan fun _ h => (ms _ h).cube J r
  let f (n : ℕ) r := ENNReal.ofReal (D.score (s.cube J r) z V (n+1))
  let g r := ⨆ n, f n r
  have mf (n) : Measurable (f n) :=
    (D.score_cube_cont ms (by positivity) J).measurable.ennreal_ofReal
  have mg : Measurable g := .iSup mf
  have ig : ∫⁻ r, g r ≤ ENNReal.ofReal M := by
    rw [lintegral_iSup mf (fun n k h r => ENNReal.ofReal_le_ofReal <|
      (fan r).mono (by positivity) (by gcongr))]
    refine iSup_le fun n => ?_
    have p : 0 < (n : ℝ) + 1 := by positivity
    exact (ofReal_integral_eq_lintegral_ofReal
      ((D.score_cube_cont ms p J).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      (Eventually.of_forall fun _ => D.score_nn ..)).ge.trans
      (ENNReal.ofReal_le_ofReal (hm _ p))

  have := nv.to_subtype
  have recovers (r) (h : g r < ⊤) : ∃ x, D.SingsTo (s.cube J r) z V x ∧
      D.price x ≤ ENNReal.ofReal (2*σ) * g r := by
    obtain ⟨x,i,k⟩ := (fan r).recover (B := (g r).toReal) (fun t ht => by
      obtain ⟨n,hn⟩ := exists_nat_gt t
      exact ((fan r).mono ht (show t ≤ (n : ℝ)+1 by linarith)).trans
        ((ENNReal.ofReal_le_iff_le_toReal h.ne).mp (le_iSup (fun n => f n r) n)))
      (fun i => D.wt_pos i)
    refine ⟨x,fun j hj => k ⟨j,hj⟩,?_⟩
    simpa [ENNReal.ofReal_mul (show 0 ≤ 2*σ by positivity), ENNReal.ofReal_toReal h.ne]
      using (D.price_le (x := x) (by positivity)).mpr i
  have dense : Dense {r | ∃ x, D.SingsTo (s.cube J r) z V x} :=
    Measure.dense_of_ae (μ := volume) <|
      (ae_lt_top mg (ig.trans_lt ENNReal.ofReal_lt_top).ne).mono fun r h =>
        let ⟨x,k,_⟩ := recovers r h
        ⟨x,k⟩
  have all (r) : ∃ x, D.SingsTo (s.cube J r) z V x ∧
      D.price x ≤ ENNReal.ofReal (2*σ) * g r := by
    rcases lt_or_eq_of_le (le_top (a := g r)) with h | h
    · exact recovers r h
    · obtain ⟨x,k⟩ := (sings_closure ms nv).closure_subset (dense r)
      rw [h, ENNReal.mul_top (by positivity)]
      exact ⟨x,k,le_top⟩
  choose x k i using all
  refine ⟨x,k,(lintegral_mono i).trans ?_⟩
  rw [lintegral_const_mul _ mg, ENNReal.ofReal_mul (show 0 ≤ 2*σ by positivity)]
  gcongr

variable (harm : D.Harmony K) (oct : D.Octaves s J a C) (fed : s.Fed z)

open Classical

include harm oct fed in
lemma ensemble {b d} (before : s.Before b) (size : s.Size z d) :
    ∃ x : Dice κ → State D.gen A,
      (∀ r, D.SingsTo (s.cube (insert a J) r) z V (x r)) ∧
      ∫⁻ r, D.price (x r) ≤ ENNReal.ofReal (2*K*C*d*exp b) := by
  rcases lt_or_eq_of_le (D.radius_nn (s := s)) with p | e
  · obtain ⟨x,k,h⟩ := sings_ensemble ms nv _ _ rfl p fun t ht =>
      (D.integral_score_pitch ms ht oct.out).ge.trans
        (harm oct p fed before size nv ms t ht)
    exact ⟨x,k,h.trans_eq (congrArg ENNReal.ofReal <| by field_simp)⟩
  · have y r := sing_zero (s := s.cube (insert a J) r) (fun _ h => (ms _ h).cube ..)
      ((D.radius_cube ..).trans e.symm)
    exact ⟨fun _ => 0,fun r => (y r).1, by simp [(y 0).2]⟩

include harm oct fed in
lemma can_sing (r) : ∃ x, D.SingsTo (s.cube (insert a J) r) z V x :=
  let ⟨_,h⟩ := (Set.finite_range s.S.hi).bddAbove
  let ⟨_,sz⟩ := s.size z
  let ⟨x,k,_⟩ := ensemble ms nv harm oct fed (fun i => h ⟨i,rfl⟩) sz
  ⟨x r,k r⟩

omit ms nv

section
omit [D.MinorLaw]

variable {i : Post E} {x : State D.gen A} {B : Lab finiteKit} {t : ℝ}

private lemma arpeggio (h : D.Sings s z x i) (m : s.Monitor z i.2) (ht : 0 < t) :
    D.Says s i z t (D.send i t x) := by
  rw [h t ht]
  exact D.voiced i m ht.le

private lemma cadence {w : Watch s.Λ B} {y : State D.gen (A.prod B)}
    (h : D.Sings s (z.join w) y i) (m : s.Monitor (z.join w) i.2)
    (ht : 0 < t) {v} (a : D.Says s i z t v) :
    Struck (D.send i t y) ∧ tap (D.send i t y) t = v ⊗ₑ anchor (D.loc i) B t := by
  obtain ⟨b,hb,hy⟩ := arpeggio h m ht
  have k := D.booth i m.1
  exact hy.cash ⟨w.view b, fun _ _ => Watch.join_view ..⟩ (k.low ht.le hb)
    ht.le (k.through_heard ht.le hb a)

private lemma bridge_vocal {w : Watch s.Λ B} {y : State D.gen (A.prod B)}
    (m : s.Monitor z i.2) (h : D.Sings s z x i)
    (hi : D.Sings s (z.join w) y i)
    {j} (mj : s.Monitor (z.join w) j.2) (hj : D.Sings s (z.join w) y j)
    (ev : s.Even z j.2) (ht : 0 < t) : D.Says s j z t (D.send j t x) := by
  have mi := m.mono (z.grows_join w)
  have low : LowAll y 0 :=
    D.reflects_low i fun _ hs =>
      let ⟨_,hb,hy⟩ := arpeggio hi mi hs
      hy.low ((D.booth i m.1).low hs.le hb)
  have returns : D.Returns x y :=
    D.return_at i low fun _ hs => cadence hi mi hs (arpeggio h m hs)
  have k := D.booth j mj.1
  obtain ⟨v,hv⟩ := k.spoken ht.le (k.rings_even ev ht.le)
  obtain ⟨p,e⟩ := cadence hj mj ht hv
  have eq := (tens_inj.mp (e.symm.trans (returns.exact j ht.le p))).1
  exact eq ▸ hv

omit [Panel] in
private lemma amplifier (s : Scene ι E κ) (j : Post E) (g : s.Good j.2) :
    ∃ (B : Lab finiteKit) (w : Watch s.Λ B), s.Monitor w j.2 := by
  obtain ⟨n,hn⟩ := s.exists_large_uniform 0
  let b := uniform j.1.val ι ^ n * s.Λ.fin j.1.val
  choose w hw using onto s.Λ b
  exact ⟨.ofFinite (Rel _ b),⟨w⟩,g,b,hn j.2 g,Watch.even_reps hw⟩

end

include harm oct

include fed in
lemma admit_ticket (r) {x} (i : Post E) (m : s.Monitor z i.2)
    (h : D.Sings (s.cube (insert a J) r) z x i) :
    D.Ticket (s.cube (insert a J) r) z x := by
  intro j g ev t ht
  have g' : s.Good j.2 := g.change s.S
  obtain ⟨B,w,mw⟩ := amplifier s j g'
  have mj := mw.mono (z.grows_join' _)
  obtain ⟨y,hy⟩ := can_sing (V := {i,j})
    (by simpa using And.intro (m.mono (z.grows_join w)) mj)
    (by simp) harm oct (fed.mono (z.grows_join w)) r
  exact bridge_vocal (m.cube ..) h (hy i (by simp)) (mj.cube ..) (hy j (by simp)) ev ht

lemma oct_seats (r) : D.Seats (s.cube (insert a J) r) := by
  intro A z f
  have f' : s.Fed z := f.adjust (S := s.S) rfl (fun i => by
    simp [Scene.cube, Scene.translate, Scene.change])
  obtain ⟨p,v,m⟩ := f'.monitor
  obtain ⟨x,hx⟩ := can_sing (V := {⟨p,v⟩}) (by simpa) (by simp) harm oct f' r
  exact ⟨x,admit_ticket harm oct f' r ⟨p,v⟩ m (hx _ (by simp))⟩

lemma harmony_crew : D.Crew s (insert a J) (2*K*C) where
  seats := oct_seats harm oct
  mean := by
    intro A z f b d hb size
    obtain ⟨p,v,m⟩ := f.monitor
    obtain ⟨x,hx,le⟩ := ensemble (V := {⟨p,v⟩}) (by simpa) (by simp) harm oct f hb size
    have e : D.row s (insert a J) z = x := funext fun r =>
      let fed' := f.cube (insert a J) r
      (D.seated (oct_seats harm oct r) fed').unique fed'
        (admit_ticket harm oct f r ⟨p,v⟩ m (hx _ _ (by simp)))
    rwa [e]

end Arena

open Classical

namespace Scene
variable {J : Finset κ} {a : κ}

lemma Free.tune (h : s.Free (insert a J)) (ha : a ∉ J) :
    (∀ᶠ x in atTop, (s.tune a x).Free J) ∧ (∀ᶠ x in atBot, (s.tune a x).Free J) := by
  obtain ⟨l,hl⟩ := (Set.finite_range s.S.lo).bddBelow
  obtain ⟨u,hu⟩ := (Set.finite_range s.S.hi).bddAbove
  have key (x : ℝ) (far : u+1-l ≤ x ∨ x ≤ l-u) : (s.tune a x).Free J := by
    intro r i j hi hij e
    have band {b} (n : b ≠ a) :
        ((s.tune a x).cube J r).S.band b = (s.cube (insert a J) r).S.band b := by
      simp [cube, translate, change, Scene.tune, Sheet.band, Sheet.translate, roll_apply,n]
    have sep {b} (n : b ≠ a) : Disjoint (((s.tune a x).cube J r).S.band a)
        (((s.tune a x).cube J r).S.band b) := by
      apply Set.disjoint_left.mpr
      simp [cube, translate, change, Scene.tune, Sheet.band, Sheet.translate, roll_apply,ha,n]
      have p : ∀ i, l ≤ s.S.lo i := fun i => hl ⟨i,rfl⟩
      have q : ∀ i, s.S.hi i ≤ u := fun i => hu ⟨i,rfl⟩
      split <;> rcases far with f | f <;> intros <;>
        linarith [p a, p b, q a, q b, (r b).property.1, (r b).property.2]
    by_cases ni : i = a
    · subst i
      exact sep (Ne.symm hij)
    by_cases nj : j = a
    · subst j
      exact (sep hij).symm
    rw [band ni,band nj]
    exact h r i j (by simp [ni,hi]) hij e
  exact ⟨(eventually_ge_atTop _).mono fun _ f => key _ (.inl f),
         (eventually_le_atBot _).mono fun _ f => key _ (.inr f)⟩

end Scene

namespace Arena

lemma HarmonyAPI.stage [Panel] {D : Arena E} [D.Good] [D.MinorLaw]
    (h : D.HarmonyAPI) (e : Scene.Key ι E) (initial : D.Stage (κ := κ) ∅ e) (J : Finset κ) :
    D.Stage J e := by
  obtain ⟨K,k,h⟩ := h
  induction J using Finset.induction with
  | empty => exact initial
  | @insert a J ha ih =>
    obtain ⟨C,c,f⟩ := ih
    refine ⟨2*K*C, one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) k) c, ?_⟩
    intro s hs free
    obtain ⟨hi,lo⟩ := free.tune ha
    exact harmony_crew h ⟨c,ha,hi.mono fun _ m => f _ hs m,lo.mono fun _ m => f _ hs m⟩

end Arena

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
