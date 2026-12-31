module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Show.Strings
import OAI.NumberTheory.Langlands.BlochKato.Tone.ToneBasic

/-!
# Temperature profile bounds (SR §§26,34)

Uniform bounds and distance formulas for single heat on block readings
or three jointly readable rows.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR.Show

open Analysis.Langlands

open EN Lab Cal _root_.MeasureTheory Filter
open scoped Topology GroupTheory.Langlands.FastLie

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K}
  {T : Screen B S} {a : T.R}


structure Cool (X : Geo finiteKit) {Y : Lab finiteKit} (t : Tone Y) (c : ℝ) : Prop where
  good : t.Good
  nonneg : 0 ≤ t
  temp (x y) : |t x y| ≤ c
  speed : dist (t.state X) 0 ≤ c

namespace Cool

variable {X : Geo finiteKit} {Y : Lab finiteKit} {t : Tone Y} {c : ℝ}

lemma mono (h : Cool X t c) {d} (l : c ≤ d) : Cool X t d :=
  ⟨h.good, h.nonneg, fun _ _ => (h.temp ..).trans l, h.speed.trans l⟩

lemma zero : Cool X (0 : Tone Y) 0 :=
  ⟨Tone.good_zero, le_rfl, fun _ _ => by simp, by simp⟩

end Cool

lemma single_abs {Y : Lab finiteKit} {W : Type} (f : Y → W) {c : ℝ}
    (hc : 0 ≤ c) (x y : Y) :
    |Tone.single f c x y| ≤ c := by
  unfold Tone.single
  split <;> simp [hc, abs_of_nonneg hc]


lemma single_nonneg {Y : Lab finiteKit} {W : Type} (f : Y → W) {c : ℝ}
    (hc : 0 ≤ c) : 0 ≤ Tone.single f c := by
  intro x y
  unfold Tone.single
  split
  · exact le_rfl
  exact hc

lemma single_zero {Y : Lab finiteKit} {W : Type} (f : Y → W) :
    Tone.single f 0 = 0 := by funext x y; simp [Tone.single]

section

variable {I : Type} [Fintype I]

private lemma multi (X : Geo finiteKit) (Y Z : ALab finiteKit) (read : I → Y → Z)
    (add : ∀ i x y, read i (x+y) = read i x + read i y)
    (onto : Function.Surjective fun x i => read i x) (rate : X.rate Z.lab = 1)
    (τ θ : I → Bool) {U V : Type} (f : Y.lab → U) (g : Y.lab → V)
    (fs : ∀ x y, f x = f y ↔ ∀ i, τ i → read i x = read i y)
    (gs : ∀ x y, g x = g y ↔ ∀ i, θ i → read i x = read i y)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (Tone.single f a).Good ∧
    dist ((Tone.single f a).state X) ((Tone.single g b).state X)^2 =
      ∑ i, ((if τ i then a else 0) - (if θ i then b else 0))^2 := by
  obtain ⟨W,p,e⟩ := splitReads Y Z read add onto
  rw [← partsTone p _ (Sum.elim τ (fun _ => false)) ha (fun _ => rfl) (by simp [fs,e]),
      ← partsTone p _ (Sum.elim θ (fun _ => false)) hb (fun _ => rfl) (by simp [gs,e])]
  constructor
  · exact Tone.good_ofParts ..
  rw [Tone.state_eq_flat, Tone.state_eq_flat, Tone.flat_dist_sq]
  simp [Fintype.sum_sum_type, rate]
  rfl

end


/-- A surjective additive row. -/
structure Pipe (Y Z : ALab finiteKit) (f : Y → Z) : Prop where
  add (x y) : f (x+y) = f x + f y
  onto : Function.Surjective f

abbrev Row (T : Screen B S) (i : T.I) (Y : ALab finiteKit) (f : Y → T.Block i) :=
  Pipe Y (Lane T i) f

abbrev hit (T : Screen B S) (i : T.I) (Y : ALab finiteKit) (f : Y → T.Block i) :=
  Tone.single (A := Y.lab) f

namespace Row

variable {i : T.I} {Y : ALab finiteKit} {f : Y → T.Block i}
    (r : Row T i Y f) (run : T.Running) {c d : ℝ}
include r run

private lemma hit_hit (hc : 0 ≤ c) (hd : 0 ≤ d) :
    (hit T i Y f c).Good ∧
    dist ((hit T i Y f c).state (T.E i).X) ((hit T i Y f d).state (T.E i).X)^2 = (c-d)^2 := by
  simpa using multi (T.E i).X Y (Lane T i) (fun _ : Unit => f)
    (fun _ => r.add) (fun y => by
      obtain ⟨x,h⟩ := r.onto (y ())
      exact ⟨x, funext fun _ => h⟩) (lane_rate run i)
    (fun _ => true) (fun _ => true) f f (by simp) (by simp) hc hd

lemma hit_dist (hc : 0 ≤ c) (hd : 0 ≤ d) :
    dist ((hit T i Y f c).state (T.E i).X) ((hit T i Y f d).state (T.E i).X) = |c-d| := by
  rw [← Real.sqrt_sq dist_nonneg, (r.hit_hit run hc hd).2, Real.sqrt_sq_eq_abs]


lemma hit_cool (hc : 0 ≤ c) : Cool (T.E i).X (hit T i Y f c) c :=
  ⟨(r.hit_hit run hc hc).1, single_nonneg _ hc, single_abs _ hc, by
    simpa [hit, single_zero, abs_of_nonneg hc] using (r.hit_dist run hc le_rfl).le⟩

end Row

/-- Stake or private-meter read with pivot tag. -/
lemma via (r : Render a) (i : T.I) (j : r.Tag)
    (f : T.reg i a → T.Block i)
    (add : ∀ x y, f (x+y) = f x + f y) :
    Row T i (r.full i) (fun x => r.channel i j x + f x.1) := by
  constructor
  · intro x y
    change (_ + _) + f (x.1+y.1) = _
    rw [add, add_add_add_comm]
  · intro y
    refine ⟨(0, fun k => (y - f 0) k.2), ?_⟩
    exact sub_add_cancel y (f 0)

abbrev Three (T : Screen B S) (i) :=
  (Lane T i).prod ((Lane T i).prod (Lane T i))

abbrev Trio (r : Render a) (d c j : r.Row) : Prop :=
  ∀ i z, Pipe (r.full i) (Three T i) (fun x => (d i z x, c i z x, j i z x))

namespace Trio
variable {r : Render a} {d c j : r.Row}
    (h : Trio r d c j) {u v : ℝ}
include h


lemma speed (run : T.Running) (hu : 0 ≤ u) (hv : 0 ≤ v) i z :
    (r.triad d c j u i z).Good ∧
    dist ((r.triad d c j u i z).state (T.E i).X)
      ((hit T i (r.full i) (c i z) v).state (T.E i).X)^2 = 2*u^2+(v-u)^2 := by
  let read : Fin 3 → r.full i → T.Block i := ![d i z, c i z, j i z]
  have add (k x y) : read k (x+y) = read k x + read k y := by
    have e := (h i z).add x y
    fin_cases k
    · exact congrArg Prod.fst e
    · exact congrArg (fun x => x.2.1) e
    · exact congrArg (fun x => x.2.2) e
  have onto : Function.Surjective fun x k => read k x := fun y => by
    obtain ⟨x,e⟩ := (h i z).onto (y 0,y 1,y 2)
    refine ⟨x, funext fun k => ?_⟩
    fin_cases k
    · exact congrArg Prod.fst e
    · exact congrArg (fun x => x.2.1) e
    · exact congrArg (fun x => x.2.2) e
  have g := multi (T.E i).X (r.full i) (Lane T i) read add onto (lane_rate run i)
    (fun _ => true) (fun k => decide (k = 1)) (fun x => (d i z x, c i z x, j i z x)) (c i z)
    (by simp [Fin.forall_fin_succ,read]) (by simp [read]) hu hv
  refine ⟨g.1, g.2.trans ?_⟩
  simp [Fin.sum_univ_succ]
  ring


lemma cool (run : T.Running) (hu : 0 ≤ u) i z :
    Cool (T.E i).X (r.triad d c j u i z) (2*u) := by
  obtain ⟨g,e⟩ := h.speed run hu le_rfl i z
  refine ⟨g, single_nonneg _ hu, fun x y => (single_abs _ hu x y).trans (by linarith), ?_⟩
  simp [hit, single_zero] at e
  apply le_of_sq_le_sq _ (by positivity)
  rw [e]; nlinarith

end Trio

lemma Launch.trio (s : Solo T) (N) j :
    Trio (s.r N) (s.dRow N) (s.cRow N) (s.rRow N j) := by
  intro i z
  constructor
  · intro x y
    exact Prod.ext (Launch.d_add ..) (Prod.ext (c_add ..) (Launch.launch_add s i _
      ((s.r N).take i (s.ν N j) x) ((s.r N).take i (s.ν N j) y)))
  · rintro ⟨d,c,r⟩
    obtain ⟨x,p,_,q,t⟩ := Launch.onto s (0,⟨0,N.pos⟩) j i z d 0 r c
    exact ⟨x, Prod.ext p (Prod.ext t q)⟩

lemma Probe.trio (s : Duet T) (N) j d c :
    Trio (s.r N) (s.dRow N d) (s.cRow N c) (s.rRow N j) := by
  intro i z
  constructor
  · intro x y
    exact Prod.ext (d_add ..) (Prod.ext (c_add ..) (Probe.padd s i _
      ((s.r N).take i (s.ν N j) x) ((s.r N).take i (s.ν N j) y)))
  · rintro ⟨p,q,r⟩
    obtain ⟨x,e,f,g⟩ := Probe.onto s d c j i z p q r
    exact ⟨x, Prod.ext e (Prod.ext f g)⟩


lemma meas_mark {A : Venue T} (v : A.Good) (i) {Ω : Type} [MeasurableSpace Ω]
    (f : T.Label i → Ω) :
    Measurable (fun z : A.Arm i => f (T.mark i z)) :=
  fun u _ => (B.C.surface S _).m_le _ _ (B.C.meas_mark S _ _ v.good (f ⁻¹' u))

lemma meas_record (T : Screen B S) (i) {Ω : Type} [MeasurableSpace Ω]
    (f : T.Label i → Ω) :
    Measurable (fun z => f (T.record i z)) :=
  fun u _ => ((isClosed_discrete (f ⁻¹' u)).preimage (B.C.continuous_record _)).measurableSet

private lemma phase_meas {A : Venue T} (v : A.Good) (i) {R}
    (h : A.fits (some R)) {Ω : Type} [MeasurableSpace Ω]
    (f : A.Face i → Ω)
    (via : ∀ z z' : A.Face i, T.mark i z.1 = T.mark i z'.1 →
      T.mark i z.2 = T.mark i z'.2 →
      T.record i (A.pose R i z) = T.record i (A.pose R i z') → f z = f z') :
    Measurable f := by
  let : MeasurableSpace (T.Label i) := ⊤
  let k (z : A.Face i) := (T.mark i z.1,T.mark i z.2,T.record i (A.pose R i z))
  have m : Measurable k :=
    ((meas_mark v i id).comp measurable_fst).prodMk
      (((meas_mark v i id).comp measurable_snd).prodMk
        ((meas_record T i id).comp (A.film_leg h i).measurable))
  intro u _
  convert m (k '' (f ⁻¹' u)).toFinite.measurableSet using 1

  refine Set.Subset.antisymm (Set.subset_preimage_image ..) ?_
  rintro z ⟨y,hy,e⟩
  simp only [k, Prod.mk.injEq] at e
  change f z ∈ u
  rw [← via _ _ e.1 e.2.1 e.2.2]
  exact hy

structure Tour (T : Screen B S) {Ω : T.I → Type} [∀ i, MeasurableSpace (Ω i)]
    {Y : T.I → Lab finiteKit} (t : ∀ i, Ω i → Tone (Y i)) : Prop where
  meas i : Measurable (t i)
  cool : ∃ c, 0 ≤ c ∧ ∀ i z, Cool (T.E i).X (t i z) c

lemma Tour.bdd {Ω : T.I → Type} [∀ i, MeasurableSpace (Ω i)]
    {Y : T.I → Lab finiteKit} {t : ∀ i, Ω i → Tone (Y i)} (h : Tour T t) i :
    ∃ c, ∀ z x y, |t i z x y| ≤ c := by
  obtain ⟨c,_,b⟩ := h.cool
  exact ⟨_, fun z => (b i z).temp⟩


lemma Launch.tour (s : Solo T) (v : s.A.toVenue.Good) (ha : 0 ≤ s.α)
    (r : s.A.toVenue.HasRoom s.h) N j : Tour T (s.target N j) where
  meas i := phase_meas v i (r.fits_core j) _ fun z z' d c l => by
    simp only [Solo.target, Render.triad, Solo.dRow, Solo.cRow, Render.cRow, Solo.rRow, d,c,l]
  cool := ⟨_, by positivity, (trio s N j).cool v.toRunning (by positivity)⟩

lemma Probe.tour (s : Duet T) (v : s.A.toVenue.Good)
    (r : s.A.toVenue.HasRoom s.h) N j d c : Tour T (s.target N j d c) where
  meas i := phase_meas v i (r.fits_core j) _ fun z z' D C L => by
    simp only [Duet.target, Render.triad, Duet.dRow, Duet.cRow, Render.dRow, Render.cRow, Duet.rRow,
      D,C,L]
  cool := by
    have t : 0 ≤ refrain T.d := by have := v.d_pos; unfold refrain; positivity
    exact ⟨_, by positivity, (trio s N j d c).cool v.toRunning t⟩


def Single (T : Screen B S) (i : T.I) (Y : ALab finiteKit) (t : Tone Y.lab) (c : ℝ) : Prop :=
  0 ≤ c ∧ ∃ f : Y → T.Block i, Row T i Y f ∧ t = hit T i Y f c

abbrev Paint (T : Screen B S) (a : T.R) (Ω : T.I → Type) :=
  ∀ i, Ω i → Tone (T.plus i a).lab

namespace Single

variable {i : T.I} {Y : ALab finiteKit} {t : Tone Y.lab} {c : ℝ}

lemma cool (s : Single T i Y t c) (run : T.Running) : Cool (T.E i).X t c := by
  obtain ⟨hc,f,h,rfl⟩ := s
  exact h.hit_cool run hc

lemma scale (s : Single T i Y t 1) (hc : 0 ≤ c) : Single T i Y (c • t) c := by
  obtain ⟨_,f,h,rfl⟩ := s
  exact ⟨hc,f,h,smul_one ..⟩

lemma big {t : Tone (T.plus i a).lab} (s : Single T i _ t c) (r : Render a) (tag : r.Tag) :
    Single T i (r.full i) (Tone.pull (r.take i tag) t) c := by
  obtain ⟨hc,f,h,rfl⟩ := s
  refine ⟨hc,f ∘ r.take i tag, ⟨fun x y => h.add (r.take i tag x) (r.take i tag y),
    h.onto.comp ?_⟩, rfl⟩
  intro y
  exact ⟨(y.1,fun k => y.2 k.2),rfl⟩

end Single


section

variable {Ω : T.I → Type} [∀ i, MeasurableSpace (Ω i)]

structure Badge (t : Paint T a Ω) (c : ∀ i, Ω i → ℝ) : Prop where
  temp i : Measurable (c i)
  meas i : Measurable (t i)
  cap : ∃ L, 0 ≤ L ∧ ∀ i z, c i z ≤ L
  count i z : Single T i _ (t i z) (c i z)

abbrev expand (t : Paint T a Ω) (r : Render a) (j : r.Tag) i (z : Ω i) : Tone (r.full i).lab :=
  Tone.pull (r.take i j) (t i z)

namespace Badge
variable {t : Paint T a Ω} {c : ∀ i, Ω i → ℝ} (b : Badge t c) (run : T.Running)
include b run

lemma cool (i z) : Cool (T.E i).X (t i z) (c i z) := (b.count ..).cool run

lemma tour : Tour T t := by
  obtain ⟨L,h,k⟩ := b.cap
  exact ⟨b.meas, L,h, fun i z => (b.cool run ..).mono (k i z)⟩

lemma big (r : Render a) (j : r.Tag) : Tour T (expand t r j) := by
  obtain ⟨L,h,k⟩ := b.cap
  refine ⟨fun i => ?_, L,h, fun i z => (((b.count ..).big r j).cool run).mono (k i z)⟩
  exact Measurable.of_eval fun x => Measurable.of_eval fun y =>
    (measurable_pi_apply (r.take i j y)).comp ((measurable_pi_apply (r.take i j x)).comp (b.meas i))

end Badge

end


section
variable (A : Venue T) (o : Bool) (a : T.R)

abbrev stakeTone : Paint T a A.Arm := fun i z => A.stake o a i (T.mark i z)

lemma front_row (i : T.I) (g) :
    Row T i (T.plus i a) (fun x => x.2 + blockRead (B := B) (A.read o i g) x.1.1) := by
  constructor
  · intro x y
    change x.2 + y.2 + blockRead (B := B) _ (x.1.1+y.1.1) = _
    rw [read_add, add_add_add_comm]
  · intro y
    exact ⟨(0,y), by simp [read_zero]⟩

lemma stake_single i g : Single T i (T.plus i a) (A.stake o a i g) A.s.d :=
  ⟨A.s.dpos.le, _, front_row .., rfl⟩

lemma stake_badge (v : A.Good) : Badge (stakeTone A o a) (fun _ _ => A.s.d) :=
  ⟨fun _ => measurable_const, fun i => meas_mark v i _,
    ⟨_,A.s.dpos.le,fun _ _ => le_rfl⟩, fun _ _ => stake_single ..⟩

end

section
variable {A : Arena T} {o v : Bool} {x : ℝ} {h : Harvest T.music v x}
    {P : Poster A o a h}

abbrev Tapes (T : Screen B S) (i : T.I) := TimeGroup (T.Gr i)
abbrev filmAge (T : Screen B S) (f : Age B.C.base.G) i (z : Tapes T i) := f (T.blur i z)

abbrev tine (t : Brush T (T.plus · a)) (f : Age B.C.base.G) : Paint T a (Tapes T) :=
  fun i z => filmAge T f i z • t i (T.record i z)


lemma meas_filmAge (T : Screen B S) (f : Age B.C.base.G) i :
    Measurable (filmAge T f i) :=
  f.measurable.comp (B.C.blur _).continuous.measurable

lemma tine_badge {t : Brush T (T.plus · a)} {f : Age B.C.base.G}
    (row : ∀ i g, Single T i (T.plus i a) (t i g) 1) (hf : 0 ≤ f) :
    Badge (tine t f) (filmAge T f) where
  temp := meas_filmAge T f
  meas i := Measurable.of_eval fun x => Measurable.of_eval fun y =>
    (meas_filmAge T f i).mul (meas_record T i fun g => t i g x y)
  cap := by
    obtain ⟨c,b⟩ := f.bounded
    exact ⟨max 0 c,le_max_left ..,fun _ _ => (le_trans (le_abs_self _) (b _)).trans (le_max_right ..)⟩
  count _ _ := (row ..).scale (hf _)


/-- Requirements on the tones of the poster. -/
structure Bill (P : Poster A o a h) : Prop where
  axis i g : (P.axis i g).Good
  spread N : ∃ L, 0 ≤ L ∧ ∀ i g,
    Cool (T.E i).X ((P.run N).spread i (P.axis i) g) L
  leg i g : Single T i (T.plus i a) (P.leg i g) 1

abbrev noteLeg (P : Poster A o a h) (j) := tine P.leg (h.pod j).f
abbrev sizeLeg (h : Harvest T.music v x) (j) := filmAge T (h.pod j).f

lemma Bill.badge (b : Bill P) j : Badge (noteLeg P j) (sizeLeg h j) :=
  tine_badge b.leg (h.pod j).tile.nonneg

abbrev bigLeg (P : Poster A o a h) N j :=
  expand (noteLeg P j) (P.run N) ((P.run N).priv j)


abbrev chordTone (r : Render a) b k i (z : r.A.Arm i) := r.axis i b k (T.mark i z)

lemma Bill.tour (b : Bill P) (v : A.toVenue.Good) N side k :
    Tour T (chordTone (P.run N) side k) := by
  rcases k with j|fill
  · exact (stake_badge A.toVenue (o ^^ side) _ v).big v.toRunning (P.run N)
      ((P.run N).stake side j)
  refine ⟨fun i => meas_mark v i _, ?_⟩
  rcases fill with _|_
  · exact ⟨0, le_rfl, fun _ _ => Cool.zero⟩
  rcases side with _|_
  · obtain ⟨L,l,w⟩ := b.spread N
    exact ⟨_,l,fun _ _ => w ..⟩
  exact ⟨0, le_rfl, fun _ _ => Cool.zero⟩

end

namespace Launch
variable (s : Solo T)

lemma read (i g) : Row T i (T.plus i s.kit) (s.read i g) := by
  refine ⟨launch_add s i g, fun y => ?_⟩
  refine ⟨(0,y-(T.tilde i s.o g 0 + 0)), ?_⟩
  exact add_sub_cancel ..

abbrev d (i) (g : T.Label i) (x : T.reg i s.kit) : T.Block i :=
  blockRead (B := B) (s.A.read s.o i g) x.1 + x.2

lemma d_row (i g) : Row T i (T.reg i s.kit) (d s i g) := by
  constructor
  · intro x y
    change blockRead (B := B) _ (x.1+y.1) + (x.2+y.2) = _
    rw [read_add, add_add_add_comm]
  · intro y
    exact ⟨(0,y), by simp [d,read_zero]⟩


lemma bill (run : T.Running) (ha : 0 ≤ s.α) : Bill s.poster where
  axis i g := ((d_row s i g).hit_cool run ha).good
  spread N := by
    refine ⟨_,ha,fun i g => ?_⟩
    let Y := (s.r N).full i
    have h : Row T i Y (fun x => d s i g x.1) :=
      ⟨fun x y => (d_row s i g).add x.1 y.1,
        (d_row s i g).onto.comp (fun x => ⟨(x,0),rfl⟩)⟩
    change Cool _ ((Tone.single (A := (T.reg i s.kit).lab) (d s i g) s.α).product 0) _
    rw [carry _ ha]
    exact h.hit_cool run ha
  leg i g := ⟨zero_le_one,_, read s i g, rfl⟩

end Launch

namespace Probe

variable (s : Duet T)

lemma read (i g) : Row T i (T.plus i T.nil) (s.read i g) := by
  refine ⟨padd s i g, fun y => ?_⟩
  exact ⟨(0,y-(T.twist i false B.d g • T.O i s.o g 0)), sub_add_cancel ..⟩

lemma bill : Bill s.poster where
  axis _ _ := Tone.good_zero
  spread N := by
    refine ⟨0, le_rfl, fun i g => ?_⟩
    change Cool _ ((0 : Tone _).product 0) _
    have z (U V : Lab finiteKit) : (0 : Tone U).product (0 : Tone V) = 0 := by
      funext x y
      unfold Tone.product
      split <;> simp_all
    rw [z]
    exact Cool.zero
  leg i g := ⟨zero_le_one,_, read s i g, rfl⟩

end Probe

end OAI.NumberTheory.Langlands.BlochKato.SR.Show
