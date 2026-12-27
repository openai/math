module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Loops.Lights
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model.BoxWash
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx.Ramp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.BoxPrice

/-!
# Emissions from detector-preserving shears
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Loops

open MeasureTheory _root_.Filter Filter Topology Model Approx

variable {p : Nat.Primes} {D E : Type}

def Tint (P : Gaze (CPlus p) D) (X : Reel Temp (CPlus p) D) : Prop :=
  ∃ c : ℝ, ∃ Y, X = Y * coin c ∧ Detector P Y

variable {P : Gaze (CPlus p) D} {Q : Gaze (CPlus p) E}
  {X : Reel Temp (CPlus p) D} {Y : Reel Temp (CPlus p) E}

lemma Tint.tensor (h : Tint P X) (k : Tint Q Y) :
    Tint (P.pull Prod.fst ⊓ Q.pull Prod.snd) (Reel.pull Prod.fst X * Reel.pull Prod.snd Y) := by
  obtain ⟨_,_,rfl,h⟩ := h
  obtain ⟨_,_,rfl,k⟩ := k
  rw [map_mul,map_mul,pull_coin,pull_coin,coin_pair]
  exact ⟨_,_,rfl,(h.pull _).mul (k.pull _)⟩

lemma Tint.copy (h : Tint P X) (I : Type) [Fintype I] :
    Tint (⨅ i, P.pull (fun u : I → D => u i)) (∏ i, Reel.pull (fun u => u i) X) := by
  obtain ⟨_,_,rfl,h⟩ := h
  simp only [map_mul,pull_coin,Finset.prod_mul_distrib,Finset.prod_const,← coin_nsmul]
  exact ⟨_,_,rfl,Detector.prod_univ (fun _ => h.pull _)⟩

variable {x : Loop (CPlus p) D} {y : Loop (CPlus p) E}

lemma meet_tint {z : Loop (CPlus p) D} {R} {a : ℝ}
    (h : z.reel R = X * coin a) (H) :
    x.meet z R H = (x.meet 0 R H * coin a) * Reel.shift (fun _ => H • (east:Base)) X := by
  have g : z.reel R * Reel.record 0 id = z.reel R :=
    funext fun _ => (z.holds R _).mul_record
  unfold Loop.meet
  rw [← g,h,Loop.reel_zero,map_mul,map_mul,shift_coin]
  ac_rfl

lemma tint_fix [Finite D] [Nonempty D]
    (e : Equiv.Perm D) (hx : x.Act)
    (h : ∀ R, ∃ P, Tint P (x.reel R) ∧ P.pull e = P) :
    x.Earn (x.pull e) 0 := by
  refine hx.self.of_price fun R H hH s pr => ?_
  obtain ⟨_,_,_,al⟩ := hx.left
  obtain ⟨_,base,_⟩ := al R
  obtain ⟨P,⟨a,Z,hz,d⟩,fix⟩ := h R
  have hz' : (x.pull e).reel R = Reel.pull e Z * coin a := by
    rw [Loop.reel_pull,hz,map_mul,pull_coin]
  rw [meet_tint hz H] at pr
  rw [meet_tint hz' H]
  have d' := d.pull e
  rw [fix] at d'
  intro ι l
  specialize pr l
  rw [map_mul,Reel.reindex_shift,← Zoom.play_id] at pr ⊢
  have good := ((base H hH).cash a l).1
  have held : l.Holds (Reel.reindex l.t (x.meet 0 R H * coin a))
      (locs fun _ => H • (east:Base)) id := by

    rw [Loop.meet,Loop.reel_zero,Reel.shift_record_zero,mul_comm (x.reel R),map_mul,map_mul,
      Reel.reindex_record]
    exact ((Zoom.holds_record ..).mul _).mul _
  exact ⟨d'.good good held,(d'.press_eq d good held).trans pr.2⟩

def inked [AddCommGroup E] (T : Tests p E ℝ) :=
  (lift T).gaze default (first p)

lemma tint_link [Finite D] [Nonempty D] [Finite E] [AddCommGroup E]
    (hx : x.Act) (hy : y.Act)
    (f : D → E)
    (h : ∀ R, ∃ T, Tint ((inked T).pull f) (x.reel R) ∧ Tint (inked T) (y.reel R)) :
    Link x y f := by
  refine tint_fix _ (hx.tensor hy) fun R => ?_
  obtain ⟨T,a,b⟩ := h R
  refine ⟨_,a.tensor b,?_⟩
  let u : D × E → E := fun z => f z.1
  let v : D × E → E := Prod.snd
  change (inked T).pull u ⊓ (inked T).pull (v + -u) =
         (inked T).pull u ⊓ (inked T).pull v
  apply le_antisymm
  · refine le_inf inf_le_left ?_
    conv_rhs => rw [show v = u + (v + -u) by abel]
    exact Tests.gaze_add _ _ _ _ _
  · exact le_inf inf_le_left (le_trans (le_inf inf_le_right
      (inf_le_left.trans (Tests.gaze_le_neg _ _ _ _))) (Tests.gaze_add _ _ _ _ _))

open P2

/-- The tent band. -/
def panel (B : FreqBox) (R : ℕ+) : Ramp B where
  ψ := tent R B.a B.b
  continuous := tent_continuous ..
  nonneg _ := Tent.nn _
  le _ h := (Tent.le _).trans (max_le le_rfl h)
  off _ := Tent.off _

lemma panel_hits (B : FreqBox) (r) (h : r ∈ Set.Ioo B.a B.b) :
    ∀ᶠ R in atTop, (panel B R).ψ r = r := by
  simpa only [panel,posPart_of_nonneg (B.a_pos.trans h.1).le] using Tent.eventually h

lemma sharpens (B : FreqBox) : Sharpens (panel B) :=
  fun r h => tendsto_const_nhds.congr' ((panel_hits B r h).mono fun _ e => e.symm)

variable {K : Type} [Field K] [NumberField K]

lemma read_injective (M : ℕ) [NeZero M] : Function.Injective (readLetter K M) :=
  Function.LeftInverse.injective (stamp_readLetter K M)

structure Frame (p : Nat.Primes) (K : Type) [Field K] where
  B : FreqBox
  τ : K →+* CPlus p
  m : ℕ

namespace Frame

variable (F : Frame p K) {M : ℕ}

def box (e : Axis) : BoxShape p K where
  shell := ⟨e,F.B.a,F.B.a_pos⟩
  page := default
  σ := F.τ
  m := F.m

abbrev pane (R : ℕ+) := panel F.B R
abbrev curve (L : ℝ) (R : ℕ+) (r : ℝ) := L * (F.pane R).ψ r

abbrev flag (e : Axis) (L : ℝ) (R : ℕ+) :=
  Stain.branch fun q => F.curve L R (horizontal e q)

/-- Detector condition for every rotation, without cash, as in TrailsBand. -/
def Lit (L : ℝ) (R : ℕ+) (X : Reel Temp (CPlus p) (Letter K M)) : Prop :=
  ∀ Q : Turn, BoxOp (F.box (Approx.turn Q north)) (readLetter K M)
    (turn Q X) 0 (F.flag (Approx.turn Q north) L R)

def collar : Collar p := ⟨F.B.a,F.B.a_pos⟩

def credit (L : ℝ) (R : ℕ+) : ℝ :=
  -(F.m * L / 2 * ∫ r, (F.pane R).ψ r ∂F.collar.radial)

def Ready (L : ℝ) (x : Loop (CPlus p) (Letter K M)) : Prop :=
  ∀ R, ∃ X, F.Lit L R X ∧ x.reel R = X * coin (F.credit L R)

lemma turn_record (Q : Turn) :
    turn Q (Reel.record 0 id : Reel Temp (CPlus p) D) = Reel.record 0 id := by
  have : Space.map Q (0:Point) = 0 := by
    change (Q 0).place = _
    rw [Q.map_zero]; rfl
  unfold turn
  rw [Reel.map_record]
  simp [this]; rfl

lemma ready_zero [NeZero M] : F.Ready (M:=M) 0 0 := by
  intro R
  refine ⟨Reel.record 0 id, ?_, by simp [credit]⟩
  intro Q
  rw [turn_record]
  unfold flag
  simp only [curve,zero_mul]
  exact BoxOp.record_zero (read_injective M)

abbrev wash := Wash.basic F.τ
abbrev nib (k) := F.wash.chalk F.m k

variable (k : ℕ) (L : ℝ) (R : ℕ+)

def filterSet : Tests p (Letter K ((p:ℕ)^k)) ℝ where
  ι := Idx K
  row := washRow (F.nib k) k
  threshold _ := F.curve L R

abbrev peek (e : Axis) :=
  ((F.filterSet k L R).reindex (horizontal (F.box e).shell.axis)).gaze (F.box e).page (F.box e).shell

lemma bubbly (h : 0 ≤ L) : Bubbly (F.filterSet k L R) :=
  fun _ => (Tent.profile R F.B.a_pos).mul h

omit [NumberField K] in
lemma curve_off (r) (h : r ∉ Set.Ioo F.B.a F.B.b) :
    F.curve L R r = 0 := by rw [curve,(F.pane R).off r h,mul_zero]

lemma fits (e : Axis) : Fits (F.filterSet k L R) (F.box e).shell := by
  intro i r h
  refine (F.curve_off L R r ?_).le
  intro g; apply h
  rw [abs_of_pos (F.B.a_pos.trans g.1)]
  exact ⟨g.1,g.2.trans (F.B.b_lt p)⟩

omit [NumberField K] in
lemma curve_range (pos : 0 ≤ L) (r) :
    F.curve L R r ∈ Set.Icc 0 (L * F.B.b) :=
  ⟨mul_nonneg pos ((F.pane R).nonneg _), mul_le_mul_of_nonneg_left
    ((Tent.bound R).trans (max_le le_rfl F.B.b_pos.le)) pos⟩

omit [NumberField K] in
lemma curve_continuous : Continuous (F.curve L R) :=
  continuous_const.mul (F.pane R).continuous

abbrev decode (p : Nat.Primes) (k : ℕ) (x : Letter K M) :=
  stamp K ((p:ℕ)^k) (readLetter K M x)

lemma peek_eq (e : Axis) :
    F.peek k L R e =
      (washOne (F.nib k) k (fun q => F.curve L R (horizontal e q))).gaze (F.box e).page (F.box e).shell := by
  unfold peek
  exact congrArg (fun T : Etch p (Letter K ((p:ℕ)^k)) => T.gaze (F.box e).page (F.box e).shell) rfl

lemma lit [NeZero M] (pos : 0 ≤ L) (dip : L * F.B.b ≤ maxDip p F.m k)
    {Y} (h : Calls (F.filterSet k L R) Y) :
    F.Lit (M:=M) L R (Reel.record 0 id * Reel.pull (decode p k) Y) := by
  intro Q
  let e := Approx.turn Q north
  let f := fun q => F.curve L R (horizontal e q)
  have hc : Continuous f := (F.curve_continuous L R).comp (by fun_prop)
  have hb (q) : f q ∈ Set.Icc 0 (L * F.B.b) := F.curve_range L R pos _
  have eq : (F.peek k L R e).pull (stamp K _) = (F.box e).gaze id f := by
    simp only [peek_eq]
    exact washOne_pull (Wash.chalk_basic F.τ F.m k) (fun q _ => (hb q).2.trans dip)
  have call : Detector (F.peek k L R e) (turn Q Y) :=
    h Q _ _ (F.fits k L R e) rfl
  have stamp := call.pull (stamp K _)
  rw [eq] at stamp
  have read := stamp.pull (readLetter K M)
  rw [BoxShape.gaze_pull,Reel.pull_pull] at read
  rw [map_mul,turn_record,turn,← Reel.pull_map]
  exact BoxOp.branch (read_injective M) read
    (hc.lowerSemicontinuous.lowerSemicontinuousOn _) (fun q _ => hb q)
    ((integrable_const (L*F.B.b)).mono' hc.aestronglyMeasurable (.of_forall fun q =>
      (Real.norm_of_nonneg (hb q).1).le.trans (hb q).2))

abbrev view :=
  (lift (F.filterSet k L R)).gaze default (F.box north).shell

lemma detect {Y} (h : Calls (F.filterSet k L R) Y) :
    Detector (F.view k L R) Y :=
  h.base _ (F.box north).shell (F.fits k L R north) rfl

variable (I : Type) [Fintype I]

abbrev tests := wet (F.nib k) k I F.B (F.curve L R)

lemma dim (pos : 0 ≤ L) : (F.tests k L R I).Dim := by
  intro j r hr
  simp only [tests,wet,curve]
  have h := stretch_pos p j.1
  apply div_nonpos_of_nonpos_of_nonneg _ h.le
  exact mul_nonpos_of_nonneg_of_nonpos pos ((Tent.le R).trans
    (max_le (mul_nonpos_of_nonneg_of_nonpos h.le hr) le_rfl))

lemma ribbon (pos : 0 ≤ L) : (F.tests k L R I).Ribbon L := by
  refine ⟨pos,?_,?_⟩
  · intro j
    simp only [tests,wet]
    exact ((F.curve_continuous L R).comp (continuous_const.mul continuous_id)).measurable.div_const _
  intro j r hr
  simp only [tests,wet,curve]
  have h := stretch_pos p j.1
  rw [div_le_iff₀ h,mul_assoc,mul_comm r]
  exact mul_le_mul_of_nonneg_left ((F.pane R).le _ (mul_pos h (belt_pos p hr)).le) pos

lemma nice : (lift (F.tests k L R I)).Nice (first p) :=
  wet_nice (F.curve_continuous L R) north

private lemma fold_aux (s : Shell p) (e : Axis) (a : s.a = F.B.a)
    (he : s.axis = e) :
    ((F.tests k L R I).reindex (horizontal e)).gaze default (.std p e) =
      ⨅ i, (((F.filterSet k L R).reindex (horizontal e)).gaze default s).pull
        (fun u => u i) := by
  subst e
  exact (wet_gaze a (F.curve_off L R)).trans washTests_gaze

lemma fold :
    inked (F.tests k L R I) = ⨅ i, (F.view k L R).pull (fun u => u i) :=
  F.fold_aux k L R I _ _ rfl rfl

abbrev tile (t) := (F.wash.stencil F.B F.m k I).layer t

lemma stabilizes (s t : ℝ) :
    Tests.Stabilizes atTop (fun R => F.tests k (s*t) R I) ((F.tile k I t).tests s) :=
  F.wash.wet_stabilizes F.B F.m k I (F.curve_off _) fun r hr =>
    (panel_hits F.B r hr).mono fun _ => congrArg _

lemma screen (pos : 0 ≤ L) :
    ∃ Y, Close Y ∧ Detector (inked (F.tests k L R I)) Y := by
  obtain ⟨_,c,h⟩ := (F.bubbly k L R pos).exists_detect
  rw [fold]
  exact ⟨_, Close.prod fun _ _ => c.pull _,
    Detector.prod_univ fun _ => (F.detect k L R h).pull _⟩

lemma page_loop {s t : ℝ} (pos : 0 ≤ s*t) :
    ∃ y, Portrays y s (F.tile k I t) ∧
      ∀ R, Tint (inked (F.tests k (s*t) R I)) (y.reel R) := by
  choose Y c h using fun R => F.screen k _ R I pos
  refine ⟨tack Y c (fun R => -(F.tests k (s*t) R I).bill / 2), ?_,
    fun R => ⟨_,_,rfl,(h R).add_record _⟩⟩
  exact ⟨_, s*t, fun R => ⟨F.ribbon k _ R I pos,F.dim k _ R I pos,F.nice k _ R I,
    _,rfl,h R⟩, F.stabilizes k I s t⟩

variable [NeZero M]

abbrev readPage (p : Nat.Primes) (k : ℕ) (x : Letters K I M) :=
  fun i => decode p k (x i)

lemma box_loop (pos : 0 ≤ L) (dip : L * F.B.b ≤ maxDip p F.m k) :
    ∃ x, F.Ready (M:=M) L x ∧
      ∀ R, Tint ((F.view k L R).pull (decode p k)) (x.reel R) := by
  choose Y c h using fun R => (F.bubbly k L R pos).exists_detect
  exact ⟨tack _ (fun R => (c R).pull (decode p k)) (F.credit L),
    fun R => ⟨_,F.lit k L R pos dip (h R),rfl⟩,
    fun R => ⟨_,_,rfl,((F.detect k L R (h R)).pull _).add_record _⟩⟩

/-- Compatible pair of loops: box single slot; digit whole page.
The box links to digits after assembly. -/
lemma duet {s t : ℝ} (pos : 0 ≤ s*t) (dip : s*t * F.B.b ≤ maxDip p F.m k) :
    ∃ x, F.Ready (M:=M) (s*t) x ∧
      ∃ y, Portrays y s (F.tile k I t) ∧
        ((Loop.pi (fun _ : I => x)).Act → y.Act →
          Link (Loop.pi (fun _ => x)) y (readPage I p k)) := by
  obtain ⟨x,a,hx⟩ := F.box_loop (M:=M) k _ pos dip
  obtain ⟨y,b,hy⟩ := F.page_loop k I pos
  refine ⟨x,a,y,b,fun u v => tint_link u v _ fun R => ⟨_,?_,hy R⟩⟩
  rw [fold,Gaze.iInf_pull,Loop.reel_pi]
  exact (hx R).copy I

end Frame
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Loops
