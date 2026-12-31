module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.Cauchy.ShortGeometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.Key

/-!
Through solve at the center: the Cauchy lift, preserving low width.
Used for probe and evidence solves as well as synthetic constraints.
All solves in pen coordinates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.Cauchy

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped XPay

section

open Filter ZoomCalc
open Function (update)
open scoped Matrix ComplexConjugate ZoomCalc.Tablet FastAdd

variable [Zoom] {k w d p : ℝ} {G : Rest} {l : Label} {f g : MF}

theorem ruler_update (h : Ruler g) (X x) :
    g (update X 2 x) = g (update X 2 0) + x • Dx g (update X 2 0) := by
  simpa only [Function.update_idem] using h (update X 2 0) (Function.update_self ..) x

theorem ruler_dx (h : Ruler g) (X x) :
    Dx g (update X 2 x) = Dx g (update X 2 0) := by
  apply HasDifZ.difZ
  rw [← normal_hasDifZ_iff, funext (ruler_update h X)]
  simpa only [one_smul, smul_zero, add_zero, zero_add] using
    (HasDifZ.const (g (update X 2 0))).add
      ((HasDifZ.id (x := x) (v := 1)).smul (HasDifZ.const (Dx g (update X 2 0))))

theorem ruler_dd (h : Ruler g) : Dx (Dx g) = 0 := by
  funext X
  rw [← Function.update_eq_self 2 X]
  apply HasDifZ.difZ
  rw [← normal_hasDifZ_iff, funext (ruler_dx h X)]
  exact HasDifZ.const _

theorem tube_fix {A : Type} [Arcs A] {h : K4 → A}
    {m z} {x} (hh : Tube 1 m w x z h) (t z') :
    Tube 1 m w t z' (fun X => h (update X 2 x)) := by
  intro X a ha ma
  apply hh X (arc_update ha 2 (.const x))
  intro u hu
  obtain ⟨b,c,-,e⟩ := ma hu
  rw [shadowBox, Set.mem_ofPred_eq]
  rw [slope_one]
  exact ⟨b,c,mem_disc_self, e⟩

theorem ruler_tube (h : Ruler g) (u : UniformZ w g) (t z) :
    Tube 1 w w t z g := by
  have a (x) : Tube 1 w w t z (fun X => g (update X 2 x)) :=
    tube_fix (tube_one_of_disc (fun X _ => u.hol X) le_rfl le_rfl le_rfl) t z
  apply ((a 0).add ((Tube.coord 2).smul ((a 1).sub (a 0)))).congr
  intro X _
  rw [Pi.add_apply, Pi.sub_apply, ruler_update h X 1, add_sub_cancel_left,
    one_smul, ← ruler_update h, Function.update_eq_self]

structure Force (l : Label) (w z : ℝ) (f : MF) : Prop where
  reg : Reg f
  flo : Flo l f
  sym : SymF f
  shell : Shell w z f

theorem Force.zero {z} : Force l w z 0 :=
  ⟨.zero,.zero,.zero, fun _ _ => .const 0⟩

structure Casing (G : Rest) (l : Label) (k w d : ℝ) (f g : MF) : Prop where
  air : Air G l k w
  wd : w < d
  force : Force l w (d-k) f
  normal : NormalF g
  ruler : Ruler g
  uniform : UniformZ w g
  flo : Flo l g

abbrev center (k w d) := channel 1 0 k w d (d-k)

/-- The through solve. The extra crop on the driving term allows it to be specified
globally, without artificial support requirements. Width `w` is a proof artifact;
the construction is independent of it. -/
def through (k w d : ℝ) (G : Rest) (f g : MF) : MF :=
  let D := center k w d
  D.solve (bow (d-k)) G (D.crop (bow (d-k)) f) g

theorem through_width (k w w' d G f g) : through k w d G f g = through k w' d G f g := rfl

namespace Casing

variable (c : Casing G l k w d f g)
include c

local notation "D" => (center k w d)
local notation "χ" => (bow (d-k))
local notation "h" => (through k w d G f g)

theorem seed : (D).Seed l g :=
  ⟨⟨.of_uniform c.uniform,c.flo,c.normal.sym,fun _ => ruler_tube c.ruler c.uniform _ _⟩,
    c.normal,ruler_dd c.ruler⟩

variable [ProfileTheory] [ArcTheory] [ElemTheory]

theorem launch : (D).Launch χ 0 G l :=
  c.air.launch_bow (.one c.air.width) .zero c.wd le_rfl

theorem pack : (D).Pack l ((D).crop χ f) :=
  c.launch.crop_pack
    ⟨c.force.reg,c.force.flo,c.force.sym,fun t =>
      (shell_iff.mp c.force.shell t).tube (.one c.air.width) c.force.flo c.air.b' c.air.q'⟩

variable [TransferTheory] [FilterTheory] [IntegrationTheory] [GenericTheory] [Surface]

theorem load : (D).Load l h := c.launch.solve_load c.pack c.seed

theorem profile : Profile l h := c.load.profile c.launch.valid

theorem support : Function.support h ⊆ bank (d-k) := fun X hx => by
  have hh : Price (d-k) (slope 1 X) := c.load.support hx
  rwa [slope_one] at hh

theorem tube (t) : Tube 1 w w t (d-k) h := c.load.wide _

theorem shell : Shell w (d-k) h :=
  shell_iff.mpr fun t => (c.tube t).cone (.one c.air.width)

/-- Any width to the right of angular and radial widths. -/
theorem uniform_h {p} (wp : w ≤ p) (zp : d-k ≤ p) : UniformZ p h :=
  ⟨c.load.reg.lifts,fun X => (c.tube (X 2)).hol_disc_one wp wp zp mem_disc_self⟩

theorem plateau {X} (hx : High (d-k) (X 2)) :
    keepOff 2 (G.L h) X = keepOff 2 f X ∧
    (X 2 = 0 → h X = g X ∧ Dx h X = Dx g X) := by
  have hx' : High (d-k) (slope 1 X) := (slope_one X).symm ▸ hx
  have e := c.launch.plateau c.pack c.seed
    (((Grid.one c.air.width).eventually_pitch X (d-k)).mono fun Y hy =>
      bow_one (by simpa using High.add hy hx'))
  refine ⟨e.1.trans ?_,fun hi => e.2 ((slope_one X).trans hi)⟩
  have eq : (D).crop χ f X = f X := by
    rw [Dial.crop_apply, show (D).χ χ X = 1 from bow_one hx', one_smul]
  unfold keepOff
  rw [eq]

theorem solves {X} (hx : High (d-k) (X 2)) :
    keepOff 2 (G.L h) X = keepOff 2 f X := (c.plateau hx).1

theorem initial (X) (hx : X 2 = 0) : h X = g X ∧ Dx h X = Dx g X :=
  (c.plateau (X := X) (hx.symm ▸ High.zero)).2 hx

theorem price (pf : Price p f) (pg : JetPrice p g) : Price (p-6*k) h :=
  c.launch.price c.pack c.seed
    (fun X => by simpa only [Dial.crop_apply, zero_add] using (c.launch.price_χ.apply X).smul (pf.apply X))
    (fun X hx => pg X ((slope_one X).symm.trans hx))

theorem add {f' g'} (c' : Casing G l k w d f' g') :
    through k w d G (f+f') (g+g') = h + through k w d G f' g' := by
  simp only [through, map_add]
  exact c.launch.add c.pack c.seed c'.pack c'.seed

theorem smul (a : KC) : through k w d G (a • f) (a • g) = a • h := by
  simp only [through, map_smul]
  exact c.launch.smul c.pack c.seed a

theorem conjugate : through k w d G (bar f) (bar g) = bar h := by
  simp only [through,Dial.crop_bar]
  exact c.launch.conjugate c.pack c.seed

theorem rev (r : G.Reversible) : through k w d G (revF f) (revF g) = revF h := by
  simp only [through,c.launch.valid.crop_rev]
  exact c.launch.rev c.pack c.seed r

theorem tune : tuneRow G 0 h = tuneRow G 0 g :=
  funext fun _ => (Surface.row c.air.good.face).jet_row c.load.reg c.seed.reg
    c.load.normal c.normal c.initial _ rfl

theorem track_eq : track l G 0 h = track l G 0 g :=
  (Surface.row c.air.good.face).jet_track c.load.reg c.seed.reg c.initial _

end Casing

variable [ProfileTheory] [ArcTheory] [ElemTheory]
variable [TransferTheory] [FilterTheory] [IntegrationTheory] [GenericTheory] [Surface]

theorem rows_through {A R : Type} [Reps A R] {U : Set A} {f g : A → MF}
    (rf : Rows f U) (rg : Rows g U)
    (ok : ∀ a ∈ U, ∃ l, Casing G l k w d (f a) (g a)) :
    Rows (fun a => through k w d G (f a) (g a)) U := by
  rcases Set.eq_empty_or_nonempty U with rfl | ⟨a,ha⟩
  · exact rf.congr fun _ h => h.1.elim
  obtain ⟨_,c⟩ := ok _ ha
  apply Dial.rows_solve (e := 0) (c.launch.rows_crop rf) rg
  intro b hb
  obtain ⟨l,z⟩ := ok b hb
  exact ⟨l,z.launch,z.pack,z.seed⟩

end

section

open ZoomCalc
open scoped Matrix ComplexConjugate ZoomCalc.Tablet FastAdd

variable [Zoom] [Request] [Design] [Forecast]
variable {s : Stage} {G : Rest} {i : Beat} {w d p : ℝ}
variable {f h : MF} {a : Song} {v : Ribbon}

/-! ### The pilot through solver -/

def racket (s : Stage) (G : Rest) : Beat → Song → Ribbon → MF :=
  Classical.epsilon (KickSpec s G)

def bore (s : Stage) (G : Rest) (w d : ℝ) (i : Beat) (f : MF) (a : Song) (v : Ribbon) : MF :=
  through (shrink s) w d (pen s G) f (racket s G i a v)

structure Range (s : Stage) (G : Rest) (w d : ℝ) (i : Beat) : Prop where
  stage : s.Valid
  calm : Calm s G
  thin : Thin s G w
  tick : Tick s i
  width : w ≤ s.bandN
  wd : w < d
  priceLab : Price (-w) (lab s i)
  b : Price (shrink s - w) (lab s i).b

theorem Range.of_tick (hs : s.Valid) (g : Calm s G) (hi : Tick s i)
    (w₀ : s.fy (24*s.b') ≤ w) (w₁ : w ≤ s.bandN) (wd : w < d) :
    Range s G w d i :=
  ⟨hs,g,(g.thin_min hs).mono (le_trans (by xpay s.weight_pos []) w₀),hi,w₁,wd,
    (lab_price hs hi).1.mono (neg_le_neg w₀), (lab_price hs hi).2.mono (by gcongr)⟩

theorem Range.zero (hs : s.Valid) (g : Calm s G) (t : Thin s G w)
    (w₁ : w ≤ s.bandN) (wd : w < d) : Range s G w d 0 :=
  ⟨hs,g,t,tick_zero,w₁,wd, by rw [lab_zero]; exact .zero, by rw [lab_zero]; exact Price.zero⟩

structure RoundIn (s : Stage) (G : Rest) (w d : ℝ) (i : Beat) (f : MF)
    (a : Song) (v : Ribbon) : Prop extends Range s G w d i where
  force : Force (lab s i) w (d-shrink s) f
  kick : KickIn s i a v
  uniform : UniformZ w a
  pad : Pad w v

variable [Kick] [ProfileTheory]

omit [Kick] in
theorem Range.air (r : Range s G w d i) :
    Air (pen s G) (lab s i) (shrink s) w :=
  full r.calm r.thin r.b (lab_q s i)

omit [ProfileTheory] in
theorem racket_spec (hs : s.Valid) (g : Calm s G) : KickSpec s G (racket s G) :=
  Classical.epsilon_spec (Kick.build hs g)

namespace RoundIn

variable (r : RoundIn s G w d i f a v)
include r

omit [ProfileTheory] in
theorem spec : KickSpec s G (racket s G) := racket_spec r.stage r.calm

theorem caseThrough :
    Casing (pen s G) (lab s i) (shrink s) w d f (racket s G i a v) := by
  obtain ⟨n,u,-,l,-⟩ := r.spec.solves r.kick
  exact ⟨r.air,r.wd,r.force,n,u,
    r.spec.thin r.kick r.width r.thin r.priceLab r.uniform r.pad,l⟩

end RoundIn

variable [ArcTheory] [TransferTheory] [FilterTheory] [IntegrationTheory] [GenericTheory]
variable [Surface] [ElemTheory]

namespace RoundIn

variable (r : RoundIn s G w d i f a v)
include r

local notation "h₀" => bore s G w d i f a v

theorem profile : Profile (lab s i) h₀ := r.caseThrough.profile

theorem normal : NormalF h₀ := r.caseThrough.load.normal

theorem shell : Shell w (d-shrink s) h₀ := r.caseThrough.shell

theorem solves {X} (hx : High (d-shrink s) (X 2)) :
    surface s G h₀ X = keepOff 2 f X := r.caseThrough.solves hx

theorem tune : tuneRow (pen s G) 0 h₀ = a :=
  r.caseThrough.tune.trans (r.spec.solves r.kick).2.2.2.2.1

theorem sight_mid (hi : i.2 = 0) : sight s i (mid s G i h₀) = v :=
  (congrArg (sight s i) r.caseThrough.track_eq).trans
    ((r.spec.solves r.kick).2.2.2.2.2 hi)

theorem price (pf : Price p f) (pa : Pays s i p a) (pv : Price p v) :
    Price (p - (kickFee s + 6*shrink s)) h₀ := by
  rw [← sub_sub]
  exact r.caseThrough.price (pf.mono (sub_le_self _ (kickFee_pos s).le))
    (r.spec.price r.kick pa pv)

theorem add {f' a' v'} (r' : RoundIn s G w d i f' a' v') :
    bore s G w d i (f+f') (a+a') (v+v') = h₀ + bore s G w d i f' a' v' := by
  unfold bore
  rw [r.spec.add r.kick r'.kick, r.caseThrough.add r'.caseThrough]

theorem smul (c : KC) : bore s G w d i (c • f) (c • a) (c • v) = c • h₀ := by
  unfold bore
  rw [r.spec.smul c r.kick, r.caseThrough.smul]

theorem rev : bore s G w d (-i) (revF f) (revSong a) (revR v) = revF h₀ := by
  unfold bore
  rw [r.spec.rev r.kick, r.caseThrough.rev (r.calm.reversible.pen _)]

theorem conjugate : bore s G w d (-i) (bar f) (conjSong a) (conjR v) = bar h₀ := by
  unfold bore
  rw [r.spec.conjugate r.kick, r.caseThrough.conjugate]

end RoundIn

theorem rows_bore {A R : Type} [Reps A R] {U : Set A}
    {i : A → Beat} {f : A → MF} {a : A → Song} {v : A → Ribbon}
    (ri : LiftsOn i U) (rf : Rows f U) (ra : Rows a U) (rv : Rows v U)
    (r : ∀ c ∈ U, RoundIn s G w d (i c) (f c) (a c) (v c))
    (pa : ∀ c ∈ U, Price p (a c)) (pv : ∀ c ∈ U, Price p (v c)) :
    Rows (fun c => bore s G w d (i c) (f c) (a c) (v c)) U := by
  rcases Set.eq_empty_or_nonempty U with rfl | ⟨c,hc⟩
  · exact rf.rcongr (fun _ h => h.elim)
  exact rows_through rf
    ((r c hc).spec.rows ri ra rv (fun _ hx => (r _ hx).kick) pa pv)
    (fun _ hx => ⟨_,(r _ hx).caseThrough⟩)

/-! ### Low rung -/

theorem gap_true [PlaneTheory] (hs : s.Valid) : GapPart true s where
  teeth := teeth hs
  rung {G d d' w} g e wl wu := by
    obtain ⟨b,wb,bd⟩ := exists_between wu
    obtain ⟨w₀,d₁⟩ := gap_costs e wl
    have w₁ := wu.le.trans d₁
    have r {i a} (ha : RungIn true s w i a) : RoundIn s G w b i 0 a 0 :=
      ⟨.of_tick hs g ha.tick w₀ w₁ wb, .zero,
       ⟨ha.toTuneIn,.zero,sight_zero ..,fun _ => rfl⟩,ha.zone,.zero⟩
    exact ⟨fun i a => bore s G w b i 0 a 0, {
      add := fun ha ha' => by simpa only [add_zero] using (r ha).add (r ha')
      smul := fun c ha => by simpa only [smul_zero] using (r ha).smul c
      rows := fun li ra ha pa => rows_bore li .rzero ra .rzero
        (fun _ hx => r (ha _ hx)) pa (fun _ _ => .zero)
      solves := fun ha => {
        profile := (r ha).profile
        shell := (r ha).shell.mono w₁ (sub_le_sub_right (bd.le.trans d₁) _)
        support := by
          rw [gap_eq]
          exact (r ha).caseThrough.support.trans (bank_anti (by gcongr; exact (wl.trans wb).le))
        normal := (r ha).normal
        surface X hx := by
          rw [(r ha).solves ((mem_gap.mp hx).high (sub_lt_sub_right bd _)), keepOff_zero]
          rfl
        tune := (r ha).tune }
      price := fun ha pa => ((r ha).price .zero pa .zero).mono
        (sub_le_sub_left (by xpay s.weight_pos []) _)
    }⟩

end

section

open ZoomCalc
open scoped Matrix ComplexConjugate ZoomCalc.Tablet FastAdd

/-! ### The initial constraint -/

variable [Zoom] {G H : Rest} {l : Label} {f h : MF} {X : K4}

abbrev call (G : Rest) (f : MF) : Song := fun u => mixed G f (section4 0 u)

theorem mixed_zero : mixed G 0 = 0 :=
  funext fun _ => funext fun _ => by simp [mixed]

theorem mixed_vanish (hf : f X = 0) : mixed G f X = 0 :=
  funext fun _ => by simp [mixed,hf]

theorem mixed_add (G f h) : mixed G (f+h) = mixed G f + mixed G h :=
  funext fun _ => funext fun _ => by
    simp only [mixed,Pi.add_apply,add_mul,Matrix.add_apply,mul_add]

theorem mixed_sub (G f h) : mixed G (f-h) = mixed G f - mixed G h :=
  funext fun _ => funext fun _ => by
    simp only [mixed,Pi.sub_apply,sub_mul,Matrix.sub_apply,mul_sub]

theorem call_zero : call G 0 = 0 := by unfold call; rw [mixed_zero]; rfl

theorem call_add (G f h) : call G (f+h) = call G f + call G h := by
  unfold call; rw [mixed_add]; rfl

theorem mixed_smul (G f) (c : KC) : mixed G (c • f) = c • mixed G f :=
  funext fun _ => funext fun _ => by
    simp only [mixed,Pi.smul_apply,smul_mul_assoc, Matrix.smul_apply,
      mul_smul_comm]

theorem call_smul (G f) (c : KC) : call G (c • f) = c • call G f := by
  unfold call; rw [mixed_smul]; rfl

theorem flo_mixed (g : Still G.g) (hf : Flo l f) : Flo l (mixed G f) :=
  fun X y u k hk => funext fun _ => by
    simp only [mixed,Rest.gc,hf X y u k hk,g X y u k hk,smul_mul_assoc,
      Matrix.smul_apply,mul_smul_comm,Pi.smul_apply]

section
variable {p q : ℝ}

theorem price_mixed (g : Price q (G.g X)) (hf : Price p (f X)) :
    Price (p+q) (mixed G f X) :=
  fun j => ((Price.ofNat 2).mul ((hf.mul (price_gc g)).entry 2 j)).mono (zero_add _).ge

theorem price_mixed_diff (g : Price q (G.g X - H.g X)) (hf : Price p (f X)) :
    Price (p+q) (mixed G f X - mixed H f X) := by
  have d : Price q (G.gc X - H.gc X) := price_matrix_iff.mpr fun i j => by
    simp only [Rest.gc,Matrix.sub_apply,Matrix.map_apply,← map_sub]
    exact (g.entry i j).ofK
  intro j
  rw [Pi.sub_apply,mixed,mixed,← mul_sub,← Matrix.sub_apply,← mul_sub]
  exact ((Price.ofNat 2).mul ((hf.mul d).entry 2 j)).mono (zero_add _).ge

end

theorem uniform_call {w}
    (g : UniformZ w (fun u => G.g (section4 0 u)))
    (hf : UniformZ w (fun u => f (section4 0 u))) :
    UniformZ w (call G f) := by
  have gc : UniformZ w (fun u => G.gc (section4 0 u)) :=
    UniformZ.matrix fun i j => (g.entry i j).ofK
  exact .pi fun j => (UniformZ.const (2:KC)).smul ((hf.smul gc).entry 2 j)

theorem conj_gc (G : Rest) (X i j) : conj (G.gc X i j) = G.gc X i j := by
  simp [Rest.gc]

theorem mixed_bar (G f X j) : mixed G (bar f) X j = conj (mixed G f X j) := by
  simp only [mixed, Matrix.mul_apply, bar, Matrix.map_apply, map_mul, map_ofNat,
    map_sum, conj_gc]

theorem call_bar (G f) : call G (bar f) = conjSong (call G f) :=
  funext fun _ => funext fun _ => mixed_bar ..

theorem mixed_rev (r : G.Reversible) (f X j) :
    mixed G (revF f) X j = revWeight j • mixed G f (rev X) j := by
  have g (X i j) :
      G.gc X i j = (revWeight i * revWeight j) • G.gc (rev X) i j := by
    have e : G.g X i j = (revWeight i * revWeight j) * G.g (rev X) i j :=
      congrArg (fun g => g X i j) r.symm
    simp only [Rest.gc,Matrix.map_apply]
    rw [e,map_mul,Algebra.smul_def]
  simp only [mixed,Matrix.mul_apply,revF,Matrix.of_apply,show revWeight 2 = 1 from rfl,
    one_mul]
  rw [← mul_smul_comm,Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [g X,smul_mul_assoc,mul_smul_comm,← mul_smul,← mul_assoc,revWeight_self,one_mul]

theorem call_rev (r : G.Reversible) (f) : call G (revF f) = revSong (call G f) := by
  funext u j
  have e : rev (section4 0 u) = section4 0 (-u) := by
    funext i
    fin_cases i <;> simp [rev, section4]
  rw [call, mixed_rev r, e]; rfl

theorem liftsOn_mixed {A R : Type} [Reps A R] {U : Set A}
    {G : A → Rest} {X : A → K4} {f : A → MF}
    (g : LiftsOn (fun a => (G a).g (X a)) U)
    (hf : LiftsOn (fun a => f a (X a)) U) :
    LiftsOn (fun a => mixed (G a) (f a) (X a)) U := by
  have gc : LiftsOn (fun a => (G a).gc (X a)) U :=
    LiftsOn.matrix fun i j => (g.entry i j).ofK
  exact .pi fun j => (LiftsOn.const _).mul ((hf.mul gc).entry 2 j)

theorem rows_call {A R : Type} [Reps A R] {U : Set A}
    {f : A → MF} (g : Lifts G.g) (rf : Rows f U) :
    Rows (fun a => call G (f a)) U := by
  apply liftsOn_mixed (A := A × K)
    (X := fun au => section4 0 au.2) (G := fun _ => G) (f := fun au => f au.1)
  · exact (liftsOn_section (.const _) (.snd .id)).post g
  · exact rf.evalOn (.fst .id) (liftsOn_section (.const _) (.snd .id)) (fun _ hx => hx.1)

variable [ProfileTheory]

theorem mid_mixed (g : G.Valid) (rh : Reg h) (fh : Flo l h)
    (ff : Flo l f) (e : tuneRow G 0 h = call G f) (X) (hx : X 2 = 0) :
    mixed G (G.L h) X = mixed G f X := by
  rw [(flo_mixed g.still (g.field.flo_L rh fh)).from_section X,
    (flo_mixed g.still ff).from_section X,hx]
  exact congrArg _ (congrFun e _)

theorem jacobi [Surface] (g : Good G)
    (rh : Reg h) (fh : Flo l h) (sh : SymF h)
    {D} (slab : Slab D) (vac : ∀ X, X 2 ∈ D → G.Vacuum X)
    (surf : ∀ X, X 2 ∈ D → keepOff 2 (G.L h) X = 0)
    (t : tuneRow G 0 h = 0) :
    ∀ X, X 2 ∈ D → G.L h X = 0 :=
  (Surface.row g.face).linear slab vac rh sh surf fun X hx =>
    (mid_mixed g.valid rh fh .zero (t.trans call_zero.symm) X hx).trans
      (congrFun mixed_zero X)

end

section

open ZoomCalc
open scoped Matrix ComplexConjugate ZoomCalc.Tablet FastAdd

variable [Zoom] [Request] [Design] [Forecast]
variable {s : Stage} {G : Rest} {i : Beat} {w d p : ℝ}
variable {f h : MF} {a : Song} {v : Ribbon}

/-- The solve for static labels (no satellite). -/
abbrev seat (s : Stage) (G : Rest) (w d : ℝ) (i : Beat) (f : MF) (v : Ribbon) :=
  bore s G w d i f (call (pen s G) f) v

theorem seat_width (w w' : ℝ) : seat s G w d i f v = seat s G w' d i f v :=
  through_width _ _ _ _ _ _ _

structure Ticket (s : Stage) (G : Rest) (w d : ℝ) (i : Beat) (f : MF)
    (v : Ribbon) : Prop extends Range s G w d i where
  force : Force (lab s i) w (d-shrink s) f
  rev0 : i = 0 → revF f = f
  pad : Pad w v
  sighted : sight s i v = v
  static : i.2 = 0

omit [Request] [Design] [Forecast] in
private theorem torque0 [IntegrationTheory] (ha : Lifts a) (hp : Periodic a)
    (hr : revSong a = a) (j) (hj : j = 0 ∨ j = 1) : mean (fun u => a u j) = 0 := by
  have e : revWeight j = -1 := by rcases hj with rfl|rfl <;> rfl
  let b := fun u => a u j
  apply (neg_eq_self (a := mean b)).mp
  have h : mean (fun u => -b (-u)) = mean b :=
    congrArg mean (funext fun u => by
      simpa only [revSong,e,neg_smul,one_smul] using congrFun (congrFun hr u) j)
  have p : Periodic b := fun u k hk => congrFun (hp u k hk) j
  rwa [mean_neg,mean_reflect p (ha.apply j)] at h

variable [ProfileTheory]

theorem pen_slice (g : Calm s G) (t : Thin s G w) (x) :
    UniformZ w (fun u => (pen s G).g (section4 x u)) := by
  have c := hol_coat (coat_pen g t) (sub_le_self _ (shrink_pos s).le)
  refine uniform_slice (z := w) (good_pen g).face.reg.lifts (shell_iff.mpr fun _ => ?_) x
  exact (tube_one_of_disc (fun X _ => c X) le_rfl le_rfl le_rfl).cone (.one t.nonneg)

namespace Ticket

local notation "Gα" => (pen s G)
local notation "song" => call Gα f
local notation "h₀" => seat s G w d i f v

variable (r : Ticket s G w d i f v)
include r

theorem uniform : UniformZ w song :=
  uniform_call (pen_slice r.calm r.thin _) (uniform_slice r.force.reg.lifts r.force.shell _)

theorem roundIn [IntegrationTheory] : RoundIn s G w d i f song v := by
  have m := flo_mixed (good_pen r.calm).valid.still r.force.flo
  refine ⟨r.toRange,r.force,
    ⟨⟨r.tick,r.uniform.mono' r.width,?_,?_⟩,r.pad.mono r.width,r.sighted,
      fun hi => (hi r.static).elim⟩,r.uniform,r.pad⟩
  · intro u k hk
    unfold call
    rw [section_shift_angle, m _ _ _ _ hk,ph, mul_zero, mul_zero,add_zero,zero_add]
    rfl
  · rintro rfl
    rw [lab_zero] at m
    apply torque0 r.uniform.lifts (periodic_slice m.still _)
    rw [← call_rev (r.calm.reversible.pen _), r.rev0 rfl]

omit [ProfileTheory] in
theorem pays (pf : Price p f) : Pays s i (p-bulk s) song :=
  ⟨fun _ => price_mixed ((price_pen r.calm).apply _) (pf.apply _),
    fun hi ni => (ni (Prod.ext hi r.static)).elim⟩

variable [Kick]
variable [ArcTheory] [TransferTheory] [FilterTheory] [IntegrationTheory] [GenericTheory]
variable [Surface] [ElemTheory]

theorem price (pf : Price p f) (pv : Price p v) :
    Price (p - s.fy 10) h₀ := by
  have le := sub_le_self p (bulk_pos s).le
  apply (r.roundIn.price (pf.mono le) (r.pays pf) (pv.mono le)).mono
  rw [sub_sub]
  exact sub_le_sub_left (by xpay s.weight_pos []) _

theorem trace : sight s i (mid s G i h₀) = v := r.roundIn.sight_mid r.static

theorem mid_eq (X) (hx : X 2 = 0) : (Gα).L h₀ X = f X := by
  have g := good_pen r.calm
  have a := r.roundIn
  exact (Surface.row g.face).eq_of
    (g.valid.field.sym_L a.profile.reg a.normal.sym _) (r.force.sym _)
    (a.solves (by rw [hx]; exact .zero))
    (mid_mixed g.valid a.profile.reg a.profile.flo r.force.flo a.tune X hx)

theorem add {f' v'} (r' : Ticket s G w d i f' v') :
    seat s G w d i (f+f') (v+v') = h₀ + seat s G w d i f' v' := by
  unfold seat
  rw [call_add,r.roundIn.add r'.roundIn]

theorem smul (c : KC) : seat s G w d i (c • f) (c • v) = c • h₀ := by
  unfold seat
  rw [call_smul,r.roundIn.smul]

theorem zero : seat s G w d i 0 0 = 0 := by simpa only [zero_smul] using r.smul 0

theorem conjugate : seat s G w d (-i) (bar f) (conjR v) = bar h₀ := by
  unfold seat
  rw [call_bar,r.roundIn.conjugate]

theorem rev : seat s G w d (-i) (revF f) (revR v) = revF h₀ := by
  unfold seat
  rw [call_rev (r.calm.reversible.pen _), r.roundIn.rev]

end Ticket

variable [Kick]
variable [ArcTheory] [TransferTheory] [FilterTheory] [IntegrationTheory] [GenericTheory]
variable [Surface] [ElemTheory]

theorem Ticket.jacobi {D} (r : Ticket s G w d i 0 v)
    (slab : Slab D) (vac : ∀ X, X 2 ∈ D → (pen s G).Vacuum X)
    (size : D ⊆ innerBall (d-shrink s)) :
    ∀ X, X 2 ∈ D → (pen s G).L (seat s G w d i 0 v) X = 0 := by
  have a := r.roundIn
  exact Cauchy.jacobi (good_pen r.calm) a.profile.reg a.profile.flo a.normal.sym
    slab vac (fun _ hx => (a.solves (size hx)).trans (congrFun (keepOff_zero _) _))
    (a.tune.trans call_zero)

theorem rows_seat {A R : Type} [Reps A R] {U : Set A}
    {i : A → Beat} {f : A → MF} {v : A → Ribbon}
    (ri : LiftsOn i U) (rf : Rows f U) (rv : Rows v U)
    (r : ∀ c ∈ U, Ticket s G w d (i c) (f c) (v c))
    (pf : ∀ c ∈ U, Price p (f c)) (pv : ∀ c ∈ U, Price p (v c)) :
    Rows (fun c => seat s G w d (i c) (f c) (v c)) U := by
  rcases Set.eq_empty_or_nonempty U with rfl | ⟨c,hc⟩
  · exact rf.rcongr (fun _ h => h.elim)
  exact rows_bore ri rf (rows_call (good_pen (r c hc).calm).face.reg.lifts rf) rv
    (fun _ hx => (r _ hx).roundIn)
    (fun _ hx => ((r _ hx).pays (pf _ hx)).price)
    (fun _ hx => (pv _ hx).mono (sub_le_self _ (bulk_pos s).le))

end

section

open ZoomCalc
open scoped Matrix ComplexConjugate ZoomCalc.Tablet FastAdd

variable [Zoom] [Request] [Design] [Forecast]
variable {s : Stage} {G : Rest} {i : Beat} {w d p : ℝ}
variable {f h : MF} {a : Song} {v : Ribbon}

variable [ProfileTheory]

omit [ProfileTheory] [Request] [Design] [Forecast] in
theorem ball_sub {q} (le : q ≤ p) : ball p ⊆ ball q :=
  fun x hx => (show Price p x from hx).mono le

theorem track_pilot [Edge] (g : Calm s G) : TrackRules (pen s G) :=
  Edge.generic (good_pen g).valid (good_pen g).gaussian

theorem center_cost (hs : s.Valid) (g : Calm s G) {X} (hx : X 2 = 0) :
    Price (-mild s) ((pen s G).g X) :=
  (near_plane hs g (X := X) (by rw [hx]; exact .zero)).left.value _ mem_disc_self

/-! ### Evidence removal -/

abbrev visible (s : Stage) (G : Rest) (i : Beat) (h : MF) :=
  sight s i (mid s G i h)

abbrev cut (s : Stage) := mild s + kickFee s

variable [Kick]

theorem evidence (hs : s.Valid) (g : Calm s G) (hi : Tick s i)
    (rh : Reg h) (fh : Flo (lab s i) h) (nh : NormalF h)
    (wh : Around s.bandN 0 h)
    (pv : Price p (visible s G i h))
    (mid0 : ∀ X, X 2 = 0 → Price p ((pen s G).L h X)) :
    JetPrice (p-cut s) h := by
  rw [cut, ← sub_sub]
  exact Kick.estimate hs g hi rh fh wh nh
    (fun _ => price_mixed (center_cost hs g rfl) (mid0 _ rfl))
    (pv.mono (sub_le_self _ (mild_pos s).le))

variable [ArcTheory] [TransferTheory] [FilterTheory] [IntegrationTheory] [GenericTheory]
variable [Surface] [ElemTheory]
variable {D : Set K}

theorem recoup {σ} (hs : s.Valid) (g : Calm s G) (hi : Tick s i)
    (slab : Slab D) (size : D ⊆ ball (-collar s)) (gr : Grid σ s.bandN)
    (rh : Reg h) (fh : Flo (lab s i) h) (nh : NormalF h)
    (wh : ∀ t ∈ D, Cone σ s.bandN t s.bandN h)
    (pv : Price p (visible s G i h))
    (mid0 : ∀ X, X 2 = 0 → Price p ((pen s G).L h X))
    (hf : ∀ X, slope σ X ∈ D → Price p (surface s G h X)) :
    ∀ X, slope σ X ∈ D → Price (p - fee s/4) (h X) := by
  have a := mild_air hs g hi
  have around : Around s.bandN 0 h := fun _ hx =>
    ((wh 0 slab.zero).tube gr fh a.b' a.q').hol_disc gr le_rfl le_rfl le_rfl
      Price.zero (by rw [slope,hx,zero_div]; exact mem_disc_self)
  have b := evidence hs g hi rh fh nh around pv mid0
  intro X hx
  apply (a.estimate_pitch gr slab size (by xpay s.weight_pos [])
    rh fh nh wh b
    (fun _ hy => (hf _ hy).mono (sub_le_self _ (add_nonneg (mild_pos s).le (kickFee_pos s).le)))
    X hx).mono
  rw [sub_sub]
  exact sub_le_sub_left (by xpay s.weight_pos []) _

theorem recoup_one (hs : s.Valid) (g : Calm s G) (hi : Tick s i)
    (slab : Slab D) (size : D ⊆ ball (-collar s))
    (rh : Reg h) (fh : Flo (lab s i) h) (nh : NormalF h)
    (wh : Shell s.bandN s.bandN h)
    (pv : Price p (visible s G i h))
    (mid0 : ∀ X, X 2 = 0 → Price p ((pen s G).L h X))
    (hf : ∀ X, X 2 ∈ D → Price p (surface s G h X)) :
    ∀ X, X 2 ∈ D → Price (p - fee s/4) (h X) := by
  have r := recoup hs g hi slab size (.one (bandN_pos s).le) rh fh nh
    (fun t _ => shell_iff.mp wh t) pv mid0
  simp only [slope_one] at r
  exact r hf

theorem recover [PlaneTheory] (hs : s.Valid) (g : Calm s G) (hi : Tick s i) (sh : SymF h)
    (fh : Flo (lab s i) h) (rh : Reg h) (wh : ∀ t ∈ D, Fine s h t s.bandN)
    (zero : 0 ∈ D) (size : ∀ t ∈ D, |t| ≤ 2)
    (stable : ∀ t ∈ D, disc s.bandN t ⊆ D)
    (star : ∀ t ∈ D, ∀ a, 0 ≤ a → a ≤ 1 → a*t ∈ D)
    (nh : ∀ X, lane s X ∈ D → ∀ j, h X 2 j = 0)
    (pf : ∀ X, lane s X ∈ D → Price p ((pen s G).L h X))
    (pv : Price p (visible s G i h)) :
    ∀ X, lane s X ∈ D → Price (p - fee s) (h X) := by
  let k := keepOff 2 h
  have slab : Slab D := ⟨zero, fun t ht => ⟨_,stable t ht⟩,star⟩
  have size' : D ⊆ ball (-collar s) := fun _ ht =>
    ((Price.ofNat 2).of_abs_le ((size _ ht).trans (le_abs_self _))).mono
      (neg_nonpos.mpr (collar_pos s).le)
  have z (X : K4) (hx : X 2 = 0) : lane s X ∈ D := by rwa [lane,hx,zero_div]
  have e (X) (hx : lane s X ∈ D) : k X = h X := flat_eq ⟨sh X,nh X hx⟩
  have gr := grid hs
  have ee (X) (hx : lane s X ∈ D) : Filter.EventuallyEq (nhdsZ X) k h :=
    (gr.eventually_pitch X _).mono fun _ hy => e _ (stable _ hx hy)
  have pk (X) (hx : lane s X ∈ D) : Price p ((pen s G).L k X) := by
    rw [L_congr _ (ee X hx)]
    exact pf _ hx
  have rk := rh.keepOff 2
  have jet : JetEq 0 k h := fun X hx =>
    ⟨e X (z X hx),difZ_congr (ee X (z X hx)) _⟩
  have vk : Price p (visible s G i k) := by
    unfold visible mid
    rwa [(Surface.row (good_pen g).face).jet_track rk rh jet]
  intro X hx
  rw [← e X hx]
  exact (recoup hs g hi slab size' gr rk (fh.keepOff 2) (sh.keepOff 2)
    (fun _ ht => fine_iff.mp ((wh _ ht).keepOff 2)) vk
    (fun _ hy => pk _ (z _ hy))
    (fun _ hy => price_flat (pk _ hy)) _ hx).mono (by linarith only [fee_pos s])

end

open ZoomCalc
open scoped Matrix ComplexConjugate ZoomCalc.Tablet FastAdd

variable [Zoom] [Request] [Design] [Forecast]
variable {s : Stage} {G : Rest} {i : Beat} {w d p : ℝ}
variable {f h : MF} {a : Song} {v : Ribbon}

/-! ### Reset -/

namespace Reset

local notation "k" => shrink s
local notation "Gα" => pen s G
local notation "push" => penF s.α
local notation "dens" => penDen s.α
local notation "pull" => penF s.α⁻¹

theorem high_dil {X} (hx : High (d-k) (X 2)) : High d (dil s.α X 2) :=
  ((exactPrice_alpha s).price.mul_high hx).mono (by linarith only)

theorem high_inv {X} (hx : High d (X 2)) : High (d-k) (dil s.α⁻¹ X 2) :=
  ((exactPrice_alpha s).inv.price.mul_high hx).mono (by linarith only)

omit [Request] [Design] [Forecast] in
theorem zero_dil {a X} (hx : X 2 = 0) : dil a X 2 = 0 := by rw [dil,hx,mul_zero]

theorem pushed (hf : Awake w d f) : Awake w (d-k) (push f) :=
  ⟨hf.reg.penF _,hf.sym.penF _,hf.still.penF _,by rw [bar_penF,hf.reality],
    by rw [revF_penF,hf.reversible], shell_iff.mpr fun _ =>
    (shell_iff.mp hf.shell _).penF (exactPrice_alpha s).price (by linarith only)⟩

theorem pushed_density (hf : Awake w d f) : Awake w (d-k) (dens f) :=
  ⟨hf.reg.penDen _,hf.sym.penDen _,hf.still.penDen _,by rw [bar_penDen,hf.reality],
    by rw [revF_penDen,hf.reversible], shell_iff.mpr fun _ =>
    (shell_iff.mp hf.shell _).penDen (exactPrice_alpha s).price (by linarith only)⟩

theorem pulled (hf : Awake w (d-k) f) : Awake w d (pull f) :=
  ⟨hf.reg.penF _,hf.sym.penF _,hf.still.penF _,by rw [bar_penF,hf.reality],
    by rw [revF_penF,hf.reversible], shell_iff.mpr fun _ =>
    (shell_iff.mp hf.shell _).penF (exactPrice_alpha s).inv.price (by linarith only)⟩

theorem pulled_price {X} (hf : Price p (f (dil s.α⁻¹ X))) :
    Price (p-2*k) (pull f X) := price_boost (shrink_pos s).le (exactPrice_alpha s).inv hf

theorem push_pull (f : MF) : push (pull f) = f := by
  rw [← penF_mul, inv_mul_cancel₀ (alpha_pos s).ne',penF_one]

theorem pull_push (f : MF) : pull (push f) = f := by
  rw [← penF_mul, mul_inv_cancel₀ (alpha_pos s).ne',penF_one]

theorem eq_of_dens {X} (e : dens f (dil s.α⁻¹ X) = dens h (dil s.α⁻¹ X)) :
    f X = h X := by
  have eq : penDen s.α⁻¹ (dens f) X = penDen s.α⁻¹ (dens h) X := by
    rw [penDen_eq,penDen_eq _ _ X,e]
  rwa [← penDen_mul,← penDen_mul,mul_inv_cancel₀ (alpha_pos s).ne',
    penDen_one,penDen_one] at eq

theorem pushed_band (hf : Awake w d f) (wd : w ≤ d) (dn : d ≤ s.bandN) :
    Awake s.bandN s.bandN (push f) :=
  (pushed hf).mono (wd.trans dn) ((sub_le_self _ (shrink_pos s).le).trans dn)

theorem flo (hf : Awake w d f) : Flo (lab s 0) f := by rw [lab_zero]; exact hf.still.flo

theorem core_of_high {X} (hx : High s.bandN (X 2)) : X ∈ core s :=
  core_of_price (hx.price.mono (bandN_pos s).le)

variable [ProfileTheory]

theorem badge_rules [Edge] (hs : s.Valid) (g : Calm s G) : BadgeRules s G where
  add rf rh := by
    unfold badge mid
    rw [penF_add, (track_pilot g).add _ _ (rf.penF _) (rh.penF _),sight_add]
  data {w d h} t wd dn hh := by
    have a := (pushed (s := s) hh).mono le_rfl ((sub_le_self _ (shrink_pos s).le).trans dn)
    unfold Soft.badge mid
    refine ⟨((Edge.mid hs g).pad_thin t (wd.trans dn) (by rw [lab_zero]; exact .zero)
      (flo a) a.reg (a.shell 0)).sight s _,?_,?_,sight_sight ..⟩
    · rw [← sight_conjR, ← (track_pilot g).conjugate _ _ a.reg,a.reality,lab_zero,neg_zero]
    · rw [← sight_revR, ← (track_pilot g).rev (g.reversible.pen _) a.reg (flo a),
        a.reversible, lab_zero, neg_zero]
  price hh wd dn ph :=
    let a := pushed_band hh wd dn
    price_sight _ _ ((Edge.mid hs g).price a.reg (fun X _ => (a.uniform le_rfl).hol X)
      (fun _ hx => ph _ (core_of_high hx)))
  lip hh wd dn ph := by
    intro H gh d
    have a := pushed_band hh wd dn
    rw [Soft.badge,Soft.badge, ← sight_sub]
    exact price_sight _ _ ((Edge.mid hs g).lip a.reg (fun X _ => (a.uniform le_rfl).hol X)
      (fun _ hx => ph _ (core_of_high hx)) gh d)

theorem L_pushed (g : Calm s G) (hf : Awake w d f) : (Gα).L (push f) = dens (G.L f) :=
  g.timber.valid.field.L_pen (alpha_pos s).ne' hf.reg hf.sym

omit [ProfileTheory] in
theorem ticket (r : Range s G w d 0) (hf : Awake w d f) (hv : AwakeData s w v) :
    Ticket s G w d 0 (dens f) v :=
  let a := pushed_density (s := s) hf
  ⟨r,⟨a.reg,flo a,a.sym,a.shell⟩,fun _ => a.reversible,hv.pad,hv.sighted,rfl⟩

variable [Kick]
variable [ArcTheory] [TransferTheory] [FilterTheory] [IntegrationTheory] [GenericTheory]
variable [Surface] [ElemTheory]

theorem fit (r : Range s G w d 0) : Fits s G w d
    (fun f v => pull (seat s G w d 0 (dens f) v)) where
  solves {f v} hf hv := by
    have t := ticket r hf hv
    have a := pushed_density (s := s) hf
    let h := seat s G w d 0 (dens f) v
    have hh : Awake w d (pull h) := by
      refine pulled ⟨t.roundIn.profile.reg,t.roundIn.normal.sym,?_,?_,?_,t.roundIn.shell⟩
      · have l : Flo (lab s 0) h := t.roundIn.profile.flo
        rw [lab_zero] at l
        exact l.still
      · simpa only [neg_zero,a.reality,hv.reality] using t.conjugate.symm
      · simpa only [neg_zero,a.reversible,hv.reversible] using t.rev.symm
    refine ⟨hh, t.roundIn.normal.penF _,fun X hx => eq_of_dens (s := s) ?_,
      fun X hx => eq_of_dens (s := s) ?_,?_⟩
    · rw [penDen_keepOff,penDen_keepOff, ← L_pushed r.calm hh,push_pull]
      exact t.roundIn.solves (high_inv hx)
    · rw [← L_pushed r.calm hh,push_pull]
      exact t.mid_eq _ (zero_dil hx)
    · rw [badge,push_pull]; exact t.trace
  price hf hv pf pv := by
    have t := (ticket r hf hv).price
      (fun _ => shrink_den (shrink_pos s).le (exactPrice_alpha s) (pf.apply _)) pv
    intro X
    apply (pulled_price (t.apply _)).mono
    rw [sub_sub]
    exact sub_le_sub_left (by xpay s.weight_pos []) _
  map_add hf hf' hv hv' := by
    rw [penDen_add,(ticket r hf hv).add (ticket r hf' hv'),penF_add]

theorem reset (hs : s.Valid) (g : Calm s G) (t : Thin s G w) (wd : w < d)
    (dn : d ≤ s.bandN) : ResetFacts s G w d := by
  have r := Range.zero hs g t (wd.le.trans dn) wd
  refine ⟨⟨_,fit r⟩,?_,?_⟩
  · intro p h hh nh pf pm pv
    have a := pushed_band hh wd.le dn
    have hi : JetPrice (p-cut s) (push h) := by
      apply evidence hs g r.tick a.reg (flo a) (nh.penF _)
        (fun X _ => (a.uniform le_rfl).hol X) pv
      rw [L_pushed g hh]
      exact fun _ hx => shrink_den (shrink_pos s).le (exactPrice_alpha s) (pm _ (zero_dil hx))
    have b : ∀ X, High (d-k) (X 2) → Price (p-cut s-6*k) (push h X) := by
      apply r.air.estimate (slab_innerBall (d-k)) (fun _ hx => High.price hx)
        (sub_lt_sub_right wd _) a.reg (flo a) (nh.penF _) (pushed hh).shell hi
      rw [L_pushed g hh, ← penDen_keepOff]
      intro X hx
      exact (shrink_den (shrink_pos s).le (exactPrice_alpha s) (pf _ (high_dil hx))).mono
        (sub_le_self _ (add_nonneg (mild_pos s).le (kickFee_pos s).le))
    intro X hx
    rw [← pull_push (s := s) h]
    apply (pulled_price (b _ (high_inv hx))).mono
    rw [sub_sub,sub_sub]
    exact sub_le_sub_left (by xpay s.weight_pos []) _
  · intro p h hh nh f pf pm pv X hx
    have a := pushed_band hh wd.le dn
    apply (recoup_one hs g r.tick (slab_ball (-s.bandR))
      (ball_sub (by xpay s.weight_pos []))
      a.reg (flo a) (nh.penF _) a.shell pv pm pf X hx).mono
    linarith only [fee_pos s]

end Reset

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.Cauchy
