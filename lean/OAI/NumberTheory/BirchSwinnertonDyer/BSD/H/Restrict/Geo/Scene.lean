module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Geo.Paths
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Geo.Snapshot

/-!
# Mixing signals through the schedule
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Finset
open scoped Classical BigOperators

namespace BSD.H.Restrict.Geo

variable {ι : Type} {r : Round ι}

open P2 SharedCat Primary

/-! ## Linearity and chord increments -/

namespace Signal

variable {X : Type}

/-- The observed chord increment. -/
def inc (C : Chord X) : Signal X :=
  Finsupp.single C.tip 1 - Finsupp.single C.base 1

lemma inc_apply_zero {C : Chord X} {x} (l : x ≠ C.base) (r : x ≠ C.tip) : inc C x = 0 := by
  simp [inc,l.symm,r.symm]

open Finsupp (linearCombination)

lemma inc_eval (C : Chord X) (f : X → ℝ) :
    linearCombination ℝ f (inc C) = f C.tip - f C.base := by
  simp [inc,Finsupp.linearCombination_single]

variable [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable {α : Type} [Fintype α]

lemma comm (u v : Signal X) : cov u v = cov v u := by
  simp only [cov,Finsupp.sum,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl (fun _ _ ↦ sum_congr rfl (fun _ _ ↦ by rw [inf_comm,mul_left_comm]))

lemma lin (u v : Signal X) :
    cov u v = linearCombination ℝ (fun x ↦
      linearCombination ℝ (fun y ↦ size (x ⊓ y) / size (⊤:X)) v) u := by
  simp only [cov,Finsupp.linearCombination_apply,smul_eq_mul]

lemma left (k : α → ℝ) (u : α → Signal X) (v : Signal X) :
    cov (∑ i, k i • u i) v = ∑ i, k i * cov (u i) v := by
  simp only [lin,map_sum,map_smul,smul_eq_mul]

lemma right (u : Signal X) (k : α → ℝ) (v : α → Signal X) :
    cov u (∑ i, k i • v i) = ∑ i, k i * cov u (v i) := by
  rw [comm,left]
  exact sum_congr rfl (fun _ _ ↦ by rw [comm])

variable {C D : Chord X}

lemma inc_self (h : C.base ≤ C.tip) :
    cov (inc C) (inc C) = C.len / size (⊤:X) := by
  rw [lin,inc_eval,inc_eval,inc_eval,inf_idem,inf_idem,
      inf_eq_right.mpr h,inf_eq_left.mpr h,sub_self,sub_zero,← sub_div]
  rfl

lemma inc_before (h : C.base ≤ C.tip) (k : D.base ≤ D.tip) (e : C.tip ≤ D.base) :
    cov (inc C) (inc D) = 0 := by
  rw [lin,inc_eval,inc_eval,inc_eval,inf_eq_left.mpr (e.trans k),inf_eq_left.mpr e,
    inf_eq_left.mpr (h.trans (e.trans k)),inf_eq_left.mpr (h.trans e)]
  ring

lemma inc_apart (h : C.base ≤ C.tip) (k : D.base ≤ D.tip) (e : C.Apart D) :
    cov (inc C) (inc D) = 0 := by
  rcases e with e|e
  · exact inc_before h k e
  rw [comm]; exact inc_before k h e

variable [CompleteSpace X]

lemma against_lin (u : Signal X) (f : Score X) :
    against u f = linearCombination ℝ (fun x ↦ charge f x / size (⊤:X)) u := by
  rw [Finsupp.linearCombination_apply]; rfl

lemma against_sum (k : α → ℝ) (u : α → Signal X) (f : Score X) :
    against (∑ i, k i • u i) f = ∑ i, k i * against (u i) f := by
  simp only [against_lin,map_sum,map_smul,smul_eq_mul]

lemma against_inc (len : 0 < C.len) (f : Score X) :
    against (inc C) f = C.value f * (C.len / size (⊤:X)) := by
  rw [against_lin,inc_eval,← sub_div,← mul_div_assoc,Chord.value_mul len]

end Signal

namespace Mesh
variable [LinearOrder ι] [Fintype ι]

/-- Signal gathering masked pixels with scalar times ξ. -/
structure Pulse (M : Mesh r) where
  path : M.Pixel → M.Trail
  mask : M.Pixel → Prop
  scale : ℝ

namespace Pulse

variable {M : Mesh r} {I : Ink ι} {X : Type} [CompleteLattice X] [MetricSpace X]
  [LengthLattice X] (u : M.Pulse) (V : Venue r I X) (s : Stage r) (P : M.Scheme s)

def cell (x) := (u.path x).chord V s

def weight (x) := u.scale * (ind (u.mask x) * M.ξ x.1)

def signal : Signal X :=
  ∑ x, u.weight x • Signal.inc (u.cell V s x)

lemma weight_zero {x} (h : ¬ u.mask x) : u.weight x = 0 := by
  simp [weight,ind_no h]

lemma congr {v : M.Pulse} (hm : u.mask = v.mask) (hs : u.scale = v.scale)
    (ht : ∀ x, u.mask x → u.path x = v.path x) :
    u.signal V s = v.signal V s := by
  refine sum_congr rfl (fun x _ ↦ ?_)
  by_cases h : u.mask x
  · rw [cell,cell,ht x h,weight,weight,hm,hs]
  · rw [u.weight_zero h,v.weight_zero (by rwa [← hm]), zero_smul,zero_smul]

variable [M.Sharp]

structure OK (e : Seed r) (p : Page (M.game s P)) : Prop where
  pixel (x) : (u.path x).pixel = x
  used (x) : u.mask x → M.Used s P e p (u.path x)

variable {u s P} {e : Seed r} {p : Page (M.game s P)}

lemma OK.support (h : u.OK s P e p) :
    (u.signal V s).support ⊆ M.cuts s P e V p := by
  intro a m; by_contra k
  apply (Finsupp.mem_support_iff.mp m)
  rw [signal,Finsupp.finsetSum_apply]
  apply sum_eq_zero; intro x _
  by_cases y : u.mask x
  · have z : Signal.inc (u.cell V s x) a = 0 :=
      Signal.inc_apply_zero
        (fun eq ↦ k ((M.mem_cuts s P e V).mpr ⟨_,h.used _ y,Or.inl eq⟩))
        (fun eq ↦ k ((M.mem_cuts s P e V).mpr ⟨_,h.used _ y,Or.inr eq⟩))
    rw [Finsupp.smul_apply,z,smul_zero]
  · rw [u.weight_zero y,zero_smul]; rfl

variable [CompleteSpace X]

omit [M.Sharp] in
private lemma ratio {t : M.Trail} (h : t.OK s) :
    (t.chord V s).len / size (⊤:X) = M.vol s := by
  rw [h.len V,mul_div_cancel_left₀ _ V.good.mass.ne']

lemma OK.against_eq (h : u.OK s P e p) (f : Score X) :
    against (u.signal V s) f =
      u.scale * (2 * s.V) *
        𝔼 x, ind (u.mask x) * M.ξ x.1 * (u.cell V s x).value f := by
  rw [signal,Signal.against_sum,mul_assoc,← M.vol_sum,mul_sum,mul_sum]
  refine sum_congr rfl (fun x _ ↦ ?_)
  by_cases y : u.mask x
  · have g := (h.used x y).ok
    rw [cell,Signal.against_inc (show 0 < ((u.path x).chord V s).len from g.node_len_pos V initial_univ),ratio V g,weight]; ring
  simp only [u.weight_zero y, ind_no y, zero_mul,mul_zero]

lemma OK.cov_eq (h : u.OK s P e p) {v : M.Pulse} (k : v.OK s P e p)
    (A : M.Pixel → Prop)
    (matchup : ∀ x, u.mask x ∧ v.mask x ∧ u.path x = v.path x ↔ A x) :
    cov (u.signal V s) (v.signal V s) =
      u.scale * v.scale * (2 * s.V) * 𝔼 x, ind (A x) * (M.ξ x.1)^2 := by
  rw [signal,signal,Signal.left,mul_assoc,← M.vol_sum,mul_sum,mul_sum]
  refine sum_congr rfl (fun x _ ↦ ?_)
  by_cases hu : u.mask x
  swap
  · rw [u.weight_zero hu,ind_no (fun a ↦ hu ((matchup x).mpr a).1)]
    ring
  have sep (y) (hy : v.mask y) (ne : u.path x ≠ v.path y) :
      cov (Signal.inc (u.cell V s x)) (Signal.inc (v.cell V s y)) = 0 :=
    Signal.inc_apart ((h.used x hu).ok.le V) ((k.used y hy).ok.le V)
      (((h.used x hu).pair (k.used y hy)).apart V (h.used x hu).ok (k.used y hy).ok ne)
  rw [Signal.right, sum_eq_single_of_mem x (mem_univ _)]
  · by_cases hv : v.mask x
    swap
    · rw [v.weight_zero hv,ind_no (fun a ↦ hv ((matchup x).mpr a).2.1)]
      ring
    obtain eq|ne := eq_or_ne (u.path x) (v.path x)
    · have g := (k.used x hv).ok
      rw [cell,cell,eq,Signal.inc_self (g.le V),ratio V g,weight,weight,
        ind_yes hu,ind_yes hv,ind_yes ((matchup x).mp ⟨hu,hv,eq⟩)]
      ring
    rw [sep x hv ne,ind_no (fun a ↦ ne ((matchup x).mpr a).2.2)]
    ring
  · intro y _ ne
    by_cases m : v.mask y
    · rw [sep y m,mul_zero]
      intro eq; apply ne
      exact (k.pixel y).symm.trans ((congrArg Trail.pixel eq.symm).trans (h.pixel x))
    · rw [v.weight_zero m,zero_mul]

lemma OK.zero (h : u.OK s P e p) {v : M.Pulse} (k : v.OK s P e p)
    (sep : ∀ x, u.mask x → v.mask x → u.path x ≠ v.path x) :
    cov (u.signal V s) (v.signal V s) = 0 := by
  rw [h.cov_eq V k (fun _ ↦ False)]
  · simp [ind]
  · exact fun x ↦ iff_false_intro (fun m ↦ sep x m.1 m.2.1 m.2.2)

end Pulse
end Mesh
end BSD.H.Restrict.Geo

/-!
# Putting on the show
-/

namespace BSD.H.Restrict.Geo

variable {ι : Type} {r : Round ι}

open P2 SharedCat Primary

/-!
The schedule provides the signals. In particular, the target
trail pulses witness all the samples on their respective page,
and the probe pulses respect the causality requirements. We
check the issue, leaving the average charge bound
for later.
-/

namespace Mesh
variable [LinearOrder ι] [Fintype ι] {I : Ink ι} {X : Type}
  [CompleteLattice X] [MetricSpace X] [LengthLattice X]
  (M : Mesh r) [M.Sharp] (V : Venue r I X) (s : Stage r) (P : M.Scheme s)
  (e : Seed r) (p : Page (M.game s P))

def intercept := M.gain s * ((1-r.ε)/2)

def reader (c : r.Cell) : M.Pulse where
  path := M.target s P e p
  mask := M.Band p.bin c
  scale := (M.σ s)⁻¹

def pilotPulse : M.Pulse where
  path := M.target s P e p
  mask := M.Pilot
  scale := 1

def sounder (i) (a : (M.game s P i).Seat) : M.Pulse where
  path := M.test s P e p i a
  mask := M.Mask s P p i a
  scale := s.T / M.σ s

def scene : Script s.race (M.game s P) X where
  cuts := M.cuts s P e V p
  read c := (M.reader s P e p c).signal V s
  pilot := (M.pilotPulse s P e p).signal V s
  probe i a := (M.sounder s P e p i a).signal V s

lemma reader_ok (c) : (M.reader s P e p c).OK s P e p :=
  ⟨fun _ ↦ rfl,fun _ _ ↦ M.used_target s P e p _⟩

lemma pilot_ok : (M.pilotPulse s P e p).OK s P e p :=
  ⟨fun _ ↦ rfl,fun _ _ ↦ M.used_target s P e p _⟩

lemma sounder_ok (i a) : (M.sounder s P e p i a).OK s P e p :=
  ⟨fun _ ↦ rfl,fun _ h ↦ Mask.used e h⟩

def issue : Issue s.race X where
  g := M.game s P
  slope := M.slope s
  gain := M.gain s
  intercept := M.intercept s
  Seed := Seed r
  sample e wins b c := M.sample V s ⟨M.labels s P e wins, b,c⟩
  script e p := M.scene V s P e p

variable [CompleteSpace X]

/-! ## Covariances -/

lemma read_pair (b c : r.Cell) :
    cov ((M.scene V s P e p).read b) ((M.scene V s P e p).read c) =
      1 - |r.center p.bin b - r.center p.bin c| := by
  refine ((M.reader_ok s P e p b).cov_eq V (M.reader_ok s P e p c)
    (fun x ↦ M.Band p.bin b x ∧ M.Band p.bin c x)
      (fun _ ↦ by simp [reader])).trans ?_
  rw [M.e_band_pair]
  simp only [reader]
  field_simp [(M.σ_pos s).ne']
  rw [M.σ_sq]
  ring

lemma pilot_var : cov (M.scene V s P e p).pilot (M.scene V s P e p).pilot ≤ 1 := by
  refine le_of_eq_of_le ((M.pilot_ok s P e p).cov_eq V (M.pilot_ok s P e p)
    M.Pilot (fun _ ↦ by simp [pilotPulse])) ?_
  simp only [pilotPulse,one_mul]
  have hv : s.V ≤ r.ε^2 := by
    rw [Round.Ok.V_eq]
    exact le_trans (mul_le_of_le_one_right (M.ok.v_pos ..).le
      (prod_le_one₀ (fun _ _ ↦ (M.ok.v_pos ..).le)
        (fun _ _ ↦ (M.ok.v_le ..).trans (pow_le_one₀ r.ε_pos.le r.ε_lt.le)))) (M.ok.v_le ..)
  apply le_trans (mul_le_of_le_one_right (by linarith [M.ok.V_pos s]) ?_)
  · nlinarith [r.ε_pos,r.ε_le]
  exact expect_le univ_nonempty fun _ _ ↦ _root_.le_trans (_root_.mul_le_of_le_one_left (sq_nonneg _) (ind_le _))
    (pow_le_one₀ (M.ξ_nonneg _) (M.ξ_le _))

lemma pilot_read (c : r.Cell) :
    s.T * cov (M.scene V s P e p).pilot ((M.scene V s P e p).read c) =
      M.intercept s + M.gain s * r.center p.bin c := by
  rw [Signal.comm]
  have h := (M.reader_ok s P e p c).cov_eq V (M.pilot_ok s P e p)
    (fun x ↦ M.Band p.bin c x ∧ M.Pilot x)
    (fun _ ↦ by simp [pilotPulse,reader])
  dsimp only [scene]
  rw [h,M.e_band_pilot,intercept,gain]
  simp only [reader,pilotPulse]; ring

lemma probe_var (i a) (h : a ≤ (p.wins i).1) :
    cov ((M.scene V s P e p).probe i a) ((M.scene V s P e p).probe i a) =
      2 * (M.game s P i).info a := by
  refine ((M.sounder_ok s P e p i a).cov_eq V (M.sounder_ok s P e p i a)
    (M.Probe s P p.bin i a)
    (fun _ ↦ by simp [sounder,Mask,h])).trans ?_
  rw [M.e_power,Game.info,M.price_eq s P i a p.bin]
  simp only [sounder]
  field_simp [(M.σ_pos s).ne',M.ν_pos.ne']
  rw [M.σ_sq]
  ring

lemma probe_pair {i j : WithBot ι} {a b}
    (hne : (⟨i,a⟩ : Σ i, (M.game s P i).Seat) ≠ ⟨j,b⟩) :
    cov ((M.scene V s P e p).probe i a) ((M.scene V s P e p).probe j b) = 0 :=
  (M.sounder_ok s P e p i a).zero V (M.sounder_ok s P e p j b)
    (fun _ h k ↦ Mask.separate e h k hne)

lemma probe_pilot_signal (i a) :
    cov ((M.scene V s P e p).probe i a) (M.scene V s P e p).pilot = 0 :=
  (M.sounder_ok s P e p i a).zero V (M.pilot_ok s P e p)
    (fun _ h k ↦ (h.2.not_pilot k).elim)

lemma probe_read (i a) (c : r.Cell) :
    s.T * cov ((M.scene V s P e p).probe i a) ((M.scene V s P e p).read c) =
      if (p.slip i).active a then 2 * (M.game s P i).info a else 0 := by
  split
  · rename_i hit
    rw [← M.probe_var V s P e p i a ((p.slip i).seat_of_active hit).le]
    dsimp only [scene]
    let h := M.sounder_ok s P e p i a
    rw [h.cov_eq V (M.reader_ok s P e p c) (M.Mask s P p i a)
          (fun _ ↦ ⟨And.left, fun m ↦ ⟨m,m.2.band c,(m.target e).mpr hit⟩⟩),
        h.cov_eq V h (M.Mask s P p i a) (fun _ ↦ by simp [sounder])]
    simp only [sounder,reader]; ring
  · rename_i miss
    exact mul_eq_zero_of_right _ ((M.sounder_ok s P e p i a).zero V (M.reader_ok s P e p c)
      (fun _ h _ k ↦ miss ((Mask.target e h).mp k)))

/-! ## Reconstruction -/

def endChord (x) := (M.target s P e p x).chord V s

lemma end_le (x) : (M.endChord V s P e p x).base ≤ (M.endChord V s P e p x).tip :=
  (M.used_target s P e p x).ok.le V

lemma end_len (x) : 0 < (M.endChord V s P e p x).len :=
  (M.used_target s P e p x).ok.node_len_pos V initial_univ

def selected (c : r.Cell) : Address r := ⟨M.labels s P e p.wins,p.bin,c⟩

lemma end_exchange {x c} (h : M.Band p.bin c x) :
    (M.endChord V s P e p x).tip ≤
      (M.endChord V s P e p x).base ⊔ M.rect V s (M.selected s P e p c) x.1 :=
  (M.used_target s P e p x).ok.exchange V (M.targets s P e p x)
    (V.blob s (M.selected s P e p c)).paint (fun _ ↦ rfl)
    _ (M.corner_cube s x.1) (fun _ ↦ rfl) h

lemma end_value {x c} (h : M.Band p.bin c x) :
    (M.σ s)⁻¹ * M.ξ x.1 ≤
      (M.endChord V s P e p x).value (M.sample V s (M.selected s P e p c)) := by
  have n := inv_nonneg.mpr (M.σ_pos s).le
  rw [sample,Chord.value_scale _ _ n]
  apply mul_le_mul_of_nonneg_left _ n
  exact Chord.le_value (M.end_le ..) (M.end_len ..) (M.snapshot_bounded ..)
    ((M.end_exchange V s P e p h).trans (sup_le_sup_left (M.rect_le ..) _))

lemma read_against (c : r.Cell) (f) :
    against ((M.scene V s P e p).read c) f =
      (M.σ s)⁻¹ * (2 * s.V) *
        𝔼 x, ind (M.Band p.bin c x) * M.ξ x.1 * (M.endChord V s P e p x).value f :=
  (M.reader_ok s P e p c).against_eq V f

lemma witness (c : r.Cell) :
    1 ≤ against ((M.scene V s P e p).read c) (M.sample V s (M.selected s P e p c)) := by
  rw [M.read_against]
  have sig := M.σ_pos s
  have hv := M.ok.V_pos s
  calc
    _ = (M.σ s)⁻¹ * (2 * s.V) * ((M.σ s)⁻¹ *
        𝔼 x, ind (M.Band p.bin c x) * (M.ξ x.1)^2) := by
          rw [M.e_band p.bin c (fun y ↦ (M.ξ y)^2), ← ν]
          field_simp
          rw [M.σ_sq]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [mul_expect]
      apply expect_le_expect; intro x _
      by_cases h : M.Band p.bin c x
      · rw [ind_yes h,one_mul,one_mul,sq,mul_left_comm]
        exact mul_le_mul_of_nonneg_left (M.end_value V s P e p h) (M.ξ_nonneg _)
      simp [ind_no h]

lemma Q_eq (c : r.Cell) (f) :
    (M.scene V s P e p).Q (M.slope s) c f =
      (2 / M.μ) *
        𝔼 x, ind (M.Band p.bin c x) * M.ξ x.1 * (M.endChord V s P e p x).value f := by
  have := M.σ_pos s
  have := M.ok.V_pos s
  have := M.μ_pos
  rw [Script.Q,M.read_against,slope,m]; field_simp

lemma Q_mono (c : r.Cell) {f g : Score X}
    (hf : f.Bounded) (hg : g.Bounded) (h : f ≤ g) :
    (M.scene V s P e p).Q (M.slope s) c f ≤ (M.scene V s P e p).Q (M.slope s) c g := by
  rw [M.Q_eq,M.Q_eq]
  refine mul_le_mul_of_nonneg_left (expect_le_expect (fun x _ ↦ ?_))
    (div_nonneg (by norm_num) M.μ_pos.le)
  exact mul_le_mul_of_nonneg_left (Chord.value_mono (M.end_le ..) hf hg h)
    (mul_nonneg (ind_nonneg _) (M.ξ_nonneg _))

lemma Q_shift (c : r.Cell) {f : Score X} (hf : f.Bounded) (a) :
    (M.scene V s P e p).Q (M.slope s) c (f.shift a) =
      (M.scene V s P e p).Q (M.slope s) c f + a := by
  rw [M.Q_eq,M.Q_eq]
  simp_rw [Chord.value_shift (M.end_len V s P e p _) hf,mul_add,expect_add_distrib]
  rw [← expect_mul,M.e_band_ξ]
  have := M.μ_pos
  field_simp

lemma Q_scale (c : r.Cell) (f : Score X) {a : ℝ} (ha : 0 ≤ a) :
    (M.scene V s P e p).Q (M.slope s) c (f.scale a) =
      a * (M.scene V s P e p).Q (M.slope s) c f := by
  rw [M.Q_eq,M.Q_eq,mul_left_comm a]
  congr 1
  rw [mul_expect]
  exact expect_congr rfl (fun x _ ↦ by rw [Chord.value_scale _ _ ha,mul_left_comm])

lemma Q_const (c : r.Cell) (a : ℝ) :
    (M.scene V s P e p).Q (M.slope s) c (Score.const a) = a := by
  rw [M.Q_eq]
  simp_rw [Chord.value_const (M.end_len V s P e p _)]
  rw [← expect_mul,M.e_band_ξ]
  have := M.μ_pos
  field_simp

lemma Q_bound (c : r.Cell) {f : Score X} (h : UnitCost f) :
    (M.scene V s P e p).Q (M.slope s) c f ≤ 1 := by
  rw [← M.Q_const V s P e p c 1]
  exact M.Q_mono V s P e p c h.bounded ⟨1,1,le_rfl,le_rfl⟩ h.one

lemma scene_ok : (M.scene V s P e p).OK p (fun c ↦ M.sample V s (M.selected s P e p c))
    (M.slope s) (M.gain s) (M.intercept s) where
  chain := M.chain s P e V p
  read_support c := (M.reader_ok s P e p c).support V
  pilot_support := (M.pilot_ok s P e p).support V
  probe_support i a := (M.sounder_ok s P e p i a).support V
  read_pair := M.read_pair V s P e p
  witness_le := M.witness V s P e p
  q_mono c := M.Q_mono V s P e p c
  q_shift c := M.Q_shift V s P e p c
  q_scale c := M.Q_scale V s P e p c _
  pilot_var := M.pilot_var V s P e p
  pilot_read := M.pilot_read V s P e p
  probe_var := M.probe_var V s P e p
  probe_pair := M.probe_pair V s P e p
  probe_pilot := M.probe_pilot_signal V s P e p
  probe_read := M.probe_read V s P e p

lemma issue_ok {Accept : Score X → Prop} {δ : ℝ}
    (h : ∀ a, Approximate (M.sample V s a) Accept δ) :
    (M.issue V s P).OK Accept δ r.slack where
  ready := M.ready s P
  slope_pos := M.slope_pos s
  slope_rate := M.slope_rate s
  gain := M.gain_ge s
  sample _ _ _ _ := h _
  script e p := M.scene_ok V s P e p
  pilot e x y hx := (M.pilotPulse s P e x).congr V s (v:=M.pilotPulse s P e y) rfl rfl
    (fun _ ↦ M.target_pilot s P e hx)
  probe e x y i a hx hy hb past play := by
    have m := M.mask_congr s P i a hx hy hb
    exact (M.sounder s P e x i a).congr V s (v:=M.sounder s P e y i a) m rfl
      (fun z hz ↦ M.test_congr s P e hz (by rw [← m]; exact hz) hb past play)

end Mesh
end BSD.H.Restrict.Geo

end OAI.NumberTheory.BirchSwinnertonDyer
