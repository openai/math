module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.Wave.Axial.Climb
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.AsymptoticSynthesis.Product
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.Wave.ClipAlgebra
import OAI.Analysis.AsymptoticField.DescendJet
import OAI.Analysis.AsymptoticField.SmoothRepresentative.Euclid

/-!
# Long ascent modulo precision

We iterate at most logarithmically many times, so the maps
and inverses in the real climb have polynomial width.
Pass the whole climb to Col, with all properties.
-/

open OAI.Analysis AsymptoticField.Hyperfinite
open AsymptoticField.SmoothRepresentative Calculus.JetBounds
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.FoldingLayer.Wave.Axial

open AsymptoticField Set Metric
open scoped FastCol

variable [Scale]

@[expose] public section

/-! ## The descent target -/

/-- All pump requests (map f with inverse b) in unit reference frame;
the scales at which to play them; cumulative endpoint maps c (inverses d). -/
structure Lift where
  n : Hyper ℕ
  size : Hyper ℕ → 𝓡
  f : Hyper ℕ → 𝓡 → AsymptoticVector3 → AsymptoticVector3
  b : Hyper ℕ → 𝓡 → AsymptoticVector3 → AsymptoticVector3
  c : Hyper ℕ → AsymptoticVector3 → AsymptoticVector3
  d : Hyper ℕ → AsymptoticVector3 → AsymptoticVector3

def wideC (x : AsymptoticVector3) : 𝓡 := max |x 0| |x 1|

def deck : Set AsymptoticVector3 := {x | 1 / 4 < wideC x ∧ x 2 < 7}

def Lift.step (L : Lift) (j : Hyper ℕ) (t : 𝓡) (x : AsymptoticVector3) :=
  L.size j • L.f j t ((L.size j)⁻¹ • x)

/-- Lift holds through all epochs. -/
structure Lift.Good (L : Lift) (ρ : 𝓡) : Prop where
  count : ‖L.n.colNat‖ ≤ ‖ρ‖
  poly : L.n.Poly
  height (j) : 1 ≤ L.size j ∧ L.size j ≤ ρ
  niSize : NearlyInternal L.size
  niF : NearlyInternal (fun p : Hyper ℕ × 𝓡 × AsymptoticVector3 => L.f p.1 p.2.1 p.2.2)
  niB : NearlyInternal (fun p : Hyper ℕ × 𝓡 × AsymptoticVector3 => L.b p.1 p.2.1 p.2.2)
  niC : NearlyInternal (Function.uncurry L.c)
  niD : NearlyInternal (Function.uncurry L.d)
  draft (j) : AsymptoticSynthesis.Draft 20000 (L.f j) (L.b j)
  span (j) : Previous ‖ρ‖ (‖ρ‖ ^ fee) (L.c j) (L.d j)
  zero : L.c 0 = id
  succ {j} (hj : j < L.n) : L.c (j + 1) = (L.step j 1) ∘ L.c j
  anchored (j) : EqOn (L.c j) id deck
  idle {j} (hj : j < L.n) (t) : EqOn (L.step j t) id deck
  concise (x) : ‖x‖ ≤ max 1 ‖L.c L.n x‖
  pocket {x} (hx : ‖x‖ < 1) : L.c L.n x = x + ρ • asymptoticUnitVec 2
  split {x} (hw : wideC x < 25 * x 2) (hz : 10000 < x 2) :
    ‖ρ‖ ≤ ‖L.c L.n x‖

end

/-! ## Descending from width estimates -/

theorem max_estimate (a b : 𝓡) : ‖max a b‖ ≤ max ‖a‖ ‖b‖ := by
  rcases le_total b a with h | h
  · rw [max_eq_left h]; exact le_max_left ..
  · rw [max_eq_right h]; exact le_max_right ..

theorem descend {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Model X (fun _ => E)] [ModelNorm X (fun _ => E)]
    {F : RepresentativeSequence (E → Space)} {r a : RepresentativeSequence ℝ} {R A : 𝓡}
    (hr : Represents r R) (ha : Represents a A) (pos : R ≠ 0)
    (width : ∀ i, Width (r i) (F i)) (val : ∀ i x, ‖F i x‖ ≤ max (a i) ‖x‖) :
    ∃ f : X → AsymptoticVector3, SMRep F f ∧
      (∀ x, CJetOffset {d | ‖d‖ ≤ ‖R‖} f x 1) ∧
      ∀ x, ‖f x‖ ≤ max ‖A‖ ‖x‖ := by
  -- Fund positive jets at width R; also descend growth
  have Rp := norm_pos_iff.mpr pos
  have g z : FundedJet (fun i x => F i x - F i (z i)) z (Real.log ‖R‖) 0 :=
    .of_budget ((hr.inv pos).norm_le_exp_iff.mp (by rw [norm_inv, Real.exp_neg, Real.exp_log Rp]))
      (Represents.one.norm_le_exp_iff.mp (by simp)) fun k => holds_of_all fun i =>
        have s := (width i).smooth k (z i)
        ⟨(width i).pos, s.sub contDiffAt_const, (jetNorm_center s).trans_le ((width i).jet ..)⟩
  have t : TameOn F (univ : Set X) := by
    intro z x _ hz
    have poly : PolyGrowth (fun i => F i (z i)) :=
      (ha.max hz.cmag).poly.mono (holds_of_all fun i => (val i _).trans (le_abs_self _))
    simpa using (g z).tame.add (.const poly)
  obtain ⟨f, hf⟩ := t.exists_sMRepOn (Y := AsymptoticVector3)
  refine ⟨f, hf, fun x => ?_, fun x => ?_⟩
  · have j := (g (reprSeq x)).univ
      (hf.sub (.const (hf.repOn trivial (represents_reprSeq x)))) (represents_reprSeq x)
    rwa [Real.exp_log Rp, Real.exp_zero] at j
  · have hz := represents_reprSeq x
    have h := (hf.repOn trivial hz).cmag.le (ha.max hz.cmag)
      (holds_of_all fun i => val i _)
    rw [← norm_cmag (f x), ← norm_cmag x]
    exact (AsymptoticField.norm_mono (cmag_nonneg _) h).trans (max_estimate ..)

theorem descended_pair {f b : AsymptoticVector3 → AsymptoticVector3} {F : RepresentativeSequence Map}
    (hf : SMRep (fun i => F i) f) (hb : SMRep (fun i => (F i).symm) b)
    (vol : ∀ i, Volume (F i)) :
    (∀ x, b (f x) = x) ∧ (∀ x, f (b x) = x) ∧ ∀ x, (jacobianWithin univ f x).det = 1 := by
  refine ⟨?_, ?_, fun x => ?_⟩
  · exact fun x => (hb.repOn trivial (hf.repOn trivial (represents_reprSeq x))).eq
      ((represents_reprSeq x).congr (holds_of_all fun _ => (Equiv.symm_apply_apply ..).symm))
  · exact fun x => (hf.repOn trivial (hb.repOn trivial (represents_reprSeq x))).eq
      ((represents_reprSeq x).congr (holds_of_all fun _ => (Equiv.apply_symm_apply ..).symm))
  have h : Represents (fun i => (fderiv ℝ (F i) (reprSeq x i)).det)
    (jacobianWithin univ f x).det := by
    simp only [ContinuousLinearMap.det, ← LinearMap.det_toMatrix']
    exact (hf.jacobian_max uniqueDiffOn_univ).det.repOn trivial (represents_reprSeq x)
  exact h.eq (Represents.one.congr (holds_of_all fun i => ((vol i).2 _).symm))

omit [Scale] in
theorem pair_bound {f : Map} {b : ℝ}
    (h : ∀ x, f x ≠ x → ‖x‖ ≤ b) (x) :
    ‖f x‖ ≤ max b ‖x‖ ∧ ‖f.symm x‖ ≤ max b ‖x‖ := by
  constructor
  · by_cases e : f x = x
    · rw [e]; exact le_max_right ..
    · exact le_max_of_le_left (h _ (f.injective.ne e))
  · by_cases e : f.symm x = x
    · rw [e]; exact le_max_right ..
    · exact le_max_of_le_left (h _ (by rw [Equiv.apply_symm_apply]; exact Ne.symm e))

/-! ## Normalized pieces -/

theorem draft (j : RepresentativeSequence ℕ) :
    ∃ f b, AsymptoticSynthesis.Draft 20000 f b ∧
      SMRep (fun i (q : ℝ × Space) => (pump (j i)).move q.1 q.2)
        (Function.uncurry f) ∧
      SMRep (fun i (q : ℝ × Space) => ((pump (j i)).move q.1).symm q.2)
        (Function.uncurry b) := by
  have u : ‖fixed (((8 : ℝ) ^ fee)⁻¹)‖ = 1 := norm_fixed (by positivity)
  have h := represents_fixed (((8 : ℝ) ^ fee)⁻¹)
  have hn : fixed (((8 : ℝ) ^ fee)⁻¹) ≠ 0 := norm_ne_zero_iff.mp (by rw [u]; exact one_ne_zero)

  have bound i t x := pair_bound (f := (pump (j i)).move t)
    (fun _ g => (pump _).norm_bound g) x
  obtain ⟨f, hf, jf, _⟩ := descend (E := ℝ × Space) (X := 𝓡 × AsymptoticVector3)
    h (represents_fixed 10000) hn (fun i => (rates (j i)).1)
    (fun i q => (bound i ..).1.trans (max_le_max le_rfl (le_max_right ‖q.1‖ _)))
  obtain ⟨b, hb, jb, _⟩ := descend (E := ℝ × Space) (X := 𝓡 × AsymptoticVector3)
    h (represents_fixed 10000) hn (fun i => (rates (j i)).2)
    (fun i q => (bound i ..).2.trans (max_le_max le_rfl (le_max_right ‖q.1‖ _)))
  rw [u] at jf jb
  refine ⟨Function.curry f, Function.curry b, ?_, hf, hb⟩
  have rep_f (t : 𝓡) (x : AsymptoticVector3) := hf.repOn trivial
    ((represents_reprSeq t).prod (represents_reprSeq x))
  have pair (t : 𝓡) : SMRep (fun i x => (reprSeq t i, x)) (fun x : AsymptoticVector3 => (t, x)) :=
    (SMRepOn.const (represents_reprSeq t)).prodMk SMRepOn.id
  have inverse t :=
    have u := hf.comp_univ (pair t)
    have v := hb.comp_univ (pair t)
    descended_pair (F := fun i => (pump (j i)).move (reprSeq t i)) u v
      (fun i => (pump _).volume_move _)
  refine ⟨(norm_ofNat_col _).le, hf.regOn, hb.regOn, fun t => (inverse t).1,
    fun t => (inverse t).2.1, fun t => (inverse t).2.2, ?_, ?_, ?_,
    fun _ => (jf _).toMap, fun _ => (jb _).toMap⟩
  · intro t x hx
    apply (rep_f t x).eq
    have hz := clen_le_two_mul_cmag x
    change 20000 < clen x at hx
    have hx' : 10000 < cmag x := by linarith only [hx, hz]
    apply (represents_reprSeq x).congr
    refine ((Represents.ofNat _).lt (represents_reprSeq x).cmag hx').mono fun i h => ?_
    exact (not_ne_iff.mp fun hn => h.not_ge ((pump _).norm_bound hn)).symm
  · intro t ht
    have h := (represents_reprSeq t).lt (Represents.one.div (Represents.ofNat 4) (by norm_num))
      (ht.trans_lt (by norm_num))
    funext x
    apply (rep_f t x).eq
    apply (represents_reprSeq x).congr
    refine h.mono fun i hi => ?_
    change _ = (pump (j i)).move (reprSeq t i) _
    rw [Pump.early _ hi.le]; rfl
  · intro t ht
    have h := ((Represents.ofNat 3).div (Represents.ofNat 4) (by norm_num)).lt (represents_reprSeq t)
      (ht.trans_lt' (by norm_num))
    funext x
    apply (rep_f t x).eq
    apply (hf.repOn trivial (Represents.one.prod (represents_reprSeq x))).congr
    refine h.mono fun i hi => ?_
    change _ = (pump (j i)).move (reprSeq t i) _
    rw [Pump.late _ hi.le]

/-! ## Constructing the lift -/

structure Mission (ρ : 𝓡) where
  r : RepresentativeSequence Rise
  k : RepresentativeSequence ℕ
  rep : Represents (fun i => (r i).scale (k i + 1)) ρ

namespace Mission

variable {ρ : 𝓡} (m : Mission ρ)

def N : Hyper ℕ := Hyper.mk fun i => m.k i + 1

def target (i) := (m.r i).scale (m.k i + 1)

theorem target_ge (i) : 1 ≤ m.target i := (m.r _).unit _

include m
theorem ge : 1 ≤ ρ := Represents.one.le m.rep (holds_of_all m.target_ge)

theorem norm_ge : 1 ≤ ‖ρ‖ := norm_one.symm.trans_le (AsymptoticField.norm_mono zero_le_one m.ge)

theorem count : m.N.Poly ∧ ‖m.N.colNat‖ ≤ ‖ρ‖ := by
  have h : m.N.up ≤ Hyper.mk m.target := by
    unfold N
    transfer i
    apply le_trans _ ((m.r i).count _)
    exact_mod_cast (Nat.lt_two_pow_self.le.trans
      (Nat.pow_le_pow_left (by decide : 2 ≤ 8) (m.k i + 1)))
  have rep := Hyper.projectsTo_mk.mpr m.rep
  have poly : m.N.Poly := rep.moderate.of_le m.N.up_nonneg h
  exact ⟨poly, AsymptoticField.norm_mono poly.colNat_nonneg (poly.moderate.represents.le rep h)⟩

def atIdx (i j : ℕ) := min j (m.k i + 1)

theorem size_le (i j) : (m.r i).scale (m.atIdx i j) ≤ m.target i :=
  (m.r i).scale_mono (min_le_right ..)

def size (j : Hyper ℕ) := realiz 𝓡 (fun i => (m.r i).scale (m.atIdx i (j.seq i)))

theorem size_represents (j) :
    Represents (fun i => (m.r i).scale (m.atIdx i (j.seq i))) (m.size j) :=
  represents_realiz (m.rep.poly.mono (holds_of_all fun i =>
    by rw [Real.norm_of_nonneg ((m.r i).pos _).le]; exact (m.size_le i _).trans (le_abs_self _)))

theorem heights (j) : 1 ≤ m.size j ∧ m.size j ≤ ρ :=
  ⟨Represents.one.le (m.size_represents j) (holds_of_all fun _ => Rise.unit ..),
   (m.size_represents j).le m.rep (holds_of_all fun _ => m.size_le ..)⟩

omit m [Scale] in
theorem seq_eq {j : Hyper ℕ} {a} (h : Represents a j) : Ev i, j.seq i = a i := by
  change Hyper.mk a = j at h
  subst j
  exact Hyper.seq_mk _

theorem ni_size : NearlyInternal m.size :=
  ⟨fun i j => (m.r i).scale (m.atIdx i j), fun _ _ _ hj =>
    (m.size_represents _).congr ((seq_eq hj).mono fun i h => by rw [h])⟩

omit m in
theorem ni {X X₀ : Type} [Model X (fun _ => X₀)]
    {f : Hyper ℕ → X → AsymptoticVector3} {F : RepresentativeSequence (ℕ → X₀ → Space)}
    (h : ∀ j, RepOn (fun i => F i (j.seq i)) (f j) univ) :
    NearlyInternal (Function.uncurry f) := by
  refine ⟨fun i => Function.uncurry (F i), ?_⟩
  intro q z _ hq
  have hz := h z.1 trivial hq.2
  exact hz.congr ((seq_eq hq.1).mono fun i e => by dsimp only; rw [e]; rfl)

def path (i j) := (m.r i).climb (m.atIdx i j)

theorem cumulative (a : RepresentativeSequence ℕ) :
    ∃ c d, Previous ‖ρ‖ (‖ρ‖ ^ fee) c d ∧ SMRep (fun i => m.path i (a i)) c ∧
      SMRep (fun i => (m.path i (a i)).symm) d := by
  have nh : ρ ^ fee ≠ 0 := pow_ne_zero _ (one_pos.trans_le m.ge).ne'
  have le i : m.atIdx i (a i) ≤ m.k i + 1 := min_le_right ..
  have width i := (m.r i).width (le i)
  have bound i x := pair_bound (f := m.path i (a i))
    (fun _ h => le_of_not_gt fun hh => h
      ((m.r i).far ((le i).trans (Nat.le_succ _)) hh)) x
  have hr := (m.rep.pow fee).inv nh
  have ha := (Represents.ofNat 10000).mul m.rep
  obtain ⟨c, hc, jc, vc⟩ := descend (E := Space) (X := AsymptoticVector3) hr ha (inv_ne_zero nh)
    (fun i => (width i).1) (fun i x => (bound i x).1)
  obtain ⟨d, hd, jd, vd⟩ := descend (E := Space) (X := AsymptoticVector3) hr ha (inv_ne_zero nh)
    (fun i => (width i).2) (fun i x => (bound i x).2)
  rw [norm_inv, norm_pow] at jc jd
  obtain ⟨left, right, det⟩ := descended_pair hc hd (fun _ => Rise.volume ..)
  have r := one_le_pow₀ m.norm_ge (n := fee)
  refine ⟨c, d, ⟨⟨r, hc.regOn, jc⟩, ⟨r, hd.regOn, jd⟩, left, right, ?_, det⟩, hc, hd⟩
  rw [norm_mul, norm_ofNat_col, one_mul] at vc vd
  exact fun x => le_antisymm (max_le (le_max_left ..) (vc x))
    (max_le (le_max_left ..) (by simpa only [left] using vd (c x)))

omit m in
theorem deck_reps {x} (hx : x ∈ deck) :
    Ev i, 1 / 4 ≤ wide (reprSeq x i) ∧ reprSeq x i 2 ≤ 7 := by
  have h := represents_reprSeq x
  exact ((Represents.one.div (Represents.ofNat 4) (by norm_num)).lt ((h 0).abs.max (h 1).abs) hx.1).mp
    (((h 2).lt (Represents.ofNat 7) hx.2).mono fun i hz hw => ⟨hw.le, hz.le⟩)

variable {last : AsymptoticVector3 → AsymptoticVector3}

def Final (last : AsymptoticVector3 → AsymptoticVector3) : Prop :=
  RepOn (fun i => (m.r i).climb (m.k i + 1)) last univ

theorem concise (hf : m.Final last) (x) : ‖x‖ ≤ max 1 ‖last x‖ := by
  have h := hf trivial (represents_reprSeq x)
  have s := (represents_reprSeq x).cmag.le
    ((Represents.ofNat 10000).mul ((Represents.ofNat 256).max ((Represents.ofNat 4).mul h.cmag)))
    (holds_of_all fun i => (m.r i).concise ..)
  rw [← norm_cmag x]
  apply (AsymptoticField.norm_mono (cmag_nonneg _) s).trans
  rw [norm_mul, norm_ofNat_col, one_mul]
  apply (max_estimate ..).trans
  simp only [norm_mul, norm_cmag, norm_ofNat_col, one_mul, le_rfl]

theorem pocket (hf : m.Final last) {x} (hx : ‖x‖ < 1) :
    last x = x + ρ • asymptoticUnitVec 2 := by
  apply (hf trivial (represents_reprSeq x)).eq
  apply ((represents_reprSeq x).add (m.rep.smul (represents_asymptoticUnitVec 2))).congr
  have hc : cmag x < 1 / 10000 := col_lt (by norm_num) (by
    rwa [norm_cmag, norm_div, norm_ofNat_col, norm_one, div_one])
  exact ((represents_reprSeq x).cmag.lt
    (Represents.one.div (Represents.ofNat _) (by norm_num)) hc).mono
    fun i h => ((m.r i).pocket _ h.le).symm

theorem split (hf : m.Final last) {x}
    (hw : wideC x < 25 * x 2) (hz : 10000 < x 2) :
    ‖ρ‖ ≤ ‖last x‖ := by
  suffices ρ ≤ last x 2 from
    (AsymptoticField.norm_mono (zero_le_one.trans m.ge) this).trans (norm_le_pi_norm ..)
  have h := represents_reprSeq x
  apply m.rep.le ((hf trivial h) 2)
  have w := ((h 0).abs.max (h 1).abs).lt ((Represents.ofNat 25).mul (h 2)) hw
  have z := (Represents.ofNat 10000).lt (h 2) hz
  internal i [w, z]
  exact ((m.r i).high w.le z.le _).1

theorem ascent : ∃ L : Lift, L.Good ρ := by
  choose f b draft smf smb using fun j : Hyper ℕ => draft j.seq
  choose c d span smc smd using fun j : Hyper ℕ => m.cumulative j.seq
  let L : Lift := ⟨m.N, m.size, f, b, c, d⟩
  have path (j : Hyper ℕ) (a : RepresentativeSequence ℕ)
    (ja : Represents a j) (x : AsymptoticVector3) :
      Represents (fun i => m.path i (a i) (reprSeq x i)) (c j x) :=
    ((smc j).repOn trivial (represents_reprSeq x)).congr ((seq_eq ja).mono fun i e => by
      rw [e])
  have hf : m.Final (c m.N) := by
    intro x y _ hx
    apply ((smc m.N).repOn trivial hx).congr
    have e : Ev i, m.N.seq i = m.k i + 1 := Hyper.seq_mk _
    exact e.mono fun i h => by dsimp only; rw [h, Mission.path, atIdx, min_self]
  have cut {j} (hj : j < m.N) : Ev i, j.seq i < m.k i + 1 := by
    unfold N at hj
    transfer i [hj]
    exact hj
  have run {j} (hj : j < m.N) {t : RepresentativeSequence ℝ} {u : 𝓡} (ht : Represents t u)
      {x : RepresentativeSequence Space} {y : AsymptoticVector3} (hx : Represents x y) :
      Represents (fun i => (m.r i).run (j.seq i) (t i) (x i)) (L.step j u y) := by
    have hs := m.size_represents j
    have hn := (one_pos.trans_le (m.heights j).1).ne'
    apply (hs.smul ((smf j).repOn trivial (ht.prod ((hs.inv hn).smul hx)))).congr
    exact (cut hj).mono fun i h => by
      rw [Rise.run_eq]
      dsimp only
      rw [atIdx, min_eq_left h.le]
  refine ⟨L, m.count.2, m.count.1, m.heights, m.ni_size, ?_, ?_, ?_, ?_,
    draft, span, ?_, ?_, ?_, ?_, m.concise hf, m.pocket hf, m.split hf⟩
  · exact ni (F := fun _ j q => (pump j).move q.1 q.2)
      (f := fun j => Function.uncurry (f j)) (fun j => (smf j).repOn)
  · exact ni (F := fun _ j q => ((pump j).move q.1).symm q.2)
      (f := fun j => Function.uncurry (b j)) (fun j => (smb j).repOn)
  · exact ni (F := fun i j => m.path i j) (fun j => (smc j).repOn)
  · exact ni (F := fun i j => (m.path i j).symm) (fun j => (smd j).repOn)
  · funext x
    apply (path 0 (fun _ => 0) rfl x).eq
    exact (represents_reprSeq x).congr
      (holds_of_all fun i => by simp [Mission.path, atIdx, Rise.climb])
  · intro j hj
    funext x
    have ej : Represents (fun i => j.seq i + 1) (j + 1) := by
      change Hyper.mk _ = _
      transfer i
      rfl
    apply (path _ _ ej x).eq
    apply (run hj Represents.one ((smc j).repOn trivial (represents_reprSeq x))).congr
    exact (cut hj).mono fun i h => by
      dsimp only [Mission.path, atIdx]
      rw [min_eq_left h.le, min_eq_left (show j.seq i + 1 ≤ m.k i + 1 from h),
          Rise.climb_succ]
  · intro j x hx
    apply ((smc j).repOn trivial (represents_reprSeq x)).eq
    apply (represents_reprSeq x).congr
    exact (deck_reps hx).mono fun i h => ((m.r i).anchored h.1 h.2 _).symm
  · intro j hj t x hx
    apply (run hj (represents_reprSeq t) (represents_reprSeq x)).eq
    apply (represents_reprSeq x).congr
    exact (deck_reps hx).mono fun i h => ((m.r i).idle h.1 h.2 _ _).symm

end Mission

public theorem lift {ρ} (h : 32 < ρ) : ∃ L : Lift, L.Good ρ := by
  choose r k hk using fun i => aim (reprSeq ρ i)
  apply Mission.ascent (ρ := ρ) ⟨r, k, ?_⟩
  exact (represents_reprSeq ρ).congr (((Represents.ofNat 32).lt (represents_reprSeq ρ) h).mono
    fun i hi => (hk i hi.le).symm)

end HarmonicTransfer.FoldingLayer.Wave.Axial

end

end OAI.MathematicalPhysics.NavierStokes
