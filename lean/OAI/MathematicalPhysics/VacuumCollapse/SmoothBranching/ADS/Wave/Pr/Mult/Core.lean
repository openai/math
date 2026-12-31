module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Mult.Polar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WavePackAPITubeAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore

/-!
# The flat operator at finite regularization

Expose an arbitrary liftable radial profile to also cover differences
of regularizers. We work on polar states; the gate gives a symmetric
low-angle energy-ratio cutoff, and includes the half-density factors.
The inner integral is spectrally compact in the time variable, before
inserting the time-test signal.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Mult

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

section
open scoped ZoomCalc.ZMove ZoomCalc.ZMove.Side ZoomCalc.ZReel
open ZoomCalc Pack Screen Matrix
open scoped ComplexConjugate

variable [Zoom]

def raw (e f : K) (s b : KS3) (D : Bell) (v : Hel) : Hel :=
  gate e f • (face e f s b D *ᵥ v)

abbrev Coat (R : K → K) := LiftsOn R (Set.Ici 0)

theorem coat_sash [GenericTheory] [IntegrationTheory] (h : K) : Coat (sash h) :=
  lift_sash .id (fun _ a => a) h

def note (R : K → K) (T e f : K) (s b : KS3) (D : Bell) (v : Hel) : Hel :=
  KC.phase ((e-f)*T) • R (gap s b) • raw e f s b D v

def stroke (R : K → K) (T : K) (D : Bell) (y : Sail) : Sail :=
  fun e s => ∫ᶻ b, (∫ᶻ f, note R T e f s b D (y f b)) ∂kProb3

abbrev Tune := K → Bell

def voyage (R : K → K) (χ : Tune) (y : Sail) : Sail :=
  fun e s => (4*K.pi) • ∫ᶻ T, stroke R T (χ T) y e s

section
variable (R : K → K) (T e f : K) (s b : KS3) (D F : Bell) (u v : Hel)

lemma peel {A : Type} [MulAction KC A] [SMul K A] [IsScalarTower K KC A]
    (c : K) (x : A) : (c:KC) • x = c • x := by
  rw [show (c:KC) = c • (1:KC) from by rw [KC.smul_def, mul_one], smul_assoc, one_smul]

theorem raw_smul (c : KC) :
    raw e f s b D (c • v) = c • raw e f s b D v := by
  rw [raw, raw, mulVec_smul, smul_comm]

theorem note_smul (c : KC) :
    note R T e f s b D (c • v) = c • note R T e f s b D v := by
  rw [note, note, raw_smul, smul_comm _ c, smul_comm _ c]

theorem note_add :
    note R T e f s b D (u+v) = note R T e f s b D u + note R T e f s b D v := by
  simp only [note, raw, mulVec_add, smul_add]

theorem add_note :
    note R T e f s b (D+F) v = note R T e f s b D v + note R T e f s b F v := by
  simp only [note, raw, face_add, add_mulVec, smul_add]

theorem smul_note (c : K) :
    note R T e f s b (c • D) v = c • note R T e f s b D v := by
  unfold note raw
  rw [face_smul, smul_mulVec, peel, smul_comm _ c, smul_comm _ c, smul_comm _ c]

theorem note_adjoint :
    kip (note R T e f s b D u) v = kip u (note R T f e b s D v) := by
  unfold note raw
  rw [kip_smul_left, kip_smul_right, KC.conj_phase, ← neg_mul, neg_sub,
    kip_real_left, kip_real_right, gap_swap, kip_real_left, kip_real_right, gate_swap,
    kip_mat (fun i j => conj_face ..)]

theorem note_sub_coat (R' : K → K) :
    note (R-R') T e f s b D u = note R T e f s b D u - note R' T e f s b D u := by
  rw [note, note, note, Pi.sub_apply, sub_smul, smul_sub]

end
section

variable (R : K → K) (χ η : Tune) (x y : Sail)

theorem voyage_add :
    voyage R χ (x+y) = voyage R χ x + voyage R χ y := by
  funext e s
  simp only [voyage, stroke, Pi.add_apply, note_add, integralZ_add, smul_add]

theorem voyage_smul (c : KC) :
    voyage R χ (c • x) = c • voyage R χ x := by
  funext e s
  simp only [voyage, stroke, Pi.smul_apply, note_smul, integralZ_csmul]
  rw [smul_comm]

theorem add_voyage :
    voyage R (χ+η) x = voyage R χ x + voyage R η x := by
  funext e s
  simp only [voyage, stroke, Pi.add_apply, add_note, integralZ_add, smul_add]

theorem smul_voyage (c : K) :
    voyage R (c • χ) x = c • voyage R χ x := by
  funext e s
  simp only [voyage, stroke, Pi.smul_apply, smul_note, integralZ_smul]
  rw [smul_comm]

theorem voyage_sub_coat (R' : K → K) :
    voyage (R-R') χ x = voyage R χ x - voyage R' χ x := by
  funext e s
  simp only [voyage, stroke, note_sub_coat, integralZ_sub, Pi.sub_apply, smul_sub]

end

variable {R : K → K} {T e f : K} {s b : KS3} {D : Bell} {u : Hel} {p a : ℝ}
  {y : Sail} {χ : Tune}

structure Contact (e f : K) (D : Bell) (u : Hel) : Prop where
  in_ne : u ≠ 0
  test : D ≠ 0
  gate : gate e f ≠ 0

theorem Contact.forward (c : Contact e f D u) (he : Firm a e) : Firm a f :=
  ratio_support ((mul_ne_zero_iff.mp c.gate).1) he

theorem Contact.back (c : Contact e f D u) (hf : Firm a f) : Firm a e :=
  ratio_support ((mul_ne_zero_iff.mp ((gate_swap ..).trans_ne c.gate)).1) hf

theorem Contact.shell (c : Contact e f D (y f b)) (hy : Sails p y) : Shell p e :=
  let ⟨_,ha,hf⟩ := hy.cut c.in_ne
  ⟨_,ha,c.back hf⟩

theorem raw_hit (h : raw e f s b D u ≠ 0) : Contact e f D u :=
  let ⟨g,n⟩ := smul_ne_zero_iff.mp h
  ⟨fun e => n (by rw [e, mulVec_zero]), fun e => n (by rw [e, face_zero, zero_mulVec]), g⟩

theorem note_hit (h : note R T e f s b D u ≠ 0) : Contact e f D u :=
  raw_hit (smul_ne_zero_iff.mp (smul_ne_zero_iff.mp h).2).2

theorem note_coat (h : note R T e f s b D u ≠ 0) : R (gap s b) ≠ 0 := by
  exact (smul_ne_zero_iff.mp (smul_ne_zero_iff.mp h).2).1

theorem note_cut (hy : Sails p y) (hn : note R T e f s b D (y f b) ≠ 0) :
    Price (-2*p) f :=
  (hy.cut (note_hit hn).in_ne).price

theorem voyage_hit (h : voyage R χ y e s ≠ 0) :
    ∃ T b f, note R T e f s b (χ T) (y f b) ≠ 0 :=
  let ⟨T,_,h₁⟩ := hit (smul_ne_zero_iff.mp h).2
  let ⟨b,_,h₂⟩ := hit h₁
  let ⟨f,_,h₃⟩ := hit h₂
  ⟨T,b,f,h₃⟩

theorem voyage_shell (hy : Sails p y) (h : voyage R χ y e s ≠ 0) : Shell p e :=
  let ⟨_,_,_,g⟩ := voyage_hit h
  (note_hit g).shell hy

section

theorem raw_door {q : ℝ} (hq : 2*p < q) (h : u ≠ 0 → Shell p f) :
    raw e f s b D u = door q e f • (face e f s b D *ᵥ u) := by
  rw [raw]
  by_cases hu : u = 0
  · rw [hu, mulVec_zero, smul_zero, smul_zero]
  obtain ⟨_,⟨ha,hb⟩,hf⟩ := h hu
  rw [door_eq hf (by zprice [hq,ha]) (hb.trans_lt hq)]

variable {A B : Type} [Reps A B] {S : Set A}
  {T e f : A → K} {s b : A → KS3} {D : A → Bell} {u : A → Hel}

lemma lift_raw (p : ℝ)
    (he : LiftsOn e S) (hf : LiftsOn f S) (hs : LiftsOn s S) (hb : LiftsOn b S)
    (hD : LiftsOn D S) (hu : LiftsOn u S)
    (h : ∀ i ∈ S, u i ≠ 0 → Shell p (f i)) :
    LiftsOn (fun i => raw (e i) (f i) (s i) (b i) (D i) (u i)) S := by
  refine (LiftsOn.smul (lift_door (2*p+1) he hf) ((move_face he hf hs hb hD).mulVec hu)).congr
    (fun i hi => (raw_door (lt_add_one _) (h i hi)).symm)

lemma lift_note (p : ℝ) (hR : Coat R) (hT : LiftsOn T S)
    (he : LiftsOn e S) (hf : LiftsOn f S) (hs : LiftsOn s S) (hb : LiftsOn b S)
    (hD : LiftsOn D S) (hu : LiftsOn u S)
    (h : ∀ i ∈ S, u i ≠ 0 → Shell p (f i)) :
    LiftsOn (fun i => note R (T i) (e i) (f i) (s i) (b i) (D i) (u i)) S :=
  have g : LiftsOn (fun i => gap (s i) (b i)) S := by zmove [hs,hb] <;> zside
  .smul (((he.sub hf).mul hT).phase) (.smul (hR.comp g (fun _ _ => gap_nn ..))
    (lift_raw p he hf hs hb hD hu h))

lemma at_note (hR : Coat R) (hy : Sails p y) (hT : LiftsOn T S)
    (he : LiftsOn e S) (hf : LiftsOn f S) (hs : LiftsOn s S) (hb : LiftsOn b S)
    (hD : LiftsOn D S) :
    LiftsOn (fun i => note R (T i) (e i) (f i) (s i) (b i) (D i) (y (f i) (b i))) S :=
  lift_note p hR hT he hf hs hb hD
    (hy.lift.comp (hf.pair hb) (fun _ _ => trivial)) (fun _ _ => hy.cut)

end

lemma arc_raw [ArcTheory] [ElemTheory]
    {e f : K → K} {s b : K → KS3} {D : K → Bell} {u : K → Hel}
    (he : Arc e) (hf : Arc f) (hs : Arc s) (hb : Arc b) (hD : Arc D) (hu : Arc u)
    (me : ∀ t ∈ delta, Firm a (e t)) (mf : ∀ t ∈ delta, Firm a (f t)) :
    Arc (fun t => raw (e t) (f t) (s t) (b t) (D t) (u t)) :=
  ((rel_ratio he hf me mf).mul ((rel_chip he me).mul (rel_chip hf mf))).smul
    (arc_mat (arc_face he hf hs hb hD) hu)

/-! For the internal analytic lemmas below we carry a common set of
background theories. -/
variable [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]
  [FourierTheory] [KAreaRender] [KAreaSym]
set_option linter.unusedSectionVars false

theorem note_phase :
    note R T e f s b D u = KC.phase (T*e - T*f) • note R 0 e f s b D u := by
  rw [note, note, mul_zero, KC.phase_zero, one_smul, ← mul_sub, mul_comm _ T]

theorem note_edge (hR : Coat R) (hy : Sails p y)
    (hn : (∫ᶻ f, note R T e f s b D (y f b)) ≠ 0) : Price (-(2*p)) T := by
  have k : Width (2*p) (fun f => note R 0 e f s b D (y f b)) := by
    refine ⟨?_, ⟨_, fun _ => note_cut hy⟩, ?_⟩
    · zmove [at_note hR hy]
    intro g ag hg
    apply arc_supp
    intro i hi hn
    obtain ⟨a,ha,hf⟩ := hy.cut (note_hit hn).in_ne
    have h : ∀ t ∈ delta, Firm a (g t) := firm_walk ag hi hf
      (fun t ht => (hg t ht).price.mono ha.2)
    unfold note
    simp only [mul_zero, KC.phase_zero, one_smul]
    exact (Arc.const (R (gap s b))).smul
      (arc_raw (.const _) ag (.const _) (.const _) (.const _) (hy.energy ag hg b)
        (fun _ _ => (note_hit hn).back hf) h)
  exact k.test _ (fun _ => note_phase) hn

theorem stroke_edge (hR : Coat R) (hy : Sails p y)
    (hn : stroke R T D y e s ≠ 0) : Price (-(2*p)) T :=
  let ⟨_,_,h⟩ := hit hn
  note_edge hR hy h

section
variable {A B : Type} [Reps A B] {S : Set A} {y : A → Sail}
  {T e : A → K} {s : A → KS3} {D : A → Bell}

theorem lift_stroke (hR : Coat R)
    (hy : ∀ i ∈ S, Sails p (y i))
    (hl : LiftsOn (fun i : A × K × KS3 => y i.1 i.2.1 i.2.2) (S ×ˢ Set.univ))
    (hT : LiftsOn T S) (he : LiftsOn e S) (hs : LiftsOn s S) (hD : LiftsOn D S) :
    LiftsOn (fun i => stroke R (T i) (D i) (y i) (e i) (s i)) S := by
  unfold stroke
  zreel [0,-2*p]
  · zmove [lift_note p hR,hT,he,hs,hD,hl] <;> try zside
    exact fun i hi => (hy _ hi.1).cut
  · exact fun _ hi _ _ hn => ⟨trivial,note_cut (hy _ hi) hn⟩

theorem at_stroke (hR : Coat R) {y : Sail} (hy : Sails p y)
    (hT : LiftsOn T S) (he : LiftsOn e S) (hs : LiftsOn s S) (hD : LiftsOn D S) :
    LiftsOn (fun i => stroke R (T i) (D i) y (e i) (s i)) S :=
  lift_stroke hR (fun _ _ => hy) (hy.lift.comp (.snd .id) (fun _ _ => trivial)) hT he hs hD

theorem lift_voyage (hR : Coat R)
    (hy : ∀ i ∈ S, Sails p (y i))
    (hl : LiftsOn (fun i : A × K × KS3 => y i.1 i.2.1 i.2.2) (S ×ˢ Set.univ))
    (he : LiftsOn e S) (hs : LiftsOn s S)
    {χ : A → Tune} (hχ : LiftsOn (Function.uncurry χ) (S ×ˢ Set.univ)) :
    LiftsOn (fun i => voyage R (χ i) (y i) (e i) (s i)) S := by
  unfold voyage
  refine (LiftsOn.const _).smul ?_
  zreel [-(2*p)]
  · apply lift_stroke hR (fun _ h => hy _ h.1)
    all_goals zmove [hl,he,hs,hχ] <;> zside
  · exact fun _ hi _ _ => stroke_edge hR (hy _ hi)

end

theorem voyage_local (hR : Coat R) (hy : Sails p y)
    {η : Tune} (h : ∀ t, Price (-(2*p)) t → χ t = η t) :
    voyage R χ y = voyage R η y := by
  funext e s
  unfold voyage
  refine congrArg _ (integralZ_congr' (fun T _ => ?_))
  by_cases g : Price (-(2*p)) T
  · rw [h T g]
  have z (D) : stroke R T D y e s = 0 := by_contra fun n => g (stroke_edge hR hy n)
  rw [z,z]

/-- Keep frequency jump fixed; the two energies move on the same scale.
Rotate the integration variable in step with the output spinor, so the
angular gap factor is constant. -/
theorem stroke_swing (hR : Coat R) (hy : Sails p y) :
    stroke R T D y e s = ∫ᶻ b, (∫ᶻ ω,
        note R T e (e+ω) s (rotS (spFrame s) b) D
          (y (e+ω) (rotS (spFrame s) b))) ∂kProb3 := by
  unfold stroke
  zreel [0,-2*p] => [] valid
  · zmove [at_note hR hy]
  · exact fun _ _ hn => ⟨trivial,note_cut hy hn⟩
  intro h
  rw [through (kOrth_spin (spFrame s)) h.1.1]
  exact integralZ_congr' fun b _ => shift e (h.2 _ trivial)

theorem arc_stroke (hR : Coat R) (hy : Sails p y)
    {e : K → K} {s : K → KS3} (w : Walk p a e s) :
    Arc (fun t => stroke R T D y (e t) (s t)) := by
  simp only [stroke_swing hR hy]
  zreel [0,-2*p]
  · intro t _
    zmove [at_note hR hy]
  · intro t ht i _ hn
    refine ⟨trivial, ?_⟩
    zprice [note_cut hy hn, w.firm _ ht, w.ok.1]
  · rintro ⟨b,ω⟩ -
    dsimp only
    apply arc_supp
    intro i hi hn
    have v := w.follow hi ((note_hit hn).forward (w.firm _ hi)) b
    simp only [note, gap_follow, sub_add_eq_sub_sub, sub_self]
    exact (Arc.const _).smul' ((Arc.const _).smul
      (arc_raw w.ae v.ae w.asph v.asph (.const _) (hy.arc v) w.firm v.firm))

theorem note_turns (θ : K) (i : Fin 2) :
    note R T e f (twist θ s) b D u i =
      KC.phase (winding i * θ) * note R T e f s b D u i := by
  unfold note raw
  rw [gap_twist]
  simp only [Pi.smul_apply, mulVec, dotProduct, face_twist, mul_assoc, ← Finset.mul_sum]
  simp only [KC.smul_def, smul_eq_mul]
  simp_rw [mul_left_comm _ (KC.phase (winding i * θ))]

theorem voyage_turns : Turns (voyage R χ y) := by
  intro e θ s i
  simp only [voyage, stroke, Pi.smul_apply, integralZ_apply, note_turns]
  simp only [← smul_eq_mul (α := KC), integralZ_csmul]
  rw [smul_comm]

theorem sails_voyage (hR : Coat R) (hy : Sails p y) (hχ : Lifts χ) :
    Sails p (voyage R χ y) where
  lift :=
    lift_voyage hR (fun _ _ => hy) (hy.lift.comp (.snd .id) (fun _ _ => trivial))
      (.fst .id) (.snd .id) (hχ.comp (.snd .id) (fun _ _ => trivial))
  cut := voyage_shell hy
  turns := voyage_turns
  arc w := by
    unfold voyage
    refine (Arc.const _).smul ?_
    zreel [-(2*p)]
    · intro t ht
      zmove [at_stroke hR hy, hχ]
      exact fun _ _ => trivial
    · exact fun _ _ _ _ => stroke_edge hR hy
    · exact fun _ _ => arc_stroke hR hy w

/-! Covariance -/

theorem stroke_reindex (hR : Coat R) (hy : Sails p y) {v : Sp → Sp} (hv : KOrth v) :
    stroke R T D y e s = ∫ᶻ b, (∫ᶻ f, note R T e f s (mapSph hv b) D
      (y f (mapSph hv b))) ∂kProb3 := by
  unfold stroke
  refine through hv ?_
  change LiftsOn _ _
  zreel [-2*p]
  · zmove [at_note hR hy]
  · exact fun _ _ _ _ => note_cut hy

theorem sum_rev (w : Fin 2 → KC) : (∑ i, w i) = ∑ i : Fin 2, w i.rev := by
  rw [Fin.sum_univ_two, Fin.sum_univ_two, add_comm]; rfl

theorem note_flip (i : Fin 2) :
    note R T e f s b D (fun j => u j.rev) i =
      note R T e f (invS s) (invS b) D u i.rev := by
  unfold note raw
  rw [gap_inv]
  simp only [Pi.smul_apply, mulVec, dotProduct, face_inv, Fin.rev_rev]
  rw [sum_rev]
  simp only [Fin.rev_rev]

theorem stroke_flip (hR : Coat R) (hy : Sails p y) (i : Fin 2) :
    stroke R T D (fun f b j => y f (invS b) j.rev) e s i =
      stroke R T D y e (invS s) i.rev := by
  rw [stroke_reindex hR hy kOrth_antip]
  unfold stroke
  simp only [integralZ_apply, note_flip]
  rfl

theorem note_spin (q : KS3) :
    note R T e f s b (whirl q.rotate D) u =
      note R T e f (rotS q⁻¹ s) (rotS q⁻¹ b) D u := by
  have r (s : KS3) : rotS q (rotS q⁻¹ s) = s := by simpa using rot_inv q⁻¹ s
  unfold note raw
  rw [gap_rot, ← face_rot (q := q) (s := rotS q⁻¹ s), r, r]

theorem stroke_spin (hR : Coat R) (hy : Sails p y) (q : KS3) :
    stroke R T (whirl q.rotate D) (fun f b => y f (rotS q⁻¹ b)) e s =
      stroke R T D y e (rotS q⁻¹ s) := by
  rw [stroke_reindex hR hy (kOrth_spin q⁻¹)]
  unfold stroke
  simp only [note_spin]
  rfl

theorem note_shift (t : K) :
    note R T e f s b D (KC.phase (t*f) • u) =
      KC.phase (t*e) • note R (T-t) e f s b D u := by
  rw [note_smul, note, note, ← mul_smul, ← mul_smul (KC.phase (t*e)),
    ← KC.phase_add, ← KC.phase_add, show t*f + (e-f)*T = t*e + (e-f)*(T-t) by ring]

theorem stroke_shift (t : K) :
    stroke R T D (fun f b => KC.phase (t*f) • y f b) e s =
      KC.phase (t*e) • stroke R (T-t) D y e s := by
  simp only [stroke, note_shift, integralZ_csmul]

theorem voyage_shift (hR : Coat R) (hy : Sails p y) (hχ : Lifts χ) (t : K) :
    voyage R (fun T => χ (T-t)) (fun f b => KC.phase (t*f) • y f b) e s =
      KC.phase (t*e) • voyage R χ y e s := by
  have hi : IntegrableZ (fun T => stroke R T (χ T) y e s) volumeZ :=
    integrableZ_volumeZ.mpr ⟨at_stroke hR hy .id (.const _) (.const _) hχ,
      _, fun _ => stroke_edge hR hy⟩
  simp only [voyage, stroke_shift, integralZ_csmul]
  rw [← volumeZ_translate (-t) hi, smul_comm (4*K.pi)]
  simp only [sub_eq_add_neg]

/-- Operator on the original state space. -/
def launch (R : K → K) (χ : Tune) (x : Rad) : Rad :=
  dock (voyage R χ (load x))

variable {x : Rad}

theorem load_launch (hx : RadBand p x) :
    load (launch R χ x) = voyage R χ (load x) :=
  load_dock fun _ _ h => (voyage_shell (sails_load hx) h).pos

theorem launch_spin (hR : Coat R) (hx : RadBand p x) (q : KS3) :
    launch R (fun T => whirl q.rotate (χ T)) (rspin q x) = rspin q (launch R χ x) := by
  funext z
  have eq := funext fun e => funext fun s => load_spin (x := x) q e s
  change _ = launch R χ x (spin q⁻¹ z)
  rw [launch, launch, dock, dock, erg_spin]
  by_cases hr : root (erg z) = 0
  · rw [hr, _root_.inv_zero, zero_smul, zero_smul]
  rw [eq, sph_map (kOrth_spin _) (erg_pos.mp (root_support hr))]
  simp only [voyage, stroke_spin hR (sails_load hx)]
  rfl

theorem launch_flip (hR : Coat R) (hx : RadBand p x) :
    launch R χ (rflip x) = rflip (launch R χ x) := by
  funext z i
  have eq := funext fun e => funext fun s => funext fun j => load_flip (x := x) e s j
  change _ = launch R χ x (antip z) i.rev
  rw [launch, launch, dock, dock, erg_antip]
  by_cases hr : root (erg z) = 0
  · rw [hr, _root_.inv_zero, zero_smul, zero_smul]
    rfl
  rw [eq, sph_map kOrth_antip (erg_pos.mp (root_support hr))]
  simp only [voyage, Pi.smul_apply, integralZ_apply, stroke_flip hR (sails_load hx)]
  rfl

theorem launch_shift (hR : Coat R) (hx : RadBand p x) (hχ : Lifts χ) (t : K) :
    launch R (fun T => χ (T-t)) (rshift t x) = rshift t (launch R χ x) := by
  funext z
  have eq := funext fun e => funext fun s => load_shift (x := x) t e s
  change _ = _ • launch R χ x z
  rw [launch, launch, dock, dock, eq, voyage_shift hR (sails_load hx) hχ, smul_comm]

theorem launch_band [KGeom] (hR : Coat R) (hx : RadBand p x) (hχ : Lifts χ) :
    RadBand p (launch R χ x) :=
  dock_band (sails_voyage hR (sails_load hx) hχ)

theorem lift_launch {A B : Type} [Reps A B] {S : Set A} {x : A → Rad} {χ : A → Tune}
    (hR : Coat R) (hx : ∀ i ∈ S, RadBand p (x i))
    (hl : LiftsOn (Function.uncurry x) (S ×ˢ Set.univ))
    (hχ : LiftsOn (Function.uncurry χ) (S ×ˢ Set.univ)) :
    LiftsOn (fun j => launch R (χ j.1) (x j.1) j.2) (S ×ˢ Set.univ) := by
  have g (i) (hi : i ∈ S) := sails_load (hx i hi)
  refine dock_lift (fun j hj => sails_voyage hR (g _ hj.1)
      (hχ.comp (.pair (.const _) .id) (fun _ _ => ⟨hj.1,trivial⟩))) ?_ (.snd .id)
  exact lift_voyage hR (fun j h => g _ h.1.1)
    ((lift_load hl).comp (.pair (.fst (.fst (.fst .id))) (.snd .id))
      (fun _ h => ⟨h.1.1.1,trivial⟩))
    (.fst (.snd .id)) (.snd (.snd .id))
    (hχ.comp (.pair (.fst (.fst (.fst .id))) (.snd .id))
      (fun _ h => ⟨h.1.1.1,trivial⟩))

/-! Adjoint -/

def trim (p : ℝ) (χ : Tune) : Tune :=
  fun T => cap (-(2*p)-1) T • χ T

lemma voyage_trim (hR : Coat R) (hy : Sails p y) :
    voyage R χ y = voyage R (trim p χ) y :=
  voyage_local hR hy (fun T h => by rw [trim, cap_one (by zprice [h]), one_smul])

lemma trim_compact (p : ℝ) (χ : Tune) : BoundSupportZ (trim p χ) :=
  ⟨_, fun _ h => cap_support (smul_ne_zero_iff.mp h).1⟩

lemma lift_trim (p : ℝ) (hχ : Lifts χ) : Lifts (trim p χ) :=
  (lift_cap _ .id).smul hχ

theorem adjoint_sails (hR : Coat R) {z : Sail} (hy : Sails p y)
    (hz : Sails p z) (hχ : Lifts χ) (hc : BoundSupportZ χ) :
    (∫ᶻ s, (∫ᶻ e, kip (voyage R χ y e s) (z e s)) ∂kProb3) =
      ∫ᶻ s, (∫ᶻ e, kip (y e s) (voyage R χ z e s)) ∂kProb3 := by
  obtain ⟨q,hq⟩ := hc
  simp only [voyage, stroke, kip_real_left, kip_real_right, integralZ_smul,
    kip_integralZ_left, kip_integralZ_right]
  refine congrArg _ ?_
  zreel [0,-2*p,q,0,-2*p] => [4,5,3]
  · zmove [at_note hR hy,hχ,hz.lift] <;> zside
  · intro x _ hn
    obtain ⟨h,_⟩ := kip_hit hn
    have c := note_hit h
    exact ⟨trivial, (c.shell hy).price, hq _ c.test, trivial, note_cut hy h⟩
  · simp only [note_adjoint]

theorem launch_adjoint [SpinTheory] [KGeom] {x z : Rad} (hR : Coat R)
    (hx : RadBand p x) (hz : RadBand p z) (hχ : Lifts χ) :
    kip2 (launch R χ x) z = kip2 x (launch R χ z) := by
  have a := sails_load hx
  have b := sails_load hz
  rw [kip2_load (launch_band hR hx hχ) hz, kip2_load hx (launch_band hR hz hχ),
    load_launch hx, load_launch hz, voyage_trim hR a, voyage_trim hR b,
    adjoint_sails hR a b (lift_trim p hχ) (trim_compact ..)]

/-! Uniform estimate. The parallel-incidence zero of the numerator pays
a gain on a profile supported near the diagonal. -/

structure Gain (R : K → K) (a : ℝ) : Prop where
  coat : Coat R
  size (s b : KS3) : Price 0 (gap s b * R (gap s b))
  near (s b : KS3) : R (gap s b) ≠ 0 → Price a (jump s b)

lemma gain_sash (h : K) : Gain (sash h) 0 where
  coat := coat_sash h
  size s b := by
    rw [mul_comm]
    exact price_weight_sash h (gap_nn ..)
  near s b _ := price_jump s b

lemma gain_diff {h k : K} (hh : Firm a h) (hk : Firm p k) (ha : a ≤ p) :
    Gain (sash h - sash k) a where
  coat := (coat_sash h).sub (coat_sash k)
  size s b := by
    rw [Pi.sub_apply, mul_sub]
    exact ((gain_sash h).size s b).sub ((gain_sash k).size s b)
  near _ _ d := support_sash hh.2 hk.2 ha (sub_ne_zero.mp d)

variable {m n : ℝ}

lemma price_note (hp : 0 ≤ p) (hg : Gain R a) (hy : Sails p y)
    (hm : Price m D) (hn : Price n y) :
    Price (a+m+n - 30*p) (gap s b • note R T e f s b D (y f b)) := by
  by_cases h : note R T e f s b D (y f b) = 0
  · rw [h, smul_zero]; exact .zero
  have c := note_hit h
  obtain ⟨q,hq,hf⟩ := hy.cut c.in_ne
  have he := c.back hf
  have d : Price (max a 0) (jump s b) := by
    zprice [hg.near s b (note_coat h), price_jump s b]
  have lo : -(2*p) ≤ q := by zprice [hq.1]
  have key := price_face (by zprice [hp]) (he.2.price.mono lo) (hf.2.price.mono lo)
    (by zprice [hp]) d hm
  rw [note, smul_comm, ← mul_smul, raw]
  exact (Price.phase _ |>.smul ((hg.size s b).smul
    ((price_gate he hf).smul (price_mat key (hn f b))))).mono (by zprice [hq.2])

variable [PolarTheory]

lemma price_stroke (hp : 0 ≤ p) (hg : Gain R a) (hy : Sails p y)
    (hm : Price m D) (hn : Price n y) :
    Price (a+m+n - 32*p) (stroke R T D y) := by
  intro e s
  refine angle_price s ?_ ?_
  · change LiftsOn _ _
    zreel [-2*p]
    · zmove [at_note hg.coat hy]
    · exact fun _ _ _ _ => note_cut hy
  · intro b
    rw [← integralZ_smul]
    refine fee (-2*p) ?_ (fun _ h => note_cut hy (smul_ne_zero_iff.mp h).2) ?_
    · zmove [at_note hg.coat hy]
    · exact fun _ => (price_note hp hg hy hm hn).mono (by zprice [])

lemma price_voyage (hp : 0 ≤ p) (hg : Gain R a) (hy : Sails p y)
    (hχ : Lifts χ) (hm : Price m χ) (hn : Price n y) :
    Price (a+m+n - 34*p) (voyage R χ y) := by
  intro e s
  have k : Price 0 (4*K.pi) := by zprice []
  rw [voyage, ← zero_add (_-34*p)]
  exact k.smul (fee (-(2*p))
    (at_stroke hg.coat hy .id (.const _) (.const _) hχ)
    (fun _ => stroke_edge hg.coat hy)
    (fun t => (price_stroke hp hg hy (hm t) hn e s).mono (by zprice [])))

lemma price_launch (hp : 0 ≤ p) (hg : Gain R a) (hx : RadBand p x)
    (hχ : Lifts χ) (hm : Price m χ) (hn : Price n x) :
    Price (a+m+n - 36*p) (launch R χ x) :=
  let hy := sails_load hx
  (price_dock (fun _ _ => voyage_shell hy)
    (price_voyage hp hg hy hχ hm (price_load hx hn))).mono (by zprice [])

end

/-!
## Removing the regularizer

The chosen extension is pointwise in the output spinor and helicity
(the operator lives on *all* states). For the states in the estimates it
is simply convergence with a power rate.
-/

open ZoomCalc Pack Screen Matrix
open scoped ComplexConjugate

section
variable [Zoom]

def pointLim (y : K → Rad) : Rad := fun z i => tailLim (fun h => y h z i)

abbrev regOp (h : K) := launch (sash h)

def wash (χ : Tune) (x : Rad) : Rad := pointLim (fun h => regOp h χ x)

def tideOnly (χ : Signal) : Tune := fun T => (χ T,0)
def poleOnly (v : V) : Tune := fun _ => (0,v)

end

@[instance_reducible]
def actualTide : Tide where
  op χ := wash (tideOnly χ)
  spin v := wash (poleOnly v)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Pr.Mult.actualTide

variable [Zoom]

lemma pointLim_congr_add {y u v : K → Rad} (h : ∀ i, y i = u i + v i) :
    pointLim y = pointLim u + pointLim v := by
  rw [funext h]
  funext z j
  exact tailLim.map_add (fun i => u i z j) (fun i => v i z j)

lemma pointLim_congr_smul {y u : K → Rad} {c : KC} (h : ∀ i, y i = c • u i) :
    pointLim y = c • pointLim u := by
  rw [funext h]
  funext z j
  exact tailLim.map_smul _ (fun i => u i z j)

lemma wash_add (χ : Tune) (x y : Rad) : wash χ (x+y) = wash χ x + wash χ y :=
  pointLim_congr_add (fun _ => by unfold regOp launch; rw [load_add, voyage_add, dock_add])

lemma add_wash (χ η : Tune) (x : Rad) : wash (χ+η) x = wash χ x + wash η x :=
  pointLim_congr_add (fun _ => by unfold regOp launch; rw [add_voyage, dock_add])

lemma wash_smul (c : KC) (χ : Tune) (x : Rad) : wash χ (c • x) = c • wash χ x :=
  pointLim_congr_smul (fun _ => by unfold regOp launch; rw [load_smul, voyage_smul, dock_smul])

lemma smul_wash (c : K) (χ : Tune) (x : Rad) : wash (c • χ) x = c • wash χ x := by
  rw [← peel c (wash χ x)]
  exact pointLim_congr_smul (fun _ => by
    unfold regOp launch
    rw [smul_voyage, ← peel, dock_smul])

-- Carry common background through the internal analytic lemmas.

variable [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]
  [FourierTheory] [KAreaRender] [KAreaSym] [SpinTheory] [PolarTheory] [KGeom]
set_option linter.unusedSectionVars false

variable {p m n : ℝ} {x y : Rad} {χ : Tune}

lemma wash_spin (hx : RadBand p x) (q : KS3) :
    wash (fun T => whirl q.rotate (χ T)) (rspin q x) = rspin q (wash χ x) := by
  rw [wash, funext (fun _ => launch_spin (coat_sash _) hx q)]
  rfl

lemma wash_flip (hx : RadBand p x) : wash χ (rflip x) = rflip (wash χ x) := by
  rw [wash, funext (fun _ => launch_flip (coat_sash _) hx)]
  rfl

lemma wash_shift (hx : RadBand p x) (hχ : Lifts χ) (t : K) :
    wash (fun T => χ (T-t)) (rshift t x) = rshift t (wash χ x) := by
  rw [wash, funext (fun _ => launch_shift (coat_sash _) hx hχ t)]
  funext z i
  exact tailLim.map_smul (KC.phase (t*erg z)) (fun h => regOp h χ x z i)

lemma wash_error (hp : 0 ≤ p) (hx : RadBand p x) (hχ : Lifts χ)
    (hm : Price m χ) (hn : Price n x) {a : ℝ} {h : K} (hh : Firm a h) :
    Price (a+(m+n-36*p)) (regOp h χ x - wash χ x) := by
  have d (h k : K) :
      regOp h χ x - regOp k χ x = launch (sash h - sash k) χ x := by
    unfold regOp launch
    rw [voyage_sub_coat]
    funext z
    exact (smul_sub ..).symm
  have diff {a b : ℝ} {h k : K} (h₁ : Firm a h) (h₂ : Firm b k) (hab : a ≤ b) :
      Price (a+(m+n-36*p)) (regOp h χ x - regOp k χ x) := by
    rw [d]
    exact (price_launch hp (gain_diff h₁ h₂ hab) hx hχ hm hn).mono (by zprice [])
  intro z i
  exact tailLim_price (w := fun k => regOp k χ x z i)
    (fun h₁ h₂ hab => diff h₁ h₂ hab z i) hh

lemma wash_price (hp : 0 ≤ p) (hx : RadBand p x) (hχ : Lifts χ)
    (hm : Price m χ) (hn : Price n x) :
    Price (m+n-36*p) (wash χ x) := by
  have h := wash_error hp hx hχ hm hn (mon_firm 0)
  have g := price_launch hp (gain_sash (mon 0)) hx hχ hm hn
  rw [zero_add] at h g
  rw [← sub_sub_cancel (regOp (mon 0) χ x) (wash χ x)]
  exact g.sub h

lemma lift_wash {A B : Type} [Reps A B] {S : Set A} {x : A → Rad} {χ : A → Tune}
    (hp : 0 ≤ p) (hx : ∀ i ∈ S, RadBand p (x i))
    (hm : ∀ i ∈ S, Price m (χ i)) (hn : ∀ i ∈ S, Price n (x i))
    (hl : LiftsOn (Function.uncurry x) (S ×ˢ Set.univ))
    (hχ : LiftsOn (Function.uncurry χ) (S ×ˢ Set.univ)) :
    LiftsOn (fun j => wash (χ j.1) (x j.1) j.2) (S ×ˢ Set.univ) := by
  apply LiftsOn.limit
  intro a
  refine ⟨_, lift_launch (coat_sash (mon (a-(m+n-36*p)))) hx hl hχ, fun j hj => ?_⟩
  exact ((wash_error hp (hx _ hj.1) (hχ.comp (.pair (.const _) .id) (fun _ _ => ⟨hj.1,trivial⟩))
    (hm _ hj.1) (hn _ hj.1) (mon_firm _)).mono (sub_add_cancel ..).ge) _

open Filter

theorem wash_lim (hp : 0 ≤ p) (hx : RadBand p x) (hχ : Lifts χ) :
    LimZ atTop (fun a => regOp (mon a) χ x) (wash χ x) := by
  have eq (h) : regOp h χ x = regOp h (trim p χ) x :=
    congrArg dock (voyage_trim (coat_sash h) (sails_load hx))
  simp only [wash, eq]
  have l := lift_trim p hχ
  obtain ⟨_, s,hs,_,hs'⟩ := integrableZ_volumeZ.mpr ⟨l,trim_compact ..⟩
  obtain ⟨m,h⟩ := hs.exists_price_image (l.restrict s)
  have hm : Price m (trim p χ) := by
    intro t
    by_cases e : trim p χ t = 0
    · rw [e]; exact .zero
    exact h _ (hs' _ trivial e)
  obtain ⟨n,hn⟩ := hx.band.exists_price
  exact fun q => (eventually_ge_atTop (q-(m+n-36*p))).mono fun a ha =>
    (wash_error hp hx l hm hn (mon_firm a)).mono (sub_le_iff_le_add.mp ha)

theorem wash_band (hp : 0 ≤ p) (hx : RadBand p x) (hχ : Lifts χ) :
    RadBand p (wash χ x) :=
  closed_radBand.limZ (.of_forall fun _ => launch_band (coat_sash _) hx hχ) (wash_lim hp hx hχ)

theorem wash_pair (hp : 0 ≤ p) (hx : RadBand p x) (hy : RadBand p y) (hχ : Lifts χ) :
    LimZ atTop (fun a => kip2 y (regOp (mon a) χ x)) (kip2 y (wash χ x)) := by
  have l := (wash_band hp hx hχ).band.lifts
  obtain ⟨n,hn⟩ := hy.band.exists_price
  intro q
  refine (wash_lim hp hx hχ (q-n-Nat.card (Cart.Index Sp) * -p)).mono (fun a ha => ?_)
  rw [← kip2_sub_right]
  exact (price_kip_left hy ((launch_band (coat_sash _) hx hχ).band.lifts.sub l) hn ha).mono
    (by zprice [])

theorem wash_pair' (hp : 0 ≤ p) (hx : RadBand p x) (hy : RadBand p y) (hχ : Lifts χ) :
    LimZ atTop (fun a => kip2 (regOp (mon a) χ x) y) (kip2 (wash χ x) y) := by
  intro q
  refine (wash_pair hp hx hy hχ q).mono (fun a ha => ?_)
  simpa only [map_sub, kip2_conj_symm] using ha.conj

theorem wash_adjoint (hp : 0 ≤ p) (hx : RadBand p x) (hy : RadBand p y) (hχ : Lifts χ) :
    kip2 x (wash χ y) = kip2 (wash χ x) y :=
  (wash_pair hp hy hx hχ).uniq ((wash_pair' hp hx hy hχ).congr
    (.of_forall (fun _ => launch_adjoint (coat_sash _) hx hy hχ)))

/-! Variation in a path of test signals. This calculus lemma will be
used to differentiate the covariance identities. -/

lemma wash_rsmul (c : K) (χ : Tune) (x : Rad) : wash χ (c • x) = c • wash χ x := by
  rw [← peel, wash_smul, peel]

lemma wash_sub (χ : Tune) (x y : Rad) : wash χ (x-y) = wash χ x - wash χ y :=
  eq_sub_of_add_eq (by rw [← wash_add, sub_add_cancel])

lemma sub_wash (χ η : Tune) (x : Rad) : wash (χ-η) x = wash χ x - wash η x :=
  eq_sub_of_add_eq (by rw [← add_wash, sub_add_cancel])

structure Dial (r m : ℝ) (C : K → Tune) (D : Tune) : Prop where
  radius : 0 ≤ r
  lifts (t : K) : High r t → Lifts (C t)
  price (t : K) : High r t → Price m (C t)
  hol (u : K) : Hol (fun t => C t u) (disc r 0)
  has (u : K) : HasDifZ (fun t => C t u) 0 1 (D u)

namespace Dial

variable {r a : ℝ} {C : K → Tune} {D : Tune}
  (h : Dial r m C D) {t : K}
include h

lemma price' (u : K) (s : K) (hs : s ∈ disc r 0) : Price m (C s u) :=
  h.price _ (by rw [← sub_zero s]; exact hs) u

lemma lip (ha : r < a) (ht : Price a t) :
    Price (m+a-r) (C t - C 0) :=
  have hd : Price a (t-0) := by rwa [sub_zero]
  fun u => (h.hol u).price_sub_disc (h.price' u) (hd.high ha) mem_disc_self hd

lemma slope (ha : r < a) (ht : ExactPrice a t) :
    Price (m+a-2*r) (t⁻¹ • (C t - C 0) - D) := by
  have hd : Price a (t-0) := by rw [sub_zero]; exact ht.1
  intro u
  have k := ht.2.inv.smul ((h.hol u).price_sub_difZ_disc (h.price' u) (hd.high ha) hd)
  rw [sub_zero, ((h.hol u).at_disc mem_disc_self).difZ_eq_smul t, (h.has u).difZ, smul_sub,
    inv_smul_smul₀ ht.2.ne_zero] at k
  exact k.mono (by zprice [])

lemma lifts_deriv : Lifts D := by
  apply LiftsOn.limit
  intro q
  let a := max (r+1) (q-m+2*r)
  have ha : r < a := (lt_add_one _).trans_le (le_max_left ..)
  let t := mon a
  have g : Lifts (fun u => t⁻¹ • (C t u - C 0 u)) :=
    LiftsOn.smul (.const _) ((h.lifts t ((Price.mon a).high ha)).sub (h.lifts 0 .zero))
  have hp := (h.slope ha (.mon _)).mono (show q ≤ _ by unfold a; zprice [])
  exact ⟨_, g, fun u _ => hp u⟩

lemma variation (hp : 0 ≤ p) {X : K → Rad} {v : Rad}
    (hX : ∀ t, High r t → RadBand p (X t)) (hv : RadBand p v)
    (hd : HasDifZ X 0 1 v) :
    HasDifZ (fun t => wash (C t) (X t)) 0 1 (wash D (X 0) + wash (C 0) v) := by
  have h₀ := hX _ (.zero)
  obtain ⟨j,hj⟩ := h₀.band.exists_price
  obtain ⟨k,hk⟩ := hv.band.exists_price
  intro q
  let l := q-m+36*p
  obtain ⟨s, hs⟩ := hd l
  refine ⟨max (max s (r+1)) (max (l+2*r-j) (l+r-k)), ?_⟩
  intro t ht hn
  have hsec := hs _ (ht.mono ((le_max_left ..).trans (le_max_left ..))) hn
  rw [smul_eq_mul, mul_one, zero_add] at hsec ⊢
  obtain ⟨b,hb⟩ := exists_exact hn
  have ha : r < b := by zprice [ht,hb]
  have g := hb.1.high ha
  have h₁ := h.lifts t g
  have h₂ := h₁.sub (h.lifts 0 .zero)
  have h₃ := (LiftsOn.smul (LiftsOn.const t⁻¹) h₂).sub h.lifts_deriv
  have f := wash_price hp ((((hX t g).sub h₀).smulK t⁻¹).sub hv) h₁ (h.price t g) hsec
  have g := wash_price hp hv h₂ (h.lip ha hb.1) hk
  have e := wash_price hp h₀ h₃ (h.slope ha hb) hj
  have eq :
      t⁻¹ • (wash (C t) (X t) - wash (C 0) (X 0)) - (wash D (X 0) + wash (C 0) v) =
      wash (C t) (t⁻¹ • (X t - X 0) - v) + wash (C t - C 0) v +
      wash (t⁻¹ • (C t - C 0) - D) (X 0) := by
    rw [wash_sub, wash_rsmul, wash_sub, sub_wash, sub_wash, smul_wash, sub_wash]
    simp only [smul_sub]
    abel
  rw [eq]
  unfold l at ht f
  exact ((f.mono (by zprice [])).add (g.mono (by zprice [ht,hb]))).add (e.mono (by zprice [ht,hb]))

/-- Differentiate covariance along a skew generator. Dial runs the
signal variation with the opposite sign to that used for probing. -/
lemma ward (hp : 0 ≤ p) (hx : RadBand p x) {ψ : Tune} (hd : D = -ψ)
    (U : K → Rad → Rad) (A : Rad → Rad)
    (hz : U 0 x = x)
    (hU : ∀ t, High r t → RadBand p (U t x)) (hv : RadBand p (A x))
    (skew : ∀ z, RadBand p z → kip2 x (A z) = -kip2 (A x) z)
    (gen : ∀ z, RadBand p z → HasDifZ (fun t => U t z) 0 1 (A z))
    (cov : ∀ t, wash (C t) (U t x) = U t (wash (C 0) x)) :
    (kip2 x (wash ψ x)).re = 2 * (kip2 (wash (C 0) x) (A x)).re := by
  have var := h.variation hp hU hv (gen x hx)
  rw [funext cov, hz, hd] at var
  have l := h.lifts _ .zero
  have b := wash_band hp hx l
  have g : wash (-ψ) x = -wash ψ x := by
    simpa only [neg_one_smul] using smul_wash (-1) ψ x
  have k := congrArg (kip2 x) (var.uniq (gen _ b))
  rw [kip2_add_right, g, kip2_neg_right, wash_adjoint hp hx hv l,
    skew _ b, ← kip2_conj_symm (A x)] at k
  have e := congrArg KC.re k
  rw [KC.add_re, KC.neg_re, KC.neg_re, KC.conj_re] at e
  linear_combination -e

end Dial

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Mult
