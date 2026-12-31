module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Mult.Algebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Mult.Gaussian
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APISpin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericComplex
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APILogMeasure
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyKmanBridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveLongitude
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZReel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierTheory

/-!
# Polar states

The flat tidal multiplier acts on normalized polar fields. Here we
set up that change of representation and the equivalent notion of
`RadBand`, using energy-dependent angular and radial widths.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Mult

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open scoped ZoomCalc.ZMove ZoomCalc.ZMove.Side

section
open ZoomCalc Pack Screen KSpin
open scoped ComplexConjugate

variable [Zoom]

abbrev Sail := K → KS3 → Hel

def here (e : K) (s : KS3) : Sp := (2*e.sqrt) • s.1

def load (x : Rad) : Sail :=
  fun e s => root e • x (here e s)

def dock (y : Sail) : Rad :=
  fun z => (root (erg z))⁻¹ • y (erg z) (KSph.toSph z)

variable {p a b : ℝ} {e : K} {s : KS3} {z : Sp} {x : Rad} {y : Sail}

theorem load_add (x u : Rad) : load (x+u) = load x + load u := by
  funext e s
  exact smul_add _ _ _

theorem dock_add (u v : Sail) : dock (u+v) = dock u + dock v := by
  funext z
  exact smul_add _ _ _

theorem load_smul (c : KC) (x : Rad) : load (c • x) = c • load x := by
  funext e s
  exact smul_comm (root e) c (x (here e s))

theorem dock_smul (c : KC) (u : Sail) : dock (c • u) = c • dock u := by
  funext z
  exact smul_comm (root (erg z))⁻¹ c (u _ _)

theorem erg_here (he : 0 < e) (s : KS3) : erg (here e s) = e := by
  rw [erg, here, smul_dotProduct, dotProduct_smul, s.2,
    smul_eq_mul, smul_eq_mul, mul_one, ← sq, mul_pow, K.sq_sqrt he.le]
  ring

theorem here_sph (z : Sp) : here (erg z) (KSph.toSph z) = z := by
  have r : 2 * (erg z).sqrt = krad z := by
    apply (sq_eq_sq₀ (mul_nonneg (by norm_num) (K.sqrt_nonneg _)) (krad_nonneg z)).mp
    rw [mul_pow, K.sq_sqrt (erg_nonneg z), krad_sq, erg]
    ring
  rw [here, r, KSph.krad_smul_toSph]

theorem sph_here (he : 0 < e) (s : KS3) : KSph.toSph (here e s) = s := by
  have h := here_sph (here e s)
  rw [erg_here he] at h
  exact Subtype.ext ((smul_right_inj (mul_ne_zero two_ne_zero (K.sqrt_pos.mpr he).ne')).mp h)

theorem dock_origin (y : Sail) : dock y 0 = 0 := by
  have r : root (erg 0) = 0 :=
    by_contra fun hn => erg_pos.mp (root_support hn) rfl
  rw [dock, r, inv_zero, zero_smul]

theorem dock_load (hx : x 0 = 0) : dock (load x) = x := by
  funext z
  by_cases h : z = 0
  · rw [h, dock_origin, hx]
  rw [dock, load, here_sph, inv_smul_smul₀ (root_pos (erg_pos.mpr h)).ne']

theorem load_hit (h : load x e s ≠ 0) :
    0 < e ∧ x (here e s) ≠ 0 :=
  let r := smul_ne_zero_iff.mp h
  ⟨root_support r.1, r.2⟩

theorem load_dock (hy : ∀ e s, y e s ≠ 0 → 0 < e) : load (dock y) = y := by
  funext e s
  by_cases h : 0 < e
  · rw [load, dock, sph_here h, erg_here h, smul_inv_smul₀ (root_pos h).ne']
  exact (by_contra fun g => h (load_hit g).1 :
    load (dock y) e s = 0).trans (by_contra fun g => h (hy e s (Ne.symm g)))

theorem dock_hit (h : dock y z ≠ 0) :
    y (erg z) (KSph.toSph z) ≠ 0 :=
  (smul_ne_zero_iff.mp h).2

theorem orth_dot {f : Sp → Sp} (hf : KOrth f) (z w : Sp) :
    f z ⬝ᵥ f w = z ⬝ᵥ w := by
  simpa only [pairZ_pi, pairZ_k, dotProduct] using hf z w

def mapSph {f : Sp → Sp} (hf : KOrth f) (s : KS3) : KS3 :=
  ⟨f s.1, (orth_dot hf _ _).trans s.2⟩

lemma here_map {f : Sp → Sp} (hf : KOrth f) (e : K) (s : KS3) :
    here e (mapSph hf s) = f (here e s) :=
  (hf.linear.map_smul _ _).symm

lemma sph_map {f : Sp → Sp} (hf : KOrth f) (hz : z ≠ 0) :
    KSph.toSph (f z) = mapSph hf (KSph.toSph z) :=
  calc
    _ = KSph.toSph (here (erg z) (mapSph hf (KSph.toSph z))) := by rw [here_map, here_sph]
    _ = _ := sph_here (erg_pos.mpr hz) _

def twist (θ : K) := mapSph (kOrth_phase θ)
def invS := mapSph kOrth_antip
def rotS (q : KS3) := mapSph (kOrth_spin q)

theorem load_helic (h : helic x) (e : K) (θ : K) (s : KS3) (i : Fin 2) :
    load x e (twist θ s) i = KC.phase (winding i * θ) * load x e s i := by
  rw [load, load, twist, here_map, Pi.smul_apply, Pi.smul_apply, h]
  exact smul_comm (root e) (KC.phase _) _

theorem load_flip (e : K) (s : KS3) (i : Fin 2) :
    load (rflip x) e s i = load x e (invS s) i.rev := by
  rw [load, load, invS, here_map]
  rfl

theorem load_spin (q : KS3) (e : K) (s : KS3) :
    load (rspin q x) e s = load x e (rotS q⁻¹ s) := by
  rw [load, load, rotS, here_map]
  rfl

theorem load_shift (t e : K) (s : KS3) :
    load (rshift t x) e s = KC.phase (t * e) • load x e s := by
  rw [load, rshift, smul_comm]
  by_cases h : root e = 0
  · rw [load, h, zero_smul, smul_zero, smul_zero]
  rw [erg_here (root_support h)]
  rfl

def Turns (y : Sail) : Prop :=
  ∀ e θ s i, y e (twist θ s) i = KC.phase (winding i * θ) * y e s i

theorem dock_turns (hy : Turns y) : helic (dock y) := by
  intro θ z i
  rw [dock, dock, erg_phase, Pi.smul_apply, Pi.smul_apply]
  by_cases h : root (erg z) = 0
  · rw [h, inv_zero, zero_smul, zero_smul, mul_zero]
  rw [sph_map (kOrth_phase θ) (erg_pos.mp (root_support h)), ← twist, hy]
  exact smul_comm (root (erg z))⁻¹ (KC.phase _) _

@[scoped zmove]
theorem lift_here {A R : Type} [Reps A R] {S : Set A} :
    ∀ {e s}, LiftsOn e S → LiftsOn s S → LiftsOn (fun i => here (e i) (s i)) S := by
  unfold here
  zmove [@LiftsOn.ksph_val]

attribute [scoped zmove] lift_root lift_door lift_chord2 arc_chord2 lift_sash lift_layer
  lift_cap arc_cap lift_window arc_erg LiftsOn.ksph_val Arc.ksph_val

section

variable {A R : Type} [Reps A R] {S : Set A}

@[scoped zmove]
theorem lift_erg {z : A → Sp} (hz : LiftsOn z S) :
    LiftsOn (fun i => erg (z i)) S :=
  free_spDot.lifts hz hz

@[scoped zmove]
theorem lift_load {x : A → Rad}
    (hx : LiftsOn (Function.uncurry x) (S ×ˢ Set.univ)) :
    LiftsOn (fun i : A × K × KS3 => load (x i.1) i.2.1 i.2.2) (S ×ˢ Set.univ) := by
  unfold load
  zmove [hx]
  zside

end

abbrev DeckPrice (p a : ℝ) := -2*p ≤ a ∧ a ≤ 2*p
abbrev Shell (p : ℝ) (e : K) := ∃ a, DeckPrice p a ∧ Firm a e

/-- Band-preserving polar arc test in an energy shell. -/
structure Walk (p a : ℝ) (e : K → K) (s : K → KS3) : Prop where
  ok : DeckPrice p a
  ae : Arc e
  asph : Arc s
  firm (t) : t ∈ delta → Firm a (e t)
  de (t) : t ∈ delta → High (p+a/2) (e t - e 0)
  ds (t) : t ∈ delta → High (p-a/2) ((s t).1 - (s 0).1)

structure Sails (p : ℝ) (y : Sail) : Prop where
  lift : Lifts (Function.uncurry y)
  cut {e : K} {s : KS3} : y e s ≠ 0 → Shell p e
  turns : Turns y
  arc {a : ℝ} {e : K → K} {s : K → KS3} : Walk p a e s → Arc (fun t => y (e t) (s t))

theorem Shell.price (h : Shell p e) : Price (-2*p) e :=
  let ⟨_, ha, hf⟩ := h
  hf.2.price.mono ha.1

theorem Shell.low (h : Shell p e) : Low (2*p) e :=
  let ⟨_, ha, hf⟩ := h
  hf.2.low.mono ha.2

theorem Shell.pos (h : Shell p e) : 0 < e :=
  let ⟨_, _, hf⟩ := h
  hf.1

theorem shell_of (hx : RadBand p x) (hn : x z ≠ 0) :
    Shell p (erg z) := by
  have hl := hx.annular z hn
  obtain ⟨a,h⟩ := exists_firm (erg_pos.mpr hl.ne_zero)
  refine ⟨a,⟨?_,?_⟩,h⟩
  · zprice [price_erg.mpr (hx.band.support z hn), h]
  · zprice [low_erg.mpr hl, h]

theorem load_shell (hx : RadBand p x) (hn : load x e s ≠ 0) : Shell p e := by
  obtain ⟨he,h⟩ := load_hit hn
  rw [← erg_here he s]
  exact shell_of hx h

theorem price_load (hx : RadBand p x) (h : Price a x) : Price (a-p) (load x) := by
  intro e s
  by_cases hn : load x e s = 0
  · rw [hn]; exact .zero
  obtain ⟨_,⟨h₁,_⟩,he⟩ := load_shell hx hn
  exact ((firm_root he).2.price.smul (h _)).mono (by zprice [h₁])

theorem price_dock (hy : ∀ e s, y e s ≠ 0 → Shell p e) (h : Price a y) :
    Price (a-p) (dock y) := by
  intro z
  by_cases hn : dock y z = 0
  · rw [hn]; exact .zero
  obtain ⟨_,⟨_,h₂⟩,he⟩ := hy _ _ (dock_hit hn)
  exact ((firm_root he).2.low.inv.smul (h _ _)).mono (by zprice [h₂])

theorem high_sqrt {f : K} (he : Firm a e) (hf : Firm a f)
    (hd : High b (e-f)) : High (b-a/2) (e.sqrt - f.sqrt) := by
  have h : e.sqrt ≤ e.sqrt + f.sqrt := le_add_of_nonneg_right (K.sqrt_nonneg _)
  have hem : (e.sqrt-f.sqrt)*(e.sqrt+f.sqrt) = e-f := by
    rw [mul_comm, ← sq_sub_sq, K.sq_sqrt he.1.le, K.sq_sqrt hf.1.le]
  have hl : Low (a/2) (e.sqrt + f.sqrt) := by
    rintro ⟨q,hq,hp⟩
    have k := hp.of_le (K.sqrt_nonneg _) h
    zprice [k, he, hq]
  zprice [hl, hd, hem]

theorem exact_sph (s : KS3) : ExactPrice 0 s.1 := by
  have h : erg s.1 = 1 / 4 := by rw [erg, s.2]
  exact ⟨price_erg.mp (by rw [h]; zprice []), low_erg.mp (by rw [h]; zprice [])⟩

section

variable {e : K → K} {s : K → KS3}

theorem Walk.high_here (h : Walk p a e s) (t : K) (ht : t ∈ delta) :
    High p (here (e t) (s t) - here (e 0) (s 0)) := by
  have c := h.firm _ zero_mem_delta
  have d := high_sqrt (h.firm t ht) c (h.de t ht)
  have m : ExactPrice (a/2) (e 0).sqrt := by zprice [c]
  unfold here
  rw [← sub_add_sub_cancel _ ((2*(e 0).sqrt) • (s t).1), ← smul_sub, ← sub_smul, ← mul_sub]
  zprice [m, d, exact_sph (s t), h.ds t ht]

theorem Walk.arc_here [ElemTheory] (h : Walk p a e s) :
    Arc (fun t => here (e t) (s t)) :=
  let c := h.firm _ zero_mem_delta
  ((Arc.const _).mul (ElemTheory.arc_sqrt h.ae c.2.low (fun t ht =>
    (h.firm t ht).2.price.sub c.2.price))).smul h.asph.ksph_val

end

theorem sails_load [ElemTheory] (hx : RadBand p x) : Sails p (load x) where
  lift := by
    unfold load Function.uncurry
    zmove [hx.band.lifts]
    zside
  cut := load_shell hx
  turns := load_helic hx.helic
  arc w := (rel_root w.ae w.firm).smul (hx.band.hol _ w.arc_here (fun _ => w.high_here _))

theorem exact_of_erg (h : Firm a (erg z)) : ExactPrice (a/2) z :=
  ⟨price_erg.mp (by zprice [h]), low_erg.mp (by zprice [h])⟩

theorem high_erg {w : Sp} (hz : Price a z) (hw : Price a w)
    (h : High p (z-w)) : High (p+a) (erg z - erg w) :=
  let ⟨_,ht,hp⟩ := h
  ⟨_, by zprice [ht], price_sub_erg hz hw hp⟩

theorem high_sph {w : Sp} (hz : Firm a (erg z)) (hw : Firm a (erg w))
    (h : High p (z-w)) : High (p-a/2) ((KSph.toSph z).1 - (KSph.toSph w).1) := by
  have hd := high_sqrt hz hw (high_erg (exact_of_erg hz).1 (exact_of_erg hw).1 h)
  have k : (2 * (erg z).sqrt) • ((KSph.toSph z).1 - (KSph.toSph w).1) =
      z - w - (2 * ((erg z).sqrt - (erg w).sqrt)) • (KSph.toSph w).1 := by
    rw [smul_sub, ← here, here_sph, mul_sub, sub_smul, show _ • _ = w from here_sph w]
    abel
  zprice [k, exact_sph (KSph.toSph w), hd, hz, h]

theorem firm_step {w : Sp} (ok : DeckPrice p a) (hw : Firm a (erg w))
    (hd : High p (z-w)) : Firm a (erg z) :=
  have hw' := (exact_of_erg hw).1
  have hz : Price (a/2) z := by zprice [hw', hd, ok.2]
  hw.change ((high_erg hz hw' hd).mono (by zprice [ok.2]))

theorem walk_of [KGeom] {z : K → Sp} {w : Sp}
    (az : Arc z) (hz : ∀ t ∈ delta, High p (z t - w))
    {i : K} (hi : i ∈ delta) (ok : DeckPrice p a) (hf : Firm a (erg (z i))) :
    Walk p a (fun t => erg (z t)) (fun t => KSph.toSph (z t)) :=
  have d (t u) (ht : t ∈ delta) (hu : u ∈ delta) : High p (z t - z u) := by
    simpa only [sub_sub_sub_cancel_right] using (hz t ht).sub (hz u hu)
  have f (t) (ht : t ∈ delta) := firm_step ok hf (d t i ht hi)
  have r (t) (ht : t ∈ delta) := exact_of_erg (f t ht)
  ⟨ok, arc_erg az, az.toSph r, f,
    fun t ht => high_erg (r t ht).1 (r _ zero_mem_delta).1 (d _ _ ht zero_mem_delta),
    fun t ht => high_sph (f t ht) (f _ zero_mem_delta) (d _ _ ht zero_mem_delta)⟩

theorem dock_lift {A R : Type} [Reps A R] {S : Set A} {y : A → Sail} {z : A → Sp}
    (hy : ∀ i ∈ S, Sails p (y i))
    (hl : LiftsOn (fun i : A × K × KS3 => y i.1 i.2.1 i.2.2) (S ×ˢ Set.univ))
    (hz : LiftsOn z S) : LiftsOn (fun i => dock (y i) (z i)) S := by
  refine .glue₂ (.ne hz (.const 0)) (.high (lift_erg hz) (2*p)) ?_ ?_ ?_
  · intro i _
    by_cases h : z i = 0
    · exact .inr (by rw [h, erg, zero_dotProduct, zero_div]; exact .zero)
    exact .inl h
  · unfold dock
    zmove [hz, hl, @liftsOn_toSph] <;> try zside
    exact fun _ ha => (root_pos (erg_pos.mpr ha.2)).ne'
  · refine (LiftsOn.const 0).congr (fun i hi => Eq.symm ?_)
    exact by_contra fun hn => ((hy i hi.1).cut (dock_hit hn)).low hi.2

theorem dock_shell (hy : Sails p y) (hn : dock y z ≠ 0) :
    Shell p (erg z) :=
  hy.cut (dock_hit hn)

theorem dock_band [KGeom] [ArcTheory] [ElemTheory] (hy : Sails p y) :
    RadBand p (dock y) := by
  refine ⟨⟨?_, fun z hz => price_erg.mp (by zprice [(dock_shell hy hz).price]), ?_⟩,
    dock_turns hy.turns, fun z hz => low_erg.mp (dock_shell hy hz).low⟩
  · exact dock_lift (fun _ _ => hy) (by zmove [hy.lift]; zside) .id
  · intro u z az hz
    refine arc_supp fun i hi hn => ?_
    obtain ⟨a,ok,hf⟩ := dock_shell hy hn
    have w := walk_of az (fun t ht => hz ht) hi ok hf
    have e := rel_root w.ae w.firm
    have r (t) (ht : t ∈ delta) := (firm_root (w.firm t ht)).2
    exact (e.inv (fun t ht => (r t ht).1) (r _ zero_mem_delta).2).smul (hy.arc w)

/-! Moving both angular variables together -/

def crown : KS3 := ⟨spNorth, dot_spNorth⟩

theorem rot_crown (s : KS3) : rotS (spFrame s) crown = s :=
  Subtype.ext (spin_spFrame s)

theorem rot_inv (q s : KS3) : rotS q⁻¹ (rotS q s) = s :=
  Subtype.ext (spin_inv_spin q s.1)

section
variable {A R : Type} [Reps A R] {S : Set A}
attribute [scoped zmove] arc_spin

@[scoped zmove]
theorem lift_spin {q : A → KS3} {z : A → Sp} (hq : LiftsOn q S) (hz : LiftsOn z S) :
    LiftsOn (fun i => spin (q i) (z i)) S :=
  free_spMat.lifts (free_qmat.lifts hq.ksph_val) hz

@[scoped zmove]
theorem lift_mapSph {f : Sp → Sp} (hf : KOrth f) {s : A → KS3} (hs : LiftsOn s S) :
    LiftsOn (fun i => mapSph hf (s i)) S :=
  liftsOn_ksph_iff.mpr (hf.free.lifts hs.ksph_val)

@[scoped zmove]
theorem lift_rotS {q s : A → KS3} (hq : LiftsOn q S) (hs : LiftsOn s S) :
    LiftsOn (fun i => rotS (q i) (s i)) S :=
  liftsOn_ksph_iff.mpr (lift_spin hq hs.ksph_val)

@[scoped zmove]
theorem arc_rotS {q s : K → KS3} (hq : Arc q) (hs : Arc s) :
    Arc (fun i => rotS (q i) (s i)) :=
  KSph.arc_iff.mpr (arc_spin hq hs.ksph_val)

@[scoped zmove]
theorem lift_frame : Lifts spFrame :=
  liftsOn_ksph_iff.mpr (kOrth_qFrame.free.lifts (LiftsOn.id.ksph_val))

@[scoped zmove]
theorem arc_frame {s : K → KS3} (hs : Arc s) : Arc (fun t => spFrame (s t)) :=
  KSph.arc_iff.mpr (kOrth_qFrame.free.arc hs.ksph_val)

end

lemma high_follow {u v : KS3} (h : High p (u.1-v.1)) (s : KS3) :
    High p ((rotS (spFrame u) s).1 - (rotS (spFrame v) s).1) := by
  rcases h with ⟨a,ha,h⟩
  have k : Price a ((spFrame u).1 - (spFrame v).1) := by
    change Price _ (qFrame _ - qFrame _)
    rw [← kOrth_qFrame.free.sub]
    exact kOrth_qFrame.free.price h
  refine ⟨a+0, by rw [add_zero]; exact ha, ?_⟩
  exact price_sub_spin k (exact_sph s).1 (by rw [sub_self]; exact .zero)

theorem Walk.follow {e : K → K} {s : K → KS3} (w : Walk p a e s)
    {i ω : K} (hi : i ∈ delta) (h : Firm a (e i + ω)) (v : KS3) :
    Walk p a (fun t => e t + ω) (fun t => rotS (spFrame (s t)) v) := by
  refine ⟨w.ok, w.ae.add (.const _), arc_rotS (arc_frame w.asph) (.const _), ?_, ?_,
    fun t ht => high_follow (w.ds t ht) _⟩
  · intro t ht
    refine h.change ?_
    rw [add_sub_add_right_eq_sub]
    have k := (w.de t ht).sub (w.de i hi)
    rw [sub_sub_sub_cancel_right] at k
    exact k.mono (by zprice [w.ok.2])
  · intro t ht; rw [add_sub_add_right_eq_sub]; exact w.de t ht

theorem Sails.energy {e : K → K} (hy : Sails p y) (he : Arc e)
    (hd : ∀ t ∈ delta, High (2*p) (e t - e 0)) (s : KS3) :
    Arc (fun t => y (e t) s) := by
  apply arc_supp
  intro i hi hn
  obtain ⟨a,ha,h⟩ := hy.cut hn
  refine hy.arc ⟨ha, he, .const _, ?_, fun t ht => (hd t ht).mono (by zprice [ha.2]),
    fun t ht => by rw [sub_self]; exact .zero⟩
  intro t ht
  have k := (hd t ht).sub (hd i hi)
  rw [sub_sub_sub_cancel_right] at k
  exact h.change (k.mono ha.2)

abbrev latS [PolarTheory] (r : KS3) (φ z : K) : KS3 :=
  ⟨polarUnit r φ z, dot_polarUnit ..⟩

lemma polar_load [PolarTheory] (r : KS3) (x : Rad) (e φ z : K) :
    polar r x (e,φ,z) = load x e (latS r φ z) :=
  rfl

end

/-!
## Matrix numerator on the spin sphere
-/

section
open ZoomCalc Pack Screen KSpin Matrix
open scoped ComplexConjugate

variable [Zoom]

def spot (s : KS3) : V := (Pack.dir s.1).1
def spark (s : KS3) : W := spinOne (asSpin s.1)
def wing (s : KS3) (i : Fin 2) : W := if i=0 then spark s else bar (spark s)
def jump (s b : KS3) : V := spot b - spot s
def mid (s b : KS3) : V := (2 : K)⁻¹ • (spot s + spot b)
def deltaK (e f : K) (s b : KS3) : V := f • spot b - e • spot s
def gap (s b : KS3) : K := chord2 (jump s b)

def face (e f : K) (s b : KS3) (D : Bell) : Matrix (Fin 2) (Fin 2) KC :=
  Matrix.of fun i j =>
    amp 1 1 e f (jump s b) (mid s b) (deltaK e f s b)
      (bar (wing s i)) (wing b j) D

variable (s b : KS3) (e f : K) (i j : Fin 2)

theorem spot_unit : spot s ⬝ᵥ spot s = 1 := (Pack.dir s.1).2
theorem gap_nn : 0 ≤ gap s b := chord2_nonneg _
theorem gap_swap : gap b s = gap s b := by
  rw [gap, gap, jump, ← neg_sub, chord2_neg]
  rfl

theorem spot_twist (θ : K) : spot (twist θ s) = spot s :=
  congrArg Subtype.val (dir_phase θ s.1)

theorem spot_inv : spot (invS s) = -spot s :=
  congrArg Subtype.val (dir_antip (KSph.val_ne_zero s))

theorem spot_rot (q : KS3) : spot (rotS q s) = q.rotate *ᵥ spot s :=
  congrArg Subtype.val (dir_spin q (KSph.val_ne_zero s))

theorem spark_twist (θ : K) :
    spark (twist θ s) = KC.phase θ ^ 2 • spark s := by
  change spinOne (asSpin (KSpin.phase θ _)) = _
  rw [asSpin_phase, spinOne_smul]; rfl

theorem spark_inv : spark (invS s) = -bar (spark s) :=
  funext (spinOne_antip s.1)

theorem spark_rot (q : KS3) :
    spark (rotS q s) = complexM q.rotate *ᵥ spark s := by
  change spinOne (asSpin (spin q s.1)) = _
  rw [spin, asSpin_asReal, spinOne_qmat]
  rfl

theorem rot_cross (q : KS3) (u v : V) :
    cross3 (q.rotate *ᵥ u) (q.rotate *ᵥ v) = q.rotate *ᵥ cross3 u v :=
  let h := Reads.rep q
  ((h.rotate_mulVec (.rep u)).cross3 (h.rotate_mulVec (.rep v))).eq
    (h.rotate_mulVec ((Reads.rep u).cross3 (.rep v)))
    (.of_forall (S3.rotate_cross3 ..).symm)

theorem rot_orth (q : KS3) : q.rotateᵀ * q.rotate = 1 := by
  let h : Reads q.rotate (S3.rotate (rep q)) := fun i j => (Reads.rep q).rotate_entry i j
  let g : Reads q.rotateᵀ (S3.rotate (rep q))ᵀ := fun i j => h j i
  exact (g.mul h).eq .one (.of_forall (S3.rotate_transpose_mul ..))

theorem bar_neg (v : W) : bar (-v) = -bar v := funext fun _ => map_neg ..

theorem wing_zero : wing s 0 = spark s := ite_eq_left rfl
theorem wing_one : wing s 1 = bar (spark s) := ite_eq_right one_ne_zero

theorem wing_rev : wing s i.rev = bar (wing s i) := by
  fin_cases i
  · change wing _ 1 = bar (wing _ 0)
    rw [wing_one, wing_zero]
  · change wing _ 0 = bar (wing _ 1)
    rw [wing_one, wing_zero, bar_bar]

theorem wing_inv : wing (invS s) i = -wing s i.rev := by
  rw [wing_rev, wing, wing, spark_inv]
  split
  · rfl
  · rw [bar_neg]

theorem wing_rot (q : KS3) : wing (rotS q s) i = complexM q.rotate *ᵥ wing s i := by
  rw [wing, wing, spark_rot]
  split
  · rfl
  · rw [bar_mulVec]

theorem wing_twist (θ : K) :
    wing (twist θ s) i = KC.phase (-(winding i * θ/2)) • wing s i := by
  rcases (show i = 0 ∨ i = 1 by fin_cases i <;> decide) with rfl | rfl
  · rw [wing_zero, wing_zero, winding_zero, spark_twist, sq, ← KC.phase_add]
    rw [show -(-4 * θ / 2) = θ+θ by ring]
  · rw [wing_one, wing_one, winding_one, spark_twist, bar_smul, sq,
      ← KC.phase_add, KC.conj_phase, show 4*θ/2 = θ+θ by ring]

theorem wing_null : wing s i ⬝ᵥ wing s i = 0 := by
  have n : spark s ⬝ᵥ spark s = 0 := spinOne_null _
  rw [wing]; split
  · exact n
  · rw [← conj_dot, n, map_zero]

theorem wing_trans : liftV (spot s) ⬝ᵥ wing s i = 0 := by
  have n : liftV (spot s) ⬝ᵥ spark s = 0 := spinOne_dir _
  rw [wing]; split
  · exact n
  · rw [← bar_liftV, ← conj_dot, n, map_zero]

theorem crown_norm : bar (spark crown) ⬝ᵥ spark crown = 2 := by
  have h : spark crown = arr3 0 1 KC.I := by
    have h₀ : asSpin spNorth 0 = 1 := by apply KC.ext <;> simp [spNorth, asSpin]
    have h₁ : asSpin spNorth 1 = 0 := by apply KC.ext <;> simp [spNorth, asSpin]
    change spinOne (asSpin spNorth) = _
    rw [spinOne_eq, h₀, h₁, mul_zero, one_pow, zero_pow two_ne_zero, sub_zero,
      add_zero, mul_one]
  rw [h, dotProduct, Fin.sum_univ_three]
  change conj 0 * 0 + conj 1 * 1 + conj KC.I * KC.I = 2
  rw [mul_zero, zero_add, map_one, one_mul, KC.conj_I, neg_mul, KC.I_mul_I, neg_neg, one_add_one_eq_two]

theorem spark_norm : bar (spark s) ⬝ᵥ spark s = 2 :=
  calc
    _ = bar (spark (rotS (spFrame s) crown)) ⬝ᵥ spark (rotS (spFrame s) crown) :=
      by rw [rot_crown]
    _ = _ := by rw [spark_rot, bar_mulVec, dot_complexM _ _ _ (rot_orth _), crown_norm]

theorem wing_norm : bar (wing s i) ⬝ᵥ wing s i = 2 := by
  rw [wing]; split
  · exact spark_norm s
  · rw [bar_bar, dotProduct_comm, spark_norm]

/-! Face symmetry -/

theorem gap_twist (θ : K) : gap (twist θ s) b = gap s b := by
  unfold gap jump
  rw [spot_twist]

theorem gap_inv : gap (invS s) (invS b) = gap s b := by
  unfold gap jump
  rw [spot_inv, spot_inv, neg_sub_neg, ← neg_sub, chord2_neg]

theorem gap_rot (q : KS3) : gap (rotS q s) (rotS q b) = gap s b := by
  unfold gap jump chord2
  rw [spot_rot, spot_rot, ← mulVec_sub, KS3.rotate_dot]

theorem gap_follow : gap s (rotS (spFrame s) b) = gap crown b :=
  (congrArg (gap · _) (rot_crown s).symm).trans (gap_rot ..)

variable (D : Bell)

theorem face_twist (θ : K) :
    face e f (twist θ s) b D i j =
      KC.phase (winding i * θ) * face e f s b D i j := by
  unfold face jump mid deltaK
  rw [spot_twist, of_apply, of_apply, wing_twist, bar_smul, KC.conj_phase, neg_neg]
  nth_rw 1 [← one_smul KC (wing b j)]
  rw [amp_both, mul_one, sq, ← KC.phase_add, add_halves]

theorem conj_face :
    conj (face e f s b D i j) = face f e b s D j i := by
  unfold face jump mid deltaK
  rw [of_apply, of_apply, conj_amp, neg_sub, neg_sub, bar_bar, add_comm]

theorem face_twist' (θ : K) :
    face e f s (twist θ b) D i j =
      conj (KC.phase (winding j * θ)) * face e f s b D i j := by
  rw [← conj_face, face_twist, map_mul, conj_face]

theorem face_inv :
    face e f (invS s) (invS b) D i j =
      face e f s b D i.rev j.rev := by
  have hj : jump (invS s) (invS b) = -jump s b := by
    rw [jump, jump, spot_inv, spot_inv, neg_sub, neg_sub_neg]
  have hm : mid (invS s) (invS b) = -mid s b := by
    rw [mid, mid, spot_inv, spot_inv, ← neg_add, smul_neg]
  have hk : deltaK e f (invS s) (invS b) = -deltaK e f s b := by
    rw [deltaK, deltaK, spot_inv, spot_inv, smul_neg, smul_neg, neg_sub, neg_sub_neg]
  rw [face, hj, hm, hk, face, of_apply, of_apply, amp_invert, wing_inv, wing_inv, bar_neg,
    ← neg_one_smul KC (wing b _), ← neg_one_smul KC (bar _), amp_both, neg_mul_neg,
    one_mul, one_pow, one_mul]

theorem face_rot (q : KS3) :
    face e f (rotS q s) (rotS q b) (whirl q.rotate D) = face e f s b D := by
  ext i' j' : 1
  unfold face jump mid deltaK
  rw [of_apply, of_apply, spot_rot, spot_rot, wing_rot, wing_rot,
    bar_mulVec]
  simp only [← mulVec_sub, ← mulVec_add, ← mulVec_smul]
  exact amp_rot _ _ _ _ _ _ _ _ _ _ _ (rot_orth q) (rot_cross q)

theorem face_add (D' : Bell) :
    face e f s b (D + D') = face e f s b D + face e f s b D' :=
  Matrix.ext fun _ _ => amp_add ..

theorem face_smul (c : K) :
    face e f s b (c • D) = (c:KC) • face e f s b D :=
  Matrix.ext fun _ _ => amp_smul ..

theorem face_zero : face e f s b 0 = 0 :=
  Matrix.ext fun _ _ => amp_zero ..

/-! Size estimates -/

theorem price_spot : Price 0 (spot s) := by
  have r : chord2 (spot s) = 1 := spot_unit s
  zprice [r]

theorem price_jump : Price 0 (jump s b) :=
  (price_spot b).sub (price_spot s)

theorem price_mid : Price 0 (mid s b) := by
  unfold mid
  zprice [price_spot s, price_spot b]

theorem spark_eq :
    spark s = fun k => spdet s.1 (spMat (pauli k) s.1) := by
  funext k
  rw [spark, spinOne, spdet, asSpin_spMat, ← mulVec_mulVec]
  generalize pauli k *ᵥ asSpin s.1 = u
  rw [dotProduct, Fin.sum_univ_two]
  simp [mulVec, dotProduct, Fin.sum_univ_two, eps, mat2, sub_eq_add_neg]

theorem price_spark : Price 0 (spark s) := by
  rw [spark_eq]
  intro k
  have hs := (exact_sph s).1
  exact (free_spdet.price hs ((free_spMat.left (price_pauli k)).price hs)).mono
    (zero_add _).ge

theorem price_wing : Price 0 (wing s i) := by
  rw [wing]; split
  · exact price_spark s
  · exact price_bar (price_spark s)

variable {s b e f D} {a p q : ℝ}

theorem price_sub_wing (hs : Price a (s.1-b.1)) :
    Price a (wing s i - wing b i) := by
  have u : Price a (spark s - spark b) := by
    rw [spark_eq, spark_eq]
    intro k
    have h := free_spMat.left (price_pauli k)
    exact free_spdet.price_sub (exact_sph b).1 (h.price (exact_sph s).1) hs
      (h.sub _ _ ▸ h.price hs) (add_zero _).ge (zero_add _).ge
  rw [wing, wing]; split
  · exact u
  · rw [← bar_sub]; exact price_bar u

theorem price_face (hp : 0 ≤ p) (he : Price (-p) e) (hf : Price (-p) f)
    (ha : -p ≤ a) (hd : Price a (jump s b)) (hD : Price q D) :
    Price (a + q - 14*p) (face e f s b D) := by
  intro k j
  have hk : Price (-p) (deltaK e f s b) := by
    unfold deltaK
    zprice [he, hf, price_spot s, price_spot b]
  rw [face, of_apply, ← wing_rev]
  have hc := price_wing s k.rev
  have hb := price_wing b j
  simpa only [mul_zero, add_zero] using price_amp hp (.one) (.one) he hf ha hd
    (price_mid s b) hk hc hb (wing_null ..) (wing_null ..) le_rfl
    (hb.sub hc) ((hf.sub he).mono (by zprice [])) hD

/-! Moves -/

@[scoped zmove]
theorem lift_spot : Lifts spot :=
  (liftsOn_dir.comp (LiftsOn.id.ksph_val) (fun s _ => KSph.val_ne_zero s)).ksph_val

@[scoped zmove]
theorem arc_spot [ArcTheory] {s : K → KS3} (h : Arc s) :
    Arc (fun t => spot (s t)) :=
  (arc_dir h.ksph_val (fun _ _ => exact_sph _)).ksph_val

@[scoped zmove]
theorem lift_spark : Lifts spark := by
  rw [funext spark_eq]
  exact LiftsOn.pi fun _ => free_spdet.lifts (.ksph_val .id)
    (free_spMat.lifts (.const _) (.ksph_val .id))

@[scoped zmove]
theorem arc_spark {s : K → KS3} (h : Arc s) : Arc (fun t => spark (s t)) := by
  simp only [spark_eq]
  exact fun _ => free_spdet.arc h.ksph_val (free_spMat.arc (.const _) h.ksph_val)

attribute [scoped zmove] wing.eq_1 jump.eq_1 mid.eq_1 deltaK.eq_1 gap.eq_1

section

variable {X R : Type} [Reps X R] {S : Set X}

@[scoped zmove]
theorem move_face :
    ∀ {e f s b D}, LiftsOn e S → LiftsOn f S → LiftsOn s S → LiftsOn b S → LiftsOn D S →
      LiftsOn (fun x => face (e x) (f x) (s x) (b x) (D x)) S := by
  unfold face
  zmove <;> zside

end

@[scoped zmove]
theorem arc_face [ArcTheory] :
    ∀ {e f s b D}, Arc e → Arc f → Arc s → Arc b → Arc D →
      Arc (fun x => face (e x) (f x) (s x) (b x) (D x)) := by
  unfold face
  zmove

end

/-!
## Some tools for the multiplier calculation
-/

open ZoomCalc Pack Screen Matrix
open scoped ComplexConjugate

variable [Zoom]

section

variable {B R : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [Reps B R] [AddCommGroup R] [Module ℝ R] [RepsCart B R]
  [Module KC B]

/-- One-dimensional Fourier width test. -/
structure Width (q : ℝ) (f : K → B) : Prop where
  lift : Lifts f
  compact : BoundSupportZ f
  move (g : K → K) : Arc g → (∀ t ∈ delta, High q (g t - g 0)) →
    Arc (fun t => f (g t))

variable {p q : ℝ} {u v : K → B} {ξ η : K}
variable [FourierTheory] [IsScalarTower K KC B]

omit [FourierTheory] in
lemma cardK : Nat.card (Cart.Index K) = 1 := by
  change Nat.card Unit = _; simp

lemma Width.edge (hu : Width q u) (hn : fourierZ u ξ ≠ 0) : Price (-q) ξ :=
  (hol_iff_fourierZ hu.lift hu.compact).mp
    (fun x g hg h => hu.move _ hg (fun t ht => by
      zprice [h ht, h zero_mem_delta, sub_sub_sub_cancel_right (g t) (g 0) x]))
    ξ hn

/-- Fourier support test, allowing phase offset. -/
lemma Width.test (hu : Width q u) (b : K)
    (e : ∀ x, v x = KC.phase (b - ξ*x) • u x)
    (hn : (∫ᶻ x, v x) ≠ 0) :
    Price (-q) ξ := by
  apply hu.edge
  rw [fourierZ_apply]
  refine smul_ne_zero (fourierScale_pos _).ne' (fun h => hn ?_)
  have E : ∀ x, v x = KC.phase b • KC.phase (-pairZ ξ x) • u x :=
    fun x => by rw [e, pairZ_k, ← mul_smul, ← KC.phase_add, sub_eq_add_neg]
  rw [funext E, integralZ_csmul, h, smul_zero]

lemma Width.invert (hu : Width q u) (x : K) :
    (∫ᶻ ξ : K, ∫ᶻ y, KC.phase ((x-y)*ξ) • u y) = (2*K.pi) • u x := by
  have ei : fourierInvZ (fourierZ u) x = u x :=
    congrFun (fourierInvZ_fourierZ hu.lift hu.compact ⟨_, fun _ => hu.edge⟩) _
  have iter : ∀ ξ : K, KC.phase (pairZ x ξ) • fourierZ u ξ =
      fourierScale K • (∫ᶻ y, KC.phase ((x-y)*ξ) • u y) := by
    intro ξ
    rw [fourierZ_apply, smul_comm, ← integralZ_csmul]
    refine congrArg _ (integralZ_congr' (fun y _ => ?_))
    rw [← mul_smul, ← KC.phase_add, sub_mul, pairZ_k, pairZ_k, mul_comm y, sub_eq_add_neg]
  rw [← ei, fourierInvZ_apply, funext iter, integralZ_smul,
    ← mul_smul (fourierScale K), ← sq, fourierScale_sq, cardK, pow_one,
    smul_inv_smul₀ (mul_ne_zero two_ne_zero K.pi_pos.ne')]

end

section

variable {B R : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [Reps B R] [AddCommGroup R] [Module ℝ R] [RepsCart B R]

lemma aff [IntegrationTheory] (b : K) {c : K} (hc : c ≠ 0)
    {f : K → B} (hf : IntegrableZ f volumeZ) :
    (∫ᶻ x, f x) = |c| • (∫ᶻ x, f (b + c*x)) := by
  obtain ⟨hl, p, hp⟩ := integrableZ_volumeZ.mp hf
  obtain ⟨q,hq⟩ := exists_price b
  have h : IntegrableZ (fun x => f (x+b)) volumeZ := by
    refine integrableZ_volumeZ.mpr
      ⟨LiftsOn.comp hl (.add .id (.const _)) (fun _ _ => trivial), min p q, fun x hn => ?_⟩
    zprice [hq,hp (x+b) hn]
  rw [← volumeZ_translate b hf, ← volumeZ_scale h hc, cardK, pow_one]
  exact congrArg _ (integralZ_congr' (fun x _ => by rw [smul_eq_mul, add_comm]))

lemma aff_pos [IntegrationTheory] (b : K) {c : K} (hc : 0 < c)
    {f : K → B} (hf : IntegrableZ f volumeZ) :
    (∫ᶻ x, f x) = c • (∫ᶻ x, f (b + c*x)) := by
  rw [aff b hc.ne' hf, abs_of_pos hc]

lemma shift [IntegrationTheory] (b : K)
    {f : K → B} (hf : IntegrableZ f volumeZ) :
    (∫ᶻ x, f x) = (∫ᶻ x, f (b+x)) := by
  rw [← volumeZ_translate b hf]
  exact integralZ_congr' fun _ _ => by rw [add_comm]

lemma fee [IntegrationTheory] (p : ℝ) {q : ℝ} {f : K → B}
    (hl : LiftsOn f Set.univ)
    (hs : ∀ x, f x ≠ 0 → Price p x)
    (hp : ∀ x, Price (q-p) (f x)) :
    Price q (∫ᶻ x, f x) := by
  simpa only [cardK, Nat.cast_one, one_mul, sub_add_cancel] using price_volumeZ hl hp hs

omit [Reps B R] [AddCommGroup R] [Module ℝ R] [RepsCart B R] in
lemma hit {A : Type} {μ : MeasureZ A} {f : A → B} (h : integralZ μ f ≠ 0) :
    ∃ x ∈ μ.set, f x ≠ 0 := by
  by_contra! hn
  exact h ((integralZ_congr' hn).trans (integralZ_zero _))

end

section

variable {A R : Type} [Reps A R] {S : Set A}

@[scoped zmove]
theorem lift_twist {θ : A → K} {s : A → KS3} (h : LiftsOn θ S) (g : LiftsOn s S) :
    LiftsOn (fun i => twist (θ i) (s i)) S :=
  liftsOn_ksph_iff.mpr (free_asReal.lifts (h.phase.smul (free_asSpin.lifts g.ksph_val)))

@[scoped zmove]
theorem lift_latS [PolarTheory] {r : A → KS3} {φ z : A → K}
    (hr : LiftsOn r S) (hφ : LiftsOn φ S) (hz : LiftsOn z S) :
    LiftsOn (fun i => latS (r i) (φ i) (z i)) S :=
  liftsOn_ksph_iff.mpr (lift_spin hr (lifts_lonSp.comp (hφ.pair hz) (fun _ _ => trivial)))

end

section

variable {B R : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [Reps B R] [AddCommGroup R] [Module ℝ R] [RepsCart B R] {f : KS3 → B}

theorem through [KAreaRender] [KAreaSym] {u : Sp → Sp} (hu : KOrth u) (hf : Lifts f) :
    integralZ kProb3 f = ∫ᶻ s, f (mapSph hu s) ∂kProb3 := by
  have g : Lifts (fun s => f (mapSph hu s)) :=
    hf.comp (lift_mapSph hu .id) (fun _ _ => trivial)
  rw [kProb_integral hf, kProb_integral g, kArea_comp_matrix (LinearMap.toMatrix' hu.free.toLinearMap)
    (mapSph hu) hf]
  intro q
  rw [LinearMap.toMatrix'_mulVec]
  rfl

variable [PolarTheory]

theorem coat_spin (hf : Lifts f) (r : KS3) :
    integralZ kProb3 f = (4*K.pi)⁻¹ • ∫ᶻ φ in 0..2*K.pi, ∫ᶻ z in -1..1,
      ∫ᶻ θ, f (twist θ (latS r φ z)) ∂circleZ := by
  have l : LiftsOn (fun z => f (KSph.toSph z)) spSphere :=
    hf.comp (liftsOn_toSph.mono (fun z hz => KSph.val_ne_zero ⟨z,hz⟩)) (fun _ _ => trivial)
  have h := kProb3_polar l r
  have e (φ z θ : K) :
      KSph.toSph (KSpin.phase θ (polarUnit r φ z)) = twist θ (latS r φ z) :=
    KSph.toSph_val_self (twist θ (latS r φ z))
  simpa only [e, KSph.toSph_val_self] using h

theorem coat [IntegrationTheory] (hf : Lifts f) (ht : ∀ θ s, f (twist θ s) = f s)
    (r : KS3) :
    integralZ kProb3 f = (4*K.pi)⁻¹ • ∫ᶻ φ in 0..2*K.pi, ∫ᶻ z in -1..1,
      f (latS r φ z) := by
  rw [coat_spin hf r]
  simp only [ht, circleZ_const]

end

/-! Align a spatial direction, then the gap is twice one plus sine latitude. -/

theorem spot_latS [PolarTheory] (r : KS3) (φ z : K) :
    spot (latS r φ z) = r.rotate *ᵥ (KS2.longitude φ z).1 :=
  congrArg Subtype.val (dir_polarUnit ..)

theorem sphere_transitive (s b : KS3) : ∃ q, rotS q s = b := by
  refine ⟨spFrame b * (spFrame s)⁻¹, Subtype.ext ?_⟩
  change spin _ s.1 = _
  have e : spin (spFrame s)⁻¹ s.1 = spNorth :=
    calc
      _ = spin (spFrame s)⁻¹ (spin (spFrame s) spNorth) := by rw [spin_spFrame]
      _ = _ := spin_inv_spin ..
  rw [spin_mul, e, spin_spFrame]

theorem spot_surj (u : V) (hu : u ⬝ᵥ u = 1) : ∃ s, spot s = u :=
  let n : KS2 := ⟨u,hu⟩
  ⟨⟨momUnit n, (momUnit_spec n).2⟩, congrArg Subtype.val (momUnit_spec n).1⟩

theorem rot_transitive (u v : V) (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) :
    ∃ q : KS3, q.rotate *ᵥ u = v := by
  obtain ⟨s, rfl⟩ := spot_surj u hu
  obtain ⟨b, rfl⟩ := spot_surj v hv
  obtain ⟨q,h⟩ := sphere_transitive s b
  exact ⟨q, by rw [← spot_rot, h]⟩

theorem gap_eq (s b : KS3) : gap s b = 2 * (1 - spot s ⬝ᵥ spot b) := by
  rw [gap, chord2, jump, sub_dotProduct, dotProduct_sub, dotProduct_sub, spot_unit,
    spot_unit, dotProduct_comm]
  ring

theorem align_gap [PolarTheory] (s : KS3) :
    ∃ r, ∀ φ z, |z| ≤ 1 → ∀ θ, gap s (twist θ (latS r φ z)) = 2*(1+z) := by
  have u : Pi.single 2 (-1) ⬝ᵥ (Pi.single 2 (-1) : V) = 1 := by
    rw [single_dotProduct, Pi.single_eq_same, neg_mul_neg, one_mul]
  obtain ⟨r,hr⟩ := rot_transitive _ _ u (spot_unit s)
  refine ⟨r,fun φ z hz θ => ?_⟩
  rw [gap_eq, spot_twist, spot_latS, ← hr, KS3.rotate_dot, single_dotProduct,
    KS2.longitude_z _ hz, neg_one_mul, sub_neg_eq_add]

section
variable {B R : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [Reps B R] [AddCommGroup R] [Module ℝ R] [RepsCart B R]
  {p : ℝ} [IntegrationTheory] [GenericTheory]

theorem log_price {f : K → B} (hf : Lifts f)
    (h : ∀ z, |z| ≤ 1 → Price p ((1+z) • f z)) :
    Price p (∫ᶻ z in -1..1, f z) := by
  have e := boxZ_translate (a := 0) (b := 2) (t := -1) (hf.restrict _)
  rw [zero_add, show (2:K) + -1 = 1 from by ring] at e
  rw [← e]
  refine price_logMeasure le_rfl zero_le_two
    (hf.comp (.add .id (.const _)) (fun _ _ => trivial)) ?_
  intro z hz
  rw [Set.uIcc_of_le zero_le_two] at hz
  have k := h (z + -1) (abs_le.mpr ⟨by linarith only [hz.1], by linarith only [hz.2]⟩)
  rwa [add_left_comm, add_neg_cancel, add_zero] at k

attribute [scoped zmove low] LiftsOn.integralZ_finite

theorem angle_price [PolarTheory] (s : KS3) {f : KS3 → B}
    (hf : Lifts f) (h : ∀ b, Price p (gap s b • f b)) :
    Price p (integralZ kProb3 f) := by
  obtain ⟨r,hr⟩ := align_gap s
  rw [coat_spin hf r]
  have k : Price 0 (4*K.pi)⁻¹ := by zprice []
  rw [← zero_add p]
  refine k.smul ?_
  rw [← zero_add p]
  refine price_integralZ_finite ?_ ?_ ?_
  · rw [boxZ_mass_k, sub_zero]
    zprice []
  · zmove [hf]
    zside
  intro φ _
  refine log_price ?_ ?_
  · zmove [hf]
    zside
  intro z hz
  rw [← integralZ_smul]
  refine price_circleZ ?_ ?_
  · zmove [hf]
    zside
  intro θ _
  have w := h (twist θ (latS r φ z))
  rw [hr _ _ hz, mul_smul] at w
  zprice [w]

end

/-! Pairings -/

abbrev HMat := Matrix (Fin 2) (Fin 2) KC

theorem kip_hel (v w : Hel) :
    kip v w = ∑ i, conj (v i) * w i := by
  rw [kip_pi]
  simp only [kip_kc]

theorem kip_mat {A B : HMat} (h : ∀ i j, conj (A i j) = B j i) (v w : Hel) :
    kip (A *ᵥ v) w = kip v (B *ᵥ w) := by
  rw [kip_hel, kip_hel]
  simp only [mulVec, dotProduct, map_sum, map_mul, h, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm (B i j), mul_assoc]

theorem price_mat {p q : ℝ} {A : HMat} {v : Hel} (h : Price p A) (g : Price q v) :
    Price (p+q) (A *ᵥ v) :=
  fun i => Price.sum (s := Finset.univ) fun j _ => (h i j).mul (g j)

attribute [scoped zmove] LiftsOn.kip

@[scoped zmove]
theorem arc_mat {A : K → HMat} {v : K → Hel} (h : Arc A) (g : Arc v) :
    Arc (fun t => A t *ᵥ v t) :=
  fun i => Arc.sum (s := Finset.univ) fun j _ => (h i j).mul (g j)

theorem jac_root (e : K) : spJac e = (4 * K.pi) * (root e)^2 := by
  rcases le_total 0 e with h | h
  · rw [spJac, max_eq_left h, root_sq h]
    ring
  · have r : root e = 0 := by_contra fun hr => (root_support hr).not_ge h
    rw [spJac, max_eq_right h, mul_zero, r, zero_pow two_ne_zero, mul_zero]

theorem kip_hit {v w : Hel} (h : kip v w ≠ 0) :
    v ≠ 0 ∧ w ≠ 0 :=
  ⟨fun e => h (by rw [e, kip_zero_left]), fun e => h (by rw [e, kip_zero_right])⟩

section
variable {p a b : ℝ} {x y : Rad}

theorem kip2_load [IntegrationTheory] [SpinTheory] (hx : RadBand p x) (hy : RadBand p y) :
    kip2 x y = (4*K.pi) • ∫ᶻ s, (∫ᶻ e, kip (load x e s) (load y e s)) ∂kProb3 := by
  have h := integrableZ_volumeZ.mpr
    ⟨hx.band.lifts.kip hy.band.lifts, _, fun _ hn => hx.band.support _ (kip_hit hn).1⟩
  rw [kip2, volumeZ_erg h, ← integralZ_smul]
  refine integralZ_congr' (fun s _ => ?_)
  rw [← integralZ_smul]
  refine integralZ_congr' (fun e _ => ?_)
  rw [load, load, kip_real_left, kip_real_right, jac_root, sq, mul_smul,
    mul_smul (root e)]
  rfl

theorem price_kip_left [IntegrationTheory]
    (hx : RadBand p x) (hy : Lifts y) (ha : Price a x) (hb : Price b y) :
    Price (a + b + Nat.card (Cart.Index Sp) * -p) (kip2 x y) :=
  price_volumeZ (hx.band.lifts.kip hy) (fun z => (ha z).kip (hb z))
    (fun z hn => hx.band.support z (kip_hit hn).1)

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Mult
