module

import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthFarInstalled
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FarGeo.FifthFarVenues
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBdRewriteMatrix
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzSlice
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FarGeo.FifthFarShort
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthFarWelcome
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewBasic

/-! # Charge gaps and carrier verification

Continuing Spots and Venues. We argue on a `Stage c x`: a local venue
for all shifts active at x (even mask activity). It presents a cell's
slots. To each live charge we associate

* its word (signed multiplicities focused in these slots),
* its raw script (corresponding K-scaled sum of duct phases),
* its note (corresponding sum of duct covectors),
* its key (projected word).

`Stage.grad_germ`: K-scaled note is actual phase gradient, even as a
germ. We'll need accurate word estimates on the sum of covectors (even
for words that aren't so short as to give an allowed merger).

* `Spot.paper_error`: interface at gates sums at word level and gives
  accuracy even under differentiation; hence `Spot.kernel` (symbol bound
  for zero key).
* `Spot.mixed` transports standard-length null tests from the modeled
  vertex (print or gate) to actual sums of covectors. Tests (also
  nonvanishing test for nonzero key) extend along slow word cutoff
  (`Spot.test`).
* Gap and kernel estimates on stage then follow (leg case just
  singletons). Thus a merger is given by addition of keys as in Far.1,
  with low defect (`Stage.defect`).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FarGeo

set_option autoImplicit false

open scoped Dominance Est EvRW Price VDom

open Kit Far Filter Topology
open scoped Accelerate EstAuto

open Placement

variable [Epoch] {b : ℝ} {p : ℋ Port} {i : ℋ ℤ} {v : ℋ Vertex} {g k : ℋ Addr}
    {x : ℋ (X 4)} {c : ℋ Cell} {w : ℋ Word} {r : ℋ Charge}

/-! ## The gradient on stage -/

/-- Predicted (normalized) gradient for a cell word. -/
def note : ℋ (Cell → Word → X 4 → X 4) := fun c => moment c.vertex c.ep

lemma grad_lf [Cur] : carrier.grad .lf = 0 := by
  funext x j
  simp [Carrier.grad, carrier_phase_lf, pd]

section
variable [Incidence]

namespace Strip
variable (h : Strip b p i x)
include h

lemma sound : Duct.Sound (duct p i) (ER.tensor g0) ((duct p i).back x) z z :=
  (clear _ h.valid).sound h.inside.here

lemma adm : K.g.Adm (ER.tensor g0 x) := by
  evrw [← h.inside.eq]
  exact ⟨by evt [h.sound.works] with w; exact w.temporal, by dominance only [h.sound.temporal]⟩

lemma symbol : K.Sym z 0 (duct p i).cov x := by
  evrw [← h.inside.eq]
  simpa only [Scale.Sym, Real.rpow_zero] using h.sound.world le_rfl h.sound.cov_pull

lemma cov : K.Mag 0 ((duct p i).cov x) := by
  have k := h.sound.k
  evrw [h.inside.eq] at k
  unfold Duct.k at k
  refine ⟨h.symbol.kval, ?_⟩
  have g := (IsFrame.ofAdm h.adm).inv.dom_mv ((duct p i).cov x)
  vdom! [g, k]

lemma null :
    Ev ((ER.tensor g0 x).inv.bil ((duct p i).cov x) ((duct p i).cov x) = 0) := by
  evt [h.sound.works, h.inside.eq] with w e
  simpa only [e] using w.eik

lemma wander : K.Wander z (-z) (duct p i).phase x := by
  evrw [← h.inside.eq]
  exact h.sound.phase_drift

lemma phase [Ladder] (hb : b ≤ 0) : K.Sym z 0 (duct p i).phase x := by
  refine (h.wander.kmono (by price)).ksym ?_
  unfold Duct.phase
  vdom [h.labels, hb]

lemma deriv (j : ℋ (Fin 4)) : Ev (PD j (duct p i).phase x (fun y => (duct p i).cov y j)) := by
  have t := h.sound.pd_phase
  evrw [h.inside.eq] at t
  evt [t, h.wander.uc 1 le_top] with t d
  exact ⟨d, t.mono fun _ h => h j⟩

end Strip

namespace Stage

variable (s : Stage c x)
include s

lemma slot (hw : Ev (Supported c w)) (hk : Ev (k ∈ w.support)) :
    Strip (-0.998 * a) (c.port k) (c.birthEp (c.port k)) x :=
  s.strip (slot_has s.ok (slots hw hk))

lemma note_sym (hw : Ev (Supported c w)) (h : Short w) :
    K.Sym z 0 (note c w) x :=
  eval_gsym h fun _ hk => (s.slot hw hk).symbol

lemma script_sym [Ladder] (hw : Ev (Supported c w)) (h : Short w) :
    K.Sym z 1 (script c w) x := by
  apply eval_gsym (f := fun k y => K.val * (c.tube (c.port k)).phase y) h
  intro k hk
  have t : K.Sym z 0 (c.tube (c.port k)).phase x := (s.slot hw hk).phase (by price)
  est

lemma script_pd (hw : Ev (Supported c w)) :
    Ev (∀ j, PD j (script c w) x (fun y => K.val * note c w y j)) := by
  have t : Ev (∀ k ∈ w.support, ∀ j, PD j (tube c.vertex c.ep k).phase x
      (fun y => (tube c.vertex c.ep k).cov y j)) := by
    simp only [Ev.forall_iff, Ev.imp_iff]
    exact fun _ hk j => (s.slot hw hk).deriv j
  evt [t]
  intro j
  unfold note moment script form eval Finsupp.sum
  simp only [Finset.sum_apply, Pi.mul_apply, Pi.intCast_apply, zsmul_eq_mul,
    Finset.mul_sum, mul_left_comm K.val]
  exact PD.sum fun k hk => (t k hk j).const_mul.const_mul

lemma grad_germ (l : Live r x) :
    Ev (carrier.grad r =ᶠ[𝓝 x] fun y => K.val • note c (word c r) y) := by
  evt [s.phase l, s.script_pd (s.supp l)] with h g
  simp only [Filter.EventuallyEq, funext_iff, Filter.eventually_all]
  exact fun j => ((g j).congr h).ev

lemma grad_eq (l : Live r x) :
    Ev (carrier.grad r x = K.val • note c (word c r) x) := by
  evt [s.grad_germ l] with g; exact g.eq_of_nhds

lemma grad_sym [Ladder] (l : Live r x) : K.Sym eps0 1 (carrier.grad r) x := by
  refine Gauge.Sym.congr ?_ (s.grad_germ l)
  have h := s.note_sym (s.supp l) (word_short l.mem c.vertex)
  est

end Stage

lemma Foot.grad (f : Foot (-a) p i x) {n : ℋ ℤ} (t : Tone n) :
    Ev (carrier.grad (.harm p n) =ᶠ[𝓝 x] fun y => ((n : ℝ) * K.val) • (duct p i).cov y) := by
  have d := f.toStrip.mono (b' := -0.9994 * a) widths
  obtain ⟨c, s⟩ := d.stage
  obtain ⟨hp, e⟩ := s.of_strip d
  evt [s.grad_germ (live (f.allow t)), e, port_slot hp] with g e a
  refine g.trans ?_
  filter_upwards with y
  simp only [note, moment, word, Charge.word, eval_single]
  change K.val • n • (c.tube (c.port (c.slot p))).cov y = _
  rw [a, ← Int.cast_smul_eq_zsmul ℝ, smul_smul, mul_comm, e]; rfl

lemma harm_null {n : ℋ ℤ} (h : K.Allowed carrier (.harm p n) x) :
    Ev ((ER.tensor g0 x).inv.bil
      (carrier.grad (.harm p n) x) (carrier.grad (.harm p n) x) = 0) := by
  obtain ⟨_, c⟩ := allowed_copy h
  have f := c.foot widths
  evt [f.grad (tone h), f.toStrip.null] with g t
  rw [g.eq_of_nhds, Mat.bil_smul_left, Mat.bil_smul_right, t, smul_zero, smul_zero]

end

/-! ## Symbol estimates for installed phases

Sharper caps hold near occurrences (including mask activity). -/

section
variable [Ladder]

lemma mask_sym (r : ℋ Charge) (x : ℋ (X 4)) : K.Sym 0.001 0 (carrier.mask r) x := by
  have t := fog_sym K.g buffer_pos (zone r) x
  change K.Sym _ _ (fog (zone r) buffer) x
  est [buffer_mag]

variable [Incidence]

lemma phase_sym (mem : Ev (r ∈ carrier.charges)) (x : ℋ (X 4)) :
    K.Sym 0.001 1 (carrier.phase r) x := by
  rcases evsplit (r = .lf) with e | ne
  · evrw [e]; simp only [carrier_phase_lf]; est
  have valid : Ev (r.Valid board book) := by evt [mem]; exact (mem_charges.mp mem).1
  by_cases h : ∃ i : ℋ ℤ, Copy (-0.9994 * a) r i x
  · obtain ⟨i, t⟩ := h
    obtain ⟨c, s⟩ := t.stage ne
    have w := s.script_sym (s.role t).supp (word_short mem c.vertex)
    have fog := fog_sym K.g (δ := 3 * buffer) (by vdom [buffer_pos]) (core r i) x
    refine Gauge.Sym.congr ?_ t.localize
    evrw [(s.role t).raw_eq]
    est [buffer_mag]
  · exact Gauge.Sym.congr (by est) (absent valid h)

lemma grad_sym (mem : Ev (r ∈ carrier.charges)) (x : ℋ (X 4)) :
    K.Sym 0.001 1.01 (carrier.grad r) x := by
  have h := phase_sym mem x
  unfold Carrier.grad
  est

lemma active_grad (l : Live r x) : K.Sym eps0 1 (carrier.grad r) x := by
  rcases evsplit (r = .lf) with e | ne
  · evrw [e]; simp only [grad_lf]; est
  · exact let ⟨_, s⟩ := l.stage ne; s.grad_sym l

end

/-! ## Gap and kernel near vertices -/

omit [Epoch] in
lemma eval_diff {F : Type*} [AddCommGroup F] (f g : Addr → F) (w : Word) :
    eval (fun k => f k - g k) w = eval f w - eval g w := by
  simp only [eval, Finsupp.sum, smul_sub, Finset.sum_sub_distrib]

/-- Nominal gate momentum, read in world coordinates. -/
def paper : ℋ (Addr → ℤ → Word → X 4 → X 4) :=
  fun g i w y => (jac (sillAt g i).coords y).tp.mv (Far.momentum (optic.labels g) w)

lemma paper_eq [Cur] (g : Addr) (i : ℤ) (w : Word) (y : X 4) :
    paper g i w y = eval (fun k => (sillAt g i).planeCov (optic.labels g k) y) w := by
  unfold paper Far.momentum eval Finsupp.sum
  rw [← Mat.clm_apply]
  simp only [map_sum, map_zsmul]
  rfl

omit [Epoch] in
lemma model_square (a : ℝ) (J : Mat 4) (ne : (a • (mink 3).pull J).det ≠ 0) (P : X 4) :
    a * (a • (mink 3).pull J).inv.bil (J.tp.mv P) (J.tp.mv P) = (mink 3).bil P P := by
  rw [Mat.det_smul, Mat.det_pull] at ne
  have hd : J.det ≠ 0 := by intro e; simp [e] at ne
  have ha : a ≠ 0 := by intro e; simp [e] at ne
  rw [Mat.inv_smul, Mat.smul_bil, Mat.inv_pull_bil _ hd, mink_inv, smul_eq_mul,
    mul_inv_cancel_left₀ ha]

lemma single_lo {n : ℋ ℤ} (hn : Ev (n ≠ 0)) (l : K.Lo 0 ((tube v i k).cov x)) :
    K.Lo 0 (moment v i (single k n) x) := by
  simp only [moment, eval_single, ← Int.cast_smul_eq_zsmul ℝ]
  dominance! only [tone_lo hn, l]

lemma on_leg (hw : Ev (Supported c w)) (e : Ev (c.leg = some p)) :
    Ev (w = single (c.slot p) (w (c.slot p))) := by
  evt [hw, e]; apply Finsupp.support_subset_singleton.mp
  rw [← Cell.slots_leg e]; exact hw

section
variable [Incidence]

lemma slot_visit (vld : Ev (board.HasVertex v)) (i : ℋ ℤ) (hk : Ev (k ∈ board.slots v)) :
    Ev (Visits (board.ofSlot v k) (birth v i (board.ofSlot v k)) v i) ∧
    Ev (board.slot v (board.ofSlot v k) = k) := by
  rw [← Ev.and_iff]
  evt [book_wf, vld, hk] with b vld hk
  obtain ⟨u, t⟩ := b.ofSlot b.noLoop vld hk
  exact ⟨⟨u, rfl⟩, t⟩

lemma Spot.strip (s : Spot (-0.996 * a) v i x) (hk : Ev (k ∈ board.slots v)) :
    Strip (-0.996 * a) (board.ofSlot v k) (birth v i (board.ofSlot v k)) x :=
  (s.walk (slot_visit s.valid i hk).1 widths widths).1.toStrip

end

variable [Ladder] [SetUp]

lemma gate_slot_cov (s : Spot (-0.996 * a) (.gate g) i x)
    (hk : Ev (k ∈ board.slots (.gate g))) :
    K.Sym eps0 (-1 + eps0 / 2)
      ((tube (.gate g) i k).cov - (sillAt g i).planeCov (optic.labels g k)) x := by
  obtain ⟨v, e⟩ := slot_visit s.valid i hk
  have h := (interface_visit v).cov s.gate
  have f : Ev (board.localPort g (board.ofSlot (.gate g) k) = ⟨g, k⟩) := by
    evt [v, e]
    exact Port.ext v.1.localPort_gate e
  evrw [f] at h
  exact h.cost (fun _ => by dominance only)

lemma Spot.paper_error (s : Spot (-0.996 * a) (.gate g) i x)
    (hw : Ev (w.support ⊆ board.slots (.gate g))) (h : Short w) :
    K.Sym eps0 (-1 + eps0 / 2) (moment (.gate g) i w - paper g i w) x := by
  let f : ℋ (Addr → X 4 → X 4) :=
    fun k => (tube (.gate g) i k).cov - (sillAt g i).planeCov (optic.labels g k)
  have e : Ev (moment (.gate g) i w - paper g i w = fun y => eval (fun k => f k y) w) := by
    evt []; funext; simp only [moment, f, Pi.sub_apply, paper_eq, eval_diff]
  evrw [e]
  apply eval_gsym h (f := f)
  intro k hk
  exact gate_slot_cov s (by evt [hw, hk]; exact hw hk)

/-- Excellent cancellation (even in symbol bounds) on kernel of projection. -/
lemma Spot.kernel (s : Spot (-0.996 * a) v i x)
    (hw : Ev (w.support ⊆ board.slots v)) (h : Short w)
    (zero : Ev ((book.recipe v).proj w = 0)) :
    K.Sym eps0 (-1 + eps0 / 2) (moment v i w) x := by
  revert s hw zero
  rcases split_vertex v with ⟨g, e⟩ | ⟨l, e⟩ <;> evrw [e] <;> intro s hw z
  · have t := s.paper_error hw h
    have k : Ev (paper g i w = 0) := by
      evt [z, (clear_board g s.valid).resonant] with z r
      change (book g).proj w = 0 at z
      funext y
      unfold paper
      rw [← r.momentum_proj w, z]
      simp [Far.momentum, Mat.mv_zero]
    evrw [k] at t
    simpa only [sub_zero] using t
  · have f : Ev (moment (.print l) i w = 0) := by
      evt [z]
      simp only [Book.recipe, Recipe.empty_proj] at z
      funext; simp [moment, z]
    evrw [f]
    est

lemma Spot.mixed (s : Spot (-0.996 * a) v i x)
    (hw : Ev (w.support ⊆ board.slots v)) (n : ℕ) (hn : Ev (mass w ≤ n))
    (m : Ev ((book.recipe v).Mixed w)) :
    K.Lo 0 (square v i w x) ∧ K.Lo 0 (moment v i w x) := by
  -- Can use any participating slot for metric bounds.
  have ex : Ev (∃ k, k ∈ board.slots v) := by
    evt [hw, m]
    have g : w.support.Nonempty := by
      refine Finsupp.support_nonempty_iff.mpr fun e => m default 0 ?_
      simp [e]
    exact g.mono hw
  obtain ⟨k, hk⟩ := Ev.exists_iff.mp ex
  have f := IsFrame.ofAdm (s.strip hk).adm
  have h : Short w := Fifth.Small.mono (K.const_bd (n : ℝ)) hn
  have bd : K.Bd 0 (moment v i w x) := by
    unfold moment; apply eval_bd h
    intro j hj
    exact (s.strip (by evt [hw, hj]; exact hw hj)).cov.bd
  suffices lo : K.Lo 0 (square v i w x) by
    constructor
    · exact lo
    · by_contra e
      obtain ⟨_, lt, z⟩ := Scale.not_lo_iff.mp e
      unfold square at lo
      dominance +defeq only [lo, lt, f.inv.bil bd z]
  -- In either case the nominal gap applies after changing the pairing data.
  revert s hw m bd
  rcases split_vertex v with ⟨g, e⟩ | ⟨l, e⟩ <;> evrw [e] <;> intro s hw m bd
  · have patch := GatePatches.patch i s.valid
    have hz := s.gate
    have me : ¬ K.Lo 0 ((sillAt g i).model x - ER.tensor g0 x) := by
      have e := (patch.error (hz.mono (by norm_num))).val
      simp only [Pi.sub_apply] at e
      vdom [e]
    have de : ¬ K.Lo 0 (paper g i w x - moment (.gate g) i w x) := by
      have e := (s.paper_error hw h).kval
      simp only [Pi.sub_apply] at e
      vdom [e]
    apply (f.pairing me bd bd de de).mp
    have cv : Cv (x - (sillAt g i).x) 0 := cv_zero_iff.mpr (by vdom [hz])
    have om := (patch.omega cv).val
    have gap := (clear_board g s.valid).gap n w (hw.and (m.and hn))
    have t : Ev ((sillAt g i).omega x ^ 2 *
        ((sillAt g i).model x).inv.bil (paper g i w x) (paper g i w x) =
          nullTest (optic.labels g) w) := by
      evt [(f.near me).ne] with ne
      exact model_square _ _ ne _
    evrw [← t] at gap
    dominance +defeq only [gap, om]
  · have hz := s.print
    have me : ¬ K.Lo 0 (pressG l - ER.tensor g0 x) := by vdom [paper_metric hz]
    have de : ¬ K.Lo 0
        (eval (fun k => nib (board.ofSlot (.print l) k) l) w - moment (.print l) i w x) := by
      unfold moment
      simp only [← eval_diff]
      apply eval_fine h
      intro j hj
      obtain ⟨hp, t⟩ := visit_print (slot_visit s.valid i (k := j) (by evt [hw, hj]; exact hw hj)).1
      unfold tube localTube
      evrw [← t]
      vdom [ink_cov hp hz]
    exact (f.pairing me bd bd de de).mp (InkOrders.specs.gap l n w (hw.and (m.and hn)))

lemma Spot.moment_lo (s : Spot (-0.996 * a) v i x)
    (hw : Ev (w.support ⊆ board.slots v)) (m : ℕ) (hm : Ev (mass w ≤ m))
    (ne : Ev ((book.recipe v).proj w ≠ 0)) :
    K.Lo 0 (moment v i w x) := by
  rcases evsplit ((book.recipe v).Mixed w) with t | t
  · exact (s.mixed hw m hm t).2
  -- Unmixed nonzero case: write modulo kernel as a nontrivial harmonic.
  have ex : Ev (∃ k n, k ∈ board.slots v ∧ n ≠ 0 ∧ mass (w - single k n) ≤ 7 * m ∧
      (book.recipe v).proj (w - single k n) = 0) := by
    evt [book_wf, s.valid, t, hw, hm, ne] with b v t hw hm ne
    have r := b.recipe v
    obtain ⟨k, n, e⟩ := (Recipe.not_mixed _).mp t
    have hn : n ≠ 0 := by intro z; apply ne; rw [e, z]; simp
    rw [Board.slots_eq] at hw ⊢
    refine ⟨k, n, r.single_mem hw hn e, hn, ?_, by rw [Recipe.proj_sub, e, sub_self]⟩
    have h := r.single_le k n
    rw [← e] at h
    have bound := r.mass_proj w
    apply (mass_sub _ _).trans
    rw [mass_single]
    omega
  simp only [Ev.exists_iff, Ev.and_iff] at ex
  obtain ⟨k, n, hk, hn, b, z⟩ := ex
  have r : Short (w - single k n) := Fifth.Small.mono (K.const_bd ((7 * m : ℕ) : ℝ)) b
  have e : Ev ((w - single k n).support ⊆ board.slots v) := by
    evt [hw, hk]
    exact support_sub hw (support_single hk)
  have d : K.Bd (-1 + eps0 / 2) (moment v i w x - moment v i (single k n) x) :=
    by simpa only [moment, eval_sub] using (s.kernel e r z).kval
  have l : K.Lo 0 (moment v i (single k n) x) := single_lo hn (s.strip hk).cov.lo
  vdom [d, l]

lemma null_const (m : ℕ) : nullGap m := by
  intro v i w x hv hw hm hx
  have s : Spot (-0.996 * a) v i x := ⟨hv, by vdom [hx]⟩
  exact ⟨fun t => (s.mixed hw (3 * m) hm t).1, s.moment_lo hw (3 * m) hm⟩

lemma null_cutoff : nullGap Nword := cutoff_good.null null_const

lemma Spot.test (s : Spot (-0.998 * a) v i x)
    (hw : Ev (w.support ⊆ board.slots v)) (hm : Ev (mass w ≤ 3 * Nword)) :
    (Ev ((book.recipe v).Mixed w) → K.Lo 0 (square v i w x)) ∧
    (Ev ((book.recipe v).proj w ≠ 0) → K.Lo 0 (moment v i w x)) :=
  null_cutoff _ _ _ _ s.valid hw hm (by dominance only [s.dist])

/-! ## The local dictionary on any stage

At an interaction cell use preceding results at a Spot. At a leg
cell things are simpler since supported words are single harmonics. -/

namespace Stage

variable (s : Stage c x)
include s

lemma note_low (hw : Ev (Supported c w)) (hm : Ev (mass w ≤ 3 * Nword))
    (ne : Ev ((book.recipe c.vertex).proj w ≠ 0)) : K.Lo 0 (note c w x) := by
  rcases leg_choice c with e | ⟨p, e⟩
  · exact ((s.int e).test (s.support hw) hm).2 ne
  have eqn := on_leg hw e
  have nz : Ev (w (c.slot p) ≠ 0) := by
    evt [ne, eqn]; intro z; apply ne; rw [eqn, z]; simp
  evrw [eqn]
  exact single_lo nz (s.slot hw (by evt [nz]; exact Finsupp.mem_support_iff.mpr nz)).cov.lo

lemma note_small (hw : Ev (Supported c w)) (h : Short w)
    (ker : Ev ((book.recipe c.vertex).proj w = 0)) :
    K.Sym eps0 (-1 + eps0 / 2) (note c w) x := by
  rcases leg_choice c with e | ⟨p, e⟩
  · exact ((s.int e).mono (by price)).kernel (s.support hw) h ker
  have z : Ev (note c w = 0) := by
    evt [book_wf, s.vertex, on_leg hw e, ker] with b v t k
    rw [t] at k ⊢
    rw [(b.recipe v).single_eq_zero k]
    funext; simp [note, moment]
  evrw [z]
  est

variable {r' r'' : ℋ Charge}

/-- Merger test. Either a full-sized mismatch, or small even as a symbol. -/
lemma defect (l : Live r x) (m : Live r' x) (n : Live r'' x) :
    (Ev (c.key r'' = c.key r + c.key r') → K.Sym eps0 eps0 (carrier.defect r r' r'') x) ∧
    (Ev (c.key r'' ≠ c.key r + c.key r') → K.Lo 1 (carrier.defect r r' r'' x)) := by
  let w : ℋ Word := word c r + word c r' - word c r''
  have mass : Ev (mass w ≤ 3 * Nword) := by
    have bank {r : ℋ Charge} (h : Live r x) : Ev (mass (word c r) ≤ Nword) :=
      word_le h.mem c.vertex
    evt [bank l, bank m, bank n]
    have := mass_add (word c r) (word c r')
    exact (mass_sub _ _).trans (by omega)
  have sh : Short w := by
    have t : Fifth.Small (3 * Nword) := by
      unfold Fifth.Small; push_cast; dominance! only [Nword_bd]
    exact t.mono mass
  have e : Ev (carrier.defect r r' r'' =ᶠ[𝓝 x] fun y => K.val • note c w y) := by
    evt [s.grad_germ l, s.grad_germ m, s.grad_germ n] with a b d
    filter_upwards [a, b, d] with y t u v
    simp only [Carrier.defect, t, u, v, w, note, moment, eval_sub, eval_add, smul_sub, smul_add]
  have supp : Ev (Supported c w) := by
    evt [s.supp l, s.supp m, s.supp n] with a b d
    exact support_sub (support_add a b) d
  have g : Ev ((book.recipe c.vertex).proj w = 0 ↔ c.key r'' = c.key r + c.key r') := by
    evt []
    dsimp only [w]
    rw [Recipe.proj_sub, Recipe.proj_add, sub_eq_zero, eq_comm]
    rfl
  constructor
  · intro h
    have t := s.note_small supp sh (by evt [g, h]; exact g.mpr h)
    refine Gauge.Sym.congr ?_ e
    est
  · intro h
    have t := s.note_low supp mass (by evt [g, h]; exact mt g.mp h)
    have z : Ev (carrier.defect r r' r'' x = K.val • note c w x) := by
      evt [e]; exact e.eq_of_nhds
    evrw [z]
    dominance only [t]

lemma key (h : K.Joins carrier r r' r'' x) : Ev (c.key r'' = c.key r + c.key r') := by
  by_contra e
  have l := (s.defect (live h.left) (live h.right) (live h.out)).2 (Ev.not_iff.mpr e)
  dominance only [l, h.defect]

end Stage

/-! ## Mixed gap (other half of charge dichotomy) and scene verification -/

lemma mixed_gap (h : K.Allowed carrier (.mixed v w) x) :
    K.Lo 2 ((ER.tensor g0 x).inv.bil
      (carrier.grad (.mixed v w) x) (carrier.grad (.mixed v w) x)) := by
  obtain ⟨i, c⟩ := allowed_copy h
  have s : Spot (-0.998 * a) v i x := c.spot.mono (by price)
  have g : Ev (carrier.grad (.mixed v w) x = K.val • moment v i w x) :=
    s.stage.grad_eq (live h)
  have l : K.Lo 0 (square v i w x) := by
    have f : Ev (mass w ≤ Nword) := word_le h.mem v
    exact (s.test (c.valid.mono fun t => t.2.1) (by evt [f]; omega)).1
      (c.valid.mono fun t => t.2.2.2)
  evrw [g]
  simp only [Mat.bil_smul_left, Mat.bil_smul_right, smul_eq_mul]
  unfold square at l
  dominance only [l]

lemma Ticket.bounds (t : Ticket c p x) : Cell.ChargeBounds c x where
  harmonic := by
    intro _ _
    constructor
    · intro h
      obtain ⟨hp, f, _⟩ := t.stage.harmonic h
      exact ⟨hp, tone h, f.labels, f.birth⟩
    · rintro ⟨g, n, l, b⟩
      exact (t.foot g l b).allow n
  phase h := (t.stage.harmonic h).2.2
  atVertex h := t.stage.here (live h)
  phase_word h := t.stage.phase (live h)
  support h := t.stage.supp (live h)
  gradient h := t.stage.grad_germ (live h)
  mixed h := let ⟨l, e, s⟩ := t.stage.mixed h; ⟨l.and e, s.dist⟩
  gap := mixed_gap
  key_add := t.stage.key

lemma scene_ok : SceneOK where
  bounds := bounds
  charges _ _ hx := let ⟨_, t⟩ := seated hx; t.bounds
  overlap := by
    intro _ _ _ _ ne _ _ hp hq _ h g
    exact Ticket.overlap ⟨hp, h⟩ ⟨hq, g⟩ ne
  cover := cover

/-! ## CarrierOK -/

variable {r' : ℋ Charge}

lemma active_sep (l : Live r x) (m : Live r' x) (ne : Ev (r ≠ r')) :
    K.Lo 1 (carrier.grad r x - carrier.grad r' x) := by
  obtain ⟨c, s⟩ : ∃ c : ℋ Cell, Stage c x := by
    rcases evsplit (r = .lf) with e | n
    · exact m.stage (by evt [ne, e]; grind)
    · exact l.stage n
  have e : Ev (c.key r' ≠ c.key r + c.key .lf) := by
    evt [book_wf, s.vertex, l.valid, m.valid, s.here l, s.here m, ne] with b v p q a d n
    rw [show c.key .lf = 0 from (book.recipe c.vertex).proj_zero, add_zero]
    exact mt (b.word_unique v q d p a) n.symm
  simpa only [Carrier.defect, grad_lf, Pi.zero_apply, add_zero] using
    (s.defect l (live (low x)) m).2 e

lemma merge (l : K.Allowed carrier r x) (m : K.Allowed carrier r' x) :
    ∃ r'' : ℋ Charge, K.Allowed carrier r'' x ∧ K.Sym eps0 eps0 (carrier.defect r r' r'') x := by
  rcases evsplit (r = .lf) with e | n
  · refine ⟨r', m, ?_⟩
    evrw [e]
    unfold Carrier.defect; simp only [grad_lf, Pi.zero_apply, zero_add, sub_self]
    est
  · obtain ⟨_, s⟩ := (live l).stage n
    obtain ⟨_, n, h⟩ := s.merge_keys l m
    exact ⟨_, n, (s.defect (live l) (live m) (live n)).1 h⟩

lemma carrier_ok (d : View K (X 4)) : d.CarrierOK carrier eps0 where
  nonneg := by price
  small := by price
  count := count
  low_mem := (low 0).mem
  phase_lf := by evt []; exact carrier_phase_lf
  flip p mem := by
    evt [flip_mem mem] with m; exact ⟨m, Charge.flip_flip _, carrier_phase_flip _⟩
  phase _ m x _ := (phase_sym m x).uc
  grad_global _ m := (View.band_zero_bare (by norm_num)).mpr (fun x _ => grad_sym m x)
  mask_global _ _ := (View.band_zero_bare (by norm_num)).mpr (fun x _ => mask_sym _ x)
  low x _ := low x
  flip_support _ _ _ := flip
  stable _ _ _ _ _ h d := allowed_ball h (d.mono (by price))
  grad _ _ _ l := by simpa only [Scale.Sym, Real.rpow_one] using active_grad (live l)
  mask _ _ _ := mask
  sep _ _ _ _ l m ne e := active_sep (masked m e) (live l) (by evt [ne]; exact ne.symm)
  exists_join _ _ _ _ := merge

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FarGeo
