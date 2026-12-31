module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod.Prism.Geo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.Handbook
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.Ribbon

/-!
# Prism on the soft aperture

The shift is prescribed in this case (not pilot-dependent).
The two widths and corresponding loss schedules are discharged
with the plume (brief) and tug (other) solvers, working at
the effective beat. Their interfaces differ a bit, so the
cast part of this file uses a common abstraction (sprig).

Further, trace reading, pinning, script insertion. Here we work
at literal beat for reading, so we have to use effective/literal
compatibility of the pin equations and of the needle normalization.
There is also a demodulation compatibility for dry terms. The
trace itself is invariant under such a retiming if the radial
components vanish at MID; the pin and free masks depend only on
the fast beat.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod.Prism

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped ZoomCalc.Tablet ComplexConjugate FastAdd Matrix

-- Common context retained across the internal lemmas

set_option linter.unusedSectionVars false

variable [Zoom] [Request] [Design] [Forecast]
variable {s : Stage} {b : Book}

variable {π π' : Prism s b} {L : Lens} {m : Ink b.Wave} {i : Beat} {e : ℤˣ}
variable {f h : MF} {a : KC}

theorem rim_width (w : L.Valid s) : 0.1 * s.w ≤ L.rim :=
  le_trans (by linarith [w.widen, w.inner, w.width]) w.width

theorem rim_le (w : L.Valid s) : L.rim ≤ 10 * s.w :=
  w.widen.le.trans w.inner

theorem sign (e : ℤˣ) : Soft.Sign (e : ℤ) := by
  rcases Int.units_eq_one_or e with h|h
  · exact Or.inl (by simp [h])
  · exact Or.inr (by simp [h])

theorem lifts_brief (b : Book) (L : Lens) : Lifts (L.Brief b) :=
  LiftsOn.and (LiftsOn.const _) (LiftsOn.id.ne (LiftsOn.const _))

theorem pays_min {τ} (h : Pays s b L m i τ) : discount s ≤ τ := by
  rcases h with g|⟨_, g|⟨g,_⟩⟩
  · exact le_trans (by eprice [s.weight_pos]) g
  · exact le_trans (by eprice [s.weight_pos]) g
  · exact g

theorem pays_nonneg {τ} (h : Pays s b L m i τ) : 0 ≤ τ :=
  le_trans (by eprice [s.weight_pos]) (pays_min h)

theorem overhead_toll (s : Stage) : Soft.toll s ≤ overhead s / 10000 := by
  eprice [s.weight_pos]

theorem cheap_fee (s : Stage) : 2 * Soft.fee s ≤ discount s / 10000 := by
  eprice [s.weight_pos]

variable [ArcTheory] [ElemTheory] [IntegrationTheory] [PlaneTheory]
  [BookTheory] [BarkTheory]

theorem dress_eq (π π' : Prism s b) (hm : SoftInk b m) (L i) :
    π.dress L m i = π'.dress L m i := by
  rw [dress, dress, π.damp_soft L hm, π'.damp_soft L hm]

theorem undress_eq (π π' : Prism s b) (hm : SoftInk b m) (L i) :
    π.undress L m i = π'.undress L m i := by
  rw [undress, undress, π.damp_soft L hm, π'.damp_soft L hm]

theorem dress_neg (π : Prism s b) (L m i f) :
    π.dress L m i (-f) = -π.dress L m i f := by
  rw [← zero_sub, dress_sub, dress_zero, zero_sub]

theorem keep_dress (π : Prism s b) (L m i a f) :
    π.dress L m i (keepOff a f) = keepOff a (π.dress L m i f) :=
  Frame.modulate_keepOff ..

theorem dress_balsa (π : Prism s b) (L m i h f a) :
    π.dress L m i (keepOff a (π.Ld L m i (π.undress L m i h) + f)) =
      keepOff a (π.pen.L h + π.dress L m i f) := by
  rw [keep_dress, dress_add, Ld, dress_undress, dress_undress]

namespace Valid

/-! ## Apertures -/

variable (v : π.Valid)
include v

theorem cane_source (L) (hl : Live s b m i) (hf : Tine s b m i f) :
    b.Cane s m (π.offset L m i) (-π.dress L m i f) := by
  rw [← dress_neg]
  exact v.cane_dress L hl (hf.neg v.view.bark).toCane

theorem plume_in (hl : Live s b m i) (hm : SoftInk b m)
    (hf : Entry s b L m i f a) (hq : L.Brief b m) :
    Soft.PlumeIn s (L.change (tone b m i)) (-π.dress L m i f) := by
  have supp : Function.support (-π.dress L m i f) ⊆ Soft.core s := by
    rw [Function.support_neg, supp_dress]; exact hf.core hq
  refine ⟨⟨v.view.band (v.offset_label L hl hm) (v.cane_source L hl hf.toTine) ?_, supp⟩,
    tick_change L (v.view.tick_tone hl), (π.sym_dress L m i hf.sym).neg⟩
  refine v.view.stored (le_refl _) (supp.trans (Soft.core_subset_gap ?_))
  linarith [Soft.w_pos s]

theorem tug_in (w : L.Valid s) (hl : Live s b m i) (hm : SoftInk b m)
    (hf : Entry s b L m i f a) :
    Soft.TugIn s L.inner (L.change (tone b m i)) (-π.dress L m i f) := by
  have supp : Function.support (-π.dress L m i f) ⊆ Soft.gap s L.inner := by
    rw [Function.support_neg, supp_dress]; exact hf.gap
  exact ⟨⟨v.view.band (v.offset_label L hl hm) (v.cane_source L hl hf.toTine)
      (v.view.stored ((rim_width w).trans w.widen.le) supp), supp⟩,
    tick_change L (v.view.tick_tone hl), (π.sym_dress L m i hf.sym).neg⟩

/-- Return to the literal aperture from a soft sleeve. -/
theorem tine_sleeve (hl : Live s b m i) (hm : SoftInk b m)
    {r} (hr : 0.1 * s.w ≤ r)
    (hh : Soft.Sleeve s r (L.change (tone b m i)) h)
    (petal : View.Petal s b h) (sym : SymF h) :
    Tine s b m i (π.undress L m i h) :=
  v.view.tine hl (v.view.seed hl.tick) (v.cane_undress hl
      (v.view.of_petal hl.sector (v.offset_label L hl hm) hh.toBand petal))
    (π.sym_undress L m i sym) (v.view.stored hr (by rw [supp_undress]; exact hh.support))

/-- Exit at soft frequencies by solving for the required tangential
source at the effective beat; then undressing. The scalar goal is
vacuous here. -/
theorem balsa_exit (w : L.Valid s) (hl : Live s b m i) (hm : SoftInk b m)
    (hf : Entry s b L m i f a)
    (hh : Soft.Sleeve s L.rim (L.change (tone b m i)) h)
    (core : L.Brief b m → Function.support h ⊆ Soft.core s)
    (normal : NormalF h)
    (fine : Soft.NoRougher s (-π.dress L m i f) h)
    (eqn : Set.EqOn (Soft.surface s π.G h)
        (keepOff 2 (-π.dress L m i f)) (Soft.verge s (e : ℤ))) :
    π.ExitOut L e m i f a (π.undress L m i h, 0) := by
  change π.Exit L e m i f a (π.undress L m i h) 0
  have petal := v.view.petal (v.offset_label L hl hm) (v.cane_source L hl hf.toTine)
  refine ⟨v.tine_sleeve hl hm (rim_width w) hh
      (v.view.petal_of_rough petal fine) normal.sym,
    ⟨by rw [supp_undress]; exact hh.support, fun q => by rw [supp_undress]; exact core q⟩,
    fun hn => (hn rfl).elim, fun _ => ⟨normal.modulate _ _, ?_⟩,
    fun hn => (hn hm).elim, fun _ hn => (hn hm).elim⟩
  intro X hx
  have d : keepOff 2 (π.pen.L h) X = (-keepOff 2 (π.dress L m i f)) X := by
    rw [← keepOff_neg]; exact eqn hx
  have vanish : π.dress L m i (keepOff 2 (π.Ld L m i (π.undress L m i h) + f)) X = 0 := by
    rw [dress_balsa, keepOff_add, Pi.add_apply, d, Pi.neg_apply, neg_add_cancel]
  exact (van_modulate ..).mp vanish

end Valid

/-! ## Single branch

The following small abstraction lets us use the common tools of the
soft solvers to obtain structural laws of the cast. It saves
duplicating the dressing and demodulation interactions across the
two soft branches.
-/

set_option genSizeOf false
set_option genInjectivity false

def twig (π : Prism s b) (L : Lens) (op : Rest → Beat → MF → MF)
    (m : Ink b.Wave) (i : Beat) (f : MF) : MF × KC :=
  (π.undress L m i (op π.G (L.change (tone b m i)) (-π.dress L m i f)), 0)

structure Sprig (π : Prism s b) (L : Lens) (e : ℤˣ)
    (P : Ink b.Wave → Prop) (op : Rest → Beat → MF → MF)
    (ok : Beat → MF → Prop) (loss : ℝ) : Prop where
  soft {m : _} : P m → SoftInk b m
  flip {m : _} : P m → P m.flip
  cost {m : _} {i : _} {τ : _} : P m → Pays s b L m i τ → loss ≤ τ / 10000
  cast {m : _} : P m → ∀ (π' : Prism s b) i f a,
    π'.cast L e m i f a = π'.twig L op m i f
  tools : Soft.Tools s op ok bar revF loss
  good {m : _} {i : _} {f : _} {a : _} : P m → Live s b m i → Entry s b L m i f a →
    ok (L.change (tone b m i)) (-π.dress L m i f)
  exit {m : _} {i : _} {f : _} {a : _} : P m → Live s b m i → Entry s b L m i f a →
    π.ExitOut L e m i f a (π.twig L op m i f)

namespace Valid

variable {P : Ink b.Wave → Prop} {op : Rest → Beat → MF → MF}
  {ok : Beat → MF → Prop} {loss : ℝ}

theorem sprig_cell (v : π.Valid) (q : Sprig π L e P op ok loss)
    (p : P m) (hl : Live s b m i) : Cell π L e m i := by
  have t := q.tools.linear v.pilot
  constructor
  · intro f a hf
    rw [q.cast p]
    exact q.exit p hl hf
  · intro f a g b hf hg
    rw [q.cast p, q.cast p, q.cast p, twig, dress_add, neg_add,
      t.add (q.good p hl hf) (q.good p hl hg), undress_add]
    exact Prod.ext rfl (add_zero _).symm
  · intro z f a hf
    rw [q.cast p, q.cast p, twig, dress_smul, ← smul_neg,
      t.smul _ (q.good p hl hf), undress_smul]
    exact Prod.ext rfl (smul_zero _).symm
  · intro f a hf
    rw [q.cast (q.flip p), q.cast p, twig, v.view.tone_flip, change_neg, v.dress_rev,
      ← revF_neg, t.rev (q.good p hl hf), v.undress_rev]
    rfl
  · intro f a hf
    rw [q.cast (q.flip p), q.cast p, twig, v.view.tone_flip, change_neg, v.dress_bar,
      ← bar_neg, t.conjugate (q.good p hl hf), v.undress_bar]
    exact Prod.ext rfl (map_zero _).symm
  · intro f a hd _
    rw [q.cast p, q.cast p, twig, v.dress_demod hd, change_hold hd, v.undress_demod hd]
    rfl
  · intro f a _ _ pays hf price
    rw [q.cast p, twig]
    exact (π.price_undress L m i ((t.price (q.good p hl hf)
      (π.price_dress L m i price.fst).neg).mono
        (sub_le_sub_left (q.cost p pays) _))).pair Price.zero
  · intro π' f a τ r z v' hc pays hf price
    rw [q.cast p, q.cast p, twig, twig, π'.undress_eq π (q.soft p),
      π'.dress_eq π (q.soft p), Prod.mk_sub_mk, sub_self, ← undress_sub]
    have d := q.tools.lip v.pilot v'.pilot (q.good p hl hf) hc.1
      (π.price_dress L m i price.fst).neg
    exact ((π.price_undress L m i d).mono (by
      linarith only [overhead_toll s, Soft.toll_pos s, pays_nonneg pays])).pair Price.zero

theorem sprig (v : π.Valid) (q : Sprig π L e P op ok loss) :
    Branch π L e P where
  zero := by
    intro m p i
    rw [q.cast p, twig, dress_zero, neg_zero,
      (q.tools.linear v.pilot).zero, undress_zero]
    rfl
  live p hl := v.sprig_cell q p hl
  rows := by
    intro A R _ U m i f a hm hi hf _ he hp
    suffices RowsOut (fun x => π.twig L op (m x) (i x) (f x)) U from
      this.congr fun x hx => (q.cast (hp x hx) ..).symm
    have k : LiftsOn (fun x => L.change (tone b (m x) (i x))) U :=
      ((hm.pair hi).post v.view.lifts_tone).post (lifts_change L)
    refine ⟨v.rows_undress L hm hi ((q.tools.linear v.pilot).rows k
      (v.rows_dress L hm hi hf).neg ?_), LiftsOn.const 0⟩
    intro x hx
    by_cases h : f x = 0
    · right; rw [h, dress_zero, neg_zero]
    · left; exact q.good (hp x hx) ((he x hx).live h) (he x hx)

/-! ## The two solvers -/

theorem plume_branch [Soft.Brief] (v : π.Valid) (w : L.Valid s) (e) :
    Branch π L e (fun m => SoftInk b m ∧ L.Brief b m) := by
  have law := Soft.Brief.plume_spec v.stage (sign e)
  refine v.sprig ⟨fun p => p.1, fun p => ⟨v.view.soft_flip.mpr p.1, brief_flip.mpr p.2⟩,
    ?_, ?_, law.toTools, fun p hl hf => v.plume_in hl p.1 hf p.2, ?_⟩
  · intro m i τ _ pays
    linarith only [pays_min pays, cheap_fee s, Soft.fee_pos s]
  · intro m p _ _ _ _
    simp only [cast, balsa, ite_eq_left p.1, ite_eq_left p.2, twig]
  · intro m i f a p hl hf
    obtain ⟨belt, normal, fine, eqn⟩ := law.solves v.pilot (v.plume_in hl p.1 hf p.2)
    exact v.balsa_exit w hl p.1 hf (belt.sleeve (rim_le w))
      (fun _ => belt.support) normal fine eqn

theorem tug_branch [Soft.Sew] (v : π.Valid) (w : L.Valid s) (e) :
    Branch π L e (fun m => SoftInk b m ∧ ¬L.Brief b m) := by
  have law := Soft.Sew.tug_spec v.stage (sign e) w.toEase
  refine v.sprig ⟨fun p => p.1, fun p => ⟨v.view.soft_flip.mpr p.1, mt brief_flip.mp p.2⟩,
    ?_, ?_, law.toTools, fun p hl => v.tug_in w hl p.1, ?_⟩
  · intro m i τ p pays
    rcases pays with g|⟨q,_⟩
    · linarith only [g, overhead_toll s]
    · exact (p.2 q).elim
  · intro m p _ _ _ _
    simp only [cast, balsa, ite_eq_left p.1, ite_eq_right p.2, twig]
  · intro m i f a p hl hf
    obtain ⟨sleeve, normal, fine, eqn⟩ := law.solves v.pilot (v.tug_in w hl p.1 hf)
    exact v.balsa_exit w hl p.1 hf sleeve (fun q => (p.2 q).elim) normal fine
      (fun _ hx => eqn (Or.inl hx))

theorem soft_branch [Soft.Brief] [Soft.Sew] (v : π.Valid) (w : L.Valid s) (e) :
    Branch π L e (SoftInk b) :=
  merge_branch (lifts_brief b L) (v.plume_branch w e) (v.tug_branch w e)
    (fun _ h d => ⟨h,d⟩) (fun _ h d => ⟨h,d⟩)

end Valid

/-! ## Trace readout -/

variable [ProfileTheory] [Soft.Edge]

theorem core_of_high {X : K4} (h : High s.bandN (X 2)) : X ∈ Soft.core s :=
  h.price.mono (by eprice [s.weight_pos])

theorem fall_mid (hf : Soft.EvenFall s f) (X : K4) (h : X 2 = 0) :
    ∀ j, f X 2 j = 0 :=
  hf X (Or.inl (by rw [Soft.lane, h, zero_div, abs_zero]; norm_num))

theorem fall_modulate (δ) (hf : Soft.EvenFall s f) :
    Soft.EvenFall s (s.frame.modulate δ f) := by
  intro X hx j
  rw [Frame.modulate, Matrix.smul_apply, hf X hx, smul_zero]

theorem pins_eq {i j : Beat} (h : i.1 = j.1) : Soft.pins s i = Soft.pins s j := by
  unfold Soft.pins Soft.Pin
  rw [h]

theorem keep_eq {i j : Beat} (h : i.1 = j.1) : Soft.keep s i = Soft.keep s j := by
  unfold Soft.keep Soft.Free Soft.Pin
  rw [h]

namespace Valid

variable (v : π.Valid)
include v

theorem track : Soft.TrackRules π.pen :=
  Soft.Edge.generic v.valid_pen
    (v.pilot.timber.valid.field.pen_gaussian v.pilot.timber.gaussian (Soft.alpha_pos s).ne')

theorem middle : Soft.MidRules s π.G := Soft.Edge.mid v.stage v.pilot

theorem mid_add (j) (hf : Reg f) (hh : Reg h) :
    Soft.mid s π.G j (f + h) = Soft.mid s π.G j f + Soft.mid s π.G j h :=
  v.track.add _ _ hf hh

theorem mid_zero (j) : Soft.mid s π.G j 0 = 0 := by
  have d := v.mid_add j Reg.zero Reg.zero
  rw [add_zero] at d
  exact add_left_cancel (d.symm.trans (add_zero _).symm)

theorem mid_sub (j) (hf : Reg f) (hh : Reg h) :
    Soft.mid s π.G j (f - h) = Soft.mid s π.G j f - Soft.mid s π.G j h := by
  rw [eq_sub_iff_add_eq, ← v.mid_add j (hf.sub hh) hh, sub_add_cancel]

theorem mid_smul (j) (z : KC) (hf : Reg f) :
    Soft.mid s π.G j (z • f) = z • Soft.mid s π.G j f :=
  v.track.smul _ _ _ hf

theorem short_lane {X : K4} (h : High s.bandN (X 2)) :
    |Soft.lane s X| ≤ 6 := by
  have p := (Soft.price_lane v.stage).mpr h.price
  have d := (p.high (show 0 < s.bandN by eprice [s.weight_pos])).abs_lt_mon
  rw [mon_zero] at d
  exact d.le.trans (by norm_num)

theorem hard_mid (hm : ¬ SoftInk b m) (hf : Tine s b m i f) :
    Soft.mid s π.G (tone b m i) f = 0 := by
  refine Eq.trans (v.track.local_eq (p := s.bandN) _ hf.reg Reg.zero ?_) (v.mid_zero _)
  intro X h
  rw [sub_zero] at h
  ext j k : 1
  change f X j k = 0
  by_contra hn
  have hl := hf.live (fun e => hn (by rw [e]; rfl))
  exact (v.view.hard_support hl hm (v.view.bark.matrix.mp hf.toCane j k) hn).2.not_ge
    (v.short_lane h)

theorem pad_mid (hf : Tine s b m i f) :
    Soft.Pad s.bandN (Soft.mid s π.G (tone b m i) f) := by
  by_cases hm : SoftInk b m
  · by_cases hn : f = 0
    · rw [hn, v.mid_zero]; exact .zero
    have hl := hf.live hn
    exact v.middle.pad (v.view.tick_tone hl)
      (by rw [← v.view.soft_label hl hm]; exact hf.flo) hf.reg (v.view.around hf)
  · rw [v.hard_mid hm hf]; exact .zero

theorem mid_rev (hf : Tine s b m i f) :
    Soft.mid s π.G (tone b m.flip (-i)) (revF f) =
      Soft.revR (Soft.mid s π.G (tone b m i) f) := by
  by_cases hm : SoftInk b m
  · by_cases hn : f = 0
    · rw [hn, revF_zero, v.mid_zero, v.mid_zero, Soft.revR_zero]
    rw [v.view.tone_flip]
    unfold Soft.mid
    rw [Soft.lab_neg]
    exact v.track.rev (v.pilot.reversible.pen _) hf.reg
      (by rw [← v.view.soft_label (hf.live hn) hm]; exact hf.flo) _
  · rw [v.hard_mid (mt v.view.soft_flip.mp hm) (hf.rev v.view.bark v.view.mapLaw),
      v.hard_mid hm hf, Soft.revR_zero]

theorem mid_bar (hf : Tine s b m i f) :
    Soft.mid s π.G (tone b m.flip (-i)) (bar f) =
      Soft.conjR (Soft.mid s π.G (tone b m i) f) := by
  rw [v.view.tone_flip]
  unfold Soft.mid
  rw [Soft.lab_neg]
  exact v.track.conjugate _ _ hf.reg

theorem mid_retime {j k : Beat} {δ : K} (hf : Reg f) (sym : SymF f)
    (radial : ∀ X : K4, X 2 = 0 → ∀ a, f X 2 a = 0)
    (hd : δ = s.sound j - s.sound k) :
    Soft.mid s π.G j (s.frame.modulate δ f) = Soft.mid s π.G k f := by
  have d := v.track.retime (Soft.lab s k) (Soft.lab s j)
    (δ * (s.frame.α * s.frame.ct)) 0 hf sym radial
  refine Eq.trans (congrArg (Soft.track _ _ _) ?_) d
  funext X
  refine congrArg (fun z => KC.phase z • f X) ?_
  simp only [Frame.t, Soft.lab, Label.ell, Frame.lab, hd]
  ring

theorem mid_demod (hf : Tine s b m i f)
    (radial : SoftInk b m → ∀ X : K4, X 2 = 0 → ∀ a, f X 2 a = 0) :
    Soft.mid s π.G (tone b m (still i)) (demod s i f) =
      Soft.mid s π.G (tone b m i) f := by
  by_cases hm : SoftInk b m
  · exact v.mid_retime hf.reg hf.sym (radial hm)
      (by rw [tone, tone, s.sound_add, s.sound_add, add_sub_add_right_eq_sub])
  rw [v.hard_mid hm (v.view.tine_demod hf), v.hard_mid hm hf]

theorem rows_mid {A R : Type} [Reps A R] {U : Set A}
    {m : A → Ink b.Wave} {i : A → Beat} {f : A → MF}
    (hm : LiftsOn m U) (hi : LiftsOn i U) (hf : Soft.Rows f U)
    (ht : ∀ x ∈ U, Tine s b (m x) (i x) (f x)) :
    Soft.Rows (fun x => Soft.mid s π.G (tone b (m x) (i x)) (f x)) U :=
  v.track.rows (((hm.pair hi).post v.view.lifts_tone).post (Soft.lab_lifts s))
    (LiftsOn.const 0) hf (fun x hx => v.view.around (ht x hx))

theorem price_mid {p} (hf : Tine s b m i f) (hp : CorePrice s p f) :
    Price (p - Soft.fee s) (Soft.mid s π.G (tone b m i) f) :=
  v.middle.price hf.reg (v.view.around hf) fun X h => hp X (core_of_high h)

theorem lip_mid {p z} (v' : π'.Valid)
    (hc : Soft.ClosePilot π.G π'.G (z + overhead s))
    (hf : Tine s b m i f) (hh : Tine s b m i h)
    (hp : CorePrice s p f) (diff : CorePrice s (p + z) (f - h)) :
    Price (p + z - Soft.fee s)
      (Soft.mid s π.G (tone b m i) f - Soft.mid s π'.G (tone b m i) h) := by
  have d := v.middle.lip (i := tone b m i) hf.reg (v.view.around hf)
    (fun X h => hp X (core_of_high h)) v'.pilot hc
  refine (d.mono ?_).sub_trans ?_
  · linarith only [overhead_toll s, Soft.toll_pos s, Soft.fee_pos s]
  rw [← v'.mid_sub _ hf.reg hh.reg]
  exact v'.price_mid (hf.sub v.view.bark hh) diff

theorem mark_demod (hf : Tine s b m i f)
    (radial : SoftInk b m → ∀ X : K4, X 2 = 0 → ∀ a, f X 2 a = 0) :
    π.mark m (still i) (demod s i f) = π.mark m i f := by
  simp only [mark, v.mid_demod hf radial]
  rfl

theorem markLaw : π.MarkLaw where
  mark_spec hf := ⟨(v.pad_mid hf).keep _ _, Soft.keep_keep ..⟩
  mark_zero m i := by simp only [mark, v.mid_zero, Soft.keep_zero]
  mark_add hf hg := by simp only [mark, v.mid_add _ hf.reg hg.reg, Soft.keep_add]
  mark_smul z _ _ _ hf := by simp only [mark, v.mid_smul _ z hf.reg, Soft.keep_smul]
  mark_rev hf := by
    simp only [mark, v.mid_rev hf]
    rw [v.view.tone_flip, Soft.keep_neg_beat, Soft.keep_revR]
  mark_conj hf := by
    simp only [mark, v.mid_bar hf]
    rw [v.view.tone_flip, Soft.keep_neg_beat, Soft.keep_conjR]
  rows_mark hm hi hf ht :=
    (v.rows_mid hm hi hf ht).keep s ((hm.pair hi).post v.view.lifts_tone)
  price_mark hf hp := Soft.price_keep _ _ ((v.price_mid hf hp).mono (by
    linarith only [cheap_fee s, Soft.fee_pos s]))
  lip_mark v' hc hf hg hp diff := by
    simp only [mark, ← Soft.keep_sub]
    exact Soft.price_keep _ _ ((v.lip_mid v' hc hf hg hp diff).mono (by
      linarith only [cheap_fee s, Soft.fee_pos s]))

end Valid

/-! ## Using the ribbon solvers even at bad labels -/

section
variable {op : Rest → Beat → Soft.Ribbon → MF} {ok : Beat → Soft.Ribbon → Prop} {loss : ℝ}

def orZero (ok : Beat → Soft.Ribbon → Prop) (j : Beat) (u : Soft.Ribbon) :=
  ok j u ∨ u = 0

theorem orZero_linear {G} (q : Soft.Tools s op ok Soft.conjR Soft.revR loss)
    (h : Soft.Calm s G) :
    Soft.LinearOps (op G) (orZero ok) Soft.conjR Soft.revR loss := by
  have t := q.linear h
  constructor
  · exact t.zero
  · rintro _ _ _ (x|rfl) y
    · rcases y with y|rfl
      · exact t.add x y
      · rw [t.zero, add_zero, add_zero]
    rw [t.zero, zero_add, zero_add]
  · rintro _ _ _ (x|rfl)
    · exact t.smul _ x
    rw [smul_zero, t.zero, smul_zero]
  · rintro _ _ (x|rfl)
    · exact t.conjugate x
    rw [Soft.conjR_zero, t.zero, t.zero, bar_zero]
  · rintro _ _ (x|rfl)
    · exact t.rev x
    rw [Soft.revR_zero, t.zero, t.zero, revF_zero]
  · rintro _ _ _ (x|rfl) p
    · exact t.price x p
    rw [t.zero]
    exact .zero
  · intro _ _ _ _ _ _ hi hf g
    exact t.rows hi hf fun d hd => (g d hd).elim id Or.inr

theorem orZero_lip {G G' j x y z p}
    (q : Soft.Tools s op ok Soft.conjR Soft.revR loss)
    (sub : ∀ {x y}, ok j x → ok j y → ok j (x-y)) (ln : 0 ≤ loss)
    (g : Soft.Calm s G) (g' : Soft.Calm s G')
    (hc : Soft.ClosePilot G G' (z + overhead s))
    (hx : orZero ok j x) (hy : orZero ok j y)
    (hp : Price p x) (diff : Price (p+z) (x-y)) :
    Price (p+z-loss) (op G j x - op G' j y) := by
  have t := q.linear g'
  rcases hx with hx|rfl
  · refine ((q.lip g g' hx hc hp).mono ?_).sub_trans ?_
    · linarith only [overhead_toll s, Soft.toll_pos s, ln]
    rcases hy with hy|rfl
    · have d := t.add (sub hx hy) hy
      rw [sub_add_cancel] at d
      rw [d, add_sub_cancel_right]
      exact t.price (sub hx hy) diff
    · rw [t.zero, sub_zero]
      rw [sub_zero] at diff
      exact t.price hx diff
  · rw [(q.linear g).zero, zero_sub]
    have d : Price (p+z) y := by simpa only [zero_sub, neg_neg] using diff.neg
    exact ((orZero_linear q g').price hy d).neg

end

/-! ## Binding

Read pins at the literal beat, correct by a warp at the effective beat.
The masks are invariant; the trace retiming result applies to the correction
because the warp is Gaussian at MID. Thus we can pin even if only the
warp, not the original field, satisfies the radial condition.
-/

def peg (π : Prism s b) (m : Ink b.Wave) (i : Beat) (f : MF) : Soft.Ribbon :=
  Soft.pins s (tone b m i) (Soft.mid s π.G (tone b m i) f)

namespace Valid
variable [Soft.Pins]
variable (v : π.Valid)
include v

theorem warp_spec : Soft.WarpSpec s (Soft.warp s) := Soft.Pins.warp_spec v.stage

theorem warp_ops : Soft.LinearOps (Soft.warp s π.G)
    (orZero (Soft.WarpIn s)) Soft.conjR Soft.revR (Soft.fee s) :=
  orZero_linear v.warp_spec.toTools v.pilot

theorem peg_zero (m i) : π.peg m i 0 = 0 := by
  rw [peg, v.mid_zero, Soft.pins_zero]

theorem peg_hard (hm : ¬SoftInk b m) (hf : Tine s b m i f) : π.peg m i f = 0 := by
  rw [peg, v.hard_mid hm hf, Soft.pins_zero]

theorem bind_eq (L) (hf : Tine s b m i f) :
    π.bind L m i f =
      f - π.undress L m i (Soft.warp s π.G (L.change (tone b m i)) (π.peg m i f)) := by
  rw [bind]
  split
  · rfl
  · rename_i hm
    rw [v.peg_hard hm hf, v.warp_ops.zero, undress_zero, sub_zero]

theorem warp_in (L : Lens) (hl : Live s b m i) (hf : Tine s b m i f) :
    Soft.WarpIn s (L.change (tone b m i)) (π.peg m i f) :=
  ⟨tick_change L (v.view.tick_tone hl), (v.pad_mid hf).pins _ _,
   by rw [pins_eq (change_fst ..), peg, Soft.pins_pins]⟩

open Classical in
theorem warp_ok (L : Lens) (hf : Tine s b m i f) :
    orZero (Soft.WarpIn s) (L.change (tone b m i)) (π.peg m i f) :=
  if h : f = 0 then Or.inr (by rw [h, v.peg_zero])
  else Or.inl (v.warp_in L (hf.live h) hf)

theorem bind_demod (hd : L.dry) (hf : Tine s b m i f)
    (radial : SoftInk b m → ∀ X : K4, X 2 = 0 → ∀ a, f X 2 a = 0) :
    π.bind L m (still i) (demod s i f) = demod s i (π.bind L m i f) := by
  rw [v.bind_eq _ (v.view.tine_demod hf), v.bind_eq _ hf,
    change_hold hd, v.undress_demod hd, peg, v.mid_demod hf radial,
    demod, Frame.modulate_sub]
  rfl

private theorem bound_warp (hl : Live s b m i) (hm : SoftInk b m)
    (hf : Tine s b m i f)
    (belt : Soft.Belt s (L.change (tone b m i)) h)
    (st : Soft.Straight s h) (fine : Soft.Filmy s h)
    (supp : ∀ X, 5 ≤ |Soft.lane s X| → h X = 0)
    (solve : π.pen.L h = 0)
    (pins : Soft.pins s (L.change (tone b m i))
      (Soft.mid s π.G (L.change (tone b m i)) h) = π.peg m i f) :
    π.Bound L m i f (f - π.undress L m i h) := by
  have width : 0.1 * s.w ≤ 10 * s.w := by linarith [Soft.w_pos s]
  have t := v.tine_sleeve hl hm width (belt.sleeve le_rfl) (v.view.petal_filmy fine) st.sym
  have reg : Reg h := by
    have d := (v.cane_dress L hl t.toCane).reg
    rwa [dress_undress] at d
  refine ⟨hf.sub v.view.bark t, ?_, ?_, ?_, fun _ => ?_⟩
  · rw [Ld, Ld, dress_sub, dress_undress,
      v.valid_pen.field.L_sub (v.cane_dress L hl hf.toCane).reg reg, solve, sub_zero]
  · intro X hx
    exact lt_of_not_ge fun g => hx (by
      have z : π.undress L m i h X = 0 := (van_modulate ..).mpr (supp X g)
      rw [Pi.sub_apply, z, sub_zero])
  · rw [sub_right_comm, sub_self, zero_sub]
    exact (fall_modulate _ st.fall).neg
  · have d : Soft.mid s π.G (tone b m i) (π.undress L m i h) =
        Soft.mid s π.G (L.change (tone b m i)) h :=
      v.mid_retime reg st.sym (fall_mid st.fall) (by rw [π.damp_soft L hm, neg_sub])
    rw [pins_eq (change_fst ..)] at pins
    rw [v.mid_sub _ hf.reg t.reg, Soft.pins_sub, d, pins, peg, sub_self]

theorem bound (L) (hf : Tine s b m i f) : π.Bound L m i f (π.bind L m i f) := by
  rw [v.bind_eq _ hf]
  by_cases hz : π.peg m i f = 0
  · rw [hz, v.warp_ops.zero, undress_zero, sub_zero]
    exact ⟨hf, rfl, fun _ hn => (hn rfl).elim, by rw [sub_self]; exact .zero, fun _ => hz⟩
  have hl := hf.live (fun g => hz (by rw [g, v.peg_zero]))
  have hm := not_not.mp (fun g => hz (v.peg_hard g hf))
  obtain ⟨b,st,t,r,q,p⟩ := v.warp_spec.solves v.pilot (v.warp_in L hl hf)
  exact v.bound_warp hl hm hf b st t r q p

theorem price_peg {p} (hf : Tine s b m i f) (hp : Price p f) :
    Price (p - Soft.fee s) (π.peg m i f) :=
  Soft.price_pins _ _ (v.price_mid hf fun X _ => hp.apply X)

theorem lip_bind (L) {p z} (v' : π'.Valid)
    (hc : Soft.ClosePilot π.G π'.G (z + overhead s))
    (hf : Tine s b m i f) (hh : Tine s b m i h)
    (hp : Price p f) (diff : Price (p + z) (f - h)) :
    Price (p + z - discount s / 10000) (π.bind L m i f - π'.bind L m i h) := by
  have d := diff.mono (show p + z - discount s / 10000 ≤ p + z by
    linarith only [cheap_fee s, Soft.fee_pos s])
  by_cases hm : SoftInk b m
  · rw [v.bind_eq L hf, v'.bind_eq L hh, sub_sub_sub_comm,
      π'.undress_eq π hm, ← undress_sub]
    refine d.sub (π.price_undress _ _ _ ?_)
    have dp : Price (p - Soft.fee s + z) (π.peg m i f - π'.peg m i h) := by
      rw [sub_add_eq_add_sub, peg, peg, ← Soft.pins_sub]
      exact Soft.price_pins _ _ (v.lip_mid v' hc hf hh
        (fun X _ => hp.apply X) (fun X _ => diff.apply X))
    exact (orZero_lip v.warp_spec.toTools Soft.WarpIn.sub (Soft.fee_pos s).le
      v.pilot v'.pilot hc (v.warp_ok L hf) (v'.warp_ok L hh) (v.price_peg hf hp) dp).mono
      (by linarith only [cheap_fee s])
  rw [bind, ite_eq_right hm, bind, ite_eq_right hm]
  exact d

theorem bindLaw : π.BindLaw where
  bound L := fun hf => v.bound L hf
  bind_zero L m i := by
    rw [v.bind_eq _ (.zero v.view.bark), v.peg_zero, v.warp_ops.zero, undress_zero, sub_zero]
  bind_add := by
    intro L m i f h hf hh
    have d : π.peg m i (f+h) = π.peg m i f + π.peg m i h := by
      rw [peg, v.mid_add _ hf.reg hh.reg, Soft.pins_add]; rfl
    rw [v.bind_eq _ (hf.add v.view.bark hh), v.bind_eq _ hf, v.bind_eq _ hh, d,
      v.warp_ops.add (v.warp_ok L hf) (v.warp_ok L hh), undress_add, sub_add_sub_comm]
  bind_smul := by
    intro L z m i f hf
    have d : π.peg m i (z • f) = z • π.peg m i f := by
      rw [peg, v.mid_smul _ _ hf.reg, Soft.pins_smul]; rfl
    rw [v.bind_eq _ (hf.smul v.view.bark z), v.bind_eq _ hf, d,
      v.warp_ops.smul _ (v.warp_ok L hf), undress_smul, smul_sub]
  bind_rev := by
    intro L m i f hf
    have d : π.peg m.flip (-i) (revF f) = Soft.revR (π.peg m i f) := by
      rw [peg, v.mid_rev hf, v.view.tone_flip, Soft.pins_neg_beat, Soft.pins_revR]; rfl
    rw [v.bind_eq _ (hf.rev v.view.bark v.view.mapLaw), v.bind_eq _ hf, d,
      v.view.tone_flip, change_neg, v.warp_ops.rev (v.warp_ok L hf), v.undress_rev, revF_sub]
  bind_conj := by
    intro L m i f hf
    have d : π.peg m.flip (-i) (bar f) = Soft.conjR (π.peg m i f) := by
      rw [peg, v.mid_bar hf, v.view.tone_flip, Soft.pins_neg_beat, Soft.pins_conjR]; rfl
    rw [v.bind_eq _ (hf.conj v.view.bark v.view.mapLaw), v.bind_eq _ hf, d,
      v.view.tone_flip, change_neg, v.warp_ops.conjugate (v.warp_ok L hf), v.undress_bar, bar_sub]
  rows_bind := by
    intro L A R _ U m i f hm hi hf ht
    have k : LiftsOn (fun x => tone b (m x) (i x)) U :=
      (hm.pair hi).post v.view.lifts_tone
    have g : Soft.Rows (fun x => π.peg (m x) (i x) (f x)) U :=
      (v.rows_mid hm hi hf ht).pins s k
    exact (hf.rsub (v.rows_undress L hm hi
      (v.warp_ops.rows (k.post (lifts_change L)) g
        (fun x hx => Or.inl (v.warp_ok L (ht x hx)))))).rcongr
      (fun x hx => (v.bind_eq L (ht x hx)).symm)
  price_bind := by
    intro L m i f p hf hp
    rw [v.bind_eq L hf]
    have q := v.warp_ops.price (v.warp_ok L hf) (v.price_peg hf hp)
    exact (hp.mono (by linarith only [cheap_fee s, Soft.fee_pos s])).sub
      (π.price_undress _ _ _ (q.mono (by linarith only [cheap_fee s])))
  lip_bind := by
    intro L _ _ _ _ _ _ _
    exact v.lip_bind L

end Valid

/-! ## Script -/

variable {u : Soft.Ribbon}

theorem thread_still (hu : Thread s i u) : Thread s (still i) u :=
  ⟨⟨hu.pad, hu.free, hu.high⟩, fun hn => tick_still (hu.tick hn)⟩

theorem needle_demod (π : Prism s b) (e i u) :
    π.needle e (still i) u = demod s i (π.needle e i u) := by
  rw [needle, needle, demod, Frame.modulate_modulate, sub_add_sub_cancel]
  rfl

theorem needle_ok (hu : Thread s i u) : orZero (Soft.NeedleIn s) (still i) u := by
  by_cases hn : u = 0
  · exact Or.inr hn
  have hs := thread_still hu
  exact Or.inl ⟨hs.toHighNote, hs.tick hn, rfl⟩

namespace Valid
variable [Soft.Sew]
variable (v : π.Valid)
include v

theorem needle_spec : Soft.NeedleSpec s (Soft.needle s) := Soft.Sew.needle_spec v.stage

theorem needle_ops (e : ℤˣ) : Soft.LinearOps (Soft.needle s (e : ℤ) π.G)
    (orZero (Soft.NeedleIn s)) Soft.conjR Soft.revR (Soft.toll s) :=
  orZero_linear (v.needle_spec.tools (sign e)) v.pilot

theorem needle_zero (e i) : π.needle e i 0 = 0 := by
  rw [needle, (v.needle_ops e).zero, Frame.modulate_zero]

theorem script_modulate (hd : L.dry) (i) :
    s.frame.modulate (s.sound i - s.sound (still i)) =
      π.undress L 0 i := by
  rw [undress, π.damp_soft L v.view.soft_zero,
    v.view.tone_zero, change_dry hd, neg_sub]

private structure Side (π : Prism s b) (e : ℤˣ) (i : Beat) (before after : MF) :
    Prop where
  tine : Tine s b 0 i after
  mid : Soft.mid s π.G i after = Soft.mid s π.G (still i) before
  support : Function.support after ⊆ Soft.gap s (5*s.w)
  fall : Soft.EvenFall s after
  pins : Soft.pins s i (Soft.mid s π.G i after) = 0
  verge (L : Lens) : L.dry → Set.EqOn (π.Ld L 0 i after) 0 (Soft.verge s (e : ℤ))

private theorem side (hi : Soft.Tick s i)
    (t : Soft.Sleeve s (5*s.w) (still i) h)
    (st : Soft.Straight s h) (fine : Soft.Filmy s h)
    (solve : ∀ X ∈ Soft.verge s (e : ℤ), π.pen.L h X = 0)
    (pins : Soft.pins s (still i) (Soft.mid s π.G (still i) h) = 0) :
    Side π e i h (s.frame.modulate (s.sound i - s.sound (still i)) h) := by
  have width : 0.1*s.w ≤ 5*s.w := by linarith [Soft.w_pos s]
  have hl : Live s b 0 i := ⟨by simp, .zero, hi⟩
  have reg := (v.view.of_sleeve (live_still hl) v.view.soft_zero width
    (by rw [v.view.tone_zero]; exact t) fine st.sym).reg
  have d := v.mid_retime (j := i) (k := still i) reg st.sym (fall_mid st.fall) rfl
  refine ⟨?_, d, by rw [supp_modulate]; exact t.support, fall_modulate _ st.fall,
    by rw [d]; exact pins, ?_⟩
  · let M : Lens := ⟨True,0,0⟩
    have hd : M.dry := trivial
    rw [v.script_modulate hd]
    exact v.tine_sleeve hl v.view.soft_zero width
      (by rw [v.view.tone_zero, change_dry hd]; exact t)
      (v.view.petal_filmy fine) st.sym
  · intro _ hd
    rw [v.script_modulate hd, Ld, dress_undress]
    exact fun X hx => (van_modulate ..).mpr (solve X hx)

theorem stitch (hu : Thread s i u) :
    Stitch π i u (fun e => π.needle e i u) := by
  by_cases hn : u = 0
  · subst u
    simp only [v.needle_zero]
    exact ⟨fun _ => .zero v.view.bark, fun _ => by simp, fun _ => .zero,
      fun _ => by rw [v.mid_zero, Soft.pins_zero],
      fun _ _ _ => by rw [v.Ld_zero]; exact fun _ _ => rfl,
      by rw [sub_self, v.markLaw.mark_zero]⟩
  have ok := (needle_ok hu).resolve_right hn
  have both (e) : Side π e i (Soft.needle s (e : ℤ) π.G (still i) u) (π.needle e i u) := by
    obtain ⟨t,st,f,g,p⟩ := v.needle_spec.solves v.pilot ok _ (sign e)
    exact v.side (hu.tick hn) t st f g p
  refine ⟨fun e => (both e).tine, fun e => (both e).support, fun e => (both e).fall,
    fun e => (both e).pins, fun _ hd e => (both e).verge _ hd, ?_⟩
  simp only [mark, v.view.tone_zero]
  simp only [v.mid_sub i (both 1).tine.reg (both (-1)).tine.reg, Soft.keep_sub,
    (both 1).mid, (both (-1)).mid]
  simp only [Units.val_one, Int.cast_one, Units.val_neg, Int.cast_neg]
  have ee : Soft.keep s i = Soft.keep s (still i) := rfl
  simp only [ee]
  exact v.needle_spec.jump v.pilot ok

theorem needleLaw : π.NeedleLaw where
  stitch := v.stitch
  needle_zero := v.needle_zero
  needle_add := by
    intro e i f g hf hg
    simp only [needle, (v.needle_ops e).add (needle_ok hf) (needle_ok hg),
      Frame.modulate_add]
  needle_smul := by
    intro e z i f hf
    simp only [needle, (v.needle_ops e).smul z (needle_ok hf), Frame.modulate_smul]
  needle_rev := by
    intro e i f hf
    rw [needle, needle, still_neg, (v.needle_ops e).rev (needle_ok hf),
      s.sound_neg, s.sound_neg, Frame.revF_modulate, neg_sub, neg_sub_neg]
  needle_conj := by
    intro e i f hf
    rw [needle, needle, still_neg, (v.needle_ops e).conjugate (needle_ok hf),
      s.sound_neg, s.sound_neg, Frame.bar_modulate, neg_sub, neg_sub_neg]
  rows_needle := by
    intro e A R _ U i f hi hf hu
    have l := hi.post lifts_still
    exact rows_modulate s ((s.lifts_sound hi).sub (s.lifts_sound l))
      ((v.needle_ops e).rows l hf (fun x hx => Or.inl (needle_ok (hu x hx))))
  price_needle := by
    intro e i f _ hf hp
    exact s.frame.price_modulate _ (((v.needle_ops e).price (needle_ok hf) hp).mono
      (sub_le_sub_left (overhead_toll s) _))
  lip_needle := by
    intro e π' i f g p z v' hc hf hg hp diff
    rw [needle, needle, ← Frame.modulate_sub]
    exact s.frame.price_modulate _ ((orZero_lip
      (v.needle_spec.tools (sign e)) Soft.NeedleIn.sub (Soft.toll_pos s).le v.pilot v'.pilot hc
      (needle_ok hf) (needle_ok hg) hp diff).mono
        (sub_le_sub_left (overhead_toll s) _))

end Valid

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod.Prism
