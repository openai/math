module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Window.Supply
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Axial.Closed
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Window.Scene.RadSpec
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.SobFourierRegT
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRadL2
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCoeff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Strip.RadBand
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.RadSolver
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Axial.Halo
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VPrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas

/-!
# Wave invariants

Separable support constraints on positions, spacetime frequencies and
slice frequencies in buffers. We first develop their algebra, including
the action of axial operators. Then we specialize to our family of
invariants (parameterized by a 'lens'). We show how they fare through
one radiative evolution. We prove the near-cone exclusion lemma for
the packet split. Finally we extract the wavefront conclusions of the
solver theorem under preservation of this family.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Window

set_option autoImplicit false

open StableAttractors StableAttractors.Torus
open scoped StableAttractors.Accelerate StableAttractors.FastAdditive

open scoped StableAttractors.Dominance StableAttractors.Price StableAttractors.VPrice
open Axial

/-! ## Buffer margins -/

namespace Scene
open scoped StableAttractors.EvRW

variable {W : ℋ Window} {s : Scene W}

/-- We track slice frequencies throughout the buffers; with an optional extra margin
of two shutter powers (expressed externally, so still closed under tiny motions). -/
def Shore (s : Scene W) (margin : Prop) (u : ℋ ℝ) : Prop :=
  ∃ d : ℋ ℝ, s.K.Bd (-2*s.δ) d ∧ (¬ margin → Ev (d = 0)) ∧ Ev (u - d ∈ W.buffers)

section
variable {margin : Prop} {u v : ℋ ℝ}

lemma Shore.of_buffer (hu : Ev (u ∈ W.buffers)) : s.Shore margin u :=
  ⟨0, .zero, fun _ => Ev.all rfl, by simpa only [sub_zero]⟩

lemma Shore.exact (hu : s.Shore False u) : Ev (u ∈ W.buffers) := by
  obtain ⟨d, -, hz, hu⟩ := hu
  evt [hu, hz id] with h z
  rwa [z, sub_zero] at h

lemma Shore.belt (hu : s.Shore margin u) : Ev (u ∈ W.belt) := by
  obtain ⟨d, hd, -, hu⟩ := hu
  have near : Ev (|d| < W.deck.w / 2) := by dominance only [hd, s.shutter, s.pos_w, s.pos]
  evt [near, hu]
  simp only [buffers, Window.belt, Set.mem_ofPred_eq] at hu ⊢
  price

lemma Shore.near (hu : s.Shore True u) (hv : s.K.Bd (-2*s.δ) (v-u)) : s.Shore True v := by
  obtain ⟨d, hd, -, hu⟩ := hu
  refine ⟨_, hv.add hd, fun h => (h trivial).elim, ?_⟩
  simpa only [← sub_sub, sub_sub_cancel]

/-- Each slice lies in a non-negligible interval (for differentiating up to endpoints). -/
lemma Shore.plank (hu : s.Shore margin u) :
    ∃ a b : ℋ ℝ, Ev (u ∈ Set.Icc a b) ∧ ¬ s.K.Negl (b-a) ∧
      ∀ v : ℋ ℝ, Ev (v ∈ Set.Icc a b) → s.Shore margin v := by
  obtain ⟨d, hd, hz, hu⟩ := hu
  let a : ℋ ℝ := d + if u-d < 0 then -5 * W.deck.w else 2 * W.deck.w
  refine ⟨a, a + 3 * W.deck.w, ?_, ?_, ?_⟩
  · evt [hu]
    simp only [buffers, Set.mem_ofPred_eq] at hu
    dsimp only [a]
    split <;> price
  · simp only [add_sub_cancel_left]
    dominance only [s.shutter]
  · intro v hv
    refine ⟨d, hd, hz, ?_⟩
    evt [hv]
    simp only [buffers, Set.mem_ofPred_eq]
    dsimp only [a] at hv
    split at hv <;> price

end

/-! ## Laws and closure algebra -/

/-- A set of restrictions on positions, spacetime frequencies, and (also)
spatial frequencies in buffers. With optional margin on the last. -/
structure Stamp (s : Scene W) where
  pos : (ℋ (X 3)) → Prop
  stable : PosStable s.K s.δ pos
  cone : (ℋ (X 4)) → Prop
  slim : (ℋ (X 3)) → Prop
  margin : Prop

/-- A signal in band obeying the restrictions. -/
structure Law (J : s.Stamp) (f : ℋ Signal) : Prop where
  band : s.strip.Band f
  loc : s.Loc4 J.pos f
  cone (k : ℋ (Z 4)) : s.K.Spec f k → J.cone (lat k)
  slim (u : ℋ ℝ) : s.Shore J.margin u → s.Mic J.slim (atU u f)

variable {J : s.Stamp} {f g : ℋ Signal}

lemma Law.reg (hf : Law J f) : s.K.RegT f := hf.band.reg

lemma Law.buff (hf : Law J f) : s.Buff J.slim f :=
  fun _ hu => hf.slim _ (.of_buffer hu)

lemma Law.zero : Law J 0 where
  band := .zero
  loc _ h := (h .zero).elim
  cone _ h := (Scale.not_spec_zero h).elim
  slim _ _ _ h := (Scale.not_spec_zero h).elim

lemma Law.add (hf : Law J f) (hg : Law J g) : Law J (f+g) where
  band := hf.band.add hg.band
  loc x h := by
    by_cases hx : s.K.Negl (f x)
    · exact hg.loc x fun hy => h (hx.add hy)
    · exact hf.loc x hx
  cone k h := (h.of_add hf.reg hg.reg).elim (hf.cone k) (hg.cone k)
  slim u hu k h :=
    (h.of_add (hf.reg.atU _) (hg.reg.atU _)).elim (hf.slim u hu k) (hg.slim u hu k)

lemma Law.neg (hf : Law J f) : Law J (-f) where
  band := hf.band.neg
  loc x h := hf.loc x fun hx => h hx.neg
  cone _ h := hf.cone _ h.of_neg
  slim _ hu _ h := hf.slim _ hu _ h.of_neg

lemma Law.sub (hf : Law J f) (hg : Law J g) : Law J (f-g) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

lemma Law.smul (hf : Law J f) {z : ℋ ℂ} (hz : s.K.Modt z) : Law J (z • f) where
  band := hf.band.smul hz
  loc x h := hf.loc x fun hx => h (hz.mul_negl hx)
  cone _ h := hf.cone _ (h.of_csmul hz)
  slim _ hu _ h := hf.slim _ hu _ (h.of_csmul hz)

private lemma nearby {K : Scale} {x y : ℋ ℂ} {a : ℝ}
    (hx : ¬ K.Bd a x) (hd : K.Bd a (x-y)) : ¬ K.Negl y := fun h =>
  hx ((hd.add (h _)).congr (Ev.all (sub_add_cancel ..)))

lemma probe {K : Scale} {d : ℕ} {F : ℋ (X d → ℂ)} {k : ℋ (Z d)}
    (hk : K.Spec F k) (rf : K.RegT F) :
    ∃ a, ∀ G : ℋ (X d → ℂ), K.RegT G → K.SupT a (F-G) → K.Spec G k := by
  obtain ⟨a, ha⟩ := not_forall.mp hk
  refine ⟨a, fun G rg hd => nearby ha ((hd.fc k).congr ?_)⟩
  evt [rf.int_fc, rg.int_fc] with r t
  exact congrFun (fc_sub r t) k

/-- Closedness in valuation (relative to regular signals). -/
lemma Law.limit (rf : s.K.RegT f)
    (lim : ∀ a, ∃ g : ℋ Signal, Law J g ∧ s.K.SupT a (f-g)) :
    Law J f := by
  have spec (k : ℋ (Z 4)) (hk : s.K.Spec f k) :
      s.strip.Rect W.τ (lat k) ∧ J.cone (lat k) := by
    obtain ⟨a, ha⟩ := probe hk rf
    obtain ⟨g, hg, hd⟩ := lim a
    exact ⟨hg.band.rect k (ha g hg.reg hd), hg.cone k (ha g hg.reg hd)⟩
  refine ⟨⟨rf, fun k hk => (spec k hk).1⟩, ?_, fun k hk => (spec k hk).2, ?_⟩
  · intro x hx
    obtain ⟨a, ha⟩ := not_forall.mp hx
    obtain ⟨g, hg, hd⟩ := lim a
    exact hg.loc x (nearby ha (hd x))
  · intro u hu k hk
    obtain ⟨a, ha⟩ := probe hk (rf.atU u)
    obtain ⟨g, hg, hd⟩ := lim a
    exact hg.slim u hu k (ha _ (hg.reg.atU _) (fun y => hd (X.cons u y)))

lemma Law.congr (hf : Law J f) (he : Ev (f = g)) : Law J g :=
  .limit (hf.reg.congr he) fun a => ⟨f, hf, fun x =>
    Scale.Bd.zero.congr (by evt [he]; rw [he, sub_self]; rfl)⟩

lemma Stamp.complete (J : s.Stamp) : CompleteIn (Law J) s.strip where
  band h := h.band
  smul hz hf := hf.smul hz
  limit h := Law.limit h.reg

lemma Law.finsetSum {ι : Type*} (t : Finset ι) {F : ℋ (ι → Signal)}
    (h : ∀ i, Law J (F i)) : Law J (∑ i ∈ t, F i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | @insert i t hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

section
variable {ι : ℋ Type*} [∀ [Cur], Fintype ι] [∀ [Cur], Nonempty ι]

lemma Law.many {F : ℋ (ι → Signal)}
    (hc : s.K.Modt (Nat.cast (R := ℝ) (Fintype.card ι)))
    (h : ∀ i : ℋ ι, Law J (F i)) :
    Law J (∑ i, F i) := by
  have reg (i : ℋ ι) (_ : Ev (i ∈ Finset.univ)) := (h i).reg
  have total : s.K.RegT (∑ i, F i) := by
    simpa only [← Finset.sum_apply] using Scale.RegT.finsetSum' hc reg
  have spec (k : ℋ (Z 4)) (hk : s.K.Spec (∑ i, F i) k) :
      s.strip.Rect W.τ (lat k) ∧ J.cone (lat k) := by
    obtain ⟨i, -, hi⟩ := hk.of_sum' hc reg
    exact ⟨(h i).band.rect k hi, (h i).cone k hi⟩
  refine ⟨⟨total, fun k hk => (spec k hk).1⟩, ?_, fun k hk => (spec k hk).2, ?_⟩
  · intro x hx
    obtain ⟨i, hi⟩ := Ev.exists_dep.mp
      (Ev.all (Finset.univ.exists_max_image (fun i => ‖F i x‖) Finset.univ_nonempty))
    refine (h i).loc x (fun hz => hx ?_)
    have bound : Ev (‖(∑ j, F j) x‖ ≤ Fintype.card ι * ‖F i x‖) := by
      evt [hi]; rw [Finset.sum_apply]
      exact (norm_sum_le_of_le _ hi.2).trans (by simp)
    dominance only [bound, hz, hc]
  · intro u hu k hk
    have hs : s.K.Spec (∑ i, atU u (F i)) k :=
      hk.congr (by evt []; funext; simp [atU]) (Ev.all rfl)
    obtain ⟨i, -, hi⟩ := hs.of_sum' hc (fun i _ => (h i).reg.atU u)
    exact (h i).slim u hu k hi

end

lemma halo_drop (hf : s.strip.Band f) (x : ℋ (X 4))
    (h : ∀ y : ℋ (X 4), s.K.Bd (-(0.55*s.δ)) (x-y) → s.K.Negl (f y))
    (i : Fin 4) : s.K.Negl (pd i f x) := by
  have loc (a) : Local s.strip s.c x a f := fun y hy =>
    h y (hy.symm.1.mono (by wp s)) a
  intro b
  have d := ((loc (b-(s.strip.m+6*s.c))).sym (by wp s) hf (.refl ..)).pd i
    (l := ⊤) le_top
  apply Scale.Bd.of_dom
  refine d.val.trans ?_
  change s.K.g.Dom (s.K.val ^ _ * s.K.val ^ _) _
  dominance

/-- Preservation by all derivatives (note the role of the plank for slice
frequencies, when differentiating in the slicing variable U). -/
lemma Law.pd (hf : Law J f) (i : Fin 4) : Law J (pd i f) where
  band := hf.band.pd i
  loc x hx := by
    by_contra hp
    apply hx
    refine halo_drop hf.band x (fun y hy => not_not.mp fun he => hp ?_) i
    refine J.stable _ _ (hf.loc y he) 0 ?_
    simp only [step_zero, sub_zero]
    exact hy.tail
  cone k hk := hf.cone k (hk.of_pd hf.reg)
  slim u hu k hk := by
    obtain ⟨a, b, hau, hl, hs⟩ := hu.plank
    obtain ⟨v, hv, he⟩ := hk.of_atU_pd hf.reg hau hl
    exact hf.slim v (hs _ hv) k he

lemma dop_eq {K : Scale} (rf : K.RegT f) (i : Fin 4) : Ev (Dop i f = pd i f) := by
  evt [diff rf] with h
  funext x
  exact Dop_eq i (h x)

lemma Law.dop (hf : Law J f) (i : Fin 4) : Law J (Dop i f) :=
  (hf.pd i).congr (by evt [dop_eq hf.reg i] with h; exact h.symm)

/-- Criterion for multiplication by a field, independent of buffer margin. -/
structure Pass (J : s.Stamp) (f : ℋ Signal) : Prop where
  mult : s.strip.Mult f
  jump (k : ℋ (Z 4)) (hk : s.K.Spec f k)
    (x : ℋ (X 4)) (hx : J.cone x) : J.cone (lat k + x)
  slice (u : ℋ ℝ) (hu : Ev (u ∈ W.belt))
    (k : ℋ (Z 3)) (hk : s.K.Spec (atU u f) k)
    (x : ℋ (X 3)) (hx : J.slim x) : J.slim (lat k + x)

lemma Pass.mul (hf : Pass J f) (hg : Law J g) : Law J (f*g) where
  band := hf.mult.mul hg.band
  loc x hx := by
    obtain ⟨b, hb⟩ := hf.mult.reg.exists_sup
    exact hg.loc x fun he => hx ((hb x).modt.mul_negl he)
  cone k hk := by
    obtain ⟨i, hi, he⟩ := hk.of_mul hf.mult.reg hg.reg
    simpa only [lat_join] using hf.jump i hi _ (hg.cone _ he)
  slim u hu k hk := by
    obtain ⟨i, hi, he⟩ := hk.of_mul (hf.mult.reg.atU u) (hg.reg.atU u)
    simpa only [lat_join] using hf.slice u hu.belt i hi _ (hg.slim u hu _ he)

/-- Stability under coefficient multiplication. Gives closure under axial operations. -/
structure Firm (J : s.Stamp) : Prop where
  lift (x y : ℋ (X 4)) : J.cone x → s.Color y → J.cone (y+x)
  wide : s.Wide J.slim

variable {S : ℋ (Supply W)}

lemma Firm.pass (hj : Firm J) (hf : s.Soft f) : Pass J f where
  mult := hf.mult
  jump k hk x hx := hj.lift x _ hx (hf.color k hk)
  slice u hu k hk x hx := hj.wide x _ hx (by
    simp only [add_sub_cancel_right]
    exact (hf.slice u hu k hk).mono (by wp s))

lemma Firm.times (hj : Firm J) {a : ℋ (X 4 → ℝ)}
    (ha : s.Soft (cx a)) : Times (Law J) a := fun _ h => (hj.pass ha).mul h

lemma Synced.ok (v : s.Synced S) : Medium.Ok s.strip s.c S.M where
  pos := s.cpos
  width := by wp s
  coef z := (v.coef z).factor
  small hz := (v.d hz).sup
  tagged := v.tagged
  reg i j := (v.reg i j).factor
  l i := (v.l i).factor
  e i j := ((v.e i j).toField.mono s.cpos.le).factor
  gal := ⟨_, s.fits, v.drift⟩

lemma Firm.closed (hj : Firm J) (v : s.Synced S) : Closed S.M (Law J) :=
  v.ok.closed_of {
    zero := .zero
    add := Law.add
    neg := Law.neg
    dop i _ h := h.dop i
    coef z := hj.times (v.coef z).toSoft
    invJ i j := hj.times (v.reg i j).toSoft
    beta i := hj.times (v.β i).full.toSoft
    l i := hj.times (v.l i).toSoft
    e i j := hj.times (v.e i j).toSoft
  } J.complete

lemma Firm.linked (hj : Firm J) {ι : Type} {A : ℋ (Wave.LinearEq ι)}
    (l : s.Linked A) : Axial.Linked (Law J) A :=
  fun z => hj.times (l z).toSoft

/-! ## Encoding and decoding -/

lemma pos_free (s : Scene W) : PosStable s.K s.δ (fun _ => True) :=
  fun _ _ _ _ _ => trivial

lemma wide_free (s : Scene W) : s.Wide (fun _ => True) :=
  fun _ _ _ _ => trivial

section
variable {pos slim : (ℋ (X 3)) → Prop}
    (hp : PosStable s.K s.δ pos) (hw : s.Wide slim)

/-- For encoding/decoding on buffers we omit spacetime frequency constraints
(beyond band membership), and don't take margins. -/
def panel (hp : PosStable s.K s.δ pos) (slim : (ℋ (X 3)) → Prop) : s.Stamp where
  pos := pos
  stable := hp
  cone _ := True
  slim := slim
  margin := False

include hp hw

lemma panel_firm : Firm (panel hp slim) where
  lift _ _ _ _ := trivial
  wide := hw

variable {k : Shape}

lemma Synced.panel_enc (v : s.Synced S)
    {f : ℋ (Physical2 k Signal)} (hf : ∀ i, s.strip.Band (f i))
    (hx : ∀ i, s.Loc4 pos (f i)) (hp' : ∀ i, s.Buff slim (f i)) (b i) :
    Law (panel hp slim) ((design k).enc2 S.M.ops f b i) :=
  ((panel_firm hp hw).closed v).enc2 _
    (fun i => ⟨hf i, hx i, fun _ _ => trivial, fun _ hu => hp' i _ hu.exact⟩) b i

lemma Synced.panel_dec (v : s.Synced S)
    {A : ℋ (Wave.LinearEq k.Idx)} (l : s.Linked A)
    {u : ℋ (Signals k)} (hu : ∀ b i, s.strip.Band (u b i))
    (hx : ∀ b i, s.Loc4 pos (u b i)) (hp' : ∀ b i, s.Buff slim (u b i)) (i) :
    Law (panel hp slim) ((design k).dec2 S.M.ops (S.M.ops.couple A) 0 u i) :=
  ((panel_firm hp hw).closed v).dec2 _ ((panel_firm hp hw).linked l)
    (fun _ => .zero) (fun b i =>
      ⟨hu b i, hx b i, fun _ _ => trivial, fun _ hu => hp' b i _ hu.exact⟩) i

end

lemma inlet_slice (hf : s.strip.Band f) (u : ℋ ℝ)
    (h : s.Mic (fun p => s.K.Bd (s.m-s.δ/100) (p 0 - W.τ) → s.K.Bd s.m p) (atU u f)) :
    s.Inlet (atU u f) where
  reg := hf.reg.atU u
  spec k hk := by
    obtain ⟨j, he, hj⟩ := hk.of_atU hf.reg
    have ht : s.K.Bd (s.m-s.δ/100) (lat k 0 - W.τ) := by
      evrw [← he]
      exact (hf.rect j hj).t
    exact ⟨ht, h k hk ht⟩

/-! ## Other basic stamps -/

def blank (s : Scene W) : s.Stamp := panel s.pos_free (fun _ => True)

lemma blank_firm (s : Scene W) : Firm s.blank := panel_firm s.pos_free s.wide_free

lemma blank_law (hf : s.strip.Band f) : Law s.blank f where
  band := hf
  loc _ _ := trivial
  cone _ _ := trivial
  slim _ _ _ _ := trivial

/-- The stamp testing only the radiative condition. -/
def burst (s : Scene W) : s.Stamp :=
  { s.blank with cone := fun ξ => s.K.Bd s.m (X.tail ξ) }

lemma burst_iff : Law s.burst f ↔ s.Radiative f :=
  ⟨fun h => ⟨h.band, h.cone⟩, fun h => { blank_law h.band with cone := h.space }⟩

lemma Trio.burst {y} {p : ℋ (X 4 → ℝ)} (t : s.Trio y f g (cx p)) :
    Pass s.burst (cx p) where
  mult := t.ref.mult
  jump k hk x hx := ((t.lead.space k hk).mono (by wp s)).add hx
  slice _ _ _ _ _ _ := trivial

/-! ## Near-momentum algebra -/

variable {pos : (ℋ (X 3)) → Prop} {p q r : ℋ (X 3)} {G : Gauge} {L : ℋ ℝ}

lemma Near.of_ev (he : Ev (p = q)) : s.Near p q :=
  Scale.Bd.zero.congr (by evt [he]; rw [he, sub_self])

lemma Near.trans (hp : s.Near p q) (hq : s.Near q r) : s.Near p r :=
  ((show s.K.Bd _ (r-q) from hq).add hp).congr (Ev.all (sub_add_sub_cancel ..))

lemma Near.t (hp : s.Near p q) :
    s.K.Bd (s.m-0.35*s.δ) (q 0 - p 0) :=
  (show s.K.Bd _ (q-p) from hp).coord 0

lemma Ratio.near (hp : s.Ratio G L p) (hl : s.K.Mag 0 L) (hq : s.Near p q) :
    s.Ratio G L q := by
  have hd : G.Dom (X.tail q - X.tail p) (L * W.τ) :=
    any_dom (show s.K.Bd _ (q-p) from hq).tail (hl.2.mul s.carrier.lo) (by wp s)
  exact (hd.add hp).congr (Ev.all (sub_add_cancel ..))

lemma ratio_wide (s : Scene W) (G : Gauge) (L : ℋ ℝ) (hl : s.K.Mag 0 L) :
    s.Wide (s.Ratio G L) := fun _ _ hx h => hx.near hl (h.mono (by wp s))

lemma angles_unit (s : Scene W) : s.Angles s.K.g 1 where
  mag := by dominance
  shift x hx i := ((s.table.shift i).slow x hx).val
  v x hx := by simpa only [one_pow] using (s.table.v.slow x hx).val
  lapse x hx := (s.table.lapse.slow x hx).val
  lapse_inv x hx := by
    simp only [Box.lapse, inv_inv]; exact (s.table.lapse_inv.slow x hx).val
  gamma x hx i j := ((s.table.gamma i j).slow x hx).val
  ell := s.table.ell_host

lemma strong_dom {x : ℋ (X 4)} (s : Scene W) (hx : Ev (x ∈ W.deck.strong)) :
    Ev (x ∈ W.deck.dom) := by
  evt [hx, s.table.strong_info] with h t
  exact (t x h).1

lemma host_dom {x : ℋ (X 4)} (s : Scene W) (hx : Ev (x ∈ W.deck.dom)) :
    Ev (x ∈ W.deck.host.dom) := by
  evt [hx, s.table.valid] with h t
  rwa [t.same]

lemma Turns.near (hp : s.Turns pos p q) (hq : s.Near q r) :
    s.Turns pos p r := by
  rcases hp with h | ⟨hm, hfp, hfq⟩
  · exact .inl (h.trans hq)
  · exact .inr ⟨hm, hfp, hfq.slide s.table hq⟩

def quad (g : Fin 2 → Fin 2 → ℝ) (η : X 2) : ℝ :=
  ∑ i, ∑ j, g i j * η i * η j

lemma Angles.ellipse (hl : s.Angles G L) {x : ℋ (X 4)} (hx : Ev (x ∈ W.deck.dom))
    (η : ℋ (X 2)) :
    G.Dom (‖η‖^2)
      (W.deck.host.lapse x * quad (fun i j => W.deck.host.gamma i j x) η) := by
  obtain ⟨c, hc, he⟩ := hl.ell
  have hq : Ev (‖η‖^2 ≤ c * quad (fun i j => W.deck.host.gamma i j x) η) := by
    evt [he, s.host_dom hx] with e d
    exact e.2 x d η
  have hn : Ev (W.deck.host.lapse x ≠ 0) := by
    evt [s.host_dom hx, s.table.valid] with d t
    exact inv_ne_zero (t.host.L_U x d).ne'
  dominance only [hc, hq, hn, hl.lapse_inv x hx]

lemma transverse_quad (B : Box) (x : X 4) (q : X 3) :
    B.lapse x * quad (fun i j => B.gamma i j x) (X.tail q) =
      ∑ i, (B.shift i x * q 0 - B.transverse x q i) * X.tail q i := by
  simp only [quad, Box.transverse, sub_sub_cancel, X.tail_apply, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Angle localization of the entire steering fan. -/
lemma Angles.ratio_fan (hl : s.Angles G L) (ht : G.Dom (p 0) W.τ)
    (hp : NearFan s.K W.deck s.m s.δ pos p) : s.Ratio G L p := by
  obtain ⟨x, hx, -, -, he⟩ := hp
  have d := s.strong_dom hx
  have h : G.Dom (‖X.tail p‖^2) (L * W.τ * ‖X.tail p‖) := by
    refine (hl.ellipse d _).trans ?_
    simp only [transverse_quad]
    refine Gauge.Dom.sum _ (fun i _ => ?_)
    have hi : G.Dom (X.tail p i) ‖X.tail p‖ := .of_le (by evt []; vprice)
    exact (((hl.shift x d i).mul ht).sub
      (any_dom (he i) (hl.mag.2.mul s.carrier.lo) (by wp s))).mul hi
  unfold Ratio
  dominance only [h]

lemma t_comparable (G : Gauge) {τ : ℋ ℝ} (ht : s.K.Bd (s.m - s.δ/100) (τ-W.τ)) :
    G.Dom τ W.τ ∧ G.Dom W.τ τ := by
  have lo : s.K.Lo s.m τ := by dominance only [ht, s.carrier.lo, s.pos]
  exact ⟨((any_dom ht s.carrier.lo (by wp s)).add .refl).congr (Ev.all (sub_add_cancel ..)),
    (Gauge.Dom.refl.sub (any_dom ht lo (by wp s))).congr (Ev.all (sub_sub_cancel ..))⟩

/-! ## Lenses -/

/-- A localization we can track through the feedback solver. Records:

* position restriction and longitudinal momentum (t-frequency) restriction;
* optional marker(s) for the near-momentum preservation / steering alternative
  (`Turns`), only used outside Born;
* angle restriction (on screen momenta), via a gauge G (at least as strict as
  the given scale) and corresponding bounds on host speeds. -/
structure Lens (s : Scene W) where
  pos : (ℋ (X 3)) → Prop
  stable : PosStable s.K s.δ pos
  longitudinal : (ℋ ℝ) → Prop
  slide (x y : ℋ ℝ) : longitudinal x → s.K.Bd (s.m-0.35*s.δ) (y-x) → longitudinal y
  mark : (ℋ (X 3)) → Prop
  marked (p : ℋ (X 3)) : mark p → Ev (¬ W.Born)
  G : Gauge
  strict (x y : ℋ ℝ) : G.Dom x y → s.K.g.Dom x y
  L : ℋ ℝ
  angles : s.Angles G L

namespace Lens

variable (l : s.Lens)

abbrev Angle (x : ℋ (X 3)) := s.Ratio l.G l.L x

/-- Scale of the detuning residual. -/
abbrev Rate (x : ℋ ℝ) := l.G.Dom x (l.L ^ 2 * W.τ)

/-- Detuned U-frequency. -/
def Tuned (x : ℋ ℝ) : Prop :=
  ∃ n : ℋ ℤ, l.Rate (x - n * (⌊W.deck.Ω⌋ : ℝ))

structure Aim (p : ℋ (X 3)) : Prop where
  long : l.longitudinal (p 0)
  turns (r : ℋ (X 3)) : l.mark r → s.Turns l.pos r p

/-- Spacetime frequency restrictions for the solver. -/
structure Focus (full : Prop) (ξ : ℋ (X 4)) : Prop where
  aim : l.Aim (X.tail ξ)
  tuned : Ev W.Born → l.Tuned (ξ 0)
  angle : full → l.Angle (X.tail ξ)

/-- If full, spatial spectrum is constrained angularly everywhere,
rather than just in buffers. -/
def stamp (full : Prop) : s.Stamp where
  pos := l.pos
  stable := l.stable
  cone := l.Focus full
  slim := l.Angle
  margin := True

/-- The finer constraint, for radiative evolution. -/
abbrev rad := l.stamp True

/-- The invariant for the full solver (angle only near buffers in Born). -/
abbrev broad := l.stamp (Ev (¬ W.Born))

/-- Data suitable for this lens. -/
structure Lit (d : ℋ (X 3 → ℂ)) : Prop where
  inlet : s.Inlet d
  loc : s.Loc l.pos d
  aim : s.Mic l.Aim d
  angle : s.Mic l.Angle d

def Lights {k : Shape} (d : ℋ (Data k)) := ∀ b i, l.Lit (d b i)

lemma lit_zero : l.Lit 0 := by
  refine ⟨⟨?_, fun _ h => (Scale.not_spec_zero h).elim⟩,
    fun _ h => (h .zero).elim, fun _ h => (Scale.not_spec_zero h).elim,
    fun _ h => (Scale.not_spec_zero h).elim⟩
  exact Scale.RegT.zero

lemma rate_small {y : ℋ ℝ} {a} (hy : s.K.Bd a y) (ha : a < s.m) : l.Rate y :=
  any_dom hy ((l.angles.mag.2.pow 2).mul s.carrier.lo) (by price)

lemma wide_angle : s.Wide l.Angle := ratio_wide s _ _ l.angles.mag

variable {l} {x y : ℋ ℝ}

lemma angle_near (hp : l.Angle p) (hq : s.Near p q) : l.Angle q :=
  hp.near l.angles.mag hq

lemma Aim.near (hp : l.Aim p) (hq : s.Near p q) : l.Aim q where
  long := l.slide _ _ hp.long hq.t
  turns _ hr := (hp.turns _ hr).near hq

lemma rate_bd (hx : l.Rate x) : s.K.Bd s.m x := by
  dominance only [l.strict _ _ hx, l.angles.mag, s.carrier.bd]

lemma tuned_of (hx : l.Rate x) : l.Tuned x :=
  ⟨0, by simpa using hx⟩

lemma Tuned.add (hx : l.Tuned x) (hy : l.Tuned y) : l.Tuned (x+y) := by
  obtain ⟨n, h⟩ := hx
  obtain ⟨m, k⟩ := hy
  refine ⟨n+m, (h.add k).congr ?_⟩
  evt []; price

lemma Tuned.near (hx : l.Tuned x) (hy : l.Rate (y-x)) : l.Tuned y := by
  simpa using (tuned_of hy).add hx

variable {α : Prop} {ξ ζ : ℋ (X 4)}

lemma Focus.tiny (h : l.Focus α ξ)
    (hd : s.K.Bd (s.m - s.δ) ζ) : l.Focus α (ζ+ξ) := by
  have hs : s.Near (X.tail ξ) (X.tail (ζ+ξ)) := by
    unfold Near
    simp only [X.tail_add, add_sub_cancel_right]
    exact hd.tail.mono (by wp s)
  exact ⟨h.aim.near hs,
    fun hb => (tuned_of (l.rate_small (hd.coord 0) (by wp s))).add (h.tuned hb),
    fun ha => angle_near (h.angle ha) hs⟩

/-- Stability for the broad stamp under general soft multipliers:
spatial frequencies move little except in Born, where t-frequencies still
move little and U-frequency shifts are detuned. -/
lemma firm (l : s.Lens) : Firm l.broad where
  wide := l.wide_angle
  lift ξ ζ h hd := by
    change l.Focus _ _ at h ⊢
    have near (ht : Ev (¬ W.Born)) : s.Near (X.tail ξ) (X.tail (ζ+ξ)) := by
      unfold Near
      simp only [X.tail_add, add_sub_cancel_right]
      have := s.thick_min ht
      exact hd.tail.mono (by wp s)
    refine ⟨⟨l.slide _ _ h.aim.long ?_, ?_⟩, ?_,
      fun ht => angle_near (h.angle ht) (near ht)⟩
    · change s.K.Bd _ (ζ 1 + ξ 1 - ξ 1)
      simpa using hd.t.mono (show s.σ ≤ s.m-0.35*s.δ by wp s)
    · exact fun p hp => (h.aim.turns p hp).near (near (l.marked p hp))
    · intro hb
      obtain ⟨n, -, he⟩ := hd.u
      exact Tuned.add ⟨n, l.rate_small he (by wp s)⟩ (h.tuned hb)

end Lens

lemma Tiny.pass (h : s.Tiny (s.m-s.δ) f) (rf : s.K.RegT f) (l : s.Lens) (α : Prop) :
    Pass (l.stamp α) f where
  mult := by
    refine ⟨rf, fun k hk => ?_⟩
    have hd := h k hk
    refine ⟨(hd.coord _).mono (by wp s), ?_, fun i => (hd.coord _).mono (by wp s)⟩
    simp only [sub_zero]
    exact (hd.coord _).mono (by wp s)
  jump k hk x hx := Lens.Focus.tiny hx (h k hk)
  slice u _ k hk x hx := l.wide_angle x _ hx (by
    simp only [add_sub_cancel_right]
    exact (h.slice rf u k hk).mono (by wp s))

variable {l : s.Lens} {α : Prop}

lemma Law.widen (h : Law l.rad f) : Law l.broad f :=
  { h with cone := fun k hk => { h.cone k hk with angle := fun _ => (h.cone k hk).angle trivial } }

lemma Law.thick (h : Law l.broad f) (ht : Ev (¬ W.Born)) : Law l.rad f :=
  by simpa only [Lens.broad, ht] using h

lemma law_rad (hf : s.strip.Band f) (loc : s.Loc4 l.pos f)
    (cone : ∀ k : ℋ (Z 4), s.K.Spec f k → l.Focus True (lat k)) :
    Law l.rad f where
  band := hf
  loc := loc
  cone := cone
  slim _ _ k hk := by
    obtain ⟨j, he, hj⟩ := hk.of_atU hf.reg
    exact Lens.angle_near ((cone j hj).angle trivial)
      (.of_ev (by evt [he]; rw [← he]; rfl))

lemma Lens.angle_bound (hp : l.Angle p)
    (ht : s.K.Bd (s.m-s.δ/100) (p 0 - W.τ)) :
    s.K.Bd s.m p := by
  have he : s.K.Bd s.m (X.tail p) := by
    unfold Angle Ratio at hp
    dominance only [l.strict _ _ hp.norm, l.angles.mag, s.carrier.bd]
  have h₀ := ((ht.mono (by wp s)).add s.carrier.bd).congr (Ev.all (sub_add_cancel ..))
  simpa only [X.cons_tail] using h₀.cons he

lemma Law.radiative (h : Law l.rad f) : s.Radiative f where
  band := h.band
  space k hk := Lens.angle_bound ((h.cone k hk).angle trivial) (h.band.rect k hk).t

lemma Law.lit (h : Law (l.stamp α) f) (u : ℋ ℝ) (hu : Ev (u ∈ W.buffers)) :
    l.Lit (atU u f) where
  inlet := inlet_slice h.band u fun k hk => Lens.angle_bound (h.buff u hu k hk)
  loc x hx := by
    simpa only [X.tail_cons] using! h.loc (X.cons u x) hx
  aim k hk := by
    obtain ⟨j, he, hj⟩ := hk.of_atU h.reg
    exact (h.cone j hj).aim.near (.of_ev (by evt [he]; rw [← he]; rfl))
  angle := h.buff u hu

/-! ## Principal symbols -/

end Scene

def Principal.linear (P : Principal) (x : X 4) (η : X 2) : ℝ :=
  ∑ i, P.c i x * η i

def Principal.quadratic (P : Principal) (x : X 4) (η : X 2) : ℝ :=
  Scene.quad (fun i j => P.metric i j x) η

/-- Symbol at frozen point, using fixed denominator from bin center. -/
def Principal.frozen (P : Principal) (w : Window) (x : X 4) (ξ : X 4) : ℝ :=
  ξ 0 + P.linear x (X.tail (X.tail ξ)) + P.v x * ξ 1 -
  P.quadratic x (X.tail (X.tail ξ)) / (2 * w.τ)

def opening (w : Window) : ℝ := w.deck.w ^ (0.001 : ℝ)

/-- Near-cone test for packets. -/
def Cone (w : Window) (P : Principal) (x : X 4) (ξ : X 4) : Prop :=
  |P.frozen w x ξ| ≤
  w.opening * (|w.τ| + ‖X.tail (X.tail ξ)‖^2 / |w.τ|)

namespace Scene

variable {W : ℋ Window} {s : Scene W} {l : s.Lens}
  {S : ℋ (Supply W)} {P : ℋ Principal} {x ξ : ℋ (X 4)} {p : ℋ (X 3)}

/-- Coefficient bounds for angular localization. -/
structure Rates (l : s.Lens) (P : ℋ Principal) (x : ℋ (X 4)) : Prop where
  c (i) : l.G.Dom (P.c i x) l.L
  v : l.G.Dom (P.v x) (l.L^2)
  metric (i j) : l.G.Dom (P.metric i j x) 1

lemma Rates.linear (h : Rates l P x) (η : ℋ (X 2)) :
    l.G.Dom (P.linear x η) (l.L * ‖η‖) :=
  .sum _ fun i _ => (h.c i).mul (.of_le (by evt []; vprice))

lemma Rates.quadratic (h : Rates l P x) (η : ℋ (X 2)) :
    l.G.Dom (P.quadratic x η) (‖η‖ ^ 2) := by
  have hη (i : Fin 2) : l.G.Dom (η i) ‖η‖ := .of_le (by evt []; vprice)
  unfold Principal.quadratic quad
  refine .sum _ fun i _ => ?_
  refine .sum _ fun j _ => ?_
  simpa only [one_mul, sq] using (((h.metric i j).mul (hη i)).mul (hη j))

lemma Rates.freq (h : Rates l P x) (hp : l.Angle p)
    (ht : s.K.Bd (s.m-s.δ/100) (p 0 - W.τ)) :
    l.Rate (P.freq x p) := by
  unfold Lens.Angle Ratio at hp
  change l.G.Dom (- P.linear x (X.tail p) - P.v x * p 0 +
    P.quadratic x (X.tail p) / (2 * p 0)) (l.L ^ 2 * W.τ)
  dominance only [hp, t_comparable l.G ht, h.linear (X.tail p), h.quadratic (X.tail p), h.v]

private lemma Synced.ellipse (v : s.Synced S) {G : Gauge} {L : ℋ ℝ}
    (hl : s.Angles G L) (x : ℋ (X 4)) (η : ℋ (X 2)) :
    G.Dom (‖η‖^2) (S.H.quadratic x η) := by
  simp only [Principal.quadratic, quad, Principal.metric, Pi.mul_apply, Supply.γ_host]
  simpa only [quad, Finset.mul_sum, mul_assoc] using!
    hl.ellipse (x := S.track x) (v.track.mono (fun h => h x)) η

lemma Synced.host_rates (v : s.Synced S) (l : s.Lens) (x : ℋ (X 4)) :
    Rates l S.H x := by
  have d := v.track.mono (fun h => h x)
  refine ⟨l.angles.shift _ d, l.angles.v _ d, fun i j => ?_⟩
  simp only [Principal.metric, Pi.mul_apply, Supply.γ_host]
  simpa only [one_mul] using! (l.angles.lapse _ d).mul (l.angles.gamma _ d i j)

lemma Trio.closeness {y} {f g : ℋ (X 4 → ℝ)} {p : ℋ Signal} {z : ℋ ℝ}
    (h : s.Trio y (cx f) p (cx g)) (hz : s.K.Lo 0 z)
    (hf : l.G.Dom (f x) z) : l.G.Dom (g x) z := by
  suffices hd : l.G.Dom (g x - f x) z by dominance only [hd, hf]
  refine any_dom ((h.rclose x).mono_left ?_) hz (by wp s)
  evt []
  change ‖g x - f x‖ ≤ ‖(g x : ℂ) - f x‖
  rw [← Complex.ofReal_sub, Complex.norm_real]

lemma Synced.ref_rates (v : s.Synced S) (l : s.Lens) (x : ℋ (X 4)) :
    Rates l S.R x := by
  have h := v.host_rates l x
  exact {
    c i := (v.c i).closeness l.angles.mag.2 (h.c i)
    v := v.v.closeness (by dominance only [l.angles.mag]) h.v
    metric i j := (v.metric i j).closeness (by dominance) (h.metric i j)
  }

lemma opening_mag (s : Scene W) : s.K.Mag (-s.δ * 0.001) W.opening :=
  s.mag_w _

/-- Near cone: U-frequency bound from size of symbol terms. -/
private lemma nubd (hr : Rates l P x) (hc : Ev (W.Cone P x ξ))
    (hrect : s.strip.Rect W.τ ξ) :
    s.K.Bd (2*s.strip.q-s.m) (ξ 0) := by
  let η : ℋ (X 2) := X.tail (X.tail ξ)
  have hη : s.K.Bd s.strip.q η := Scale.Bd.pi hrect.y
  unfold Cone Principal.frozen at hc
  dominance +defeq only [hc, hη, l.strict _ _ (hr.linear η), l.strict _ _ (hr.quadratic η),
    l.strict _ _ hr.v, l.angles.mag.bd, (t_comparable s.K.g hrect.t).1, s.carrier,
    s.opening_mag.bd, s.pos, show s.m ≤ s.strip.q from s.strip.mq]

/-- No shifted sideband can be near the cone. -/
private lemma unshift {ν : ℋ ℝ} (hb : Ev W.Born) (ht : l.Tuned ν)
    (hn : s.K.Bd (2*s.strip.q-s.m) ν) : l.Rate ν := by
  obtain ⟨n, he⟩ := ht
  have hm := s.born_max hb
  have h : s.K.Bd (2*s.strip.q-s.m) (n * (⌊W.deck.Ω⌋ : ℝ)) :=
    (hn.sub ((Lens.rate_bd he).mono (by wp s))).congr (Ev.all (sub_sub_cancel ..))
  have gap : 2*s.strip.q-s.m < 2*s.h-s.σ := by wp s
  have hz : Ev (|(n : ℝ)| < 1) := by dominance only [h, s.lo_N, gap]
  refine he.congr ?_
  evt [hz]
  rw [← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at hz
  simp [hz]

/-- Near cone: completing the square to recover the angle from the U-frequency bound
at the angular rate. -/
private lemma ellipse_close {a b c d z : ℋ ℝ}
    (ha : l.Rate a) (hb : l.G.Dom b (l.L*z))
    (hc : l.Rate c) (hd : l.G.Dom (z^2) d)
    (hf : Ev (|a + b + c - d / (2 * W.τ)| ≤
      W.opening * (|W.τ| + z^2 / |W.τ|))) :
    l.G.Dom z (l.L * W.τ) := by
  have hε : ¬ l.G.Dom (1 : ℋ ℝ) W.opening := fun h => by
    dominance only [l.strict _ _ h, s.opening_mag, s.pos]
  have hε' : l.G.Dom W.opening (l.L ^ 2) :=
    any_dom s.opening_mag.1 (l.angles.mag.2.pow 2) (by wp s)
  have ht : Ev (W.τ ≠ 0) := by dominance only [s.carrier.lo]
  unfold Lens.Rate at *
  dominance only [ha, hb, hc, hd, hf, hε, hε', ht]

/-- On a near-cone significant frequency we can add angular localization. -/
lemma Lens.Focus.on_cone {α : Prop}
    (h : l.Focus α ξ) (v : s.Synced S) (hb : Ev W.Born)
    (hrect : s.strip.Rect W.τ ξ) (hc : Ev (W.Cone S.H x ξ)) :
    l.Focus True ξ := by
  refine ⟨h.aim, h.tuned, fun _ => ?_⟩
  have hr := v.host_rates l x
  have ha := unshift hb (h.tuned hb) (nubd hr hc hrect)
  have he := hr.v.mul (t_comparable l.G hrect.t).1
  unfold Lens.Angle Ratio
  exact .of_norm (ellipse_close ha (hr.linear _) he (v.ellipse l.angles x _) hc)

/-! ## Radiative propagation -/

private lemma Synced.diag (v : s.Synced S) (x : ℋ (X 4)) (i : Fin 2) :
    s.K.Lo 0 (S.H.metric i i x) := by
  have h := v.ellipse s.angles_unit x (Pi.single i 1)
  simp only [Pi.norm_single, norm_one, one_pow] at h
  have hd : s.K.g.Dom (1 : ℋ ℝ) (S.H.metric i i x) := by
    simpa [Principal.quadratic, quad, Pi.single_apply] using h
  dominance only [hd]

/-- Reference coefficients furnish a model for the radiative solver,
with proxy taken from the host. -/
lemma Synced.model (v : s.Synced S) : s.Model S.R where
  β i := (v.β i).lead
  c i := (v.c i).lead
  v := v.v.lead
  b := v.b.lead
  γ i j := (v.γ i j).lead
  small i := v.drift_ref.sup i
  symm i j := Ev.all (S.γ_symm i j)
  proxy := by
    refine ⟨⟨S.H.c, S.H.metric⟩, {
      c i := (v.c i).lead_host
      g i j := (v.metric i j).lead_host
      c_u i := ((v.c i).host_pd 0).mono (by wp s)
      g_u i j := ((v.metric i j).host_pd 0).mono (by wp s)
      c_error i := (v.c i).rclose.mono (by wp s)
      g_error i j := (v.metric i j).rclose.mono (by wp s)
      diag := v.diag
      force := ?_
    }⟩
    intro x hx i hs
    obtain ⟨hm, he, hd⟩ := v.force x hx i hs
    refine ⟨hm, hd, ?_, ?_⟩
    · evt [he]
      intro a
      exact congrArg (W.deck.host.shift a) he
    · evt [he]
      intro a b
      change W.deck.host.lapse (S.track x) * S.H.γ a b x = _
      rw [Supply.γ_host, he]

section
variable {d : ℋ (X 3 → ℂ)} {f u : ℋ Signal}
  {pos : (ℋ (X 3)) → Prop}

lemma Incoming.aim (hp : s.Incoming d f p)
    (hd : l.Lit d) (hf : Law l.rad f) :
    l.Aim p ∧ l.Angle p := by
  suffices h : ∃ q : ℋ (X 3), Ev (p = q) ∧ l.Aim q ∧ l.Angle q by
    obtain ⟨q, he, h₁, h₂⟩ := h
    have hn : s.Near q p := .of_ev (by evt [he]; exact he.symm)
    exact ⟨h₁.near hn, Lens.angle_near h₂ hn⟩
  rcases hp with ⟨j, hj, he⟩ | ⟨j, hj, he⟩
  · exact ⟨_, he, hd.aim j hj, hd.angle j hj⟩
  · exact ⟨_, he, (hf.cone j hj).aim, (hf.cone j hj).angle trivial⟩

lemma Evolved.turns (h : s.Evolved d f P u) (hpos : s.Situated d f pos)
    (hin : ∀ q : ℋ (X 3), s.Incoming d f q → s.Turns pos p q)
    (k : ℋ (Z 4)) (hk : s.K.Spec u k) :
    s.Turns pos p (X.tail (lat k)) := by
  rcases h.momentum pos hpos k hk with ⟨q, hq, hd⟩ | ⟨hm, he⟩
  · exact (hin q hq).near (hd.mono (by wp s))
  by_cases hp : NearFan s.K W.deck s.m s.δ pos p
  · exact .inr ⟨hm, hp, he⟩
  left
  exact h.single pos hpos p hp
    (fun q hq => (hin q hq).resolve_right (fun e => hp e.2.1)) k hk

/-- Turns for the leading response (zero forcing), even in the Born regime. -/
lemma Evolved.leading (h : s.Evolved d 0 P u)
    (stable : PosStable s.K s.δ pos)
    (hx : s.Loc pos d)
    (hp : s.Mic (s.Near p) d) :
    s.Buff (s.Turns pos p) u := by
  intro t _ k hk
  obtain ⟨j, he, hj⟩ := hk.of_atU h.rad.band.reg
  refine (h.turns ⟨stable, hx, fun _ h => (h .zero).elim⟩ ?_ j hj).near
    (.of_ev (by evt [he]; rw [← he]; rfl))
  rintro q (⟨k', hk', he'⟩ | ⟨k', hk', -⟩)
  · exact .inl ((hp _ hk').trans (.of_ev (by evt [he']; exact he'.symm)))
  · exact (Scale.not_spec_zero hk').elim

/-- Radiative evolution is closed on the finer constraint. -/
lemma Evolved.law (h : s.Evolved d f S.R u) (v : s.Synced S)
    (hd : l.Lit d) (hf : Law l.rad f) :
    Law l.rad u := by
  have pos : s.Situated d f l.pos := ⟨l.stable, hd.loc, hf.loc⟩
  refine law_rad h.rad.band (h.location l.pos pos) fun k hk => ?_
  have ht := (h.rad.band.rect k hk).t
  have ha : l.Angle (X.tail (lat k)) := by
    rcases h.momentum _ pos k hk with ⟨q, hq, hd'⟩ | ⟨_, he⟩
    · exact Lens.angle_near (hq.aim hd hf).2 (hd'.mono (by wp s))
    · exact l.angles.ratio_fan (t_comparable l.G ht).1 he
  refine ⟨⟨?_, ?_⟩, ?_, fun _ => ha⟩
  · obtain ⟨p, hp, he⟩ := h.long k hk
    exact l.slide _ _ (hp.aim hd hf).1.long (he.mono (by wp s))
  · intro r hr
    exact h.turns pos (fun q hq => (hq.aim hd hf).1.turns r hr) k hk
  · intro hb
    rcases h.detune hb k hk with ⟨j, hj, he⟩ | ⟨x, χ, hχ, he⟩
    · exact ((hf.cone j hj).tuned hb).near (l.rate_small (he.coord 0) (by wp s))
    · refine Lens.Tuned.near (Lens.tuned_of ?_) (l.rate_small he (by wp s))
      have hc : l.G.Dom χ 1 := .of_le (by evt [hχ]; price)
      simpa only [Lens.Rate, one_mul] using hc.mul ((v.ref_rates l x).freq ha ht)

end

/-! ## Extracting wavefront bounds -/

/-- Default lens: any inlet data suitable. -/
def plain (s : Scene W) : s.Lens where
  pos _ := True
  stable := s.pos_free
  longitudinal _ := True
  slide _ _ _ _ := trivial
  mark _ := False
  marked _ h := h.elim
  G := s.K.g
  strict _ _ := id
  L := 1
  angles := s.angles_unit

lemma Inlet.plain_angle {d} (hd : s.Inlet d) : s.Mic s.plain.Angle d := by
  intro k hk
  change s.K.g.Dom _ (1 * W.τ)
  simpa using (hd.spec k hk).2.tail.dom_of_lo s.carrier.lo

lemma Inlet.plain_lit {d} (hd : s.Inlet d) : s.plain.Lit d :=
  ⟨hd, fun _ _ => trivial, fun _ _ => ⟨trivial, fun _ h => h.elim⟩, hd.plain_angle⟩

variable {k : Shape} {d : ℋ (Data k)} {u : ℋ (Signals k)}

lemma Ready.plain_lights (hd : s.Ready d) : s.plain.Lights d :=
  fun b i => (hd b i).plain_lit

/-- Preservation of the family of broad constraints. -/
def Guided (s : Scene W) (d : ℋ (Data k)) (u : ℋ (Signals k)) : Prop :=
  ∀ l : s.Lens, l.Lights d → ∀ b i, Law l.broad (u b i)

private abbrev tighter (G H : Gauge) :=
  ∀ x y : ℋ ℝ, G.Dom x y → H.Dom x y

private lemma comparable (G : Gauge) (K : Scale) :
    tighter G K.g ∨ tighter K.g G := by
  have mono {K H : Scale} (h : Ev (K.val ≤ H.val)) : tighter K.g H.g := by
    intro x y hd ε he
    evt [h, hd ε he] with e d
    exact d.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow K.pos.le e he.le) (abs_nonneg _))
  cases G with
  | ordinary => exact .inl (fun _ _ h => h.of_ordinary)
  | byScale H =>
    rcases Ev.or_iff.mp (Ev.all (le_total H.val K.val)) with h | h
    · exact .inl (mono h)
    · exact .inr (mono h)

lemma Guided.bounds (h : s.Guided d u) (hd : s.Ready d) : s.Bounds d u where
  band b i := (h s.plain hd.plain_lights b i).band
  inlet b i t ht := ((h s.plain hd.plain_lights b i).lit t ht).inlet
  loc pos stable hx b i := by
    let l : s.Lens := { s.plain with pos, stable }
    have lights : l.Lights d := fun b i =>
      ⟨hd b i, hx b i, fun _ _ => ⟨trivial, fun _ h => h.elim⟩, (hd b i).plain_angle⟩
    exact (h l lights b i).loc
  long p hp b i t ht j hj := by
    let l : s.Lens := { s.plain with
      longitudinal y := s.K.Bd (s.m-0.35*s.δ) (y - p 0)
      slide _ _ hx hy := (hy.add hx).congr (Ev.all (sub_add_sub_cancel ..)) }
    have lights : l.Lights d := fun b i =>
      ⟨hd b i, fun _ _ => trivial, fun k hk => ⟨hp b i k hk, fun _ h => h.elim⟩,
       (hd b i).plain_angle⟩
    exact (((h l lights b i).lit t ht).aim j hj).long
  ratio G L angles hp b i t ht j hj := by
    rcases comparable G s.K with strict | weak
    · let l : s.Lens := { s.plain with G, L, strict, angles }
      have lights : l.Lights d := fun b i =>
        ⟨hd b i, fun _ _ => trivial, fun _ _ => ⟨trivial, fun _ h => h.elim⟩, hp b i⟩
      exact ((h l lights b i).lit t ht).angle j hj
    · have hm := (((h s.plain hd.plain_lights b i).lit t ht).inlet.spec j hj).2
      have hlo : s.K.Lo s.m (L * W.τ) := by dominance only [angles.mag, s.carrier]
      exact Gauge.Dom.of_norm (weak _ _ (hm.tail.norm.dom_of_lo hlo))

lemma Guided.turns (h : s.Guided d u) (hd : s.Ready d)
    (thick : Ev (¬ W.Born))
    (pos : (ℋ (X 3)) → Prop) (p : ℋ (X 3))
    (stable : PosStable s.K s.δ pos)
    (hx : ∀ b i, s.Loc pos (d b i))
    (hp : ∀ b i, s.Mic (s.Near p) (d b i)) (b i) :
    s.Buff (s.Turns pos p) (u b i) := by
  let l : s.Lens := { s.plain with pos, stable, mark := (s.Near · p), marked := fun _ _ => thick }
  have lights : l.Lights d := by
    intro b i
    refine ⟨hd b i, hx b i, fun k hk => ⟨trivial, ?_⟩, (hd b i).plain_angle⟩
    exact fun _ hr => .inl (Near.trans hr (hp b i k hk))
  intro t ht j hj
  exact (((h l lights b i).lit t ht).aim j hj).turns p (Near.of_ev (Ev.all rfl))

end Scene

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Window
