module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL.Glass.Scope
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL.Ret
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Hull.KSep
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationSubstitution

/-!
# Admission calculus, terminal width test, and retarded profiles

Part of the proof of `ChartTheory` (see `K.DSL.Theory` and references there).

Given a basis ring with the geometry installed and given a crew
(a module), we consider the profiles with witnesses in the crew
at every marker level.

* `Seat.path`: their calculus, including differentiation (also
  in slope frame), hull stability (given goodness), and Taylor shifts.
* `Station.access`: also for profiles without clocks, with witnesses
  in the basis. Includes applying regular shapes given bandwidth.

Also spreading agreement by identity theorem.

Then the terminal grammar `Broad`, trading tickets for analyticity
width. We check it is a theory. Notably, iterating edges in one color
doesn't repeatedly pay for chart changes. For this we prove a regularity
lemma for integration against gap kernels (also used with offset boxes
in the proof of `RetTheory`).

We assemble the `ChartTheory` provider. Finally we prove `RetTheory`
on profiles for chirp pairing, using both admission and gap integration.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL.Glass

set_option autoImplicit false

public section
noncomputable section

section
open ZoomCalc Filter Hull
open scoped ZoomCalc.Fast Cache

variable [Zoom]
variable {α β σ ρ : Type} {ι : α → Type}
variable {w η cost : ℝ}
local notation "Spec" => (ρ → K)

/-! ## Agreement on a disc -/

private theorem unit4 (j : Cart.Index K4) : Cart.unit j = Pi.single j.1 1 := by
  classical
  rcases j with ⟨j,⟨⟩⟩
  funext i
  have h := congrFun (Cart.coord_unit (A := K4) (⟨j,()⟩ : Cart.Index K4)) (⟨i,()⟩ : Cart.Index K4)
  rw [Pi.single_apply] at h ⊢
  by_cases e : i = j
  · subst i; rw [ite_eq_left rfl] at h ⊢; exact h
  · rw [ite_eq_right (fun e' => e (congrArg Sigma.fst e'))] at h
    rw [ite_eq_right e]
    exact h

theorem spread [ArcTheory] {P : Sheet β ι ρ → Prop} {a b x} {r : ℝ}
    (e : Agree P a b x)
    (dx : ∀ ⦃f⦄, P f → ∀ i, P (Sheet.dx i f))
    (h : ∀ ⦃f⦄, P f → ∀ θ, Hol (fun y => f a.1 (θ, a.2, y)) (disc r x) ∧
      Hol (fun y => f b.1 (θ, b.2, y)) (disc r x))
    {y} (hy : y ∈ disc r x) : Agree P a b y := by
  intro f hf θ
  obtain ⟨ha,hb⟩ := h hf θ
  refine ha.eqOn_disc_of_iterZ hb (fun n v => ?_) hy
  have := Fintype.ofFinite (Cart.Index K4)
  rw [(ha.at_disc mem_disc_self).iterZ_coord, (hb.at_disc mem_disc_self).iterZ_coord]
  refine Finset.sum_congr rfl (fun j hj => congrArg (_ • ·) ?_)
  clear ha hb v hj
  induction n generalizing f with
  | zero => simpa only [iterZ_zero] using e hf θ
  | succ n ih =>
    rw [iterZ_succ', iterZ_succ', unit4]
    exact ih (dx hf (j (Fin.last n)).1) (fun i => j i.castSucc)

/-! ## Band criterion (global) -/

theorem apply_band [SepTheory]
    {X R : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
    [Reps X R] [AddCommGroup R] [Module ℝ R] [RepsCart X R]
    {W} {P : (β → X → KC) → Prop} {f} {χ : K → KC}
    (hf : Band W P f) (s : Stable P) (hχ : UniformZ W χ) :
    P (fun b z => χ (f b z)) := by
  refine s.separate_one (fun b => by simpa only [KC.ofK_re] using (s.good hf.val b).re) hχ ?_
  simp only [pairZ_k]
  exact fun _ h => hf.phase h

/-! ## Admission calculus

We call a palette with basis a station; if also with crew, a seat.
-/

section

structure Station (w η cost W : ℝ) (p : Palette β ρ) (P : Ground β ρ → Prop) : Prop where
  Q : Scope w η cost p
  base : BasisSet P
  install : p.Installed W P

structure Seat (w η cost W : ℝ) (p : Palette β ρ)
    (P : Ground β ρ → Prop) (V : Sheet β ι ρ → Prop) : Prop
    extends Station w η cost W p P where
  crew : Crew P V

variable {W : ℝ} {p : Palette β ρ}
variable {P : Ground β ρ → Prop} {V : Sheet β ι ρ → Prop}
variable {Y : InkOn β ι ρ} {c d : Coat β ρ}

omit [Zoom] in
/-- Pointwise rewriting inside a predicate. -/
theorem field_eq {X A : Type} {U : (β → X → A) → Prop} {f g : β → X → A}
    (h : U f) (e : ∀ b x, f b x = g b x) : U g := (funext fun b => funext (e b)) ▸ h

/-- Combine two tests in a stable class. -/
theorem stable_and {X R : Type} [Prices X] [Reps X R]
    {A B C : (β → X → KC) → Prop}
    (b : Stable (fun f => A f ∧ B f)) (c : Stable (fun f => A f ∧ C f)) :
    Stable (fun f => A f ∧ (B f ∧ C f)) :=
  (b.and c).congr fun _ => ⟨fun ⟨⟨x,y⟩,_,z⟩ => ⟨x,y,z⟩, fun ⟨x,y,z⟩ => ⟨⟨x,y⟩,x,z⟩⟩

theorem admits_congr (h : p.Admits V Y) {Y' : InkOn β ι ρ}
    (e : ∀ b θ v a, Visible ((p.chart b v).light a) → Y b (θ,v,a) = Y' b (θ,v,a)) :
    p.Admits V Y' := by
  intro n
  obtain ⟨f,hf,k⟩ := h n
  exact ⟨f, hf, fun b θ v a hn => (e b θ v a ⟨n,hn⟩).symm.trans (k b θ v a hn)⟩

/-- Mask on coats, also used with clocks. -/
@[expose] def mask (p : Palette β ρ) (n : ℕ) : Coat β ρ :=
  fun b z => flare n ((p.chart b z.1).light z.2)

/-! ### Use seats also for the ground version (no clocks)

Given any basis, we have a crew with blank clocks; below this will
be used to deduce many of the ground lemmas from those about sheets.
-/

@[expose] def Quiet (P : Ground β ρ → Prop) (f : Sheet β Blank ρ) : Prop := P f.rest

theorem admit_quiet : p.Admits (Quiet P) (fun b z => c b z.2) ↔ p.Allows P c := by
  constructor
  · intro h n
    obtain ⟨f,hf,k⟩ := h n
    exact ⟨f.rest, hf, fun b => k b 0⟩
  · exact fun h => Palette.Admits.inert h (fun _ => id)

theorem shows_quiet : p.ShowsInk (Quiet P) (fun b z => c b z.2) ↔ p.Shows P c :=
  ⟨fun ⟨g,d⟩ => ⟨g, fun _ _ _ _ h e => d h e 0⟩,
    fun ⟨g,d⟩ => ⟨g, fun _ _ _ _ h e _ => d h e⟩⟩

variable (S : Station w η cost W p P) (T : Seat w η cost W p P V)

include S in
theorem Station.quiet [HullTheory] [ArcTheory] [Finite ρ] :
    Seat w η cost W p P (Quiet P) := by
  have loft (f : Sheet β Blank ρ) : Ground.inert f.rest = f := by
    funext b z
    exact congrArg (fun t => f b (t,z.2)) (Subsingleton.elim _ _)
  refine ⟨S, ?_, fun {c f} h g => without_expected_type S.base.mul h g,
    fun {f} h => without_expected_type S.base.dx h, ?_⟩
  · refine (stable_good.comap S.base.toStable normal_settle).congr
      (fun f => ⟨And.right, fun h => ⟨?_,h⟩⟩)
    rw [← loft f]
    exact without_expected_type normal_loft.good (S.base.good h)
  · intro f h b z
    rw [← loft f]
    exact without_expected_type (S.base.hol h b z.2).comp (HolAt.id (x := z)).snd

-- Throughout palette calculations we fix common analytic assumptions.
-- Some individual steps may need fewer.

set_option linter.unusedSectionVars false
variable [Finite α] [∀ a, Finite (ι a)] [Finite ρ]
variable [ArcTheory] [ElemTheory] [IntegrationTheory] [TransferTheory] [FilterTheory]
variable [HullTheory] [SepTheory]

namespace Station
include S

theorem legal (b v) : (p.chart b v).Legal := (S.Q.chart b).legal v

theorem mask_good (n) : Good (mask p n) :=
  fun b => ((S.Q.L b).light_mask n).lifts

theorem allows_mask (n) : p.Allows P (mask p n) := by
  intro k
  refine ⟨_, S.install.pad n, fun b v a h => ?_⟩
  rw [(S.legal b v).pad_at (visible_pos ⟨k,h⟩)]
  rfl

theorem const (x : KC) : p.Allows P (fun _ _ => x) :=
  fun _ => ⟨_, S.base.const x, fun _ _ _ _ => rfl⟩

theorem mul (hc : p.Allows P c) (hd : p.Allows P d) :
    p.Allows P (fun b z => c b z * d b z) := by
  intro n
  obtain ⟨f,hf,h⟩ := hc n
  obtain ⟨g,hg,k⟩ := hd n
  exact ⟨_, S.base.mul hf hg, fun b v a e => congrArg₂ (· * ·) (h b v a e) (k b v a e)⟩

theorem sub (hc : p.Allows P c) (hd : p.Allows P d) :
    p.Allows P (fun b z => c b z - d b z) := by
  intro n
  obtain ⟨f,hf,h⟩ := hc n
  obtain ⟨g,hg,k⟩ := hd n
  exact ⟨_, S.base.sub hf hg, fun b v a e => congrArg₂ (· - ·) (h b v a e) (k b v a e)⟩

theorem prod {I : Type} (s : Finset I) {F : I → Coat β ρ} (h : ∀ i, p.Allows P (F i)) :
    p.Allows P (fun b z => ∏ i ∈ s, F i b z) := by
  induction s using Finset.cons_induction with
  | empty =>
    simp only [Finset.prod_empty]
    exact S.const 1
  | cons i _ _ ih =>
    simp only [Finset.prod_cons]
    exact S.mul (h i) ih

end Station

namespace Seat
include T

theorem mul (hc : p.Allows P c) (hy : p.Admits V Y) :
    p.Admits V (fun b z => c b z.2 * Y b z) := by
  intro n
  obtain ⟨f,hf,h⟩ := hc n
  obtain ⟨g,hg,k⟩ := hy n
  exact ⟨_, T.crew.mul hf hg,
    fun b θ v a e => congrArg₂ (· * ·) (h b v a e) (k b θ v a e)⟩

theorem add (hy : p.Admits V Y) {Z} (hz : p.Admits V Z) :
    p.Admits V (fun b z => Y b z + Z b z) := by
  intro n
  obtain ⟨f,hf,h⟩ := hy n
  obtain ⟨g,hg,k⟩ := hz n
  exact ⟨_, T.crew.add hf hg, fun b θ v a e =>
    congrArg₂ (· + ·) (h b θ v a e) (k b θ v a e)⟩

/-! A key for stability of admission is that at each marker level we
can **canonically** produce a witness via a normal operator, given
the installation of pad markers in the basis. Thus, although
the admission criterion involved arbitrary witnesses, we can
characterize it via stable tests (asking also goodness here).
-/

theorem shows : p.Admits V Y ↔ p.ShowsInk V Y := by
  constructor
  · intro hy
    constructor
    · intro n
      obtain ⟨f,hf,k⟩ := hy n
      refine field_eq (T.crew.mul (T.install.pad n) hf) ?_
      rintro b ⟨θ,v,x⟩
      have L := T.legal b v
      symm
      change (p.chart b v).push n _ x = _ * f b (θ,v,x)
      refine push_eq L _ _ _ (fun e j hj => ?_)
      have h := visible_pos ⟨n,e⟩
      rw [k b θ v _ (by rwa [L.light_back h hj]), L.pos_back h hj]
    · rintro b v a a' ⟨n,hn⟩ e θ
      obtain ⟨f,_,k⟩ := hy n
      rw [k b θ v a hn, k b θ v a' (by rwa [← same_light (T.legal b v) e]), e.pos]
  · intro h n
    refine ⟨_, h.1 (n+1), fun b θ v a e => ?_⟩
    dsimp only [Palette.stamp]
    rw [push_pos (T.legal b v) (visible_pos ⟨n,e⟩) _ _ (fun ha _ same => h.2 ha same θ),
      marker_next e, one_mul]

theorem stable : Stable (fun Y => Good Y ∧ p.Admits V Y) := by
  simp only [T.shows, Palette.ShowsInk]
  apply stable_and
  · exact stable_good.forall_of_and fun n =>
      stable_good.comap T.crew.toStable (T.Q.normal_stamp n)
  · iterate 7
      refine stable_good.forall_of_and ?_
      intro
    exact stable_eqAt ..

/-- Any admitted profile is good after masking. -/
theorem crop (n) (hy : p.Admits V Y) :
    (fun Z => Good Z ∧ p.Admits V Z) (fun b z => mask p n b z.2 * Y b z) := by
  obtain ⟨f,hf,k⟩ := hy n
  refine ⟨field_eq ((T.Q.normal_paint n).good (T.crew.good hf)) ?_, T.mul (T.allows_mask n) hy⟩
  rintro b ⟨θ,v,a⟩
  dsimp only [Palette.paint, Chart.pull, mask]
  by_cases e : flare n ((p.chart b v).light a) = 0
  · rw [e, zero_mul, zero_mul]
  · rw [k b θ v a e]

end Seat

theorem of_crop (h : ∀ n, p.Admits V (fun b z => mask p n b z.2 * Y b z)) : p.Admits V Y := by
  intro n
  obtain ⟨f,hf,k⟩ := h (n+1) n
  refine ⟨f, hf, fun b θ v a e => ?_⟩
  simpa only [mask, marker_next e, one_mul] using k b θ v a e

namespace Station
include S

theorem shows : p.Allows P c ↔ p.Shows P c :=
  admit_quiet.symm.trans (S.quiet.shows.trans shows_quiet)

theorem stable : Stable (fun Y => Good Y ∧ p.Allows P Y) :=
  (stable_good.comap S.quiet.stable normal_loft).congr fun _ =>
    ⟨fun h => ⟨h.1, admit_quiet.mp h.2.2⟩,
      fun h => ⟨h.1, normal_loft.good h.1, admit_quiet.mpr h.2⟩⟩

theorem crop (n) (hc : p.Allows P c) :
    (fun Z => Good Z ∧ p.Allows P Z) (fun b z => mask p n b z * c b z) :=
  ⟨normal_settle.good (S.quiet.crop n (admit_quiet.mpr hc)).1, S.mul (S.allows_mask n) hc⟩

theorem velocity (n i) : P (fun b z =>
    flare n ((p.chart b z.1).pad z.2) * (p.velocity b z.1 z.2 i : KC)) := by
  have h : p.Allows P (fun b z => ((p.rule b z.1).speed z.2 i : KC)) := by
    simp only [Ruling.speed, Pi.smul_apply, smul_eq_mul, KC.ofK_mul]
    exact without_expected_type S.mul S.install.stretch (S.install.jac (0,1) i)
  refine field_eq ((S.shows.mp h).1 n) ?_
  rintro b ⟨v,x⟩
  dsimp only [Palette.push]
  have L := S.legal b v
  refine push_eq L _ _ _ (fun e j hj => ?_)
  have hx := visible_pos ⟨n,e⟩
  have k := S.Q.vision.velocity_pos (light_pos L hx hj)
  rw [L.pos_back hx hj] at k
  rw [k]

/-! ### Shapes

We'd like to use the global shape criterion with the class of
admitted profiles, but stability requires goodness, so we need to
localize. For each marker level, we replace the input variable by
a globally liftable field; multiply the shape and phase expressions
by a mask that vanishes where that substitution isn't exact.
-/

theorem patch (n : ℕ) {f : β → Spec × Coord K → K}
    (hf : p.Allows P (fun b z => (f b z : KC))) :
    ∃ g : β → Spec × Coord K → K,
      (∀ b, Lifts (g b)) ∧ ∀ b z, mask p n b z ≠ 0 → g b z = f b z := by
  refine ⟨_, fun b => ((S.crop (n+1) hf).1 b).re, fun b z e => ?_⟩
  dsimp only [mask] at e ⊢
  rw [marker_next e, one_mul, KC.ofK_re]

theorem shape {w' f} (hf : Band w' (p.Allows P) f)
    {χ : K → KC} (hχ : UniformZ w' χ) :
    p.Allows P (fun b z => χ (f b z)) := by
  refine admit_quiet.mp (of_crop (fun n =>
    (admit_quiet (c := fun b z => mask p n b z * χ (f b z))).mpr ?_))
  obtain ⟨g,hg,e⟩ := S.patch n hf.val
  have mask_eq (b z) (φ : K → KC) :
      mask p n b z * φ (g b z) = mask p n b z * φ (f b z) := by
    by_cases h : mask p n b z = 0
    · rw [h, zero_mul, zero_mul]
    · rw [e b z h]
  refine field_eq (S.stable.separate (f := mask p n) hg hχ ?_).2 (fun b z => mask_eq b z χ)
  simp only [pairZ_k]
  intro ξ hξ
  exact field_eq (U := fun Y => Good Y ∧ p.Allows P Y) (S.crop n (hf.phase hξ))
    (fun b z => (mask_eq b z (fun y => KC.phase (ξ*y))).symm)

end Station

/-! ### Differentiation

Given a witness at level n+1, we can differentiate and get a
witness at level n, because we included position Jacobian
coefficients and closure under spatial differentiation.
-/

theorem dif4 {f : K4 → KC} {x} (hf : HolAt f x) (v) :
    difZ f x v = ∑ i, (v i : KC) * difZ f x (Pi.single i 1) := by
  have e : ∑ i, v i • (Pi.single i 1 : K4) = v := by
    simp only [← Pi.single_smul, smul_eq_mul, mul_one, Finset.univ_sum_single]
  conv_lhs => rw [← e]
  simp only [hf.difZ_dir_sum, hf.difZ_dir_smul, KC.smul_def]

namespace Seat
include T

variable {b : β} {v : ρ → K} {a : Coord K} {n : ℕ}

theorem wider (e : flare n ((p.chart b v).light a) ≠ 0) :
    ∀ᶠ a' in nhdsZ a, flare (n+1) ((p.chart b v).light a') ≠ 0 := by
  have hl := ((T.Q.cv b).rich v).light_reg.holAt a
  have h := positive_near (((HolAt.const (2^(n+1))).mul hl).sub (.const 1))
    (sub_pos.mpr (marker_nonzero e))
  exact h.mono fun _ h' => (marker_one (sub_pos.mp h').le).symm ▸ one_ne_zero

theorem hol_pos (b v a) : HolAt (p.chart b v).pos a :=
  ((T.Q.cv b).rich v).pos.holAt _

theorem hol_cut {f} (hf : V f) (b θ v x) : HolAt (fun y => f b (θ,v,y)) x :=
  (T.crew.hol hf b _).comp (.pair (.const θ) (.pair (.const v) .id))

theorem hol (hy : p.Admits V Y) (h : Visible ((p.chart b v).light a)) (θ) :
    HolAt (fun y => Y b (θ,v,y)) a := by
  obtain ⟨n,e⟩ := h
  obtain ⟨f,hf,k⟩ := hy (n+1)
  exact ((T.hol_cut hf b θ v _).comp (T.hol_pos b v a)).congr
    ((T.wider e).mono fun _ hn => (k _ _ _ _ hn).symm)

theorem diff (hy : p.Admits V Y) (h) : p.Admits V (fun b z =>
    difZ (fun a => Y b (z.1,z.2.1,a)) z.2.2 h) := by
  intro n
  choose c hc j using fun i => T.install.jac h i n
  obtain ⟨f,hf,k⟩ := hy (n+1)
  refine ⟨_, T.crew.sum (u := Finset.univ)
    (fun i _ => T.crew.mul (hc i) (T.crew.dx hf i)), fun b θ v a e => ?_⟩
  have d := T.hol_cut hf b θ v ((p.chart b v).pos a)
  have eqn : (fun y => Y b (θ,v,y)) =ᶠ[nhdsZ a] (fun y => f b (θ,v,(p.chart b v).pos y)) :=
    (T.wider e).mono fun _ => k b θ v _
  dsimp only at j ⊢
  rw [difZ_congr eqn, d.difZ_comp (T.hol_pos ..), dif4 d,
    Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [j i b v a e]
  rfl

theorem iter (hy : p.Admits V Y) (m) (d) :
    p.Admits V (fun b z => iterZ m (fun a => Y b (z.1,z.2.1,a)) z.2.2 d) := by
  induction m with
  | zero =>
    simpa only [iterZ_zero]
  | succ m ih =>
    simp only [iterZ_succ]
    exact T.diff (ih (fun i => d i.succ)) (d 0)

end Seat

include S in
theorem Station.diff (hc : p.Allows P c) (h) :
    p.Allows P (fun b z => difZ (fun a => c b (z.1,a)) z.2 h) :=
  admit_quiet.mp (S.quiet.diff (admit_quiet.mpr hc) h)

/-! To differentiate in the slope frame, the direction `h` needs a
correction in the ruling direction when applied to the composite. -/

private def correction (u : Warp K) (a h : Coord K) : K :=
  (h.2 - difZ u.slope a h) * u.stretch (u.bend a)

private theorem dif_slope {u : Warp K} {c : Chart K} (R : Warp.Rich w cost c u)
    {Y : Coord K → KC} {a} (hy : HolAt (fun y => Y (u.bend y)) a) (h) :
    difZ (fun y => Y (u.bend y)) a h +
      (correction u a h : KC) * difZ (fun y => Y (u.bend y)) a (0,1)
      = difZ Y (u.bend a) h := by
  have hs := R.slope.holAt a
  have hb : HolAt u.bend a := .pair (.fst .id) hs
  have ky : HolAt Y (u.bend a) := by
    have hu : HolAt u.unbend (u.bend a) := .pair (.fst .id) (R.aff.holAt _)
    rw [← R.unbend_bend a] at hy
    simpa only [R.bend_unbend] using hy.comp hu
  have d (v) : difZ u.bend a v = (v.1, difZ u.slope a v) := by
    unfold Warp.bend
    rw [HolAt.id.fst.difZ_pair hs, HolAt.id.difZ_fst, difZ_id]
  have ne := (R.stretch_pos (u.bend a)).ne'
  rw [ky.difZ_comp hb, ky.difZ_comp hb, ← KC.smul_def, ← ky.difZ_dir_smul, ← ky.difZ_dir_add]
  apply congrArg (difZ Y (u.bend a))
  rw [d,d,R.slope_dif]
  apply Prod.ext
  · rw [Prod.fst_add, Prod.smul_fst, smul_zero, add_zero]
  · rw [Prod.snd_add, Prod.smul_snd]
    rw [correction, smul_eq_mul, mul_assoc, mul_inv_cancel₀ ne, mul_one, add_sub_cancel]

include S in
private theorem Station.admit_correction (h : Coord K) :
    p.Allows P (fun b z => (correction (p.warp b z.1) z.2 h : KC)) := by
  simp only [correction, KC.ofK_mul, KC.ofK_sub]
  refine S.mul (S.sub (S.const _) ?_) S.install.stretch
  refine field_eq (S.diff S.install.slope.val h) (fun b z => ?_)
  exact (((S.Q.wv b).rich z.1).slope.holAt z.2).difZ_linear (Algebra.linearMap K KC) h

include T in
theorem Seat.diff_slope (hy : p.Admits V (p.bend Y)) (h) :
    p.Admits V (p.bend (fun b z => difZ (fun a => Y b (z.1,z.2.1,a)) z.2.2 h)) := by
  have m := T.add (T.diff hy h) (T.mul (T.admit_correction h) (T.diff hy (0,1)))
  refine admits_congr m (fun b θ v a e => ?_)
  exact without_expected_type dif_slope ((T.Q.wv b).rich v)
    (Y := fun y => Y b (θ,v,y)) (T.hol hy e θ) h

/-! ### Taylor shift

Use the hull Taylor criterion on each masked output. Keep the
mask **fixed** through the differentiation. No validity of a
chart at displaced points is needed; what matters is validity at
the Taylor center and hol along the small displacement.
-/

section

variable {X R : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
  [Reps X R] [AddCommGroup R] [Module ℝ R] [RepsCart X R]
variable {A U : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A U] [AddCommGroup U] [Module ℝ U] [RepsCart A U]
variable {r s : ℝ}
include U

/-- Taylor shift in a stable class and with a mask. -/
private theorem masked_shift
    {H : (β → X → KC) → Prop} (st : Stable H) (hr : r < s)
    {F : β → X → A → KC} {u v : β → X → A} {m : β → X → KC}
    (hh : ∀ b x, m b x ≠ 0 → Price s (v b x) ∧ Hol (F b x) (disc r (u b x)))
    (hl : ∀ b, Lifts (fun z : X × K => m b z.1 * F b z.1 (u b z.1 + z.2 • v b z.1)))
    (coeff : ∀ n (j : Fin n → Cart.Index A), H (fun b x => m b x *
      ((∏ i, (Cart.coord (v b x) (j i) : KC)) *
        iterZ n (F b x) (u b x) (fun i => Cart.unit (j i))))) :
    H (fun b x => m b x * F b x (u b x + v b x)) := by
  refine st.taylor_shift (F := fun b x y => m b x * F b x y)
    (sub_neg.mpr hr) ?_ hl ?_ ?_
  · intro b x
    by_cases h : m b x = 0
    · simp only [h, zero_mul]
      exact .const _
    · exact .mul (.const _) ((hh b x h).2.at_disc mem_disc_self)
  · intro b x
    by_cases h : m b x = 0
    · simp only [h, zero_mul]
      exact .const _
    · obtain ⟨hp,hf⟩ := hh b x h
      refine .mul (.const _) (hf.comp (.add (.const _) (.smul .id (.const _))) ?_)
      intro t ht
      rw [mem_disc, sub_zero] at ht
      rw [mem_disc, add_sub_cancel_left]
      simpa only [sub_add_cancel] using ht.smul_price hp
  · intro n j
    refine field_eq (coeff n j) (fun b x => ?_)
    by_cases h : m b x = 0
    · simp only [h, zero_mul, iterZ_const_zero]
    · rw [mul_comm (∏ _, _) _, ← mul_assoc]
      congr 1
      exact (((hh b x h).2.at_disc mem_disc_self).iterZ_linear (LinearMap.mulLeft K _) n _).symm

end

variable {r s : ℝ} {v : β → (ρ → K) × Coord K → Coord K}

theorem nudge_coord (hv : p.Nudge P s v) (j : Cart.Index (Coord K)) :
    p.Allows P (fun b z => (Cart.coord (v b z) j : KC)) := by
  rcases j with j | _
  · exact hv.fst j.1
  · exact hv.snd

include S in
theorem Station.nudge_patch (hv : p.Nudge P s v) (n : ℕ) :
    ∃ g : β → Spec × Coord K → Coord K,
      (∀ b, Lifts (g b)) ∧ ∀ b z, mask p n b z ≠ 0 → g b z = v b z := by
  choose a ha ea using fun i => S.patch n (hv.fst i)
  obtain ⟨f,hf,ef⟩ := S.patch n hv.snd
  exact ⟨fun b z => ((fun i => a i b z), f b z),
    fun b => .pair (.pi (fun i => ha i b)) (hf b),
    fun b z h => Prod.ext (funext (fun i => ea i b z h)) (ef b z h)⟩

namespace Seat
include T

theorem shift (hr : r < s) (hv : p.Nudge P s v) (hy : p.Admits V Y) (hg : Good Y)
    (hh : ∀ ⦃b t a⦄, Visible ((p.chart b t).light a) →
      ∀ θ, Hol (fun y => Y b (θ,t,y)) (disc r a)) :
    p.Admits V (fun b z => Y b (z.1,z.2.1,z.2.2 + v b z.2)) := by
  refine of_crop (fun k => (masked_shift T.stable hr
    (F := fun b z y => Y b (z.1,z.2.1,y))
    (m := fun b z => mask p k b z.2)
    (u := fun _ z => z.2.2)
    (v := fun b z => v b z.2)
    (fun _ _ e => ⟨hv.price ⟨k,e⟩, hh ⟨k,e⟩ _⟩) ?_ ?_).2)
  · obtain ⟨g,lg,eqn⟩ := T.nudge_patch hv k
    intro b
    have u : Lifts (@id (Cabin ι ρ × K)) := .id
    have a := u.fst.snd.snd.add (u.snd.smul (u.fst.snd.post (lg b)))
    have f := (u.fst.fst.pair (u.fst.snd.fst.pair a)).post (hg b)
    refine ((u.fst.snd.post (T.mask_good k b)).mul f).congr (fun z _ => ?_)
    dsimp only [id]
    by_cases e : mask p k b z.1.2 = 0
    · rw [e, zero_mul, zero_mul]
    · rw [eqn _ _ e]
  · intro n j
    exact T.crop k (T.mul (T.prod _ (fun i => nudge_coord hv (j i))) (T.iter hy n _))

theorem path : p.Path P V where
  shows := T.shows
  stable := T.stable
  mul := T.mul
  diff := T.diff
  diff_slope := T.diff_slope
  shift := T.shift

end Seat

include S in
theorem Station.access : p.Access P where
  marked := S.install.pad
  shows := S.shows
  stable := S.stable
  diff := S.diff
  shape _ h := S.shape h
  velocity := S.velocity
  shift hr hv hy hg hh :=
    admit_quiet.mp (S.quiet.shift hr hv (admit_quiet.mpr hy)
      (normal_loft.good hg) (fun _ _ _ e _ => hh e))

end

/-! ## Gap kernels and regularity

Keep the coordinate frame (affine or slope) fixed through a move.
To do this:

* Substitute for the child slope; write its coordinate as
  parent coordinate plus increment.
* For an increment relevant anywhere we have price control relative
  to kernel scale, since the map to slope has controlled inverse.
* Thus at fixed increment **the kernel has width independent of
  kernel scale**. Use secants and hence Schwarz on the gap.
* Conclude by hull stability; translation (in this frame) doesn't
  lose width on the child profile.

These tools work also with extra coordinates and with analyticity on
boxes, since the gap only depends on the core coordinates.
-/

section

variable {X R : Type} [Prices X] [Arcs X] [Reps X R]

/-- Regularity test. -/
@[expose] def Sheen (B : X → Set X) (f : X → KC) : Prop :=
  Lifts f ∧ ∀ x, Hol f (B x)

namespace Sheen

variable {f : X → KC}

theorem disc_iff [Sub X] : Sheen (disc w) f ↔ UniformZ w f :=
  ⟨fun ⟨h,g⟩ => ⟨h,g⟩, fun h => ⟨h.lifts, h.hol⟩⟩

variable [AddCommGroup X] [Module K X] [Cart X] [AddCommGroup R] [Module ℝ R]
  [RepsCart X R] [HullTheory]

theorem stable (B : X → Set X) :
    Stable (fun f : β → X → KC => ∀ b, Sheen B (f b)) := by
  have h : Stable (fun f : β → X → KC => Good f ∧ ∀ b x, Hol (f b) (B x)) := by
    refine stable_good.forall_of_and fun b =>
      stable_good.forall_of_and fun x =>
      stable_good.forall_of_and fun _ =>
      stable_good.forall_of_and fun ha =>
      stable_good.forall_of_and fun _ => stable_arc b ha
  exact h.congr fun _ => ⟨fun ⟨l,v⟩ b => ⟨l b, v b⟩,
    fun k => ⟨fun b => (k b).1, fun b => (k b).2⟩⟩

theorem integral [SepTheory] {B : X → Set X} {F : X × K → KC}
    (hl : Lifts F) {q} (hp : ∀ x t, F (x,t) ≠ 0 → Price q t)
    (hh : ∀ t x, Hol (fun y => F (y,t)) (B x)) :
    Sheen B (fun x => ∫ᶻ t, F (x,t)) :=
  (stable B).volume (F := fun (_ : Unit) x t => F (x,t)) (fun _ => hl)
    (fun _ _ => ⟨_, fun x _ => hp x⟩)
    (fun t _ => ⟨(LiftsOn.id.pair (.const t)).post hl, hh t⟩) ()

end Sheen

end

open ChirpPair

abbrev Hub (ρ : Type) := (ρ → K) × Coord K

/-- Signature in a frame. `s` gives slope coordinate; `g` takes slope coordinates. -/
@[expose] def sign (s g : Hub ρ → K) (z : Hub ρ) : K × K :=
  (s z, g (z.1,z.2.1,s z))

@[expose] def advance (z : Hub ρ) (t : K) : Hub ρ := (z.1,z.2.1,z.2.2+t)

/-- Signature gap for increment `t`. -/
@[expose] def deltaSig (s g : Hub ρ → K) (d : K) (z : Hub ρ) (t : K) : K × K :=
  d⁻¹ • (sign s g (advance z t) - sign s g z)

/-- Gap kernel for increment `t`. -/
@[expose] def ripple (s g : Hub ρ → K) (χ : K × K → KC) (d : K) (z : Hub ρ) (t : K) : KC :=
  χ (deltaSig s g d z t)

structure Stamp (w : ℝ) (s g : Hub ρ → K) : Prop where
  nonneg : 0 ≤ w
  reg : UniformZ (w+w) (sign s g)
  forward (z : Hub ρ) (d t) : Price (-w) (t/d) →
    Price (-w + -w) ((s (advance z t) - s z)/d)
  back (z : Hub ρ) (d t) : Price 0 ((s (advance z t) - s z)/d) → Price (-w) (t/d)
  sec_g (v l x y) : Price 0 ((g (v,l,x)-g (v,l,y))/(x-y))

theorem advance_add (z : Hub ρ) (t : K) : advance z t = z + (0,0,t) :=
  Prod.ext (add_zero z.1).symm (Prod.ext (add_zero z.2.1).symm rfl)

theorem lifts_advance : Lifts (Function.uncurry (advance (ρ := ρ))) := by
  have u : Lifts (@id (Hub ρ × K)) := .id
  exact .pair u.fst.fst (.pair u.fst.snd.fst (u.fst.snd.snd.add u.snd))

private theorem scaled {x y d : K} {a b : ℝ} (f : K → K)
    (h : Price a ((f x - f y)/(x-y))) (k : Price b ((x-y)/d)) :
    Price (a+b) ((f x - f y)/d) := by
  by_cases e : x = y
  · rw [e, sub_self, zero_div]; exact .zero
  simpa only [← mul_div_assoc, div_mul_cancel₀ _ (sub_ne_zero.mpr e)] using h.mul k

namespace Stamp
variable {s g : Hub ρ → K} (S : Stamp w s g)
variable {H r : ℝ} {χ : K × K → KC} (D : Disk H χ) {d t : K}
include S

theorem price (z : Hub ρ) (ht : Price (-w) (t/d)) :
    Price (-w + -w) (deltaSig s g d z t) := by
  have h := S.forward z d t ht
  have k := scaled (fun y => g (z.1,z.2.1,y)) (S.sec_g z.1 z.2.1 ..) h
  rw [div_eq_inv_mul] at h
  rw [div_eq_inv_mul, zero_add] at k
  exact without_expected_type h.pair k

include D

theorem support {z} (e : ripple s g χ d z t ≠ 0) : Price (-w) (t/d) := by
  apply S.back z
  rw [div_eq_inv_mul]
  have h := D.support (p := deltaSig s g d z t) e
  exact without_expected_type (Price.ofNat 2).of_abs_le (h.trans (le_abs_self _))

theorem lifts (d : K) : Lifts (Function.uncurry (ripple s g χ d)) := by
  have u : Lifts (@id (Hub ρ × K)) := .id
  exact ((LiftsOn.const d⁻¹).smul ((lifts_advance.post S.reg.lifts).sub
    (u.fst.post S.reg.lifts))).post D.uniform.lifts

variable [Finite ρ] [ArcTheory]

theorem slice (h₀ : 0 ≤ H) (hr : H+4*w ≤ r) (d t) :
    UniformZ r (fun z => ripple s g χ d z t) := by
  by_cases h : Price (-w) (t/d)
  · let Δ (z) := deltaSig s g d z t
    have u : UniformZ (w+w) Δ := by
      simp only [Δ, deltaSig, advance_add]
      exact .ksmul (.const _) ((S.reg.translate _).sub' S.reg)
    refine without_expected_type D.uniform.comp
      (u.mono' (show w+w ≤ r by linarith only [hr,h₀,S.nonneg])) (fun z y hy => ?_)
    exact mem_disc.mpr ((u.high_sub (fun _ => S.price _ h) (mem_disc.mp hy)).mono
      (by linarith only [hr]))
  · have eqn (z) : ripple s g χ d z t = 0 :=
      not_ne_iff.mp (fun e => h (S.support D e))
    simp only [eqn]
    exact .const _

/-- Gap integral preserves regularity. Allow extra variables and
more general boxes; `u` projects to core coordinates, `v` is typically
translation in the increment coordinate. -/
theorem sheen
    {X R : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
    [Reps X R] [AddCommGroup R] [Module ℝ R] [RepsCart X R]
    [HullTheory] [SepTheory] {B : X → Set X}
    {u : X → Hub ρ} {v : X → K → X} {F : X → KC}
    (hd : d ≠ 0) (h₀ : 0 ≤ H) (hr : H+4*w ≤ r)
    (lu : Lifts u) (hu : ∀ x, Hol u (B x))
    (mu : ∀ x, Set.MapsTo u (B x) (disc r (u x)))
    (lv : Lifts (Function.uncurry v)) (hv : ∀ x t, Hol (fun y => v y t) (B x))
    (mv : ∀ x t, Set.MapsTo (fun y => v y t) (B x) (B (v x t)))
    (hf : Sheen B F) :
    Sheen B (fun x => ∫ᶻ t, ripple s g χ d (u x) t * F (v x t)) := by
  obtain ⟨q,hq⟩ := exists_price d
  refine Sheen.integral (F := fun (z : X × K) =>
    ripple s g χ d (u z.1) z.2 * F (v z.1 z.2)) (q := -w+q) ?_ ?_ ?_
  · exact .mul (((LiftsOn.id.fst.post lu).pair LiftsOn.id.snd).post (S.lifts D d))
      (lv.post hf.1)
  · intro x t e
    simpa only [div_mul_cancel₀ _ hd] using (S.support D (left_ne_zero_of_mul e)).mul hq
  · intro t x
    exact .mul (((S.slice D h₀ hr d t).hol _).comp (hu x) (mu x))
      ((hf.2 _).comp (hv x t) (mv x t))

theorem uniform [HullTheory] [SepTheory] (hd : d ≠ 0) (h₀ : 0 ≤ H) (hr : H+4*w ≤ r)
    {F} (hf : UniformZ r F) :
    UniformZ r (fun z => ∫ᶻ t, ripple s g χ d z t * F (advance z t)) := by
  refine Sheen.disc_iff.mp (S.sheen D hd h₀ hr .id (fun _ => .id) (fun _ _ => id)
    lifts_advance ?_ ?_ (Sheen.disc_iff.mpr hf))
  · intro x t
    simp only [advance_add]
    exact .add .id (.const _)
  · intro x t y h
    beta_reduce
    rw [advance_add, advance_add, mem_disc, add_sub_add_right_eq_sub]
    exact h

end Stamp

/-! ### Changing the integration variable -/

section

variable [IntegrationTheory]
variable {H : ℝ} {χ : K × K → KC} {d : K} {g : K → K} {f : K → KC}
variable (D : Disk H χ) (hd : 0 < d) (hg : Lifts g) (hf : Lifts f)
include D hd hg hf

private theorem edge_integrable (x) :
    IntegrableZ (fun y => kernel g χ d x y * f y) volumeZ := by
  have u : Lifts (sig g) := .pair .id hg
  have v : Lifts (gap g d x) := .smul (.const _) (u.sub (.const _))
  apply ((v.post D.uniform.lifts).mul hf).integrable_volumeZ
  obtain ⟨p,hp⟩ := exists_price (2*d + |x|)
  refine ⟨p, fun y e => hp.of_abs_le (le_trans ?_ (le_abs_self _))⟩
  have h := D.bound (g := g) (x := x) hd (left_ne_zero_of_mul e)
  simpa only [sub_add_cancel] using (abs_add_le (y-x) x).trans (add_le_add h le_rfl)

theorem edge_change {j j' : K → K} (lj : Lifts j) (lj' : Lifts j')
    (m : StrictMono j) (s : Function.Surjective j) (h : ∀ y, HasDifZ j y 1 (j' y)) (z) :
    edge g χ d (j z) f =
      ∫ᶻ t, kernel g χ d (j z) (j (z+t)) * ((j' (z+t) : KC) * f (j (z+t))) := by
  have l : Lifts (fun t => z+t) := .add (.const _) .id
  have sy (y) : ∃ t, z+t = y := ⟨_, add_sub_cancel z y⟩
  have hdif (t) : HasDifZ (fun t => j (z+t)) t 1 (j' (z+t)) := by
    have a := (HasDifZ.const z).add (HasDifZ.id (x := t) (v := 1))
    simpa only [zero_add, one_smul] using (h (z+t)).comp_k (g := fun t => z+t) a
  refine (volumeZ_subst (g := fun t => j (z+t)) (edge_integrable D hd hg hf (j z))
    (m.comp (strictMono_id.const_add z)) (s.comp (f := fun t => z+t) sy)
    (l.post lj) (l.post lj') hdif).symm.trans (integralZ_congr' fun t _ => ?_)
  rw [KC.smul_def, mul_left_comm]

theorem edge_translate (z) :
    edge g χ d z f = ∫ᶻ t, kernel g χ d z (z+t) * f (z+t) := by
  simpa only [KC.ofK_one, one_mul] using
    edge_change D hd hg hf .id (.const 1) strictMono_id (fun y => ⟨y,rfl⟩) (fun _ => .id) z

end

/-! ### Signature regularity from the warp -/

-- Throughout palette calculations we fix the common analytic assumptions.
-- Some individual steps may need fewer.

set_option linter.unusedSectionVars false
variable [Finite ρ] [ArcTheory] [ElemTheory] [IntegrationTheory] [TransferTheory] [FilterTheory]
variable [HullTheory] [SepTheory]

@[expose] def sField (p : Palette β ρ) (b : β) (z : Hub ρ) : K := (p.warp b z.1).slope z.2
@[expose] def gField (p : Palette β ρ) (b : β) (z : Hub ρ) : K := (p.warp b z.1).g z.2

namespace Scope
variable {p : Palette β ρ} (Q : Scope w η cost p)
include Q

/-- Stamp in slope coordinates. -/
theorem slopeStamp (b) : Stamp w (fun z => z.2.2) (gField p b) where
  nonneg := Q.nonneg
  reg := .pair (.snd (.snd .id)) ((Q.warp b).g.mono' Q.double)
  forward z d t h := by
    simp only [advance, add_sub_cancel_left]
    exact h.mono (by linarith only [Q.nonneg])
  back z d t h := by
    simp only [advance, add_sub_cancel_left] at h
    exact h.mono (neg_nonpos.mpr Q.nonneg)
  sec_g := (Q.warp b).sec_g

/-- Stamp in affine coordinates. -/
theorem stamp (b) : Stamp w (sField p b) (gField p b) where
  nonneg := Q.nonneg
  reg := .pair ((Q.warp b).slope.mono' Q.double) (Q.bend b (Q.warp b).g)
  forward := by
    rintro ⟨v,l,x⟩ d t h
    exact scaled (fun y => (p.warp b v).slope (l,y))
      (((Q.wv b).rich v).sec_slope l (x+t) x) (by rwa [add_sub_cancel_left])
  back := by
    rintro ⟨v,l,x⟩ d t h
    dsimp only [sField, advance] at h
    have r := (Q.wv b).rich v
    simpa only [r.aff_slope, add_sub_cancel_left, add_zero] using
      scaled (fun y => (p.warp b v).aff (l,y)) (r.sec_aff l _ _) h
  sec_g := (Q.warp b).sec_g

/-! ### The affine-frame estimate -/

variable {r : ℝ} {b : β} {m : Move}

/-- Regularity of an edge in affine frame (both input and output);
one price for gap kernels, no further fee on the input. -/
theorem affine_edge {f : Hub ρ → KC} (hf : UniformZ r f)
    (hm : m.Legal p.band) (hr : p.band+4*w ≤ r) (b) :
    UniformZ r (fun z : Hub ρ =>
      let u := p.warp b z.1
      edge (fun y => u.g (z.2.1,y)) m.kernel m.scale (u.slope z.2)
        (fun y => f (z.1,u.unbend (z.2.1,y)))) := by
  let j (z : Hub ρ) := difZ (p.warp b z.1).slope z.2 (0,1)
  have dj : UniformZ r j := (uniform_second (Q.warp b).slope (0,1)).mono'
    (by linarith only [Q.band, Q.nonneg, hr])
  have h := (Q.stamp b).uniform hm.disk hm.scale.ne' Q.band hr (dj.ofK.mul' hf)
  refine (congrArg (UniformZ r) (funext ?_)).mpr h
  rintro ⟨v,l,x⟩
  dsimp only
  have R := (Q.wv b).rich v
  have u := R.slope.fix_fst l
  refine (edge_change hm.disk hm.scale (R.g.fix_fst l).lifts ?_ u.lifts
    ((dj.fix_fst v).fix_fst l).lifts (R.strictMono_slope l)
    (fun y => ⟨_, R.slope_aff l y⟩) ?_ x).trans ?_
  · exact ((LiftsOn.const v).pair ((LiftsOn.const l).pair
      (R.aff.fix_fst l).lifts)).post hf.lifts
  · intro y
    simpa only [dif_second] using (u.holAt y).hasDifZ 1
  · simp only [Warp.unbend, R.aff_slope]
    rfl

variable {f : Ground β ρ}

theorem onChart (hm : m.Legal p.band) (hr : p.band+4*w ≤ r)
    (hf : UniformZ r (p.pull m.child f b)) :
    UniformZ r (fun z : Hub ρ =>
      m.onChart (p.rule b z.1) (fun x => f b (z.1,x)) z.2) := by
  have h := (Q.bend b (Q.limit_mask b m.side m.guard)).mono'
    (show w+w ≤ r by linarith only [hr,Q.band,Q.nonneg])
  refine (congrArg (UniformZ r) (funext ?_)).mpr (Q.affine_edge (h.mul' hf) hm hr b)
  intro z
  dsimp only [Move.onChart, Move.slope, Ruling.weight, Palette.pull, Chart.pull]
  refine edge_congr (fun y _ => ?_)
  rw [((Q.warp b).legal _).bend_unbend, mul_comm (flare m.child _), mul_assoc]
  rfl

/-- On a move, return regularity in space as well as in this chart. -/
theorem regular_act (hm : m.Legal p.band) (hr : p.band+4*w ≤ r)
    (hf : UniformZ r (p.pull m.child f b)) :
    UniformZ (r+η) (p.act m f b) ∧
    ∀ n, UniformZ r (p.pull n (p.act m f) b) := by
  have h := Q.onChart hm hr hf
  have hr' : w ≤ r := by linarith only [hr,Q.band,Q.nonneg]
  constructor
  · exact without_expected_type (Q.cv b).descend hr' h.lifts
      (fun _ _ _ => h.hol _)
      (fun v _ _ _ e => (Q.M b v).move e m _) m.root
  · intro n
    have k (i) := ((Q.L b).light_mask i).mono' hr'
    refine (congrArg (UniformZ r) (funext ?_)).mpr ((k n).mul' ((k m.root).mul' h))
    intro z
    dsimp only [Palette.pull, Chart.pull, Palette.act, Palette.chart]
    by_cases e : flare n ((p.rule b z.1).chart.light z.2) = 0
    · rw [e, zero_mul, zero_mul]
    · rw [(Q.M b z.1).move_pos (visible_pos ⟨n,e⟩)]

/-! ## Terminal width test

Recall (`Broad`) that the test combines spatial regularity
with regularity of pulls in a specific frame, at a slightly
better-width requirement. We can differentiate and move
keeping this combination, and when we switch frames we
just use spatial regularity and spend part of a width budget.
-/

omit Q in
theorem space_dx (hf : UniformZ r (f b)) (i) : UniformZ r (Ground.dx i f b) :=
  uniform_second hf _

/-- Transfer spatial differentiation to work in the chart's frame. -/
theorem pull_dx (hr : w+η ≤ r) (hf : UniformZ (r+η) (f b))
    (hp : ∀ n, UniformZ r (p.pull n f b)) (i) :
    ∀ n, UniformZ r (p.pull n (Ground.dx i f) b) := by
  have le : w ≤ r := (le_add_of_nonneg_right Q.fee).trans hr
  have S := Q.L b
  refine (S.ascend_local le (space_dx hf i).lifts).mpr (fun z hz => ?_)
  have h := (S.ascend_local le hf.lifts).mp hp z hz
  have k := (S.hol_embark le_rfl z ((Q.inverse b (Pi.single i 1)).hol _) hz).mono (disc_anti hr)
  refine ((h.hol_difZ (.disc ..)).comp (.pair .id (.pair (.const 0) k))
    (fun _ e => ⟨e,Set.mem_univ _⟩)).congr ?_
  rintro ⟨v,a⟩ e
  have ha := visible_pos (visible_disc hz (S.light_disc (disc_anti le e)))
  have R := S.rich v
  dsimp only [Chart.embark, Ground.dx]
  rw [← dif_second]
  dsimp only
  rw [((hf.fix_fst v).holAt _).difZ_comp (R.pos.holAt _), R.pos_inv ha]

omit Q in
theorem pull_mul {g : Ground β ρ} (hf : ∀ n, UniformZ r (p.pull n f b))
    (hg : ∀ n, UniformZ r (p.pull n g b)) (n) :
    UniformZ r (p.pull n (f*g) b) := by
  refine (congrArg (UniformZ r) (funext ?_)).mpr ((hf n).mul' (hg (n+1)))
  intro z
  dsimp only [Palette.pull, Chart.pull, Pi.mul_apply]
  by_cases e : flare n ((p.chart b z.1).light z.2) = 0
  · rw [e, zero_mul, zero_mul, zero_mul]
  · rw [marker_next e, one_mul, mul_assoc]

end Scope

abbrev Stock (R w η : ℝ) {C : Type} (p : C → Palette β ρ) := Broad.Ready R w η p

namespace Stock

variable {C : Type} [LinearOrder C] [Finite C] {N : ℕ}
variable {p : C → Palette β ρ} {R : ℝ} (S : Stock R w η p)
variable {t u : Ticket C N} {f g : Ground β ρ}
include S

theorem Q (i) : Scope w η w (p i) := S.quality i

theorem res (t : Ticket C N) : 16*w ≤ t.rate R η :=
  S.budget.trans (le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg (by norm_num) S.nonneg) (by positivity)))

theorem res' (t : Ticket C N) : w ≤ t.rate R η := by
  linarith only [S.res t, S.nonneg, S.le]

theorem mono (l : t ≤ u) (hf : Broad R η p t f) : Broad R η p u f := by
  rcases l.eq_or_lt with rfl | lt
  · exact hf
  have h : t.rate R η + η + η ≤ u.rate R η := by
    unfold Ticket.rate
    have e : (t.mass : ℝ)+1 ≤ u.mass := by exact_mod_cast Ticket.mass_lt lt
    linarith only [mul_le_mul_of_nonneg_left e S.nonneg]
  refine ⟨fun b => (hf.space b).mono' (by linarith only [h,S.nonneg]), fun {i} _ n b => ?_⟩
  exact (((S.Q i).cv b).ascend
    ((S.res' t).trans (le_add_of_nonneg_right S.nonneg)) (hf.space b) n).mono' h

theorem one : Broad R η p t 1 where
  space _ := .const 1
  active {i} _ n b :=
    (congrArg (UniformZ (t.rate R η)) (funext (fun _ => mul_one _))).mpr
      ((((S.Q i).L b).light_mask n).mono' (S.res' t))

omit S in
theorem mul (hf : Broad R η p t f) (hg : Broad R η p t g) : Broad R η p t (f*g) where
  space b := (hf.space b).mul' (hg.space b)
  active h n b := Scope.pull_mul (fun k => hf.active h k b) (fun k => hg.active h k b) n

theorem dx (hf : Broad R η p t f) (j) : Broad R η p t (Ground.dx j f) where
  space b := Scope.space_dx (hf.space b) j
  active {i} h n b := (S.Q i).pull_dx (by linarith only [S.res t,S.nonneg,S.le])
    (hf.space b) (fun k => hf.active h k b) j n

/-- Free movement for a ticket already budgeting for this color's frame. -/
theorem free {i m} (a : t.Active i) (hm : Move.Legal (p i).band m) (hf : Broad R η p t f) :
    Broad R η p t ((p i).act m f) := by
  have hr : (p i).band + 4*w ≤ t.rate R η := by
    linarith only [S.band i, S.res t, S.nonneg, S.le]
  have h (b) := (S.Q i).regular_act hm hr (hf.active a _ b)
  refine ⟨fun b => (h b).1, ?_⟩
  intro j aj n b
  rw [aj.unique a]
  exact (h b).2 n

theorem stable : Stable (Broad R η p t) := by
  let A (f : Ground β ρ) := ∀ b, UniformZ (t.rate R η + η) (f b)
  have s : Stable A := stable_uniform _
  have h : Stable (fun f => A f ∧ ∀ i, t.Active i →
      ∀ n b, UniformZ (t.rate R η) ((p i).pull n f b)) :=
    s.forall_of_and fun i => s.forall_of_and fun _ => s.forall_of_and fun n =>
      s.comap (stable_uniform _) (((S.Q i).pull_normal n).on s)
  exact h.congr fun _ => ⟨fun ⟨x,y⟩ => ⟨x,y _⟩, fun f => ⟨f.space,fun _ => f.active⟩⟩

theorem theory {D : Set (MI σ)} (d : MI.Down D) (N) :
    GroundTheory D p (fun t : Ticket C N => fun _ => Broad R η p t) where
  alg _ := ⟨d, fun _ => S.stable, S.one, fun _ => mul⟩
  dx _ := S.dx
  mono h _ := S.mono h
  edge e hm _ hf := S.mono (Ticket.step_le _ _) (S.free e.active_step hm hf)

end Stock

end

section
open ZoomCalc Hull

theorem provideChart [HullTheory] [SepTheory]
    [ArcTheory] [ElemTheory] [IntegrationTheory] [TransferTheory] [FilterTheory] :
    ChartTheory where
  visible_iff := visible_real
  flare_one := marker_one
  flare_nonzero := marker_nonzero
  flare_price := marker_price
  flare_uniform := marker_uniform
  chartVision q _ hη := Lens.vision ⟨q, hη⟩
  warpVision q hw _ := Prism.vision ⟨q, hw⟩
  vision := Scope.vision
  apply_band h s _ := apply_band h s
  access q b i := Station.access ⟨q,b,i⟩
  path q b i c := Seat.path ⟨⟨q,b,i⟩,c⟩
  spread e dx h _ hy := spread e dx h hy
  theory q d := Stock.theory q d

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.DSL.Glass.provideChart

end

/-!
# Building retarded chart profiles

Discharge `DSL.RetTheory`. The *Ret* class for the chirp-pairing theorem
consists of slope-coordinate profiles which are

* lifted and holomorphic on specified discs in all variables
  (a box: the width for the strip offset may differ),
* in the grammar on each offset slice, in chart coordinates
  (matching upon each light crop).

All geometric coefficients we need are in the class; a slope-gap
integral with child fence preserves it.
-/

section
open ZoomCalc Filter Hull
open scoped ZoomCalc.Fast Cache

variable [Zoom]
variable {α β σ ρ : Type} {ι : α → Type}
variable {w η cost : ℝ}
local notation "Spec" => (ρ → K)

open ChirpPair

/-! ## Tent boxes

The variables of our profiles are clocks, spectators, offset, launch, slope.
Their box has two widths: one for offset, one for all else.
-/

abbrev SitePt (ι : α → Type) (ρ : Type) := OnePt (Tent ι ρ)

@[expose] def core (z : SitePt ι ρ) : Hub ρ := (Tent.noOffset z).2

theorem core_lifts : Lifts (core (ι := ι) (ρ := ρ)) := by
  have h : Lifts (@id (SitePt ι ρ)) := .id
  exact .pair h.fst.snd.fst (.pair h.fst.snd.snd.snd h.snd)

theorem core_hol {s : Set (SitePt ι ρ)} : Hol core s := by
  have h : Hol id s := .id
  exact .pair h.fst.snd.fst (.pair h.fst.snd.snd.snd h.snd)

theorem core_maps {r u} (x : SitePt ι ρ) :
    Set.MapsTo core (Tent.box r u x) (disc r (core x)) :=
  fun _ hy => without_expected_type (mem_disc.mp hy.1).snd

variable {r u U W : ℝ}

theorem box_disc (h : u ≤ r) (x : SitePt ι ρ) :
    disc r x ⊆ Tent.box r u x := by
  intro y hy
  have v := mem_disc.mp hy
  exact ⟨without_expected_type v.fst.fst.pair
    (v.fst.snd.fst.pair (v.fst.snd.snd.snd.pair v.snd)),
    without_expected_type v.fst.snd.snd.fst.mono h⟩

theorem box_translate (v x : SitePt ι ρ) :
    Set.MapsTo (fun z => z + v) (Tent.box r u x) (Tent.box r u (x+v)) := by
  intro z hz
  constructor
  · change Tent.noOffset z + Tent.noOffset v ∈ disc r (Tent.noOffset x + Tent.noOffset v)
    rw [mem_disc, add_sub_add_right_eq_sub]
    exact hz.1
  · change z.1.2.2.1 + v.1.2.2.1 ∈ disc u (x.1.2.2.1 + v.1.2.2.1)
    rw [mem_disc, add_sub_add_right_eq_sub]
    exact hz.2

theorem box_wide (h : u ≤ r) (x : SitePt ι ρ) :
    WideZ (Tent.box r u x) := by
  refine ⟨r, fun y hy z hz => ?_⟩
  have k := box_disc h y hz
  exact ⟨disc_subset hy.1 k.1, disc_subset hy.2 k.2⟩

private theorem dif_translate
    {X R : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
    [Reps X R] [AddCommGroup R] [Module ℝ R] [RepsCart X R]
    [SepTheory] {P : (β → X → KC) → Prop} (S : Stable P)
    {F : β → X → KC} (reg : ∀ b, UniformZ r (F b)) (v : X)
    (tr : ∀ t : K, P (fun b x => F b (x+t • v))) :
    P (fun b x => difZ (F b) x v) := by
  obtain ⟨s,hs⟩ := exists_price v
  refine field_eq (S.taylor_coeff (F := fun b x t => F b (x+t • v))
    (h := r-s) ?_ ?_ (fun t _ => tr t) 1) (fun b x => ?_)
  · exact fun b => (LiftsOn.id.fst.add (LiftsOn.id.snd.smul
      (.const v))).post (reg b).lifts
  · intro b x
    refine ((reg b).hol x).comp (.add (.const x) (.smul .id (.const v))) ?_
    intro t ht
    simp only [mem_disc, add_sub_cancel_left]
    simpa only [sub_zero, sub_add_cancel] using (mem_disc.mp ht).smul_price hs
  · rw [iterZ_line, iterZ_one]

/-! ## The retarded ring -/

-- Throughout profile calculations fix common analytic assumptions;
-- some individual steps may need fewer.

set_option linter.unusedSectionVars false
variable [Finite ρ] [ArcTheory] [ElemTheory] [IntegrationTheory] [TransferTheory] [FilterTheory]
variable [HullTheory] [SepTheory]
variable [LinearOrder α] [Finite α] [∀ a, Finite (ι a)]

structure Camp (w η cost W r u U : ℝ) (p : Palette β ρ)
    (A : Ground β ρ → Prop) (leg : β → Spec → Coord K → K)
    (D : Set (MI σ)) (s : Set α) (G : Grammar σ β ι ρ) : Prop
    extends p.Ready A leg w η cost W r u U, p.Active A D s G

namespace Camp

variable {p : Palette β ρ} {A : Ground β ρ → Prop} {leg : β → (ρ → K) → Coord K → K}
variable {D : Set (MI σ)} {s : Set α} {G : Grammar σ β ι ρ}
variable (C : Camp w η cost W r u U p A leg D s G)
variable {a : MI σ} {F : FieldOn β (SitePt ι ρ)}
local notation:max "Ret" a:max => Palette.Ret p r u (G a)
include C

theorem Q : Scope w η cost p := C.quality

theorem station : Station w η cost W p A := ⟨C.Q, C.basis, C.installed⟩

theorem seat (ha : a ∈ D) : Seat w η cost W p A (G a) :=
  ⟨C.station, C.sound.stable ha, fun h f => C.sound.coeff_mul ha (C.base h) f,
    C.sound.dx ha, C.hol ha⟩

theorem width_ret (h : Ret a F) (b) : UniformZ r (F b) :=
  ⟨h.good b, fun x => (h.hol b x).mono (box_disc C.offset x)⟩

theorem normal (t) : IsNormal (p.sectionAt (ι := ι) t) := by
  refine normal_pull id (u := fun b (z : Cabin ι ρ) =>
    ((z.1,z.2.1,t,z.2.2.1), sField p b z.2)) ?_
  have i : Lifts (@id (Cabin ι ρ)) := .id
  exact fun b => (i.fst.pair (i.snd.fst.pair ((LiftsOn.const t).pair i.snd.snd.fst))).pair
    (i.snd.post (C.Q.warp b).slope.lifts)

theorem stable (ha : a ∈ D) : Stable (Ret a) := by
  have k := Sheen.stable (β := β) (X := SitePt ι ρ) (Tent.box r u)
  refine (k.forall_of_and (P' := fun t f =>
    Good (p.sectionAt t f) ∧ p.Admits (G a) (p.sectionAt t f))
    (fun t => k.comap (C.seat ha).stable ((C.normal t).on k))).congr ?_
  exact fun f => ⟨fun ⟨l,g⟩ => ⟨fun b => (l b).1, fun b => (l b).2, fun t => (g t).2⟩,
    fun h => ⟨fun b => ⟨h.good b, h.hol b⟩, fun t => ⟨(C.normal t).good h.good, h.admits t⟩⟩⟩

theorem alg : Alg D (fun a => Ret a) where
  down := C.sound.down
  stable := C.stable
  one := {
    good := fun _ => .const 1
    hol := fun _ _ => .const 1
    admits := fun _ _ => ⟨1,C.sound.one,fun _ _ _ _ _ => rfl⟩ }
  mul ha h g := {
    good := fun b => (h.good b).mul (g.good b)
    hol := fun b x => (h.hol b x).mul (g.hol b x)
    admits := by
      intro t n
      obtain ⟨y, hy, e⟩ := h.admits t n
      obtain ⟨z, hz, k⟩ := g.admits t n
      exact ⟨_, C.sound.mul ha hy hz, fun b θ v x hx =>
        congrArg₂ (· * ·) (e b θ v x hx) (k b θ v x hx)⟩ }

/-! ## Derivatives

* Offset derivatives: translations preserve the class, so we
  can take Taylor coefficients into the stable space.
* Launch/slope derivatives: after fixing offset, the admission
  calculus handles these even with the coordinate change to slope.
-/

@[expose] def offsetVec (d : K) : SitePt ι ρ := ((0,0,d,0),0)
@[expose] def coordVec (v : Coord K) : SitePt ι ρ := ((0,0,0,v.1),v.2)

theorem translate (h : Ret a F) (d) : Ret a (fun b z => F b (z + offsetVec d)) where
  good b := (LiftsOn.id.add (.const _)).post (h.good b)
  hol b x := (h.hol b _).comp (.add .id (.const _)) (box_translate _ x)
  admits t := by
    refine field_eq (h.admits (t+d)) (fun b z => ?_)
    simp only [Palette.sectionAt, offsetVec, Prod.mk_add_mk, add_zero]

theorem dif_offset (ha : a ∈ D) (h : Ret a F) (d) :
    Ret a (fun b z => difZ (F b) z (offsetVec d)) := by
  refine dif_translate (C.stable ha) (C.width_ret h) (offsetVec d) (fun t => ?_)
  have e : t • offsetVec (ι := ι) (ρ := ρ) d = offsetVec (t • d) := by
    simp only [offsetVec, Prod.smul_mk, smul_zero]
  rw [e]
  exact C.translate h _

@[expose] def slot (θ : Clocks ι) (s : ρ → K) (t : K) (x : Coord K) : SitePt ι ρ :=
  ((θ,s,t,x.1),x.2)

theorem dif_coord (ha : a ∈ D) (h : Ret a F) (v) :
    Ret a (fun b z => difZ (F b) z (coordVec v)) where
  good b := ((C.width_ret h b).difZ_dir _).lifts
  hol b x := (h.hol b x).hol_difZ_const (box_wide C.offset x) _
  admits t := by
    refine field_eq ((C.seat ha).diff_slope
      (Y := fun b z => F b (slot z.1 z.2.1 t z.2.2)) (h.admits t) v) ?_
    intro b z
    let x := (p.warp b z.2.1).bend z.2.2
    have d : HasDifZ (slot z.1 z.2.1 t) x v (coordVec v) :=
      .pair (.pair (.const _) (.pair (.const _) (.pair (.const _) (.fst .id)))) (.snd .id)
    exact without_expected_type (d.comp ((C.width_ret h b).holAt _)).difZ

theorem dif (ha : a ∈ D) (h : Ret a F) {v : SitePt ι ρ} (hv : v.1 ∈ Palette.dirs) :
    Ret a (fun b z => difZ (F b) z v) := by
  obtain ⟨⟨θ,σ,d,l⟩,y⟩ := v
  change θ = 0 ∧ σ = 0 at hv
  obtain ⟨rfl,rfl⟩ := hv
  refine field_eq ((C.stable ha).add (C.dif_offset ha h d) (C.dif_coord ha h (l,y)))
    (fun b z => ?_)
  rw [Pi.add_apply, Pi.add_apply, ← ((C.width_ret h b).holAt z).difZ_dir_add]
  simp [offsetVec, coordVec]

/-! ## Geometric coefficients -/

theorem rich (b v) : Warp.Rich w cost (p.chart b v) (p.warp b v) :=
  (C.Q.wv b).rich v

theorem room : p.band + cost + 4*w ≤ r := by
  linarith only [C.width, C.Q.band, C.Q.cost_nonneg, C.Q.nonneg]

theorem gapRoom : p.band + 4*w ≤ r := by
  linarith only [C.room, C.Q.cost_nonneg]

theorem double : w + w ≤ r := by
  linarith only [C.gapRoom, C.Q.band, C.Q.nonneg]

theorem single : w ≤ r := C.Q.double.trans C.double

theorem geometry (Y : Coat β ρ) {v} (hv : v ≤ r) (hy : ∀ b, UniformZ v (Y b))
    (m : p.Allows A (fun b z => Y b (z.1,(p.warp b z.1).bend z.2))) :
    Ret 0 (fun b z => Y b (core z)) where
  good b := core_lifts.post (hy b).lifts
  hol b x := (((hy b).mono' hv).hol _).comp core_hol (core_maps x)
  admits _ := Palette.Admits.inert m (fun _ => C.base)

@[expose] def lamp (p : Palette β ρ) (n : ℕ) : Coat β ρ :=
  fun b z => mask p n b (z.1,(p.warp b z.1).unbend z.2)

theorem light (n : ℕ) : Ret 0 (fun b z => lamp p n b (core z)) := by
  refine C.geometry (lamp p n) C.double
    (fun b => C.Q.unbend b ((C.Q.L b).light_mask n)) ?_
  refine field_eq (C.station.allows_mask n) (fun b z => ?_)
  simp only [lamp, (C.rich b z.1).toLegal.unbend_bend]

theorem fence (s n) : Ret 0 (p.fence s n) :=
  without_expected_type C.alg.coeffs.mul (C.light n) (C.geometry _ C.single
    (fun b => C.Q.limit_mask b s n) (C.installed.limit s n))

theorem ret_g : Ret 0 (fun b z => gField p b (core z)) :=
  C.geometry (fun b z => gField p b z) C.single (fun b => (C.Q.warp b).g.ofK)
    C.installed.g

theorem ret_L : Ret 0 (fun b z => Palette.onTent leg b z) :=
  C.geometry (fun b z => leg b z.1 z.2) C.single (fun b => (C.L b).ofK) C.L_admit

theorem test {χ : K → KC} (h : UniformZ U χ) :
    Ret 0 (fun _ z => χ z.2) := by
  have ub : U ≤ p.band + cost := by linarith only [C.out,C.Q.cost_nonneg]
  refine C.geometry (fun _ z => χ z.2.2) (v := U) ?_ ?_ ?_
  · linarith only [ub,C.room,C.Q.nonneg]
  · exact fun _ => h.comp (.snd (.snd .id)) (fun _ _ m =>
      without_expected_type (mem_disc.mp m).snd.snd)
  · exact C.station.shape C.installed.slope (h.mono' (ub.trans C.probe))

theorem speed {χ : K → KC} (h : UniformZ (p.band + cost) χ) :
    Ret 0 (fun b z => χ ((p.warp b (core z).1).gSlope (core z).2)) := by
  refine C.geometry (fun b z => χ ((p.warp b z.1).gSlope z.2)) le_rfl ?_
    (C.station.shape C.installed.gSlope (h.mono' C.probe))
  intro b
  have u := (C.Q.wv b).gSlope
  refine h.comp (u.mono' C.single) (fun x y hy => ?_)
  exact mem_disc.mpr ((u.high_sub (fun z => (C.rich b z.1).price_gSlope z.2)
    (mem_disc.mp hy)).mono (by linarith only [C.room, C.Q.nonneg]))

theorem g_slope (b v l y) : (p.warp b v).gSlope (l,y) =
    difZ (fun t => (p.warp b v).g (l,t)) y 1 :=
  (dif_second _ _ _ _).symm

theorem legendre (b v l y) : HasDifZ (fun t => leg b v (l,t)) y 1 ((p.warp b v).g (l,y)) := by
  rw [← C.dif_leg]
  have h : UniformZ w (leg b v) := (C.L b).fix_fst v
  have path : HasDifZ (fun t => (l,t)) y 1 (0,1) := .pair (.const _) .id
  exact without_expected_type path.comp (h.holAt _)

/-! ### Turning between fences

To enlarge a source fence on side s, the target (itself fenced on some
side) supplies its own visible light; the s guard propagates from the
source by monotonicity.
-/

omit C in
private theorem flare_larger {n k : ℕ} {x y : K}
    (hn : n ≤ k) (hx : flare n x ≠ 0) (h : x ≤ y) :
    flare (k+1) y = 1 :=
  marker_one ((marker_nonzero hx).le.trans (mul_le_mul
    (pow_le_pow_right₀ one_le_two (Nat.succ_le_succ hn)) h
    (visible_pos ⟨n,hx⟩).le (by positivity)))

theorem limit_le (s : Side) {x y : K} (h : s.sign * (y-x) ≤ 0) (b v l) :
    (p.warp b v).limit s (l,x) ≤ (p.warp b v).limit s (l,y) := by
  cases s
  · exact (C.rich b v).antitone_plus _ (by simpa [Side.sign] using h)
  · exact (C.rich b v).monotone_minus _ (by simpa [Side.sign] using h)

theorem switch {s t n k} {b} {x : Tent ι ρ} {y z}
    (hn : p.fence s n b (x,y) ≠ 0) (hk : p.fence t k b (x,z) ≠ 0)
    (h : s.sign * (z-y) ≤ 0) :
    p.fence s (max n k + 1) b (x,z) = 1 := by
  unfold Palette.fence Ruling.weight at *
  refine Eq.trans ?_ (one_mul _)
  exact congrArg₂ (· * ·)
    (flare_larger (le_max_right ..) (left_ne_zero_of_mul hk) le_rfl)
    (flare_larger (le_max_left ..) (right_ne_zero_of_mul hn) (C.limit_le s h ..))

/-! ## Gap integral

First the box test. Translate the slope integration variable to a
slope **increment**. Now we can integrate slice regularity via
the stamp argument above.
-/

@[expose] def gTent (p : Palette β ρ) (b : β) (z : SitePt ι ρ) : K :=
  gField p b (core z)

variable {χ : K × K → KC} {d : K}

theorem smooth_edge (hf : Ret a F) (h : Disk p.band χ) (hd : 0 < d) (b) :
    Sheen (Tent.box r u) (Request.oneEdge (gTent p) χ d F b) := by
  have eqn : Request.oneEdge (gTent p) χ d F b =
      fun z => ∫ᶻ t, ripple (fun y => y.2.2) (gField p b) χ d (core z) t *
        F b (z+(0,t)) := by
    have g : Lifts (gTent p (ι := ι) b) := core_lifts.post (C.Q.warp b).g.lifts
    funext z
    have j : Lifts (fun y : K => (z.1,y)) := .pair (.const _) .id
    have e (t) : z + (0,t) = (z.1,z.2+t) := Prod.ext (add_zero z.1) rfl
    simp only [e]
    exact without_expected_type edge_translate h hd (j.post g) (j.post (hf.good b)) z.2
  rw [eqn]
  refine (C.Q.slopeStamp b).sheen (v := fun z t => z+(0,t)) h hd.ne'
    C.Q.band C.gapRoom core_lifts (fun _ => core_hol) core_maps
    ?_ ?_ (fun x t => box_translate _ x) ⟨hf.good b,hf.hol b⟩
  · exact .add (.fst .id) (.pair (.const 0) (.snd .id))
  · exact fun _ _ => .add .id (.const _)

/-! ### Admission via a grammar move

At fixed offset, take a witness for the profile at the child fence's
level n. Wherever the weight doesn't vanish, it has to give exactly
the right value. So we can take a palette move of that witness to
witness any given crop of the edge output.
-/

theorem child {t n} {f : Sheet β ι ρ} {b θ v}
    (e : ∀ x, flare n ((p.chart b v).light x) ≠ 0 →
      p.sectionAt t F b (θ,v,x) = f b (θ,v,(p.chart b v).pos x))
    (s) (y : Coord K) :
    (p.fence (ι := ι) s n * F) b (slot θ v t y) =
    (p.rule b v).weight s n n y *
      f b (θ,v,(p.chart b v).pos ((p.warp b v).unbend y)) := by
  by_cases h : (p.rule b v).weight s n n y = 0
  · change (p.rule b v).weight s n n y * _ = _
    rw [h, zero_mul, zero_mul]
  · have k := e ((p.warp b v).unbend y) (left_ne_zero_of_mul h)
    change F b (slot θ v t ((p.warp b v).bend ((p.warp b v).unbend y))) = _ at k
    rw [(C.rich b v).toLegal.bend_unbend] at k
    exact congrArg ((p.rule b v).weight s n n y * ·) k

theorem move (ha : a ∈ D) (hf : Ret a F) {s} (h : Ann p.band s χ) (hd : 0 < d) (n) :
    Ret a (Request.oneEdge (gTent p) χ d (p.fence (ι := ι) s n * F)) := by
  have k := C.smooth_edge (C.alg.coeff_mul ha (C.fence s n) hf) h.toDisk hd
  refine ⟨fun b => (k b).1, fun b => (k b).2, ?_⟩
  intro t r
  obtain ⟨f,hf',e⟩ := hf.admits t n
  let m : Move := ⟨s,d,χ,r+1,n,n⟩
  have l : m.Legal p.band := ⟨hd,h⟩
  refine ⟨_, C.edge l.mem_edges ha hf', fun b θ v x hx => ?_⟩
  let g (z) := f b (θ,v,z)
  refine Eq.trans ?_ ((C.Q.M b v).move_pos (a := x) (visible_pos ⟨r,hx⟩) m g).symm
  have one : flare m.root ((p.rule b v).chart.light x) = 1 := marker_next hx
  rw [one, one_mul]
  exact without_expected_type congrArg
    (edge (fun y => (p.warp b v).g (x.1,y)) χ d ((p.warp b v).slope x))
    (funext fun y => C.child (f := f) (e b θ v) s (x.1,y))

/-! ## Assembly -/

theorem rig : p.Rig r u D G leg cost U where
  setup sep price license := {
    toAlg := C.alg
    dirs := ⟨rfl,rfl⟩
    u_nonneg := C.shape
    c_nonneg := C.Q.cost_nonneg
    ub := C.out
    r_nonneg := C.Q.nonneg.trans C.single
    sep := sep
    price := price
    width _ hf := C.width_ret hf
    dif ha hf hv := C.dif ha hf hv
    guard := by
      rintro s _ ⟨n,rfl⟩
      exact C.fence s n
    switch := by
      rintro s t _ _ ⟨n,rfl⟩ ⟨k,rfl⟩
      exact ⟨_, ⟨_,rfl⟩, fun _ _ _ _ => C.switch⟩
    edge := by
      rintro _ _ _ _ _ _ ha hf h hd ⟨n,rfl⟩
      exact C.move ha hf h hd n
    program := license.ret
    access := license.access
    ray_mono b x := (C.rich b x.2.1).strictMono_g x.2.2.2
    secant b x := (C.rich b x.2.1).sec_g x.2.2.2
    invSecant b x := (C.rich b x.2.1).sec_g_inv x.2.2.2
    legendre b x := C.legendre b x.2.1 x.2.2.2
    g_price b z h := (C.g_price b (core z).1 (core z).2.1 h).mono (neg_le_neg C.single)
    L_price b z h := (C.L_price b (core z).1 (core z).2.1 h).mono (neg_le_neg C.single)
    ret_g := C.ret_g
    ret_L := C.ret_L
    shape := C.test
    speed {χ} h := field_eq (C.speed h) (fun b z =>
      congrArg χ (C.g_slope b (core z).1 (core z).2.1 z.2))
  }
  light := C.light

end Camp
end

open ZoomCalc Hull

theorem provideRet [HullTheory] [SepTheory]
    [ArcTheory] [ElemTheory] [IntegrationTheory] [TransferTheory] [FilterTheory] :
    RetTheory where
  rig h g := Camp.rig ⟨h,g⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.DSL.Glass.provideRet

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL.Glass
