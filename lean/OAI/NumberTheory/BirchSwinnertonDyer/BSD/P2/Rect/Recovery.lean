module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Handoff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.KernelBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TestGeometry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingBasic

/-!
Recovery geometry and kinetic bound.

Using separated runs with shadows (`ShadowRuns`), from slot readings of lengths
slightly exceeding residual widths, we recover sections passing the seam
tests. Change readings to full ones, one axis at a time using sums of the
relay operators as in `Handoff`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Rect

open Arc
variable {C : Type*} [Category* C]
variable {I : Type} [Finite I]

attribute [local instance 2000] Preorder.smallCategory

open SharedCat
open BirchSwinnertonDyer.CategoryTheory.Subobject
open _root_.CategoryTheory.Subobject hiding inf inf_le_left inf_le_right le_inf sup sInf sInf_le le_sInf sSup sSup_le le_sSup
variable [Abelian C]


variable {V : Net (I → Pole) C} {F : Net (I → Arc Pole) C}
  {B D a b : I → Pole} {i : I} {s : SeamTuple I Seam} {w o : I → ℝ} {T ε : ℝ}

def FarTest (V : Net (I → Pole) C) (B : I → Pole) (s : SeamTuple I Seam) (T : ℝ)
    (U : Subobject (V.obj B)) : Prop :=
  ∀ ⦃i j⦄, i ≠ j → ∀ ⦃p q : Pole⦄, (s i j).Covers p q → p.After T → q.After T →
    ∀ (hp : 0 ≤ p) (hq : 0 ≤ q), U ≤ query V B i j hp hq

def smallErr (I : Type) (ε : ℝ) : ℝ := ε / (Nat.card I + 1 : ℝ)

def shortSize (s : SeamTuple I Seam) (w : I → ℝ) (ε : ℝ) (i : I) : ℝ :=
  (w i - s.offset i)⁺ + ε

def runSizes (s : SeamTuple I Seam) (w : I → ℝ) (ε : ℝ) (i : I × Bool) : ℝ :=
  cond i.2 (w i.1) (shortSize s w ε i.1)

/-- Runs and shadows for short (false) and full (true) readings. -/
abbrev Recon (s : SeamTuple I Seam) (w : I → ℝ) (ε T : ℝ) :=
  ShadowRuns (fun ij : I × I => s ij.1 ij.2) (smallErr I ε) T (runSizes s w ε)

theorem smallErr_pos (I : Type) (hε : 0 < ε) : 0 < smallErr I ε :=
  div_pos hε (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one)

theorem recon_exists (hs : 0 ≤ s) (w) (hε : 0 < ε) (T) : Nonempty (Recon s w ε T) :=
  exists_shadowRuns (fun _ => hs _ _) (smallErr_pos _ hε) _ _

theorem offset_others (s : SeamTuple I Seam) (i : I) :
    s.offset i = ∑ᶠ j : Others i, mass (s i j) := by
  classical
  cases nonempty_fintype I
  simp only [SeamTuple.offset, finsum_eq_sum_of_fintype]
  rw [Fintype.sum_eq_add_sum_subtype_ne _ i]
  simp

theorem smallErr_budget (hε : 0 < ε) (i : I) :
    (∑ᶠ _ : Others i, smallErr I ε) ≤ ε := by
  classical
  cases nonempty_fintype (Others i)
  rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card, smallErr, ← mul_div_assoc,
    div_le_iff₀ (by positivity), mul_comm _ ε]
  exact mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr (Nat.card_le_card_of_injective _
    Subtype.val_injective)).trans (le_add_of_nonneg_right zero_le_one)) hε.le

theorem off_apart {p q : Pole} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : apart p q) :
    Off p q := (Pole.apart_iff hp hq).mp h

namespace Recon

variable (g : Recon s w ε T)

/-- Readings at specified runs. -/
def inc (σ : I → Bool) (i : I) : Pole := (g.run (i,σ i)).pole

theorem inc_nonneg {I : Type} [Finite I]
    {s : SeamTuple I Seam} {w : I → ℝ} {T ε : ℝ} (g : Recon s w ε T)
    (σ) : 0 ≤ g.inc σ := fun _ => TickRun.nonneg _

def short := g.inc (fun _ => false)
def full := g.inc (fun _ => true)
theorem short_nonneg : 0 ≤ g.short := g.inc_nonneg _
theorem full_nonneg : 0 ≤ g.full := g.inc_nonneg _

theorem mass_short {I : Type} [Finite I]
    {s : SeamTuple I Seam} {w : I → ℝ} {T ε : ℝ} (g : Recon s w ε T)
    (hε : 0 < ε) (i) : mass (g.short i) = shortSize s w ε i :=
  (g.width _).trans (posPart_eq_self.mpr (add_nonneg (posPart_nonneg _) hε.le))

theorem mass_full {I : Type} [Finite I]
    {s : SeamTuple I Seam} {w : I → ℝ} {T ε : ℝ} (g : Recon s w ε T)
    (i) : mass (g.full i) = (w i)⁺ := g.width _

/-- Pick one tick per spectator. -/
abbrev Pick (i : I) (σ : I → Bool) :=
  ∀ j : Others i, Fin (g.run (j.val,σ j)).n

variable {σ : I → Bool}

def shade (t : g.Pick i σ) (j : Others i) : Pole :=
  g.shadow (j.val,σ j) (t j) (i,j.val)

theorem shade_nonneg {I : Type} [Finite I] {i : I}
    {s : SeamTuple I Seam} {w : I → ℝ} {T ε : ℝ} (g : Recon s w ε T) {σ : I → Bool}
    (t : g.Pick i σ) (j) : 0 ≤ g.shade t j := g.nonneg _ _ _

theorem shade_off (t : g.Pick i σ) : Pairwise fun j j' => Off (g.shade t j) (g.shade t j') :=
  fun _ _ h => off_apart (g.shade_nonneg _ _) (g.shade_nonneg _ _)
    (g.apart_shadow (fun e => h (Subtype.ext (congrArg Prod.fst e))) _ _ _ _)

def shadeSum (t : g.Pick i σ) : Pole := shadowTotal (g.shade t)

theorem shade_width (hε : 0 < ε) (t : g.Pick i σ) :
    s.offset i - ε ≤ mass (g.shadeSum t) := by
  rw [shadeSum,shadowTotal,map_finsum _ (Set.toFinite _),offset_others]
  refine (sub_le_sub_left (smallErr_budget hε i) _).trans ?_
  cases nonempty_fintype (Others i)
  simp only [finsum_eq_sum_of_fintype]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun j _ => (le_posPart _).trans ?_
  exact le_of_eq (g.shadow_width (j.val,σ j) (t j) (i,j.val)).symm

def share (b : I → Pole) (t : g.Pick i σ) (j : I) : Pole := by
  classical
  exact if h : j ≠ i then ((g.run (j,σ j)).tick (t ⟨j,h⟩)).pole else b j

theorem share_here {I : Type} [Finite I] {i : I}
    {s : SeamTuple I Seam} {w : I → ℝ} {T ε : ℝ} (g : Recon s w ε T) {σ : I → Bool}
    (b) (t : g.Pick i σ) : g.share b t i = b i := by simp [share]

theorem share_away {I : Type} [Finite I] {i : I}
    {s : SeamTuple I Seam} {w : I → ℝ} {T ε : ℝ} (g : Recon s w ε T) {σ : I → Bool}
    (b) (t : g.Pick i σ) (j : Others i) :
    g.share b t j = ((g.run (j,σ j)).tick (t j)).pole :=
  _root_.dite_eq_left j.property

theorem share_nonneg {I : Type} [Finite I] {b : I → Pole} {i : I}
    {s : SeamTuple I Seam} {w : I → ℝ} {T ε : ℝ} (g : Recon s w ε T) {σ : I → Bool}
    (hb : 0 ≤ b) (t : g.Pick i σ) : 0 ≤ g.share b t := by
  intro j; unfold share; split
  · exact Tick.nonneg _
  · exact hb j

/-- Condition on slot increments a→b for one step expanding at i. -/
structure Step (i : I) (σ : I → Bool) (a b : I → Pole) : Prop where
  sp : ∀ j, j ≠ i → a j = b j
  uses : ∀ j, j ≠ i → b j = g.inc σ j
  size : mass (a i) = shortSize s w ε i
  off : ∀ (t : g.Pick i σ) j, Off (a i) (g.shade t j)

theorem step (hε : 0 < ε) (i : I) (σ : I → Bool) :
    g.Step i σ (g.inc (put i σ false)) (g.inc (put i σ true)) := by
  have e : g.inc (put i σ false) i = g.short i := by simp [short,inc]
  refine ⟨fun j h => by simp [inc,h], fun j h => by simp [inc,h],
    by rw [e,g.mass_short hε], fun t j => ?_⟩
  rw [e]
  exact (off_apart (g.shade_nonneg _ _) (g.short_nonneg i)
    (g.apart_shadow_run (fun e => j.property (congrArg Prod.fst e)) _ _)).symm

/-- Can start with special increment at one axis if it avoids the shadows. -/
theorem step_special (i : I) (ha : 0 ≤ a)
    (sp : ∀ j, j ≠ i → a j = g.short j)
    (size : mass (a i) = shortSize s w ε i)
    (off : ∀ p : Pole, p.After T → apart (a i) p) :
    g.Step i (fun _ => false) a g.short :=
  ⟨sp,fun _ _ => rfl,size,fun _ _ =>
    off_apart (ha i) (g.shade_nonneg _ _) (off _ (g.shadow_after _ _ _))⟩

namespace Step

variable {g} (l : g.Step i σ a b)
include l

theorem width (hε : 0 < ε) (t : g.Pick i σ) :
    w i ≤ mass (a i) + mass (g.shadeSum t) := by
  rw [l.size,shortSize]
  linarith only [le_posPart (w i - s.offset i),g.shade_width hε t]

theorem avoids (ha : 0 ≤ a) (t : g.Pick i σ) :
    Off (a i) (g.shadeSum t) := by
  cases nonempty_fintype (Others i)
  rw [shadeSum,shadowTotal,finsum_eq_sum_of_fintype]
  exact Off.sum_right (ha i) (fun j _ => l.off t j)

theorem dissect (hb : 0 ≤ b) :
    Dissection b (fun t : g.Pick i σ => g.share b t) := by
  refine dissect_others hb (f := fun j t => ((g.run (j.val, σ j)).tick t).pole)
    (fun j => ?_) (g.share_here b) (g.share_away b)
  rw [l.uses _ j.property]
  exact ⟨fun _ => Tick.nonneg _, TickRun.disj _, finsum_eq_sum_of_fintype _⟩

variable {ha : 0 ≤ a} {hb : 0 ≤ b}
  {U : Subobject (F.obj (sections B))}

/-- Any handoffs on these shapes deliver in sum. -/
theorem delivers [Length C] (k : ArcLaw o F) (u : FarTest (secsNet F) B s T U)
    {f : g.Pick i σ → (F.obj (reading B ha) ⟶ F.obj (reading B hb))}
    (r : ∀ t, Handoff F B i ha hb (g.share_nonneg hb t) (g.shadeSum t) (f t)) :
    Delivers F B U (readLE B ha) (readLE B hb) (∑ᶠ t, f t) := by
  refine k.handoff_sum (l.dissect hb) g.shade_nonneg g.shade_off (fun t j => ?_) r
  refine u j.property.symm ?_ (g.shadow_after _ _ _) ?_ _ _
  · rw [g.share_away]
    exact g.covers _ _ (i,j.val)
  · rw [g.share_away]
    exact TickRun.tick_after (g.after _) _

/-- In test category alone we can just choose the operators directly. -/
theorem transport [Length C] (k : ArcLaw o F) (u : FarTest (secsNet F) B s T U)
    (hε : 0 < ε) (e : ∀ i, mass (B i) + o i = w i) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ f, Delivers F B U (readLE B ha) (readLE B hb) f := by
  choose f hf using fun t => k.handoff ha hb (g.share_nonneg hb t) l.sp
    ((l.dissect hb).part t) (l.avoids ha t) ((e i).le.trans (l.width hε t))
  exact ⟨_,l.delivers k u hf⟩

end Step

variable [Length C]

/-- Recover U from the short slots. -/
theorem recover (k : ArcLaw o F) {U} (u : FarTest (secsNet F) B s T U)
    (hε : 0 < ε) (e : ∀ i, mass (B i) + o i = w i) :
    ∃ f, Delivers F B U (readLE B g.short_nonneg) le_rfl f := by
  refine replace_all (fun σ => ∃ f, Delivers F B U (readLE B (g.inc_nonneg σ)) le_rfl f)
    (x := fun _ => true) ?_ ?_
  · have := k.read_iso (B := B) g.full_nonneg (fun i => by rw [g.mass_full,e])
    exact ⟨_,Delivers.of_inverse (IsIso.hom_inv_id (F.go (readLE B g.full_nonneg)))⟩
  · rintro i σ ⟨_,h⟩
    obtain ⟨f,hf⟩ := (g.step hε i σ).transport k u hε e (g.inc_nonneg _) (g.inc_nonneg _)
    exact ⟨_,hf.comp h⟩

end Recon

variable [Length C] {c : ℝ}

omit [Abelian C] [Length C] in
theorem Delivers.fixes {I : Type} [Finite I] [Abelian C]
    {F : Net (I → Arc Pole) C} {B : I → Pole} [Length C]
    {U : Subobject (F.obj (sections B))} {x} {p : sections B ≤ x} {f}
    (h : Delivers F B U p le_rfl f) : U.arrow ≫ F.go p ≫ f = U.arrow := by
  rw [h,F.go_refl,Category.comp_id]

theorem Delivers.bound {U : Subobject (F.obj (sections B))} {x} {p : sections B ≤ x} {f}
    (h : Delivers F B U p le_rfl f) : size U ≤ len (F.obj x) := by
  have : Mono ((U.arrow ≫ F.go p) ≫ f) := by rw [Category.assoc,h.fixes]; infer_instance
  have := mono_of_mono (U.arrow ≫ F.go p) f
  exact len_le_of_mono (U.arrow ≫ F.go p)

open Topology Filter

theorem FarTest.kinetic {U} (u : FarTest V B s T U) (m : Measured o c V)
    (hs : 0 ≤ s) : size U ≤ c * vol (o - s.offset) B := by
  obtain ⟨F,k,rfl⟩ := m.box.arced
  let w i := mass (B i) + o i
  let f ε := c * ∏ᶠ i, shortSize s w ε i
  have e : f 0 = c * vol (o - s.offset) B := by simp [f,w,vol,shortSize,add_sub_assoc]
  have cf : Continuous f := by
    cases nonempty_fintype I
    simp only [f,shortSize,finprod_eq_prod_of_fintype]
    fun_prop
  rw [← e]
  refine ge_of_tendsto (x := 𝓝[>] 0) cf.continuousWithinAt ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨g⟩ := recon_exists hs w hε T
  obtain ⟨r,h⟩ := g.recover k u hε (fun _ => rfl)
  exact h.bound.trans (by rw [k.reading_len m.volume]; simp only [f,bulk,g.mass_short hε,le_refl])

variable [SubobjectComplete C]

theorem BoxLaw.seam_query (h : BoxLaw o V) (s : SeamTuple I Seam) (B)
    {i j} (ij : i ≠ j) {p q : Pole} (g : (s i j).Covers p q)
    (hp : 0 ≤ p) (hq : 0 ≤ q) :
    seamKernel V B s ≤ query V B i j hp hq :=
  (seamKernel_le i j).trans (h.le_query ij (s i j).continuous g hp hq)

theorem BoxLaw.far (h : BoxLaw o V) (B s T) :
    FarTest V B s T (seamKernel V B s) :=
  fun _ _ ij _ _ g _ _ => h.seam_query _ _ ij g

theorem fresh_after (a : I → Pole) : ∃ T, ∀ p : Pole, p.After T → ∀ i, apart (a i) p := by
  choose t h using fun i => RefinesPole.after_const Pole (a i)
  obtain ⟨T,w⟩ := (Set.finite_range t).bddAbove
  exact ⟨T,fun p g i => h i p (g.mono (w (Set.mem_range_self i)))⟩

theorem BoxLaw.far_pull (k : BoxLaw o V) (h : B ≤ D) (s : SeamTuple I Seam) :
    ∃ T, FarTest V B s T (pull (V.go h) (seamKernel V D s)) := by
  obtain ⟨T,t⟩ := fresh_after (D-B)
  refine ⟨T,fun i j ij p q g tp tq hp hq =>
    (pull_mono _ (k.seam_query s D ij g hp hq)).trans ?_⟩
  exact (k.pull_query ij h hp hq
    (off_apart (sub_nonneg.mpr (h i)) hp (t p tp i)).trims
    (off_apart (sub_nonneg.mpr (h j)) hq (t q tq j)).trims).le

/-- Kinetic bound, also on the preimage of a kernel in a
larger box (use detecting tests distant from the difference). -/
theorem Measured.kinetic_pull (m : Measured o c V) (h : B ≤ D) (hs : 0 ≤ s) :
    size (pull (V.go h) (seamKernel V D s)) ≤ c * vol (o - s.offset) B := by
  obtain ⟨_,t⟩ := m.box.far_pull h s
  exact t.kinetic m hs

end BSD.P2.Rect

end OAI.NumberTheory.BirchSwinnertonDyer
