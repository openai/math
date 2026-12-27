module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tide.Warp.Placement
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Motion.Beacon
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Motion.Pen

/-!
# Physical placement and the mobile packet

Use a common physical scale, changing to the normalized floor on
the mobile panel. This gives the ratio formula on cohomology needed
for packing, via placement on spare axes.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Tide.Warp

open Canvas Motion Rect P3.Global
open SharedCat hiding Cell

variable {B : Basin} {A : B.toContext.AxisRegion} {I : Type} [Fintype I]
  (x : Warp B A I)

@[expose] public section

open Real

lemma factor_off (j) {i} (h : i ∉ Set.range x.k) : (x.D j).factor i = 1 := by
  rw [(x.std j).factor, Backdrop.width, x.off j h,
    Backdrop.width_ref, B.width, div_self b₀_pos.ne']

variable (p : Cfg)

abbrev layer (j) (l i : ℝ) :=
  p.bottomFloor + l - log ((x.D j).factor i)

lemma layer_bdd (j) (l : ℝ) : BddAbove (Set.range (x.layer p j l)) := by
  let s := Set.range (x.layer p j l ∘ x.k)
  have e : Set.range (x.layer p j l) ⊆ insert (p.bottomFloor + l) s := by
    rintro _ ⟨i, rfl⟩
    by_cases h : i ∈ Set.range x.k
    · obtain ⟨i, rfl⟩ := h
      exact Set.mem_insert_of_mem _ ⟨i, rfl⟩
    rw [layer, x.factor_off j h, log_one, sub_zero]
    exact Set.mem_insert ..
  exact (((Set.finite_range _).insert _).subset e).bddAbove

/-- Display flooring to use at a common physical scale `exp l`. -/
abbrev physical (j : Stage.Pages I) (l : ℝ) : Flooring p where
  value := x.layer p j l
  cutoff := (x.layer_bdd p j l).choose
  bounded i := (x.layer_bdd p j l).choose_spec ⟨i, rfl⟩

lemma cut_physical (j) (l i : ℝ) :
    (x.D j).cut i ((x.physical p j l).level i) = p.bottomFloor + l := by
  rw [(x.D j).cut_eq]
  exact sub_add_cancel ..

lemma physical_mono (j) : Monotone (x.physical p j) :=
  fun _ _ h _ => sub_le_sub (add_le_add le_rfl h) le_rfl

end

local notation "C" => B.toContext

abbrev mobile : Exhibit B A.axes I (Cell I) where
  axes := A.incl
  k := x.k
  live := x.live
  A := Set.univ
  r := Panel.scale C
  pos q i := by
    rw [(Panel.scale C q).active i (Set.mem_univ _)]
    exact mul_pos (Panel.scale C q).pos B.R.b_pos

lemma b_mobile : (x.b : Set ℝ) = x.mobile.focus := by
  rw [x.b_eq]
  exact (Set.image_univ).symm

abbrev page (q : Cell I) : Stage.Pages I :=
  fun i => ⟨_, x.mobile.pos q i⟩

lemma page_D (q) : x.D (x.page q) = x.mobile.D q := by
  apply Exhibit.backdrops (x.std _) (x.mobile.std _)
  intro i
  by_cases h : i ∈ Set.range x.k
  · obtain ⟨i, rfl⟩ := h
    rw [x.placed]
    exact (x.mobile.placed q i).symm
  rw [x.off _ h]
  exact (x.mobile.off q h).symm

omit [Fintype I] in
lemma width (q : Cell I) (i) : Pos.wt (x.page q i) = q.side * b₀ := by
  rw [← B.width]
  exact (x.mobile.r q).active i (Set.mem_univ _)

open scoped BottomWeight

abbrev water (p : Cfg) (q : Cell I) := x.physical p (x.page q) (Real.log q.side)

lemma water_on (p : Cfg) (q : Cell I) {i} (h : i ∈ Set.range x.k) :
    (x.water p q).level i = p.bottomFloor := by
  change p.bottomFloor + Real.log q.side - Real.log ((x.D (x.page q)).factor i) = p.bottomFloor
  have g : i ∈ x.mobile.focus := by rwa [← x.b_mobile, x.b_eq]
  have : (x.D (x.page q)).factor i = q.side := by
    rw [x.page_D]
    exact x.mobile.factor q g
  rw [this, add_sub_cancel_right]

lemma water_le (p : Cfg) (q : Cell I) : x.water p q ≤ p.bottomWeight := by
  intro i
  by_cases h : i ∈ Set.range x.k
  · exact (x.water_on p q h).le
  change p.bottomFloor + Real.log q.side - Real.log ((x.D (x.page q)).factor i) ≤ p.bottomFloor
  rw [x.factor_off _ h, sub_le_iff_le_add]
  exact add_le_add le_rfl (Real.log_le_log q.side_pos q.side_le)

variable {p : Site} {M : Type} [Finite M] (w : Swatch p M)
  [LinearOrder I] {j : ℤ}

abbrev card (q) := printAt (w.palette B) x.mobile q

attribute [local instance] Abelian.hasFiniteBiproducts

section

variable {D : Type*} [Category.{1} D] [Abelian D] (U : RObj A.ring D)

omit [LinearOrder I] in
lemma clip (q) :
    Nonempty ((x.sketch w U.evalP (x.page q)).chain x.b ≅
      ((x.card w q).apply U.evalP).chain) := by
  rw [x.b_mobile]
  let X := x.paint w U.evalP (x.page q)
  let Y := (x.card w q).apply U.evalP
  suffices ∃ f : (x.port w (x.page q)).ink ⟶ (x.card w q).ink, Canvas.Clear x.mobile.focus f by
    obtain ⟨f, h⟩ := this
    exact ⟨@asIso _ _ _ _ _ ((X.restrict x.mobile.focus_s).iso_map Y _ (h.post U.evalP))⟩
  let T := w.palette B
  suffices ∀ (s : (x.D (x.page q)).Standard) (g : Fits (x.D (x.page q)) A A.axes),
      ∃ f : (T.panel s g).ink ⟶ (x.card w q).ink, Canvas.Clear x.mobile.focus f from this _ _
  rw [x.page_D]
  exact fun s g => T.onto s g _ x.mobile.focus_s

lemma mark (s : A.Separate) (q : Cell I) (hj : j ≤ x.depth) :
    Ratio q (outcome (x.card w q) j U.evalP)
      (PIP.const.obj ((heart D j).obj (x.home w U.evalP))) := by
  let t := x.page q
  let : Flooring p.cfg := x.water p.cfg q
  obtain ⟨e, ⟨m⟩⟩ := x.placement w U.evalP s
  have r : Ratio q (m.value t) (x.home w U.evalP) := by
    intro a n hn h
    have z (v : ℕ) : v ^ Fintype.card I = ∏ _i : I, v := by simp
    let f (i : ℕ) (X : StdD D) := ⨁ fun _ : Fin i => X
    change Nonempty (f (n ^ Fintype.card I) (m.value t) ≅
      f (a ^ Fintype.card I) (x.home w U.evalP))
    rw [z, z]
    exact m.rational t (fun _ => a) (fun _ => n) (fun _ => hn)
      (fun i => by rw [← h]; exact x.width q i)
  let H := heart (PIP D) j
  let u := @asIso _ _ _ _ _ (x.placement_raise w U.evalP (x.water_le p.cfg q) s t)
  let c := (tack x.depth).mapIso (x.clip w U q).some
  exact (r.map (moor ⋙ H)).iso
    (H.mapIso (m.see t ≪≫ u ≪≫ c) ≪≫ heartTack _ hj)
    (heartHaul PIP.const _ _)

end

section

variable {b : B.toContext.District} (y : Warp B (B.toContext.areaRegion b) I)

lemma measures (L : Loom C) [Nonempty I] (bd : max 1 (j + 1) + 3 ≤ Fintype.card I) :
    (L.stock y.mobile.panel).Measures ((w.system B).H b j).obj := by
  have large : Large y.mobile.focus (j + 1) := by
    rw [← y.b_mobile]
    exact large_finset _ (by simpa [Warp.b])
  refine PrintKit.measures _ (y.card w)
    (print_dyed _ (afloat w B) y.mobile (L.pen y.mobile.panel)) j large ?_
  intro q U
  have hj : j ≤ y.depth := by unfold depth; omega
  exact (y.mark w U (B.toContext.areaRegion_separate b) q hj).iso (.refl _)
    (PIP.const.mapIso ((heart _ j).mapIso (y.homeEval w U) ≪≫ heartTack _ hj))

omit [LinearOrder I] in
lemma available (A : B.toContext.AxisRegion) : Nonempty (Warp B A I) := by
  have := A.inf.to_subtype
  obtain ⟨g, hg⟩ := Countable.exists_injective_nat I
  let k := Function.Embedding.trans ⟨g, hg⟩ (Infinite.natEmbedding A.axes)
  exact ⟨k.trans (Function.Embedding.subtype _), fun i => (k i).2⟩

omit [Fintype I] [LinearOrder I] in
lemma separate {c : B.toContext.District} (u : Warp B (B.toContext.areaRegion c) I)
    (h : Disjoint b.s c.s) :
    Disjoint y.mobile.panel.B.s u.mobile.panel.B.s :=
  B.model.spread_disjoint (B.toContext.halo_axes_of y.mobile.axes)
    (B.toContext.halo_axes_of u.mobile.axes) (B.toContext.piste_disjoint h)

lemma draw (L : Loom C)
    [Nonempty I] (bd : max 1 (j + 1) + 3 ≤ Fintype.card I) :
    Nonempty (Plan L.W L.M L.r (w.system B) j) := by
  let t (b : B.toContext.District) : Warp B (B.toContext.areaRegion b) I :=
    Classical.choice (available _)
  exact ⟨
   { d := I
     site b := L.deck (t b).mobile.panel
     printKit b := L.stock (t b).mobile.panel
     measures b := (t b).measures w L bd
     external b c g := L.product _ _ ((t b).separate (t c) g) }⟩

end
end BSD.P4.Tide.Warp

namespace BSD.P4.Motion

open Canvas Rect P3.Vol

public theorem swatch_zero {p : Site} {M : Type} [Finite M] (W : Swatch p M) (B : Basin)
    (generic : ∃ b, ∀ j, QForm.rank ((W.system B).hw B.R.stock b j) = 0)
    (path : (W.system B).PathCondition) :
    ∀ b j, IsZero ((W.system B).hw B.R.stock b j) :=
  criterion B.toContext _ generic path (fun L j _ =>
    Tide.Warp.draw (I := Fin (j.toNat + 4)) W L (by rw [Fintype.card_fin]; omega))

end BSD.P4.Motion

end OAI.NumberTheory.BirchSwinnertonDyer
