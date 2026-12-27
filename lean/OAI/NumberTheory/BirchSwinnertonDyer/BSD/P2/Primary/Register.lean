module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Cut
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PrimaryTransport
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CanvasModel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Table
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Canvas.Jet
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Functor

/-! # Primary registers

The data and basic laws for one primary register at finite axes.
For the main calculation after priors see `Register.size_eval` and `Register.eval_split`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Subobject Filter
open scoped Classical

namespace BSD.P2.Primary

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count SharedCat

variable {σ : Scale} {F : Level}

lemma World.isMap (w : World σ F) {X : CountCat σ} :
    Score.IsMap (fmap w.inc (X := X)) :=
  .of_continuous (fun _ _ ↦ fmap_mono _) w.lenPres.isometry_fmap.continuous (fmap_bot _) (fmap_top _)

/-- The fixed data at a finite set of axes. -/
structure Problem (ι : Type) where
  P : ι → Pencil
  a : ι → ℚ
  u : Factorial
  W : ℝ
  a_pos (i) : 0 < a i
  W_pos : 0 < W

variable {ι : Type} [Fintype ι]

namespace Problem
variable (p : Problem ι)

lemma vol_pos : 0 < Canvas.volume p.a := Canvas.volume_pos p.a_pos

abbrev canvas (F : Level) : Canvas := ⟨p.u, F, Canvas.volume p.a, p.vol_pos⟩

abbrev scale (F : Level) : Scale := (p.canvas F).scale ι

end Problem

/-- Primary register over one field. -/
structure Register (p : Problem ι) where
  F : Level
  world : World (p.scale F) F
  [good : world.Good]


namespace Register

attribute [instance] good

variable {p : Problem ι} (r : Register p)

abbrev canvas := p.canvas r.F

abbrev scale := p.scale r.F

variable [DecidableEq ι]

abbrev coords : Coords r.scale := r.canvas.coords p.P p.a

lemma cap_coords : cap r.F r.coords = 1 := by
  have h : p.a⁺ = p.a := posPart_of_nonneg (show 0 ≤ p.a from fun i ↦ (p.a_pos i).le)
  rw [cap, coords, Canvas.volume_coords,h]
  change Canvas.volume p.a / (r.F.degree * Canvas.volume p.a) * _ = _
  rw [mul_comm (r.F.degree : ℝ), ← div_div, div_self p.vol_pos.ne',
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr r.F.degree_pos.ne')]

abbrev L := Subobject (r.world.tape r.coords p.W)

def cut : Pole → r.L := r.world.cut r.coords p.W

def loc : LocTests r.L := r.world.loc r.coords p.W

def jet (i) (x : (p.P i).Point) : Score r.L :=
  (r.canvas.jetScore p.P p.a (p.W • Pole.H) i x).map _ r.world.isMap

def table : Table p.P r.L := ⟨r.cut, fun i x ↦ (r.jet i x).level⟩

def depth (d : Pole) : Score r.L :=
  regularize (fun t ↦ r.cut (t⁺ • d))

def slice (A d : Pole) : Score (Set.Iic (r.cut A)) :=
  regularize (fun t ↦ Score.restrictMap (r.cut A) (r.cut (A + t⁺ • d)))

def score (A : Pole) : Marker p.P → Score (Set.Iic (r.cut A))
  | .jet i x => (r.jet i x).restrict _
  | .pin d => if d.IsPin ∧ 0 < d then r.slice A d else 0

lemma cut_zero : r.cut 0 = ⊤ := r.world.cut_zero ..

lemma size_top : size (⊤ : r.L) = p.W := by
  rw [SharedCat.size_top, World.len_tape, r.cap_coords, one_mul, posPart_of_nonneg p.W_pos.le]

variable {A B d : Pole}

lemma size_cut (h : 0 ≤ A) (hl : A.AtLevel r.F) :
    size (r.cut A) = (p.W - A.width)⁺ := by
  rw [cut, World.size_cut _ _ _ h hl, r.cap_coords, one_mul]

lemma comp_cut (h : 0 ≤ A) (hl : A.AtLevel r.F) : IsComplemented (r.cut A) :=
  r.world.comp_cut _ _ h hl

lemma cut_bot (h : 0 ≤ A) (hl : A.AtLevel r.F) (hw : p.W ≤ A.width) : r.cut A = ⊥ :=
  r.world.cut_bot _ h hl hw

lemma cut_sup (h : 0 ≤ A) (hl : A.AtLevel r.F) (k : 0 ≤ B) (kl : B.AtLevel r.F) :
    r.cut (A ⊔ B) = r.cut A ⊓ r.cut B :=
  r.world.cut_sup _ p.W_pos.le h hl k kl

lemma cut_anti (h : 0 ≤ A) (hl : A.AtLevel r.F) (kl : B.AtLevel r.F) (hab : A ≤ B) :
    r.cut B ≤ r.cut A :=
  r.world.cut_anti _ p.W_pos.le h hl kl hab

lemma jet_level (i x t) :
    (r.jet i x).level t = ((r.canvas.jetScore p.P p.a (p.W • Pole.H) i x).level t).fmap
      r.world.inc :=
  Score.level_map ..

lemma jet_split (i x) : (r.jet i x).Split := by
  intro t; rw [jet_level]; exact r.world.comp_fmap _


section
variable {i : ι} [(p.P i).IsArith] {x : (p.P i).Point}
variable (hx : (p.P i).GoodPoint x r.F)
include hx

lemma jet_start : (r.jet i x).level 0 = ⊤ := by
  rw [jet_level, Canvas.jetScore_zero (valH _) hx, fmap_top]

lemma jet_end : (r.jet i x).level (p.a i) = ⊥ := by
  rw [jet_level, Canvas.jetScore_end (valH _) hx, fmap_bot]

lemma jet_nonneg : 0 ≤ r.jet i x := (Score.const_le_iff _).mpr (r.jet_start hx)

lemma jet_le : r.jet i x ≤ Score.const (p.a i) :=
  (Score.le_const_iff _).mpr <| bot_unique <|
    ((r.jet i x).strict_le_level _).trans (r.jet_end hx).le

end


section

variable (ha : 0 ≤ A) (hl : A.AtLevel r.F) (hd : 0 < d) (hk : d.AtLevel r.F)
include ha hl hd hk

lemma ray_anti : Antitone (fun t : ℝ ↦ r.cut (A + t⁺ • d)) :=
  fun _ _ h ↦ r.cut_anti (add_nonneg ha (smul_nonneg (posPart_nonneg _) hd.le))
    (hl.add (hk.smul _)) (hl.add (hk.smul _))
    (by gcongr; exact posPart_mono h)

lemma ray_cts : Continuous (fun t : ℝ ↦ r.cut (A + t⁺ • d)) := by
  apply continuous_antitone (r.ray_anti ha hl hd hk)
  simp_rw [r.size_cut (add_nonneg ha (smul_nonneg (posPart_nonneg _) hd.le))
    (hl.add (hk.smul _)), Pole.width_add, Pole.width_smul, posPart_def]
  fun_prop

lemma ray_end : r.cut (A + (p.W / d.width)⁺ • d) = ⊥ := by
  apply r.cut_bot (add_nonneg ha (smul_nonneg (posPart_nonneg _) hd.le))
    (hl.add (hk.smul _))
  rw [Pole.width_add,Pole.width_smul]
  exact le_add_of_nonneg_of_le (Pole.width_nonneg ha)
    ((div_le_iff₀ (Pole.width_pos hd)).mp (le_posPart _))

omit ha hl in
lemma depth_level (t) : (r.depth d).level t = r.cut (t⁺ • d) := by
  have h : Regular (fun t : ℝ ↦ r.cut (0 + t⁺ • d)) :=
    .of_continuous (r.ray_anti le_rfl (.zero _) hd hk) (r.ray_cts le_rfl (.zero _) hd hk)
      (l := 0) (by simp [r.cut_zero]) (r.ray_end le_rfl (.zero _) hd hk)
  simp only [zero_add] at h
  rw [depth,h.level]


lemma slice_level (t) :
    ((r.slice A d).level t : r.L) = r.cut (A + t⁺ • d) := by
  let g (t : ℝ) := Score.restrictMap (r.cut A) (r.cut (A + t⁺ • d))
  have hg (t) : (g t : r.L) = r.cut (A + t⁺ • d) :=
    inf_eq_left.mpr (r.cut_anti ha hl (hl.add (hk.smul _))
      (le_add_of_nonneg_right (smul_nonneg (posPart_nonneg _) hd.le)))
  have h : Regular g := by
    refine .of_continuous (l := 0) (u := p.W / d.width) ?_ ?_ (Subtype.ext ?_) (Subtype.ext ?_)
    · intro x y h
      show (g y : r.L) ≤ g x
      rw [hg,hg]
      exact r.ray_anti ha hl hd hk h
    · apply continuous_induced_rng.mpr
      simpa only [Function.comp_def,hg] using r.ray_cts ha hl hd hk
    · simp [hg]
    · exact (hg _).trans (r.ray_end ha hl hd hk)
  change ((regularize g).level t : r.L) = _
  rw [h.level,hg]


omit ha hl

lemma depth_split : (r.depth d).Split := by
  intro t
  rw [r.depth_level hd hk]
  exact r.comp_cut (smul_nonneg (posPart_nonneg _) hd.le) (hk.smul _)

lemma depth_nonneg : 0 ≤ r.depth d := by
  apply (Score.const_le_iff _).mpr
  simp [r.depth_level hd hk, r.cut_zero]

lemma depth_le : r.depth d ≤ Score.const (p.W / d.width) := by
  apply (Score.le_const_iff _).mpr
  apply bot_unique
  apply le_trans ((r.depth d).strict_le_level _)
  rw [r.depth_level hd hk]
  simpa using (r.ray_end le_rfl (.zero _) hd hk).le

end

lemma score_level (ha : 0 ≤ A) (hl : A.AtLevel r.F) {m : Marker p.P} (hm : m.AtLevel r.F) (t) :
    ((r.score A m).level t : r.L) = r.table.raw A m t := by
  cases m with
  | jet => rfl
  | pin d =>
    rw [score,Table.raw]
    split_ifs with h ht
    · exact r.slice_level ha hl h.2 (hm h) _
    · simp [ht,table]
    · simp [ht]

/-! ## Built from literal cuts

For the complements needed in the first, full-tape expressions. -/

def Native (f : Score r.L) :=
  ∃ g, Score.map g _ r.world.isMap = f

lemma native_jet (i x) : r.Native (r.jet i x) := ⟨_,rfl⟩

lemma native_depth (hd : 0 < d) (hk : d.Valid r.F) : r.Native (r.depth d) := by
  refine ⟨pinScore _ _ _ d, ?_⟩
  ext t : 1
  rw [Score.level_map,pinScore_level (valH _) hk hd,r.depth_level hd hk.2,
    cut,World.cut_pin _ _ _ (hk.smul _).1]
  rfl

lemma native_const (a) : r.Native (Score.const a) :=
  ⟨Score.const a, Score.map_const ..⟩

lemma native_zero : r.Native 0 := r.native_const 0

namespace Native

variable {r} {f g : Score r.L}

lemma split (hf : r.Native f) : f.Split := by
  obtain ⟨f,rfl⟩ := hf
  intro a; exact r.world.comp_fmap _

lemma shift (hf : r.Native f) (c) : r.Native (f.shift c) := by
  obtain ⟨f,rfl⟩ := hf
  exact ⟨f.shift c, Score.map_shift ..⟩

lemma scale (hf : r.Native f) (c) : r.Native (f.scale c) := by
  obtain ⟨f,rfl⟩ := hf
  exact ⟨f.scale c, Score.map_scale ..⟩


lemma inf (hf : r.Native f) (hg : r.Native g) : r.Native (f ⊓ g) := by
  obtain ⟨f,rfl⟩ := hf
  obtain ⟨g,rfl⟩ := hg
  refine ⟨f ⊓ g, ?_⟩
  rw [Score.map_inf_of]
  · exact fmap_inf _

lemma sup (hf : r.Native f) (hg : r.Native g) : r.Native (f ⊔ g) := by
  obtain ⟨f,rfl⟩ := hf
  obtain ⟨g,rfl⟩ := hg
  refine ⟨f ⊔ g, ?_⟩
  rw [Score.map_sup_of]
  · exact fmap_sup _

lemma add (hf : r.Native f) (hg : r.Native g) : r.Native (f + g) := by
  obtain ⟨f,rfl⟩ := hf
  obtain ⟨g,rfl⟩ := hg
  refine ⟨f + g, ?_⟩
  rw [Score.map_add_of]
  · exact fmap_inf _
  · exact fmap_sup _

lemma eval {M : Type*} (x : M → Score r.L) (hx : ∀ i, r.Native (x i)) (e : Term M) :
    r.Native (e.eval x) := by
  choose y hy using hx
  refine ⟨e.eval y, ?_⟩
  rw [e.map_eval _ _ _ (fmap_inf _) (fmap_sup _), funext hy]

end Native
end Register
end BSD.P2.Primary

end OAI.NumberTheory.BirchSwinnertonDyer
