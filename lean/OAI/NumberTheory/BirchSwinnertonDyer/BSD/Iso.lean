module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Map
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rows
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Push

/-!
# Reader is an isomorphism
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory P2 P3 SharedCat

abbrev APcut (p : Nat.Primes) (s t : ℝ) :=
  (TMap.ofHom (STw.path p)).cut (AP s t).cut

namespace Sense

variable {R : Realization} [R.World] {p : Nat.Primes}
variable (S : Sense R p Unit)
variable {s t : ℝ} {D : Pole} {z : Cut (STw p Unit)}

lemma hearBand (h : STw.Files p (AP s t) D z) : S.HearBand [z] () := by
  let c : Cut ℝ := ⟨(t-s)⁺,posPart_nonneg _⟩
  have e : z = STw.ordPin p () (WKey.duration (.infinite ()) c) := by
    apply Subtype.ext
    rw [h.eq]
    change STw.path p (AP s t).depth = _
    rw [AP,Pane.band_depth]; exact STw.ofTT_unary ..
  refine ⟨c,?_⟩
  change S.Restr [STw.ordPin p () (WKey.duration _ c)] _
  rw [e]
  exact fun _ => QSlot.Restr.refl _ _


variable (w : Wrd Unit)

/-- Screen as functor. -/
abbrev screenF (D : Pole) : Sh Unit (STw p Unit) (Obj S.P) ⥤ R.sat.RAb where
  obj X := S.screen X D
  map f := S.apply.map ((Γmap f).app (STw.path p D))
  map_comp _ _ := by rw [Γmap_comp,NatTrans.comp_app,Functor.map_comp]
  map_id _ := by rw [Γmap_id,NatTrans.id_app,S.apply.map_id]

instance : (S.screenF D).Additive where
  map_add := by intros; simp [screenF]

lemma unary_axes : w.axes ⊆ {()} := fun x _ => by cases x; rfl

/-- Row view as screen of row. -/
lemma rowView_map (h : S.HearBand [z] ()) (i) (c) :
    S.rowView w D z i c = (S.screenF D).map (S.prismR [z] w () i) := by
  rw [h.row_eq (unary_axes w) i c]; rfl

@[reassoc] lemma reader_prismR (h : STw.Files p (AP s t) D z) (i) :
    S.reader w s t D z ≫ S.eyeProj _ s t i ≫ S.lit _ D z =
    (S.screenF D).map (S.prismR [z] w () i) := by
  rw [S.reader_row_zero w h, S.rowView_map w (S.hearBand h)]

@[reassoc]
lemma prismC_reader (h : STw.Files p (AP s t) D z) (i) :
    S.lit (AP s t) D z ≫ (S.screenF D).map (S.prismC [z] w () i) ≫
      S.reader w s t D z = S.eyeIncl _ s t i := by
  have := S.isIso_lit h
  apply eyeProj_ext
  intro k
  rw [← cancel_mono (S.lit (AP s t) D z), S.eye_dot]
  simp only [Category.assoc]
  rw [S.reader_prismR w h, ← (S.screenF D).map_comp, (S.hearBand h).col_row (unary_axes w)]
  by_cases e : i = k <;> simp [e, Ne.symm]

lemma isIso_reader_impl (h : STw.Files p (AP s t) D z) :
    IsIso (S.reader w s t D z) := by
  let U := S.lit (AP s t) D z
  refine ⟨∑ i, S.eyeProj w.ι s t i ≫ U ≫ (S.screenF D).map (S.prismC [z] w () i),?_,?_⟩
  · rw [Preadditive.comp_sum]
    simp_rw [U, S.reader_prismR_assoc w h, ← (S.screenF D).map_comp]
    rw [← (S.screenF D).map_sum, (S.hearBand h).total (unary_axes w), (S.screenF D).map_id]
  · rw [Preadditive.sum_comp]
    simp_rw [Category.assoc, U, S.prismC_reader w h]
    exact S.eye_total ..

lemma reader_row_impl (h : STw.Files p (AP s t) D z) (i) (c) :
    S.reader w s t D z ≫ S.eyeProj _ s t i ≫ S.lit _ D z =
    S.rowView w D z i c := by
  rw [S.reader_prismR w h, S.rowView_map w (S.hearBand h)]

/-! ## Arch slot functoriality -/

open Log
attribute [local instance_reducible] TMap.ofHom

variable {D' : Pole} {z' : Cut (STw p Unit)} {s' t' : ℝ}
variable (X : Sh Unit (STw p Unit) (Obj S.P))

abbrev screenGo (l : D ≤ D') : S.screen X D ⟶ S.screen X D' :=
  S.apply.map ((Γ X).go ((STw.path p).monotone' l))

@[reassoc]
lemma screen_go {X Y} (f : X ⟶ Y) (l : D ≤ D') :
    S.screenGo X l ≫ (S.screenF D').map f =
      (S.screenF D).map f ≫ S.screenGo Y l := by
  simp only [screenGo,screenF,← Functor.map_comp]
  exact congrArg S.apply.map ((Γmap f).naturality _)

/-- Amplification at a sensor. -/
abbrev beam (m : BSD.Shape)
    (f : (AP s t).obj (R.sWire S.dir) ⟶ (AP s' t').obj (R.sWire S.dir)) :
    S.eyeL m s t ⟶ S.eyeL m s' t' :=
  (R.eye p S.n).map ((Raw.copies m).map f.raw)

/-- Test reader compatibility against scalar arrows. -/
lemma reader_square (h : STw.Files p (AP s t) D z) (h' : STw.Files p (AP s' t') D' z')
    (f : (AP s t).obj (R.sWire S.dir) ⟶ (AP s' t').obj (R.sWire S.dir))
    (g : S.screen (S.slot w [z]) D ⟶ S.screen (S.slot w [z']) D')
    (k : S.screen (S.slot 1 [z]) D ⟶ S.screen (S.slot 1 [z']) D')
    (hf : (R.eye p S.n).map f.raw ≫ S.lit _ D' z' = S.lit _ D z ≫ k)
    (hg : ∀ i, g ≫ (S.screenF D').map (S.prismR [z'] w () i) =
      (S.screenF D).map (S.prismR [z] w () i) ≫ k) :
    S.reader w s t D z ≫ S.beam w.ι f =
      g ≫ S.reader w s' t' D' z' := by
  have := S.isIso_lit h'
  apply eyeProj_ext
  intro i

  have be : S.beam w.ι f ≫ S.eyeProj _ s' t' i =
      S.eyeProj _ s t i ≫ (R.eye p S.n).map f.raw := by
    rw [beam, eyeProj, eyeProj, ← Functor.map_comp, ← Functor.map_comp]
    exact congrArg _ (Raw.map_sumProj _ i)
  rw [Category.assoc,be, ← cancel_mono (S.lit _ D' z')]
  simp only [Category.assoc]
  rw [hf, S.reader_prismR_assoc w h, S.reader_prismR w h', hg]

@[reassoc]
lemma reader_move_go (h : STw.Files p (AP s t) D z) (h' : STw.Files p (AP s' t') D' z)
    (l : D ≤ D') :
    S.reader w s t D z ≫ S.beam w.ι ((AP s t).move (AP s' t') _) =
    S.screenGo _ l ≫ S.reader w s' t' D' z := by
  apply S.reader_square w h h' _ _ (S.screenGo _ l)
  · rw [lit,lit, ← watch_map_assoc, Category.assoc, screenGo,
      ← Functor.map_comp, ← Functor.map_comp]
    rw [S.breeze.move_flash_go h h' (by simp [AP]) l]
  · exact fun _ => S.screen_go ..

@[reassoc]
lemma reader_shrink (h : STw.Files p (AP s t) D z) (h' : STw.Files p (AP s' t') D z')
    (l : z' ≤ z) :
    S.reader w s t D z ≫ S.beam w.ι ((AP s t).move (AP s' t') _) =
    (S.screenF D).map (QSlot.shrink _ l) ≫ S.reader w s' t' D z' := by
  apply S.reader_square w h h' _ _ ((S.screenF D).map (QSlot.shrink _ l))
  · rw [lit,lit, ← watch_map_assoc, Category.assoc]
    rw [← Functor.map_comp, ← Functor.map_comp]
    rw [S.breeze.move_flash_shrink h h' l (by simp [AP])]
    rfl
  · intro i
    rw [← (S.screenF D).map_comp, ← (S.screenF D).map_comp]
    exact congrArg (S.screenF D).map ((S.hearBand h).res_row (unary_axes w) i
      (S.restr_of_le (by simpa using l)))

@[reassoc] lemma slide_move_go (h : STw.Files p (AP s t) D z)
    (h' : STw.Files p (AP s' t') D' z) (l : D ≤ D') :
    S.slide w s t D z ≫ S.beam w.ι ((AP s t).move (AP s' t') _) =
    S.screenGo _ l ≫ S.slide w s' t' D' z := by
  rw [slide, Category.assoc, S.reader_move_go w h h' l, slide]
  exact (S.screen_go_assoc _ l _).symm

lemma screenπ_map :
    S.screenπ w D z = (S.screenF D).map (QSlot.π _ _) := rfl

@[reassoc] lemma slide_shrink (h : STw.Files p (AP s t) D z) (h' : STw.Files p (AP s' t') D z')
    (l : z' ≤ z) :
    S.slide w s t D z ≫ S.beam w.ι ((AP s t).move (AP s' t') _) =
    S.slide w s' t' D z' := by
  rw [slide, Category.assoc, S.reader_shrink w h h' l, slide, screenπ_map,
    ← (S.screenF D).map_comp_assoc, QSlot.shrink,QSlot.π_res]

/-! ## Coefficient naturality -/

variable {w} {x : Wrd Unit}

abbrev beamInt (s t : ℝ) (M : Matrix x.ι w.ι ℤ) :
    S.eyeL w.ι s t ⟶ S.eyeL x.ι s t :=
  (R.eye p S.n).map (Raw.copiesInt _ M)

@[reassoc]
lemma beamInt_proj (s t : ℝ) (M : Matrix x.ι w.ι ℤ) (j) :
    S.beamInt s t M ≫ S.eyeProj _ s t j =
    ∑ i, M j i • S.eyeProj _ s t i := by
  apply eyeIncl_ext
  intro k
  rw [Preadditive.comp_sum, Finset.sum_eq_single k]
  · rw [Preadditive.comp_zsmul, S.eye_dot, ite_eq_left rfl]
    rw [eyeIncl,beamInt,eyeProj, ← Functor.map_comp, ← Functor.map_comp, Raw.copiesInt_entry,
      Functor.map_zsmul,(R.eye p S.n).map_id]
  · intro i _ h
    rw [Preadditive.comp_zsmul, S.eye_dot, ite_eq_right (Ne.symm h), smul_zero]
  · simp

/-- Action of an integral matrix in ordinary coordinates. -/
abbrev chord (w x : Wrd Unit) (M : Matrix x.ι w.ι ℤ) (ps) :
    S.slot w ps ⟶ S.slot x ps :=
  (WAtom.coeff w x M).op.still S ps (by simp)

abbrev Rings (w x : Wrd Unit) (M : Matrix x.ι w.ι ℤ) :=
  (WAtom.coeff w x M).op.Ready S

abbrev chordX (w x : Wrd Unit) (M : Matrix x.ι w.ι ℤ) :
    S.X w ⟶ S.X x := S.chord w x M []

section
variable (f : Matrix x.ι w.ι ℤ) (hk : w.coeff.IsKEquivariant x.coeff f)
    (hf : S.Rings w x f)
include hk hf

@[reassoc]
lemma reader_chord_k (h : STw.Files p (AP s t) D z) :
    S.reader w s t D z ≫ S.beamInt s t (x := x) f =
    (S.screenF D).map (S.chord w x f _) ≫ S.reader x s t D z := by
  have := S.isIso_lit h
  apply eyeProj_ext
  intro j
  rw [← cancel_mono (S.lit (AP s t) D z)]
  simp only [Category.assoc]
  rw [S.beamInt_proj_assoc, S.reader_prismR x h, ← (S.screenF D).map_comp,
    chord, (S.hearBand h).coeff_row (unary_axes w) (unary_axes x) f hk hf,
    (S.screenF D).map_sum,Preadditive.sum_comp, Preadditive.comp_sum]
  simp_rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, S.reader_prismR w h]
  exact Finset.sum_congr rfl fun i _ =>
    ((S.screenF D).map_zsmul (r := f j i) (f := S.prismR [z] w () i)).symm

omit hk hf in
@[reassoc]
lemma π_chord (M : Matrix x.ι w.ι ℤ) (h : S.Rings w x M) (ps) :
    S.π w ps ≫ S.chord w x M ps = S.chordX w x M ≫ S.π x ps := by
  have u : (WAtom.coeff w x M).op.Heard S [] := ⟨h, by simp⟩
  simpa only [S.res_nil] using! u.res_hom (by simp) (S.restr_nil ps)

@[reassoc]
lemma slide_chord_k (h : STw.Files p (AP s t) D z) :
    S.slide w s t D z ≫ S.beamInt s t (x := x) f =
    (S.screenF D).map (S.chordX w x f) ≫ S.slide x s t D z := by
  rw [slide,slide,Category.assoc, S.reader_chord_k f hk hf h,
    S.screenπ_map,S.screenπ_map, ← (S.screenF D).map_comp_assoc]
  rw [S.π_chord f hf, (S.screenF D).map_comp, Category.assoc]

end

variable (f : w.coeff ⟶ x.coeff) (hf : S.Rings w x f.matrix)
include hf

@[reassoc]
lemma reader_chord (h : STw.Files p (AP s t) D z) :
    S.reader w s t D z ≫ S.beamInt s t (x := x) f.matrix =
    (S.screenF D).map (S.chord w x f.matrix _) ≫ S.reader x s t D z :=
  S.reader_chord_k _ f.isEquivariant.isKEquivariant hf h

@[reassoc]
lemma slide_chord (h : STw.Files p (AP s t) D z) :
    S.slide w s t D z ≫ S.beamInt s t (x := x) f.matrix =
    (S.screenF D).map (S.chordX w x f.matrix) ≫ S.slide x s t D z :=
  S.slide_chord_k _ f.isEquivariant.isKEquivariant hf h

end Sense

def _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Loads (D : Pole) (s : ℝ) : Prop :=
  ∀ x : PlaceOver (.infinite ()), D x.lab = -s

namespace Sense

variable {R : Realization} [R.World] {p : Nat.Primes}
variable (S : Sense R p Unit)
variable {s t s' t' : ℝ} {D D' : Pole}

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Loads.files (h : D.Loads s) (t : ℝ) :
    STw.Files p (AP s t) D (APcut p s t) := by
  exact ⟨fun x _ => (h x).trans (by simp [AP]), rfl⟩

lemma APC_le (h : t-s ≤ t'-s') : APcut p s t ≤ APcut p s' t' := by
  apply (TMap.ofHom (STw.path p)).lin.monotone'
  change (AP s t).depth ≤ (AP s' t').depth
  simp only [AP,Pane.band_depth]
  exact fun x => mul_le_mul_of_nonneg_right (sup_le_sup_right h _) (Pole.atBase_nonneg _ x)

abbrev roll (w : Wrd Unit) (D : Pole) (s t : ℝ) :=
  S.slide w s t D (APcut p s t)

variable (w : Wrd Unit)

@[reassoc]
lemma roll_shrink (h : D.Loads s) (l : t' ≤ t) :
    S.roll w D s t ≫ S.beam _ ((AP s t).move (AP s t') _) =
    S.roll w D s t' :=
  S.slide_shrink w (h.files _) (h.files _) (APC_le (by linarith))

lemma roll_equal (e : t-s=t'-s') :
    S.roll w D s t = S.slide w s t D (APcut p s' t') := by
  rw [roll,le_antisymm (APC_le e.le) (APC_le e.ge)]

@[reassoc]
lemma beam_comp {s'' t'' : ℝ}
    (f : (AP s t).obj _ ⟶ (AP s' t').obj _)
    (g : (AP s' t').obj _ ⟶ (AP s'' t'').obj _) (m : BSD.Shape) :
    S.beam m f ≫ S.beam m g = S.beam m (f ≫ g) := by
  rw [beam,beam,beam,Log.Proj.Hom.raw_comp,(Log.Raw.copies m).map_comp, (R.eye p S.n).map_comp]

variable {w}

/-- Reduce a reading identity to one with equal-length intervals. -/
lemma roll_extend {w' : Wrd Unit}
    (h : D.Loads s) (h' : D'.Loads s')
    (k : S.eyeL w.ι s t ⟶ S.eyeL w'.ι s' t')
    (g : S.screen (S.X w) D ⟶ S.screen (S.X w') D')
    (big : ∀ a b : ℝ, t ≤ a → t' ≤ b → a - s = b - s' →
      ∀ z : Cut (STw p Unit), STw.Files p (AP s a) D z → STw.Files p (AP s' b) D' z →
      ∃ k' : S.eyeL w.ι s a ⟶ S.eyeL w'.ι s' b,
        S.beam _ ((AP s a).move (AP s t) _) ≫ k =
          k' ≫ S.beam _ ((AP s' b).move (AP s' t') _) ∧
        S.slide w s a D z ≫ k' = g ≫ S.slide w' s' b D' z) :
    S.roll w D s t ≫ k = g ≫ S.roll w' D' s' t' := by
  obtain ⟨a,b,la,lb,e⟩ : ∃ a b, t ≤ a ∧ t' ≤ b ∧ a-s=b-s' := by
    let c := max (t-s) (t'-s')
    have hc : t-s ≤ c := le_max_left ..
    have kc : t'-s' ≤ c := le_max_right ..
    exact ⟨c+s,c+s',by linarith,by linarith,by ring⟩
  have ez : APcut p s a = APcut p s' b :=
    le_antisymm (APC_le e.le) (APC_le e.ge)
  obtain ⟨k',sq,l⟩ := big a b la lb e _ (h.files _) (by rw [ez]; exact h'.files _)
  rw [← S.roll_shrink w h la, ← S.roll_shrink w' h' lb, Category.assoc, sq,
    ← Category.assoc, roll,l, Category.assoc, ez]

@[reassoc]
lemma roll_go (h : D.Loads s) (h' : D'.Loads s') (l : D ≤ D') (k : t' ≤ t) (e : s' ≤ s) :
    S.roll w D s t ≫ S.beam _ ((AP s t).move (AP s' t') _) =
    S.screenGo _ l ≫ S.roll w D' s' t' := by
  apply S.roll_extend h h'
  intro a b la lb wth z ha hb
  refine ⟨_, ?_, S.slide_move_go _ ha hb l⟩
  rw [S.beam_comp, S.beam_comp,
    Pane.move_move (R.binary_sWire _) (Pane.canMove_band _ le_rfl la)
      (Pane.canMove_band _ e k),
    Pane.move_move (R.binary_sWire _) (Pane.canMove_band _ e (by linarith))
      (Pane.canMove_band _ le_rfl lb)]

end Sense
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
