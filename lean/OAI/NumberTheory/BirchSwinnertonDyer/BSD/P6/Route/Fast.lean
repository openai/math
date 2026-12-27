module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route.Slide
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Tracks
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Basic

/-!
# Colorfastness: the coherence of colors

Equivariance of rewiring in color tensors. Diagonal dormant
projectors on swatches; tightening and widening colors. Relations
with vacua.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route

open CategoryTheory BSD.Bound BSD.P3.Vol

variable {C : Type*} [Category C] [Preadditive C] [Linear ℝ C] [CostCat C]
variable {W : C}


open Motion Log

variable {R : Ray W} {s t u : Region W} {X Y Z : Deck W}

/-- Agreement along a permutation. -/
def Fast (a : Color R s X) (b : Color R s Y) (f : ∀ i, X.sh i ≃ Y.sh i) : Prop :=
  (dye R s).Equivar (stamp R s (fun i => f i)) a b

namespace Fast

lemma turn_id (R : Ray W) (s : Region W) (f : ∀ i, X.sh i ≃ Y.sh i) :
    stamp R s (fun i => f i) ≫ stamp R s (fun i => (f i).symm) = 𝟙 _ := by
  apply FMat.Hom.ext
  simp only [FMat.Hom.comp_mat, FMat.Hom.id_mat, stamp]
  funext i x y
  rw [MF.mul_insert_apply,MF.insert_apply,Equiv.symm_apply_apply,MF.one_apply,
    Matrix.one_apply]
  simp only [eq_comm]

variable {a : Color R s X} {b c : Color R s Y} {f : ∀ i, X.sh i ≃ Y.sh i}

lemma symm (h : Fast a b f) : Fast b a (fun i => (f i).symm) := by
  have e : stamp R s (fun i => (f i).symm) ≫ stamp R s (fun i => f i) = 𝟙 _ :=
    turn_id _ _ _
  unfold Fast Bimod.Equivar Bimod.Square at *
  rw [← Bimod.id_pre _ b, ← e, Bimod.comp_pre, ← h, Bimod.pre_post, Bimod.post_post,
    turn_id, Bimod.post_id]

lemma unique (h : Fast a b f) (h' : Fast a c f) : b = c := by
  have e : stamp R s (fun i => (f i).symm) ≫ stamp R s (fun i => f i) = 𝟙 _ :=
    turn_id _ _ _
  unfold Fast Bimod.Equivar Bimod.Square at h h'
  rw [← Bimod.id_pre (dye R s) b, ← e, Bimod.comp_pre, ← h, h',
    ← Bimod.comp_pre, e, Bimod.id_pre]

lemma pre (h : Fast a b f)
    (p : swatch R s X ⟶ swatch R s X) (q : swatch R s Y ⟶ swatch R s Y)
    (e : p ≫ stamp R s (fun i => f i) = stamp R s (fun i => f i) ≫ q) :
    Fast ((dye R s).pre p a) ((dye R s).pre q b) f := by
  unfold Fast Bimod.Equivar Bimod.Square at *
  rw [Bimod.pre_post,h, ← Bimod.comp_pre, e, Bimod.comp_pre]

lemma slides [CostLinear ℝ C] (h : Fast a b f) :
    Slides a b (QMat.push (fun i => f i)) :=
  .push h

end Fast

lemma raw_relabel {A B : (R.row s).Cat (Cab R.t)}
    {a : (R.G.edge (R.row s)).Hom A A} {b : (R.G.edge (R.row s)).Hom B B}
    {r : Proj.Relabel A B}
    (h : (R.G.edge (R.row s)).Equivar r.hom a b) :
    (dye R s).Equivar r.permute a.val b.val :=
  ((dye R s).square_relabel_iff (R.G.precise (R.row s)) a b r r).mp h

lemma tint_relabel [CostLinear ℝ C] {A B : s.arch.Cat}
    {a : R.Act s A} {b : R.Act s B} {r : Proj.Relabel A B}
    (h : (R.plain s).Equivar r.hom a b) :
    Fast (tint a) (tint b) r.e := by
  change (R.G.edge (R.row s)).Equivar ((R.funnel s false).reindex.functor.map r.hom) a b at h
  rw [r.pull_hom] at h
  exact raw_relabel h

/-- Inclusion to a larger region. -/
def bleach (h : s ≤ t) (a : Color R s X) : Color R t X :=
  (R.G.pullRaw (Region.row_change h R.toLens)).edge a

lemma bleach_id (a : Color R s X) : bleach (le_refl s) a = a :=
  R.G.pullRaw_refl _

/-- The wire color. -/
def white (R : Ray W) (s : Region W) : Color R s 1 :=
  R.G.wire (R.row s)

lemma assoc_fast {l r z : Region W}
    (p : s.Joint t l) (q : l.Joint u z) (m : t.Joint u r) (j : s.Joint r z)
    (a : Color R s X) (b : Color R t Y) (c : Color R u Z) :
    Fast (blend q (blend p a b) c) (blend j a (blend m b c))
      (fun _ => Equiv.prodAssoc ..) :=
  raw_relabel (s := z) (R.G.assoc (p.external R.toLens) (q.external R.toLens)
    (m.external R.toLens) (j.external R.toLens)
    (ink a) (ink b) (ink c))

lemma right_fast (j : s.Joint t u) (a : Color R s X) :
    Fast (blend j a (white R t)) (bleach j.left a)
      (fun _ => Equiv.prodPUnit _) :=
  raw_relabel (s := u) (R.G.runit (j.external R.toLens) (ink a))

lemma left_fast (j : s.Joint t u) (b : Color R t Y) :
    Fast (blend j (white R s) b) (bleach j.right b)
      (fun _ => Equiv.punitProd _) :=
  raw_relabel (s := u) (R.G.lunit (j.external R.toLens) (ink b))

abbrev Fog (s : Region W) := s.Vacuum Place.cost

def glazeRep (V : Fog s) (X : Deck W) : Proj.Rep (foil s X) (foil s X) :=
  Slides.foilRep (f := fun i => Matrix.diagonal (fun _ => V.p i.1)) (by
    refine ⟨X.size, X.size, ?_, ?_⟩
    · intro i x y
      rw [Matrix.diagonal_apply]
      split
      · exact V.mem _
      · exact s.S.zero_mem
    · obtain ⟨P,h⟩ := V.atD.weight
      refine ⟨P, ?_⟩
      rintro ⟨i,x,y⟩ a ha
      dsimp
      rw [Matrix.diagonal_apply]
      split
      · exact h i a ha
      · exact le_of_eq_of_le (CostCat.ocost_zero _) zero_le)

/-- Diagonal swatch projector. -/
def glaze (R : Ray W) (V : Fog s) (X : Deck W) : swatch R s X ⟶ swatch R s X where
  mat p := Matrix.diagonal (fun _ => V.p (R.sample p).1)
  good := ((R.funnel s false).reindex.mapRep (glazeRep V X)).good

/-- Project a color by the dormant projector, acting on the source. -/
def shade (V : Fog s) (a : Color R s X) : Color R s X :=
  (dye R s).pre (glaze R V X) a

section
variable (V U H : Fog s) (a : Color R s X)

lemma shade_id (e : ∀ i, V.p i = 1) : shade V a = a := by
  have h : glaze R V X = 𝟙 _ := by
    apply FMat.Hom.ext
    rw [FMat.Hom.id_mat]
    dsimp only [glaze]
    funext p x y
    rw [Matrix.diagonal_apply,e,MF.one_apply,Matrix.one_apply]
  rw [shade,h,Bimod.id_pre]

lemma shade_shade (e : ∀ i, V.p i * U.p i = H.p i) :
    shade U (shade V a) = shade H a := by
  have h : glaze R U X ≫ glaze R V X = glaze R H X := by
    apply FMat.Hom.ext
    rw [FMat.Hom.comp_mat]
    funext i
    simp [glaze,MF.mul_apply,e]
  unfold shade
  rw [← Bimod.comp_pre,h]

lemma stamp_glaze (f : ∀ i, X.sh i → Y.sh i) :
    glaze R V X ≫ stamp R s f = stamp R s f ≫ glaze R V Y := by
  apply FMat.Hom.ext
  simp only [FMat.Hom.comp_mat,stamp,glaze]
  funext i x y
  rw [MF.mul_apply,MF.mul_apply,Matrix.mul_diagonal,Matrix.diagonal_mul,MF.insert_apply]
  split <;> simp

lemma Fast.shade {a : Color R s X} {b : Color R s Y} {f}
    (h : Fast a b f) : Fast (shade V a) (shade V b) f := by
  exact h.pre _ _ (stamp_glaze V _)

end

lemma bleach_shade (V : Fog s) (U : Fog t) (e : ∀ i, V.p i = U.p i)
    (h : s ≤ t) (a : Color R s X) :
    bleach h (shade V a) = shade U (bleach h a) := by
  have e' : ((Region.row_change h R.toLens).reindex (Cab R.t)).fmat.map (glaze R V X) =
      glaze R U X := by
    apply FMat.Hom.ext
    change (fun i => Matrix.diagonal (fun _ => V.p (R.sample i).1)) = _
    simp only [e]
    rfl
  unfold bleach shade
  rw [Bimod.Map.pre,e']

lemma bleach_bleach (h : s ≤ t) (g : t ≤ u) (a : Color R s X) :
    bleach g (bleach h a) = bleach (h.trans g) a :=
  R.G.pullRaw_trans _ _ _

lemma bleach_white (R : Ray W) (h : s ≤ t) : bleach h (white R s) = white R t :=
  R.G.pullMask ..

lemma bleach_blend {s' t' u' : Region W} (js : s.Joint t u) (js' : s'.Joint t' u')
    (p : s ≤ s') (q : t ≤ t') (r : u ≤ u')
    (a : Color R s X) (b : Color R t Y) :
    bleach r (blend js a b) = blend js' (bleach p a) (bleach q b) :=
  R.G.pullRaw_tensor ..

lemma kron_glaze (j : s.Joint t u)
    (V : Fog s) (U : Fog t) (H : Fog u) (e : ∀ i, V.p i * U.p i = H.p i) :
    ((j.external R.toLens).kron (Cab R.t)).fmap (glaze R V X) (glaze R U Y) =
      glaze R H (X*Y) := by
  apply FMat.Hom.ext
  dsimp only [Kronecker.fmap,glaze]
  funext i x y
  rw [MF.kron_apply,Matrix.diagonal_apply,Matrix.diagonal_apply,Matrix.diagonal_apply]
  obtain ⟨x,p⟩ := x
  obtain ⟨y,q⟩ := y
  dsimp only
  split
  · split
    · subst y q; rw [e,_root_.ite_eq_left rfl]
    · rename_i h; rw [mul_zero,_root_.ite_eq_right (fun g => h (congrArg Prod.snd g))]
  · rename_i h; rw [zero_mul,_root_.ite_eq_right (fun g => h (congrArg Prod.fst g))]

lemma blend_shade (j : s.Joint t u)
    (V : Fog s) (U : Fog t) (H : Fog u) (e : ∀ i, V.p i * U.p i = H.p i)
    (a : Color R s X) (b : Color R t Y) :
    blend j (shade V a) (shade U b) = shade H (blend j a b) := by
  unfold blend shade
  rw [Bimod.Map₂.pre,kron_glaze j V U H e]

lemma glaze_one_entry (R : Ray W) (V : Fog s) (p x y) :
    (glaze R V 1).mat p x y = V.p (R.sample p).1 := by
  dsimp only [glaze]
  rw [Matrix.diagonal_apply,_root_.ite_eq_left (by cases x; cases y; rfl)]

variable [CostLinear ℝ C]

omit [CostLinear ℝ C] in
lemma wire_glaze (R : Ray W) (V : Fog s) :
    ((R.funnel s false).reindex.mapRep V.plainD.inclusionRep).frm = glaze R V 1 := by
  apply FMat.Hom.ext
  funext i x y
  erw [glaze_one_entry]

lemma post_wire {V : Fog s} (v : R.Wire V) :
    (dye R s).post (tint v) (glaze R V 1) = tint v := by
  rw [← wire_glaze]
  exact v.prop.2

lemma tint_wire {V : Fog s} {v : R.Wire V} (h : R.Inside v) :
    tint v = shade V (white R s) := by
  have e := (tint_arrow_iff v (R.unit s) V.plainD.inclusionRep).mp h
  unfold Bimod.Equivar Bimod.Square at e
  erw [wire_glaze,post_wire] at e
  exact e

lemma QMat.wire_through (f : QMat X Y) :
    QMat.cutR Y * ((f.tensor (1 : QMat (b := sea W) 1 1)) * QMat.addR X) = f := by
  have p : (cutR Y).Represents (MF.select _ (fun _ x => (x,()))) :=
    push_represents_select _ _ (fun _ _ => rfl) (fun _ _ => rfl)
  have h := f.represents_mat
  refine (p.mul ((h.tensor .one).mul (.push _))).eq h ?_
  funext i x y
  rw [MF.select_mul_apply,MF.mul_insert_apply,MF.kron_apply,MF.one_apply,
    Matrix.one_apply_eq, _root_.mul_one]

lemma Slides.frame {f : QMat X Y} {a : Color R s X} {b : Color R s Y}
    (hf : Slides a b f) (j : s.Joint t u) (v : Color R t 1)
    {c : Color R u X} {d : Color R u Y}
    (hc : Fast (blend j a v) c (fun _ => Equiv.prodPUnit _))
    (hd : Fast (blend j b v) d (fun _ => Equiv.prodPUnit _)) :
    Slides c d f := by
  rw [← QMat.wire_through f]
  exact hd.slides.mul ((hf.tensor j (.one v)).mul hc.symm.slides)

lemma Slides.bleach_joint {f : QMat X Y} {a : Color R s X} {b : Color R s Y}
    (hf : Slides a b f) (j : s.Joint t u) :
    Slides (bleach j.left a) (bleach j.left b) f :=
  hf.frame j (white R t) (right_fast j a) (right_fast j b)

omit [CostLinear ℝ C] in
abbrev activeRay {bound : ℝ} (x : ℂ) (G : EdgeKit W (Cab bound)) : Ray W :=
  ⟨Lens.activate bound x, G⟩

section
variable {x z r : ℂ} {bound : ℝ} {G : EdgeKit W (Cab bound)}

/-- Tracks from a pair of global arrows sliding in a region. -/
lemma Slides.tracks (j : s.Joint t ⊤) {V : Fog s} {v : (activeRay x G).Wire V}
    (hv : (activeRay x G).Inside v)
    {a : Color (activeRay x G) s X} {T : QMat X X} {h : QMat 1 X}
    (st : Slides a a T) (sh : Slides (tint v) a h)
    {T₀ h₀} (rt : T.Represents T₀) (rh : h.Represents h₀)
    (disk : WithinPlot x z r) (k : ℕ) :
    Tracks G (testBase W) (testMatrix T₀ h₀ V.p bound z r k) := by
  let R := activeRay x G
  let F := R.funnel (⊤ : Region W) false
  let w := Region.row_change j.left R.toLens
  let p := (w.reindex (Cab R.t)).fmat.map (glaze R V 1)
  let c := bleach j.left (tint v)
  have hp : (dye R ⊤).pre p (white R ⊤) = c := by
    calc _ = (dye R ⊤).pre p (bleach j.left (white R s)) := by rw [bleach_white]
         _ = bleach j.left (shade V (white R s)) :=
           ((R.G.pullRaw w).pre (glaze R V 1) _).symm
         _ = c := by rw [← tint_wire hv]
  have hq : (dye R ⊤).post c p = c :=
    ((R.G.pullRaw w).post (tint v) (glaze R V 1)).symm.trans (by rw [post_wire]; rfl)
  exact Tracks.of_funnel R.G F rt.good rh.good p c (bleach j.left a) hp hq
    ((st.bleach_joint j).herald rt) ((sh.bleach_joint j).herald rh) disk k

end

/-! ## Sliding the dormant projectors -/

/-- The diagonal projector intertwines the color. -/
def Suspends (V : Fog s) (a : Color R s X) : Prop :=
  (dye R s).Equivar (glaze R V X) a a

namespace Suspends
variable {V : Fog s}

section
omit [CostLinear ℝ C]

lemma rename {a : Color R s X} {b : Color R s Y} (ha : Suspends V a) {f}
    (hf : Fast a b f) : Suspends V b := by
  have e : stamp R s (fun i => (f i).symm) ≫ stamp R s (fun i => f i) = 𝟙 _ :=
    Fast.turn_id _ _ _
  have hg := hf.symm
  unfold Fast Suspends at *
  have h := Bimod.Square.comp hg (ha.comp hf)
  rw [stamp_glaze, ← Category.assoc, e, Category.id_comp] at h
  exact h

lemma blend {U : Fog t} {H : Fog u} {a : Color R s X} {b : Color R t Y}
    (ha : Suspends V a) (hb : Suspends U b) (j : s.Joint t u)
    (e : ∀ i, V.p i * U.p i = H.p i) :
    Suspends H (blend j a b) := by
  unfold Suspends
  rw [← kron_glaze j V U H e]
  exact (R.G.tensorRaw (j.external R.toLens)).square ha hb

lemma blot_glaze (f : ∀ i, Y.sh i → X.sh i) :
    glaze R V X ≫ blot R s f = blot R s f ≫ glaze R V Y := by
  apply FMat.Hom.ext
  simp only [FMat.Hom.comp_mat, blot, glaze]
  funext i x y
  rw [MF.mul_apply, MF.mul_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, MF.select_apply]
  split <;> simp

lemma palette {I : Type} [Fintype I] [DecidableEq I]
    (S : I → Deck W) (a : ∀ i, Color R s (S i)) (ha : ∀ i, Suspends V (a i)) :
    Suspends V (palette S a) := by
  unfold Suspends at *
  unfold Route.palette Bimod.Equivar Bimod.Square
  rw [Bimod.sum_post, Bimod.pre_sum]
  exact Finset.sum_congr rfl fun i _ => ((ha i).postcomp (stamp_glaze V _).symm).precomp
    (blot_glaze _).symm

end

lemma wire (v : R.Wire V) : Suspends V (tint v) := by
  unfold Suspends Bimod.Equivar Bimod.Square
  erw [post_wire v, ← wire_glaze]
  exact v.prop.1.symm

lemma native {A : PCat s.stage} (a : R.On s A) (ha : Nailed V.p A) :
    Suspends V (tint a) := by
  let e : swatch R s (frame ((s.static false).obj (s.plain A))) ⟶
      swatch R s (frame ((s.static false).obj (s.plain A))) :=
    ((R.funnel s false).reindex.functor.obj (s.plain A)).frameE
  have el : glaze R V _ ≫ e = e := by
    apply FMat.Hom.ext
    rw [FMat.Hom.comp_mat]
    funext i x y
    dsimp only [glaze]
    rw [MF.mul_apply,Matrix.mul_diagonal]
    exact (ha (R.sample i).1 _ _).right
  have er : e ≫ glaze R V _ = e := by
    apply FMat.Hom.ext
    rw [FMat.Hom.comp_mat]
    funext i x y
    dsimp only [glaze]
    rw [MF.mul_apply,Matrix.diagonal_mul]
    exact (ha (R.sample i).1 _ _).left
  have hl : (dye R s).pre e (tint a) = tint a := a.prop.1
  have hr : (dye R s).post (tint a) e = tint a := a.prop.2
  unfold Suspends Bimod.Equivar Bimod.Square
  refine Eq.trans (b := tint a) ?_ ?_
  · rw [← hr, Bimod.post_post, er]
  · rw [← hl, ← Bimod.comp_pre, el]

lemma slides {a : Color R s X} (ha : Suspends V a) :
    ∃ f : QMat X X, Slides a a f ∧
      f.Represents (fun i => Matrix.diagonal (fun _ => sconst (V.p i.1))) := by
  let k := glazeRep V X
  have e := view_rep ((s.pm false).static.mapRep k)
  refine ⟨_, .via_static k ha e, e.congr ?_⟩
  change PMBase.staticMF (m := X.sh) (fun i => Matrix.diagonal (fun _ => V.p i.1)) = _
  funext i x y
  rw [PMBase.staticMF_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
  split
  · rfl
  · exact map_zero _

end Suspends

lemma Slides.clip {V : Fog s} {a : Color R s X} {b : Color R s Y}
    {f : QMat X Y} (h : Slides a b f)
    (ha : Suspends V a) (hb : Suspends V b) {M} (hf : f.Represents M) :
    ∃ g, Slides a b g ∧ g.Represents (berthClip (fun i => V.p i.1) M) := by
  obtain ⟨x,hx,rx⟩ := ha.slides
  obtain ⟨y,hy,ry⟩ := hb.slides
  refine ⟨_, (hy.mul h).mul hx, ((ry.mul hf).mul rx).congr ?_⟩
  funext i x y
  rw [MF.mul_apply,Matrix.mul_diagonal,MF.mul_apply,Matrix.diagonal_mul]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route
