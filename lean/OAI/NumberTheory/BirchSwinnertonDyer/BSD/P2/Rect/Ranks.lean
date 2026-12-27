module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TwistWidth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Volume
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.NullKernel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Flexible
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Stats
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Functor.LenPres
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Functor

/-!
# Cut ranks

Lattice-expression sizes on the cuts at each box. Includes scaling on
spectator axes and transfer through seam kernels.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Rect

open Arc
variable {C : Type*} [Category* C]
variable {I : Type*}

attribute [local instance 2000] Preorder.smallCategory

open SharedCat
open BirchSwinnertonDyer.CategoryTheory.Subobject
open _root_.CategoryTheory.Subobject hiding inf inf_le_left inf_le_right le_inf sup sInf sInf_le le_sInf sSup sSup_le le_sSup
variable [Abelian C]


inductive Letter (I : Type*) where
  | bot
  | top
  | edge (i : I) {a : Pole} (ha : 0 ≤ a)

variable {J : Type*}

def Letter.map (e : I → J) : Letter I → Letter J
  | .bot => .bot
  | .top => .top
  | .edge i ha => .edge (e i) ha

abbrev Ranks (I : Type*) := (I → Pole) → Stats (Letter I)

def config (V : Net (I → Pole) C) (B : I → Pole) :
    Letter I → Subobject (V.obj B)
  | .bot => ⊥
  | .top => ⊤
  | .edge i ha => cut V B i ha

variable {V W : Net (I → Pole) C} {B D E : I → Pole} {i j : I} {o : I → ℝ}
variable {a b : Pole} {x y : Tick} {p q : Profile} {s t : SeamTuple I Seam}

theorem cut_slice (V : Net (I → Pole) C) (e : J ↪ I) (B : I → Pole)
    (D : J → Pole) (i) (ha : 0 ≤ a) :
    cut (slice V e B) D i ha =
      (cut V (puts e B D) (e i) ha : Subobject (V.obj (puts e B D))) := by
  apply image_go_eq V
  simp [lower]

theorem config_slice (V : Net (I → Pole) C) (e : J ↪ I) (B : I → Pole) (D : J → Pole) :
    config (slice V e B) D = config V (puts e B D) ∘ Letter.map e := by
  funext l
  cases l with
  | bot | top => rfl
  | edge i ha => exact cut_slice V e B D i ha

theorem pairKernel_slice [SubobjectComplete C] (V : Net (I → Pole) C)
    (e : J ↪ I) (B : I → Pole) (D : J → Pole) (i j p) :
    pairKernel (slice V e B) D i j p = pairKernel V (puts e B D) (e i) (e j) p := by
  simp only [pairKernel,test,cut_slice]


variable [Length C]

def ranks (V : Net (I → Pole) C) : Ranks I :=
  fun B => stats (config V B)

theorem ranks_top (V : Net (I → Pole) C) (B) :
    ranks V B (.atom .top) = len (V.obj B) := size_top _

theorem volume_of_rank {c : ℝ} (m : VolumeLaw o c V) (e : ranks W = ranks V) :
    VolumeLaw o c W :=
  fun B => by rw [← ranks_top,e,ranks_top,m B]

theorem ranks_slice (V : Net (I → Pole) C) (e : J ↪ I) (B : I → Pole) (D : J → Pole) :
    ranks (slice V e B) D = select (Letter.map e) (ranks V (puts e B D)) := by
  rw [ranks,ranks,select_stats,config_slice]

theorem stats_push {X Y : C} (f : X ⟶ Y) [Mono f]
    {A : J → Subobject X} {S : J → Subobject Y} (h : ∀ j, push f (A j) = S j) :
    stats A = stats S :=
  stats_map _ (push_inf f) (push_sup f) (size_push_of_mono f) h

omit [Length C] in
theorem cut_iso [Length C] (e : V ≅ W) (B i) (ha : 0 ≤ a) :
    push (e.app B).hom (cut V B i ha) = cut W B i ha := by
  refine le_antisymm (cut_natural e.hom _ _ ha).push_le ?_
  rw [push_iso]
  exact (cut_natural e.inv _ _ ha).le_pull

theorem ranks_iso (e : V ≅ W) : ranks V = ranks W := by
  funext B
  apply stats_push (e.app B).hom
  intro l
  cases l with
  | bot => exact push_bot _
  | top => rw [push_iso,config,config,pull_top]
  | edge i ha => exact cut_iso e _ _ ha

variable {C' : Type*} [Category* C'] [Abelian C'] [Length C']
  {U : Net (I → Pole) C'}

theorem ranks_exact (V : Net (I → Pole) C) {F : C ⥤ C'}
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] (h : F.LenPres) :
    ranks V = ranks (V ⋙ F) := by
  let := F.additive_of_preserves_binary_products
  funext B
  apply stats_map _ (fmap_inf F) (fmap_sup F) h.size_fmap
  intro l
  cases l with
  | bot => exact fmap_bot F
  | top => exact fmap_top F
  | edge => exact fmap_image _ _

omit [Length C] in section

theorem input_congr [Length C] {A : Type*} [Preorder A] (F : Net (I → A) C)
    {x : I → A} {d d' : A} (e : d = d') {h : d ≤ x i} {k : d' ≤ x i} :
    input F x i h = input F x i k := by subst e; rfl

theorem output_congr [Length C] {A : Type*} [Preorder A] (F : Net (I → A) C)
    {x : I → A} {d d' : A} (e : d = d') {h : x i ≤ d} {k : x i ≤ d'} :
    output F x i h = output F x i k := by subst e; rfl

end

theorem cut_slide (ne : i ≠ j) (l : Loc j E B a) (m : Loc j E D b)
    (f : (axis V j).obj a ⟶ (axis V j).obj b) {p} (hp : 0 ≤ p) :
    MapsTo (slide l m f) (cut V B i hp) (cut V D i hp) := by
  have e : D i - p = B i - p := by rw [m.eq,l.eq,put_ne _ _ _ ne,put_ne _ _ _ ne]
  rw [cut_input,cut_input,input_congr V e (k := e.ge.trans (sub_le_self _ hp))]
  exact input_slide ne l m f


theorem BoxLaw.ranks_axis (h : BoxLaw o V) (e : J ↪ I) (B : I → Pole)
    {i} (hi : i ∉ Set.range e) (t : LatTerm (Letter J)) :
    ∃ c, ∀ p, select (Letter.map e) (ranks V (put i B p)) t =
      c * (mass p + o i)⁺ := by
  simp only [ranks,select_stats]
  unfold stats
  apply h.size_axis
  intro p q f
  refine term_rel (MapsTo _) MapsTo.inf MapsTo.sup ?_ t
  intro l; cases l with
  | bot => exact .bot ..
  | top => exact .top ..
  | edge j ha => exact cut_slide (fun g => hi ⟨j,g⟩) (lp ..) (lp ..) f ha

section
variable [Finite I]

theorem BoxLaw.ranks_slice_unit (h : BoxLaw o V) (e : J ↪ I)
    {B : I → Pole} (u : ∀ i, i ∉ Set.range e → mass (B i) + o i = 1)
    (D : I → Pole) (X : J → Pole) :
    ranks (Rect.slice V e D) X = rest o D (Set.range e) • ranks (Rect.slice V e B) X := by
  classical
  let r (i : I) := if i ∈ Set.range e then 1 else (mass (D i) + o i)⁺
  have prod : (∏ᶠ i, r i) = rest o D (Set.range e) := by
    rw [fp_slice e,show (∏ᶠ j, r (e j)) = 1 from by simp [r],mul_one]
    exact outside_congr fun _ g => _root_.ite_eq_right g
  rw [← prod,ranks_slice,ranks_slice]
  funext t
  rw [Pi.smul_apply,smul_eq_mul,mul_comm]
  refine scale_many (fun A => select (Letter.map e) (ranks V A) t) _ _ _ ?_
  intro i A
  by_cases g : i ∈ Set.range e
  · obtain ⟨j,rfl⟩ := g; simp [r]
  obtain ⟨c,hc⟩ := h.ranks_axis e A g t
  rw [puts_out _ _ _ g,puts_out _ _ _ g,hc,hc,u i g]
  dsimp [r]
  rw [_root_.ite_eq_right g]
  simp

theorem BoxLaw.ranks_slice_scale (h : BoxLaw o V) (e : J ↪ I)
    (b : rest o B (Set.range e) ≠ 0) (D : I → Pole) (X : J → Pole) :
    ranks (Rect.slice V e D) X =
      (rest o D (Set.range e) / rest o B (Set.range e)) • ranks (Rect.slice V e B) X := by
  obtain ⟨A,u,_⟩ := exists_vol_one (P := Pole) o
  have k := h.ranks_slice_unit e (fun i _ => u i)
  rw [k D,k B,smul_smul,div_mul_cancel₀ _ b]

end


variable [Length.Complete C] [Length.Complete C']

def stamp (V : Net (I → Pole) C) (s : SeamTuple I Seam) : Ranks I :=
  fun B => stats fun l => seamKernel V B s ⊓ config V B l

@[simp] theorem stamp_zero (V : Net (I → Pole) C) : stamp V 0 = ranks V := by
  funext B; simp only [stamp,ranks,seamKernel_zero,top_inf_eq]

theorem stamp_top (V : Net (I → Pole) C) (s B) :
    stamp V s B (.atom .top) = size (seamKernel V B s) := by
  simp [stamp,stats,config]

namespace Hull
variable (V B U D)

omit [Length.Complete C] [Length.Complete C'] in
theorem cut [Length.Complete C] [Length.Complete C'] (i : I) (ha : 0 ≤ a) :
    Hull (config V B) (config U D) (cut V B i ha) (cut U D i ha) :=
  atom (config V B) (config U D) (.edge i ha)

omit [Length.Complete C] [Length.Complete C'] in
theorem top [Length.Complete C] [Length.Complete C'] :
    Hull (config V B) (config U D) ⊤ ⊤ :=
  atom (config V B) (config U D) .top

theorem pair (i j p) :
    Hull (config V B) (config U D) (pairKernel V B i j p) (pairKernel U D i j p) :=
  iInf (top ..) fun x => iInf (top ..) fun y => iInf (top ..) fun _ =>
    sup (cut V B D U i x.nonneg) (cut V B D U j y.nonneg)

theorem seam (s) :
    Hull (config V B) (config U D) (seamKernel V B s) (seamKernel U D s) :=
  iInf (top ..) fun _ => iInf (top ..) fun _ => pair ..

theorem challenge (i j p) :
    Hull (config V B) (config U D) (challengeKernel V B i j p) (challengeKernel U D i j p) := by
  cases p with
  | unary a ha => exact cut V B D U i ha
  | edge p => exact pair V B D U i j p

end Hull

theorem stamp_scale {c : ℝ} (e : ranks U D = c • ranks V B) (s) :
    stamp U s D = c • stamp V s B :=
  Hull.stats_scale e (fun _ => (Hull.seam ..).inf (Hull.atom ..))

theorem stamp_eq (e : ranks V B = ranks U D) (s) :
    stamp V s B = stamp U s D :=
  Hull.stats_eq e (fun _ => (Hull.seam ..).inf (Hull.atom ..))


theorem Propagates.transfer {p q : Challenge} {g : Pole} {hg : 0 ≤ g} {θ : ℝ} {o' : I → ℝ}
    (v : Propagates o V i j p q hg θ)
    (rel : ∀ D, ∃ B, (∀ k, mass (B k)+o k = mass (D k)+o' k) ∧
      ∃ c : ℝ, ranks U D = c • ranks V B) :
    Propagates o' U i j p q hg θ := by
  intro D hi hj
  obtain ⟨B,w,c,e⟩ := rel D
  exact (Hull.cut V B D U j hg).le
    ((Hull.challenge ..).sup (Hull.challenge ..)) e
    (v B (by rw [w]; exact hi) (by rw [w]; exact hj))

section

variable (V) (e : J ↪ I) (B : I → Pole) (X : J → Pole)

theorem challenge_slice (i j p) :
    challengeKernel (slice V e B) X i j p = challengeKernel V (puts e B X) (e i) (e j) p := by
  cases p with
  | unary a ha => exact cut_slice _ _ _ _ _ ha
  | edge => exact pairKernel_slice ..

theorem seamKernel_slice (s) :
    seamKernel (slice V e B) X s = seamKernel V (puts e B X) (s.extend e) := by
  refine le_antisymm ((le_seamKernel (V := V) (B := puts e B X) (s := s.extend e)).mpr ?_)
    ((le_seamKernel (V := slice V e B)).mpr ?_)
  · intro i j _
    by_cases hi : i ∈ Set.range e
    · obtain ⟨i,rfl⟩ := hi
      by_cases hj : j ∈ Set.range e
      · obtain ⟨j,rfl⟩ := hj
        rw [SeamTuple.extend_apply,← pairKernel_slice]
        exact seamKernel_le ..
      · rw [SeamTuple.extend_eq_zero_right _ _ _ hj]
        simp
    · rw [SeamTuple.extend_eq_zero_left _ _ hi]
      simp
  · intro i j _
    rw [pairKernel_slice,← s.extend_apply e i j]
    exact seamKernel_le ..

theorem stamp_slice (s) :
    stamp (slice V e B) s X =
      select (Letter.map e) (stamp V (s.extend e) (puts e B X)) := by
  rw [stamp,stamp,select_stats,seamKernel_slice,config_slice]
  rfl

end

variable [Finite I]

theorem Propagates.unslice {e : J ↪ I} {i j : J}
    {p q : Challenge} {g : Pole} {hg : 0 ≤ g} {θ : ℝ}
    (v : Propagates (o ∘ e) (slice V e B) i j p q hg θ)
    (h : BoxLaw o V) (b : rest o B (Set.range e) ≠ 0) :
    Propagates o V (e i) (e j) p q hg θ := by
  intro D hi hj
  have z : Propagates (o ∘ e) (slice V e D) i j p q hg θ :=
    v.transfer (fun X => ⟨X,fun _ => rfl,_,h.ranks_slice_scale e b D X⟩)
  have k := z (D ∘ e) hi hj
  rw [cut_slice,challenge_slice,challenge_slice] at k
  rw [← puts_rfl e D]
  exact k


theorem vol_seam_slice (o : I → ℝ) (e : J ↪ I)
    (B : I → Pole) (X : J → Pole) (s : SeamTuple J Seam) :
    vol (o - (s.extend e).offset) (puts e B X) =
      rest o B (Set.range e) * vol (o ∘ e - s.offset) X := by
  have k : (o - (s.extend e).offset) ∘ e = o ∘ e - s.offset := by
    funext i; simp
  rw [vol_puts,k]
  congr 1
  exact rest_congr (fun i hi => by rw [Pi.sub_apply,s.offset_extend_outside e hi,sub_zero])

variable {c : ℝ}

omit [Finite I] in
theorem PairK.of_ranks [Finite I] {c : ℝ} (v : PairK o c V i j) (e : ranks V = ranks U) :
    PairK o c U i j :=
  fun D p hp np => (v D p hp np).trans_eq ((Hull.pair ..).equal (congrFun e D))

theorem PairK.unslice {e : J ↪ I} {i j : J}
    (v : PairK (o ∘ e) (c * rest o B (Set.range e)) (slice V e B) i j)
    (h : BoxLaw o V) (b : rest o B (Set.range e) ≠ 0) :
    PairK o c V (e i) (e j) := by
  intro D p hp np
  rw [← puts_rfl e D, ← SeamTuple.extend_pair, vol_seam_slice,← pairKernel_slice]
  have s := (Hull.pair _ _ _ _ i j p).scale (h.ranks_slice_scale e b D (D ∘ e))
  have k :
      c * rest o D (Set.range e) =
        rest o D (Set.range e) / rest o B (Set.range e) * (c * rest o B (Set.range e)) := by
    rw [mul_left_comm, div_mul_cancel₀ _ b]
  change _ ≤ size (pairKernel (slice V e D) _ _ _ _)
  rw [s,← mul_assoc,k,mul_assoc]
  exact mul_le_mul_of_nonneg_left (v _ p hp np)
    (div_nonneg (rest_nonneg ..) (rest_nonneg ..))

theorem KLaw.slice (v : KLaw o c V) (e : J ↪ I) (B : I → Pole) :
    KLaw (o ∘ e) (c * rest o B (Set.range e)) (slice V e B) := by
  intro i j h X p hp np
  rw [mul_assoc,← vol_seam_slice,SeamTuple.extend_pair,pairKernel_slice]
  exact v (e.injective.ne h) _ p hp np

end BSD.P2.Rect

end OAI.NumberTheory.BirchSwinnertonDyer
