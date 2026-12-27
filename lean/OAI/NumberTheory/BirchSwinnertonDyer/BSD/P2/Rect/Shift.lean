module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Balance
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Recovery
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Components

/-!
# Negative shifts in one test

Kinetic bound and its consequences: kernel length and pullback,
transport of ranks. Adding shifts shows excellence for all tuples
given the case of single pairs.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Rect

open Arc
variable {C : Type*} [Category* C]
variable {I : Type}

attribute [local instance 2000] Preorder.smallCategory

open SharedCat
open BirchSwinnertonDyer.CategoryTheory.Subobject
open _root_.CategoryTheory.Subobject hiding inf inf_le_left inf_le_right le_inf sup sInf sInf_le le_sInf sSup sSup_le le_sSup
variable [Abelian C]


variable {V W : Net (I → Pole) C} {B D E : I → Pole} {i j : I} {o : I → ℝ}
variable {a b : Pole} {x y : Tick} {p q : Profile} {s t : SeamTuple I Seam}
variable [Finite I] [Length C] {c : ℝ}

theorem Measured.kinetic [SubobjectComplete C] (m : Measured o c V) (hs : 0 ≤ s) (B) :
    size (seamKernel V B s) ≤ c * vol (o - s.offset) B := by
  simpa only [V.go_refl,pull_id] using m.kinetic_pull (le_refl B) hs

variable [Length.Complete C]

theorem Measured.full (m : Measured o c V) (hs : 0 ≤ s)
    (lo : ∀ B, c * vol (o - s.offset) B ≤ size (seamKernel V B s)) :
    Full o c V s :=
  fun B => le_antisymm (m.kinetic hs B) (lo B)

theorem KLaw.full (k : KLaw o c V) (m : Measured o c V) (ij : i ≠ j)
    {p : Seam} (hp : 0 ≤ p) (np : p ∈ nulls Seam) :
    Full o c V (SeamTuple.pair i j p) := by
  apply m.full (SeamTuple.pair_nonneg _ _ hp)
  intro B; rw [seamKernel_pair _ _ ij]; exact k ij B p hp np

theorem Full.pullback (l : Full o c V s) (m : Measured o c V) (hs : 0 ≤ s) (h : B ≤ D) :
    pull (V.go h) (seamKernel V D s) = seamKernel V B s :=
  (eq_of_le_of_size_eq (seamKernel_go V h s).le_pull
    (le_antisymm (size_mono (seamKernel_go V h s).le_pull)
      ((m.kinetic_pull h hs).trans (l B).ge))).symm

theorem Full.push_kernel (l : Full o c V s) (m : Measured o c V) (hs : 0 ≤ s) (h : B ≤ D) :
    push (V.go h) (seamKernel V B s) =
      seamKernel V D s ⊓ imageSubobject (V.go h) := by
  rw [← l.pullback m hs h,push_pull,inf_comm]

/-- A negative shift via imposing vanishing. -/
structure Shift (o : I → ℝ) (c : ℝ) (f : W ⟶ V) (s : SeamTuple I Seam) : Prop where
  nonneg : 0 ≤ s
  target : Measured o c V
  volume : VolumeLaw (o - s.offset) c W
  mono (B : I → Pole) : Mono (f.app B)
  through : Through f s

namespace Shift

variable {f : W ⟶ V} (l : Shift o c f s)
include l

theorem full : Full o c V s := by
  refine l.target.full l.nonneg (fun B => ?_)
  have := l.mono B
  have e := size_mono (l.through B)
  rw [size_imageSubobject,rk_of_mono,l.volume _] at e
  exact e

theorem image : ImageLaw f s := by
  intro B
  have := l.mono B
  exact eq_of_le_of_size_eq (l.through B) (by
    rw [l.full B,size_imageSubobject,rk_of_mono,l.volume _])

theorem push_go_image (h : B ≤ D) :
    push (f.app D) (imageSubobject (W.go h)) =
      seamKernel V D s ⊓ imageSubobject (V.go h) := by
  rw [← image_comp]
  simp only [f.go_naturality]
  rw [image_comp,l.image _,l.full.push_kernel l.target l.nonneg]

theorem push_cut (B i) (ha : 0 ≤ a) :
    push (f.app B) (cut W B i ha) = seamKernel V B s ⊓ cut V B i ha :=
  l.push_go_image (lower_le B i ha)

theorem ranks_eq : ranks W = stamp V s := by
  funext B
  have := l.mono B
  refine stats_push (f.app B) ?_
  intro i; cases i
  · rw [config,config,push_bot,inf_bot_eq]
  · rw [config,config,push_top,l.image _,inf_top_eq]
  · rename_i ha; exact l.push_cut _ _ ha

theorem source : Measured (o - s.offset) c W := by
  refine measured_of_meet l.volume (fun {B D} h => ?_) ?_
  · have := l.mono B
    have := l.target.box.mono h
    have : Mono (W.go h ≫ f.app D) := by rw [f.go_naturality]; infer_instance
    exact mono_of_mono _ (f.app D)
  intro B D E g k
  have := l.mono D
  apply push_injective (f.app D)
  rw [push_inf,l.push_go_image,l.push_go_image,l.push_go_image,← l.target.box.image_go_inf g k]
  ac_rfl

theorem matched :
    ShiftGood o V s ↔ RankEq o V (o - s.offset) W := by
  rw [ShiftGood, RankEq,l.ranks_eq]

theorem eqv (v : Excellent o V) (n : s.Null) :
    RankEq o V (o - s.offset) W :=
  l.matched.mp (v _ l.nonneg n)

theorem superb (v : Excellent o V) (n : s.Null) :
    Superb (o - s.offset) c W :=
  ⟨l.source,v.transfer (l.eqv v n)⟩

theorem comp {U : Net (I → Pole) C} {g : U ⟶ W}
    (k : Shift (o - s.offset) c g t) : Shift o c (g ≫ f) (s+t) where
  nonneg := add_nonneg l.nonneg k.nonneg
  target := l.target
  volume := by rw [SeamTuple.offset_add,← sub_sub]; exact k.volume
  mono B := by
    have := l.mono B
    have := k.mono B
    rw [NatTrans.comp_app]
    infer_instance
  through := by rw [add_comm]; exact k.through.comp l.source.box l.target.box l.through

end Shift

/-- Canonical shift as kernel. -/
def impose (V : Net (I → Pole) C) (s : SeamTuple I Seam) : Net (I → Pole) C where
  obj B := seamKernel V B s
  map f := (seamKernel_go V f.le s).restrict
  map_id B := by
    rw [← cancel_mono (seamKernel V B s).arrow, MapsTo.restrict_arrow,V.go_refl,
      Category.id_comp, Category.comp_id]
  map_comp {B D E} f g := by
    rw [← cancel_mono (seamKernel V E s).arrow,MapsTo.restrict_arrow, Category.assoc,
      MapsTo.restrict_arrow,MapsTo.restrict_arrow_assoc,V.go_go]

def imposeι (V : Net (I → Pole) C) (s : SeamTuple I Seam) : impose V s ⟶ V where
  app B := (seamKernel V B s).arrow
  naturality _ _ f := (seamKernel_go V f.le s).restrict_arrow

omit [Finite I] [Length C] [Length.Complete C] in
theorem Full.shift [Finite I] [Length C] {c : ℝ} [Length.Complete C]
    (l : Full o c V s) (m : Measured o c V) (hs : 0 ≤ s) :
    Shift o c (imposeι V s) s where
  target := m
  nonneg := hs
  volume := l
  mono B := inferInstanceAs (Mono (seamKernel V B s).arrow)
  through B := show imageSubobject (seamKernel V B s).arrow ≤ _ from
    by simp [imageSubobject_mono]

theorem Full.measured (l : Full o c V s) (m : Measured o c V) (hs : 0 ≤ s) :
    Measured (o - s.offset) c (impose V s) :=
  (l.shift m hs).source


theorem shiftGood_add (m : Measured o c V) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (g : ShiftGood o V s) (h : ShiftGood o V t) :
    ShiftGood o V (s+t) := by
  have x := (g.full m.volume).shift m hs
  have a := x.matched.mp g
  have b := a.shiftGood h
  have y := (b.full x.volume).shift x.source ht
  apply (x.comp y).matched.mpr
  rw [SeamTuple.offset_add,← sub_sub]
  exact a.trans (y.matched.mp b)

theorem superb_of_single (m : Measured o c V) (self : RankEq o V o V)
    (h : ∀ {i j}, i ≠ j → ∀ p : Seam, 0 ≤ p → p ∈ nulls Seam →
      ShiftGood o V (SeamTuple.pair i j p)) :
    Superb o c V := by
  classical
  cases nonempty_fintype I
  let : LinearOrder I := linearOrderOfSTO WellOrderingRel
  refine ⟨m, fun s hs ns => ?_⟩
  rw [← s.sum_pair_eq]
  let pair (z : UpperPair I) := SeamTuple.pair z.i z.j (s z.i z.j)
  have nn z : 0 ≤ pair z := SeamTuple.pair_nonneg _ _ (hs _ _)
  suffices ∀ u : Finset (UpperPair I), ShiftGood o V (∑ z ∈ u, pair z) from this _
  intro u
  induction u using Finset.induction with
  | empty => simpa using self
  | @insert z u hz ih =>
    rw [Finset.sum_insert hz]
    exact shiftGood_add m (nn z) (Finset.sum_nonneg fun _ _ => nn _)
      (h z.ne _ (hs _ _) (ns _ _)) ih

/-- To see shift-good in a row, one can increase to a matched row that
realizes this one by shifting back. -/
theorem Shift.reflect {f : W ⟶ V} (l : Shift o c f s)
    (h : RankEq o V (o - s.offset) W) :
    ShiftGood (o - s.offset) W s :=
  h.shiftGood (l.matched.mpr h)


/-!
## Reducing shift-good to boxes at high width
-/

variable {θ : ℝ} {A : I → Pole} {o' : I → ℝ}

def High (θ : ℝ) (o : I → ℝ) (B : I → Pole) : Prop :=
  ∀ i, θ < mass (B i) + o i

omit [Finite I] in
theorem High.mono [Finite I] {θ : ℝ} (h : High θ o B) (e : B ≤ D) : High θ o D :=
  fun i => (h i).trans_le (width_mono _ (e i))

theorem high_zero : High 0 o B ↔ 0 < vol o B := vol_pos_iff.symm

def Safe (θ : ℝ) (o : I → ℝ) (B : I → Pole) : Letter I → Prop
  | .bot | .top => True
  | @Letter.edge _ i a _ => High θ o (lower B i a)

abbrev safeLetters (θ : ℝ) (o : I → ℝ) (B : I → Pole) : Subtype (Safe θ o B) → Letter I :=
  Subtype.val

omit [Finite I] in
theorem lower_add [Finite I] (B A : I → Pole) (i a) :
    lower (B+A) i a = lower B i a + A := by
  funext j
  by_cases g : j = i
  · simp only [g,lower_self,Pi.add_apply]; abel
  · simp [g]

theorem BoxLaw.image_cuts (v : BoxLaw o V) (h : B ≤ D) :
    imageSubobject (V.go h) = ⨅ i, cut V D i (sub_nonneg.mpr (h i)) :=
  eq_of_forall_le_iff fun _ => (v.le_image_go_iff_cut h).trans le_iInf_iff.symm

omit [Length.Complete C] in
theorem Measured.image_bot [Length.Complete C]
    (m : Measured o c V) (h : B ≤ D) (z : vol o B = 0) :
    imageSubobject (V.go h) = ⊥ := by
  rw [← size_eq_zero,m.size_image,z,mul_zero]

theorem ranks_eq_of_high (m : Measured o c V) (n : Measured o' c W)
    (w : ∀ i, mass (A i) = o i - o' i)
    (h : ∀ D, High θ o D →
      select (safeLetters θ o D) (ranks V D) =
        select (safeLetters θ o D) (ranks W (D + A))) (B : I → Pole) :
    ranks V B = ranks W (B + A) := by
  -- Add either of two disjoint paddings.
  choose u v uv big bigger using show ∀ i, ∃ u v : Pole,
      Off u v ∧ (θ ≤ mass u ∧ θ ≤ mass v) ∧ θ < mass (B i + u) + o i from by
    intro i
    obtain ⟨r,hr⟩ := exists_gt (max (max 0 θ) (θ - (mass (B i) + o i)))
    simp only [max_lt_iff] at hr
    obtain ⟨u,p,q⟩ := fresh (le_refl (0 : Pole)) hr.1.1.le
    obtain ⟨v,j,k⟩ := fresh p.right hr.1.1.le
    refine ⟨u,v,j,by rw [q,k]; exact ⟨hr.1.2.le,hr.1.2.le⟩,?_⟩
    rw [width_add,q]; linarith only [hr.2]
  let D := B + u + v
  have un : 0 ≤ u := fun i => (uv i).left
  have vn : 0 ≤ v := fun i => (uv i).right
  have ud : B + u ≤ D := le_add_of_nonneg_right vn
  have vd : B + v ≤ D := add_le_add_left (le_add_of_nonneg_right un) v
  have hd : B ≤ D := (le_add_of_nonneg_right un).trans ud
  have e := h D ((show High θ o (B+u) from bigger).mono ud)
  rw [ranks,ranks,select_stats,select_stats] at e

  let L := config V D ∘ safeLetters θ o D
  let R := config W (D + A) ∘ safeLetters θ o D
  let P := Hull L R
  have bot : P ⊥ ⊥ := Hull.atom L R ⟨.bot,trivial⟩
  have top : P ⊤ ⊤ := Hull.atom L R ⟨.top,trivial⟩
  have large {E} (g : E ≤ D) (he : High θ o E) :
      P (imageSubobject (V.go g)) (imageSubobject (W.go (add_le_add_left g A))) := by
    rw [m.box.image_cuts,n.box.image_cuts]
    refine Hull.iInf top (fun i => ?_)
    have ge : E ≤ lower D i (D i - E i) := by
      intro j; by_cases ji : j = i
      · simp [ji]
      · rw [lower_ne _ _ _ ji]; exact g _
    rw [cut_congr W (add_sub_add_right_eq_sub _ _ _) (hq := sub_nonneg.mpr (g i))]
    exact Hull.atom L R ⟨.edge i (sub_nonneg.mpr (g i)),he.mono ge⟩
  have aux {E} (g : E ≤ B) :
      P (imageSubobject (V.go (g.trans hd)))
        (imageSubobject (W.go (add_le_add_left (g.trans hd) A))) := by
    rcases eq_or_lt_of_le (vol_nonneg o E) with z|pos
    · have vv : vol o' (E+A) = vol o E :=
        vol_congr (fun i => by rw [Pi.add_apply,map_add,w]; ring)
      rw [m.image_bot _ z.symm,n.image_bot _ (vv.trans z.symm)]
      exact bot
    have big' {p} (b : ∀ i, θ ≤ mass (p i)) : High θ o (E+p) := by
      intro i; rw [Pi.add_apply,width_add]
      linarith only [b i,high_zero.mpr pos i]
    have hu := large ((add_le_add_left g u).trans ud) (big' fun i => (big i).1)
    have hv := large ((add_le_add_left g v).trans vd) (big' fun i => (big i).2)
    have t : u ⊓ v = 0 := funext uv
    have eq : (E+u) ⊓ (E+v) = E := by rw [← add_inf,t,add_zero]
    have eq' : (E+u+A) ⊓ (E+v+A) = E+A := by rw [← inf_add,eq]
    have hh := Hull.inf hu hv
    rw [m.box.image_go_inf,n.box.image_go_inf,
      image_go_eq V eq (r := g.trans hd),
      image_go_eq W eq' (r := add_le_add_left (g.trans hd) A)] at hh
    exact hh
  have := m.box.mono hd
  have := n.box.mono (add_le_add_left hd A)
  let move := push (V.go hd) ∘ config V B
  let more := push (W.go (add_le_add_left hd A)) ∘ config W (B+A)
  have pl : ranks V B = stats move := stats_push _ (fun _ => rfl)
  have pr : ranks W (B+A) = stats more := stats_push _ (fun _ => rfl)
  rw [pl,pr]
  refine Hull.stats_eq e (fun l => ?_)
  simp only [move,more,Function.comp_apply]
  cases l with
  | bot => rw [config,config,push_bot,push_bot]; exact bot
  | top => rw [config,config,push_top,push_top]; exact aux le_rfl
  | @edge i p hp =>
    rw [config,config,cut,cut,push_go,push_go,
      image_go_eq W (lower_add ..)
        (r := add_le_add_left ((lower_le B i hp).trans hd) A)]
    exact aux (lower_le B i hp)

/-- Assuming translation invariance, compare with a shift by using
just one compensating translation, and only boxes entirely at high width. -/
theorem shiftGood_of_high (m : Measured o c V) (self : RankEq o V o V)
    (hs : 0 ≤ s) (l : Full o c V s)
    (ha : ∀ i, (A i).IsAnchor) (w : ∀ i, mass (A i) = s.offset i)
    (h : ∀ B, High θ o B →
      select (safeLetters θ o B) (ranks V B) =
        select (safeLetters θ o B) (stamp V s (B + A))) :
    ShiftGood o V s := by
  apply self.of_some
  have w' (i) : mass (A i) = o i - (o - s.offset) i := by simp [w]
  suffices e : ∀ B, ranks V B = stamp V s (B+A) by
    intro D; refine ⟨D-A,?_⟩
    simpa using And.intro (Balance.of_diff (D-A) ha w') (e (D-A))
  rw [← (l.shift m hs).ranks_eq] at h ⊢
  exact ranks_eq_of_high m (l.measured m hs) w' h

end BSD.P2.Rect

end OAI.NumberTheory.BirchSwinnertonDyer
