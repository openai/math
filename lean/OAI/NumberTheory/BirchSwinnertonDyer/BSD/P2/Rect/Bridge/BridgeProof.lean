module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Pair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.NullData
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Cover
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Cut
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingBasic


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Rect.Bridge

open Log SharedCat Subobject

attribute [local instance 2000] Preorder.smallCategory

section
variable {C : Type*} [Category* C] {I : Type*}

section
variable {P S T : Type*}
  [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S] [Nulls S]
  [AddCommGroup T] [Lattice T] [IsOrderedAddMonoid T] [Mass P T] [Mass S T]

variable (I P S) in
abbrev All := {D : Twist I P S // D.Null}

variable (N : Net (All I P S) C)

def matrix : Stage.full.Rows I S ⥤ Net (I → P) C :=
  grid N (fun s x => ⟨⟨x,s.val⟩,s.2⟩) (fun a b => ⟨b,a⟩)

def green : GreenDiagram I P S C :=
  Monotone.functor (f := fun d => ⟨_,d.2.null⟩) (fun _ _ a => a) ⋙ N

variable {D : Twist I P S}

def row (d : D.Green) : Stage.full.Rows I S := ⟨_,d.null⟩

def key (s : Stage.full.Rows I S) (B : I → P) : All I P S := ⟨⟨B,s.val⟩,s.2⟩

omit [IsOrderedAddMonoid P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S] [Nulls S] in
theorem subUnary [IsOrderedAddMonoid P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S] [Nulls S]
    {D : Twist I P S}
    (i : I) (p : Cut P) :
    D - (unaryCut i p).val = ⟨lower D.pole i p.val, D.seam⟩ := by
  apply Twist.ext
  · funext j; by_cases h : j = i <;> simp [h]
  · simp

omit [IsOrderedAddMonoid T] [Mass P T] [Mass S T] in
theorem unary [IsOrderedAddMonoid T] [Mass P T] [Mass S T]
    (N : Net (All I P S) C) {D : Twist I P S}
    (d : D.Green) (i : I) (p : Cut P) (dp) :
    Same ((green N).lower d (unaryCut i p) dp)
      (((matrix N).obj (row d)).go (lower_le D.pole i p.2)) :=
  Same.go N
    (show (⟨_,dp.null⟩ : All I P S) = key (row d) (lower D.pole i p.val)
      from Subtype.ext (subUnary i p))
    (show (⟨_,d.null⟩ : All I P S) = _ from rfl) _ _

theorem duoSame [Preadditive C] {X Y X' Y' Z Z' : C} {i : X ⟶ Z} {j : Y ⟶ Z}
    {i' : X' ⟶ Z'} {j' : Y' ⟶ Z'} (a : Same i i') (b : Same j j') : Duo i' j' → Duo i j := by
  cases a; cases b; exact id

theorem binary [Apart P] [Preadditive C]
    (h : ∀ s, BoxLaw s.val.offset ((matrix N).obj s))
    (o : ∀ p q : Cut P, apart p.val q.val → Off p.val q.val) :
    (green N).Binary := by
  intro D d i p q k z dp dq
  have t : Tile (D.pole i - q.val - p.val)
      (D.pole i - p.val) (D.pole i - q.val) (D.pole i) :=
    Off.tile_sub (by simpa using (o p q k).symm)
  have w : mass (D.pole i - q.val - p.val) + (row d).val.offset i = 0 := by
    dsimp [Twist.width] at z
    dsimp [row]
    rw [map_sub,map_sub,
      sub_right_comm,sub_add_eq_add_sub,sub_add_eq_add_sub,← z]
    abel
  refine duoSame (unary N d i p dp) (unary N d i q dq) ?_
  refine duoSame ?_ ?_ ((h (row d) i D.pole).duo t w)
  · exact Same.go _ rfl (put_rfl i D.pole).symm _ (put_mono i D.pole t.bd)
  · exact Same.go _ rfl (put_rfl i D.pole).symm _ (put_mono i D.pole t.cd)

end

variable [Finite I] [Abelian C] [Length C] [Length.Complete C]
  (N : Net (All I Pole Seam) C)

omit [Length.Complete C] in
theorem volume [Length.Complete C] (N : Net (All I Pole Seam) C)
    {b : ℝ}
    (h : ∀ s, VolumeLaw s.val.offset (factor I b) ((matrix N).obj s)) :
    (green N).Volume b := by
  intro D d
  refine (h (row d) D.pole).trans ?_
  cases nonempty_fintype I
  simp only [factor,vol,finprod_eq_prod_of_fintype,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  change b⁻¹ * (D.width i)⁺ = _
  rw [posPart_eq_self.mpr (d.nn i),div_eq_inv_mul]

variable {D : Twist I Pole Seam} {i j : I}

def range (d : D.Green) (a : Cut (Twist I Pole Seam)) (da : (D - a.val).Green) :
    Subobject (((matrix N).obj (row d)).obj D.pole) :=
  imageSubobject ((green N).lower d a da)

omit [Finite I] [Abelian C] [Length C] [Length.Complete C] in
theorem range_eq [Finite I] [Abelian C] [Length C] [Length.Complete C]
    (N : Net (All I Pole Seam) C) {D : Twist I Pole Seam}
    (d : D.Green) (a : Cut (Twist I Pole Seam)) (da)
    {X} {f : X ⟶ (((matrix N).obj (row d)).obj D.pole)}
    (h : Same ((green N).lower d a da) f) :
    range N d a da = imageSubobject f := by
  cases h; rfl

theorem range_unary (d : D.Green) (i : I) (p : Cut Pole) (dp) :
    range N d (unaryCut i p) dp =
      cut ((matrix N).obj (row d)) D.pole i p.2 :=
  range_eq N d _ dp (unary N d i p dp)

omit [Finite I] in
theorem below [Finite I] {D : Twist I Pole Seam}
    (d : D.Green) (a : Cut (Twist I Pole Seam))
    (da : (D - a.val).Green) :
    row da ≤ row d :=
  (sub_le_self D a.2).2

omit [Finite I] in
theorem diff [Finite I] {D : Twist I Pole Seam}
    (d : D.Green) (a : Cut (Twist I Pole Seam))
    (da : (D - a.val).Green) :
    (row d).val - (row da).val = a.val.seam :=
  sub_sub_cancel ..

theorem seam_arrow (d : D.Green) (i j : I) (p : Cut Seam) (dp) :
    range N d (seamCut i j p) dp =
      imageSubobject (((matrix N).go (below d _ dp)).app D.pole) :=
  range_eq N d _ dp <| Same.go N
    (show (⟨_,dp.null⟩ : All _ _ _) = key (row dp) D.pole from
      Subtype.ext <| Twist.ext (by simp [key]) rfl)
    (show (⟨_,d.null⟩ : All _ _ _) = _ from rfl) _ _

theorem mixed (d : D.Green) (i j : I) (g : Cut Seam) (q : Cut Pole) (dg) :
    range N d (seamCut i j g + unaryCut j q) dg =
      (cut ((matrix N).obj (row dg)) D.pole j q.2).push
        (((matrix N).go (below d _ dg)).app D.pole) := by
  rw [cut,← image_comp]
  refine range_eq N d _ dg ?_
  let X := key (row dg) (lower D.pole j q.val)
  let Y := key (row dg) D.pole
  let Z := key (row d) D.pole
  change Same _ (N.go (show X ≤ Y from ⟨lower_le _ _ q.2,le_rfl⟩) ≫
    N.go (show Y ≤ Z from ⟨le_rfl,below d _ dg⟩))
  rw [N.go_go]
  have eq : (⟨_,dg.null⟩ : All _ _ _) = X := by
    refine Subtype.ext <| Twist.ext ?_ rfl
    simpa [X,key] using congrArg Twist.pole (subUnary (D := D) j q)
  exact Same.go N eq rfl _ _

/-- Half of a propagation after padding. -/
inductive Half (i j : I) (g : Cut Seam) : Challenge → Cut (Twist I Pole Seam) → Prop
  | edge (s a : Cut Seam) (h : a.val - s.val ≤ g.val) :
      Half i j g (.edge s.val) (seamCut i j a)
  | unary (p : Cut Pole) : Half i j g (.unary p.val p.2) (unaryCut i p)

structure Laws : Prop where
  box (s) : BoxLaw s.val.offset ((matrix N).obj s)
  image {s t} (h : s ≤ t) : ImageLaw ((matrix N).go h) (t.val - s.val)
  raises {s t} (h : s ≤ t) : Raises ((matrix N).go h) (t.val - s.val)

variable {N} (h : Laws N)
include h

theorem seam_image (d : D.Green) (ij : i ≠ j) (p : Cut Seam) (dp) :
    range N d (seamCut i j p) dp =
      pairKernel ((matrix N).obj (row d)) D.pole i j p.val := by
  rw [seam_arrow,h.image,diff]
  exact seamKernel_pair _ _ ij _

theorem push_half (ij : i ≠ j) {g p a} (ha : Half i j g p a) (d : D.Green)
    {s} (e : s ≤ row d) (w : (row d).val - s.val = SeamTuple.pair i j g.val)
    (da) :
    (challengeKernel ((matrix N).obj s) D.pole i j p).push (((matrix N).go e).app D.pole)
      ≤ range N d a da := by
  cases ha with
  | edge t a k =>
    rw [challengeKernel,seam_image h d ij]
    refine (h.raises e D.pole ij (show 0 ≤ t.val.toProfile from t.2)).trans (pairKernel_anti ?_)
    rw [w]
    simpa [ij] using (Seam.toProfile_le ..).mpr (sub_le_iff_le_add'.mp k)
  | unary p =>
    rw [challengeKernel,range_unary]
    exact cut_natural ..

theorem anchor (ij : i ≠ j) {p q : Cut Pole} {s : Cut Seam}
    (hc : covers p.val q.val s.val) (D : Twist I Pole Seam) :
    (green N).Incidence (unaryCut i p) (unaryCut j q) (seamCut i j s) D := by
  intro d da db dg
  change range N d _ dg ≤ range N d _ da ⊔ range N d _ db
  rw [seam_image h d ij,range_unary,range_unary]
  rw [Seam.covers_pole] at hc
  exact pairKernel_le (h.box _) _ ij s.val.continuous hc.2.2 _ _

theorem high (ij : i ≠ j) {p q a b g} {r : Cut Pole}
    (ha : Half i j g p a) (hb : Half i j g q b)
    (prop : ∃ θ, ∀ s, Propagates s.val.offset ((matrix N).obj s) i j p q r.2 θ) :
    (green N).High a b (seamCut i j g + unaryCut j r) := by
  obtain ⟨θ,t⟩ := prop
  let m := (SeamTuple.pair i j g.val).offset
  intro _
  refine ⟨θ + max (m i) (m j), ?_⟩
  intro D _ u d da db dg
  change range N d _ dg ≤ range N d _ da ⊔ range N d _ db
  let e := below d _ dg
  have w : (row d).val - (row dg).val = SeamTuple.pair i j g.val := by rw [diff]; simp
  have inc : (row dg).val.offset = D.seam.offset - m := by
    rw [show (row dg).val = D.seam - SeamTuple.pair i j g.val by rw [← w]; exact (sub_sub_cancel ..).symm,
      SeamTuple.offset_sub]
  have highEnough (k : I) (hk : m k ≤ max (m i) (m j)) :
      θ ≤ mass (D.pole k) + (row dg).val.offset k := by
    rw [inc,Pi.sub_apply,← add_sub_assoc, le_sub_iff_add_le]
    exact (add_le_add le_rfl hk).trans (u k)
  rw [mixed]
  refine (push_mono _ (t _ D.pole (highEnough i (le_max_left ..)) (highEnough j (le_max_right ..)))).trans ?_
  rw [push_sup]
  exact sup_le_sup (push_half h ij ha d e w da) (push_half h ij hb d e w db)

end

variable {D : Type*} {C : D → Type*} [∀ d, Category* (C d)] [∀ d, Abelian (C d)]
  [∀ d, Length (C d)] [∀ d, Length.Complete (C d)]
variable {A R : Type*} [Ring R] {r : Pole}
  {L : Plot R} {M : Support A R}
  {W : Scalar (RectLayout A Seam r) L M}
  {V : Scalar (NullLayout A Seam r) L M}
  {F : SensorSystem R C}

variable {I : Type} [Finite I] {ι : Type}

def sensed (V : Scalar (NullLayout A Seam r) L M) (F : SensorSystem R C)
    (k : I ↪ A) (d : D) : Net (All I Pole Seam) (C d) :=
  Monotone.functor (f := fun x => ⟨_,(winKey_on (d := .full) k x.2 x.val.pole).good⟩)
    (fun _ _ u => Twist.inflate_mono _ _ u)
    ⋙ V.rawDiagram ⋙ F.eval d

def fam (V : Scalar (NullLayout A Seam r) L M) (b : Budget ι) (k : ι → I ↪ A) :
    Net (All I (Ctrl b.u Pole) (Ctrl b.u Seam)) (VP L b (fun j => M (Set.range (k j)))) :=
  Monotone.functor (Y := (NullLayout A Seam r).Window b (fun j => Set.range (k j)))
    (f := fun x => ⟨_,winKey_fits (d := .full) k x.2 x.val.pole⟩)
    (fun _ _ u j => Twist.inflate_mono _ _ (Twist.le_iff_eval.mp u j))
    ⋙ V.diagram b _

theorem sensedLaws (n : NullLaw V) (d : D)
    (out : NullOutputs W V (F.eval d)) (k : I ↪ A) : Laws (sensed V F k d) where
  box s := (n.box k s).post (F.eval d)
  image h := out.image k h
  raises h := out.raises k h

theorem guarded (n : NullLaw V) (d : D)
    (out : NullOutputs W V (F.eval d)) (s : SharpInputs W (F.eval d))
    (k : I ↪ A) : (green (sensed V F k d)).Guards ⊥ where
  anchor {i j} ij {p q s} _ hc := anchor (sensedLaws n d out k) ij hc
  pin {i j} ij {p a b} hp cost g z _ _ _ le := by
    obtain ⟨θ,h⟩ := (s ((duoAxes ij).trans k)).pin hp cost
    exact high (sensedLaws n d out k) ij (.edge p g le) (.unary a)
      ⟨θ,fun t => out.propagate k t ij h⟩
  edges {i j} ij {p q r} hp hq hap cost a b g _ _ _ ha hb _ le := by
    obtain ⟨θ,h⟩ := (s ((duoAxes ij).trans k)).edges hp hq hap cost
    exact high (sensedLaws n d out k) ij
      (.edge p a ((le_add_of_nonneg_right (sub_nonneg.mpr hb)).trans le))
      (.edge q b ((le_add_of_nonneg_left (sub_nonneg.mpr ha)).trans le))
      ⟨θ,fun t => out.propagate k t ij h⟩
  bonusCovers {i j} _ {p q s} _ h := False.elim h
  bonusSide {i j} _ {p q s} _ h := False.elim h

public theorem nullData (n : NullLaw V) (out : ∀ d, NullOutputs W V (F.eval d))
    (s : ∀ d, SharpInputs W (F.eval d)) (hr : 0 ≤ mass r) :
    (V.restrict (wideNull_le_null hr)).NullData F ⊥ where
  binary b k :=
    binary (fam V b k) (n.window.vp b k) fun p q h =>
      Ctrl.ext (funext fun i => (Pole.apart_iff (p.2 i) (q.2 i)).mp (by exact h i))
  volume k d := volume (sensed V F k d) ((out d).volume k)
  guards k d := guarded n d (out d) (s d) k

end BSD.P2.Rect.Bridge

end OAI.NumberTheory.BirchSwinnertonDyer
