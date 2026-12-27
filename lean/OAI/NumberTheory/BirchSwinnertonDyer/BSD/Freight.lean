module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Cash
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.SpectatorRibbon
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Ops
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Ctrl.TameE
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Functors


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.Log.Knot
open Proj

variable {R : Type*} [Ring R]
  {Y X X' X'' Z Z' Z'' : Raw R}
  {K : Knot X Y Z} {K' : Knot X' Y Z'} {K'' : Knot X'' Y Z''}
  {S T U : Subring R}

abbrev wideGrid (f : X ⟶ X') (Y : Raw R) :
    standard R (X.shape * Y.shape) ⟶ standard R (X'.shape * Y.shape) :=
  grid (Y := standard R Y.shape) (Y' := standard R Y.shape) f (𝟙 (standard R Y.shape))

private lemma wideGrid_proj (h : Cross S T U) {f : X ⟶ X'} (hf : f.over S) (y : Y.over T) :
    wideGrid f Y ≫ grid (𝟙 X') (𝟙 Y) = grid f (𝟙 Y) :=
  Hom.ext_matrix (by
    change mkron X'.proj Y.proj * mkron f.matrix 1 = mkron f.matrix Y.proj
    rw [h.mul _ _ _ _ hf y,f.left_matrix,Matrix.mul_one])

@[reassoc]
private lemma grid_wideGrid (f : X ⟶ X') (g : X' ⟶ X'') (Y : Raw R) :
    grid f (𝟙 Y) ≫ wideGrid g Y = grid (f ≫ g) (𝟙 Y) :=
  Hom.ext_matrix (by
    have h : Cross ⊤ (Subring.center R) ⊤ :=
      ⟨le_rfl,le_top,fun x _ _ hy => Subring.mem_center_iff.mp hy x⟩
    change mkron g.matrix 1 * mkron f.matrix Y.proj = mkron (g.matrix * f.matrix) Y.proj
    rw [h.mul _ _ _ _ (fun _ _ => trivial),Matrix.one_mul]
    intro i j
    rw [Matrix.one_apply]
    split
    · exact one_mem _
    · exact zero_mem _)

variable (K K') in
def Seam (f : X ⟶ X') (p : Z ⟶ Z') : Prop :=
  K.hom ≫ p = wideGrid f Y ≫ K'.hom

lemma Seam.of_map (h : Cross S T U) (hx : X.over S) (hy : Y.over T)
    (ht : K.Tight) (ht' : K'.Tight)
    {f : X ⟶ X'} (hf : f.over S)
    {p} (hw : K.map K' f (𝟙 Y) = p) : K.Seam K' f p := by
  rw [Seam,← hw,ht.hom_map _ h hx f hy.id,← wideGrid_proj h hf hy,
    Category.assoc,ht'.grid_hom]

lemma Seam.push {f : X ⟶ X'} {p : Z ⟶ Z'} (e : K.Seam K' f p)
    {R' : Type*} [Ring R'] (φ : R →+* R') :
    (K.push φ).Seam (K'.push φ) ((Raw.baseChange φ).map f) ((Raw.baseChange φ).map p) :=
  Hom.ext_matrix (by
    have t := congrArg (fun g => g.matrix.map φ) e
    change (p.matrix * K.hom.matrix).map φ =
      (K'.hom.matrix * mkron f.matrix (1 : Matrix Y.shape Y.shape R)).map φ at t
    rw [Matrix.map_mul, Matrix.map_mul, push_mkron,
      Matrix.map_one _ (map_zero _) (map_one _)] at t
    exact t)

lemma Seam.comp (g : X ⟶ X') {f : X' ⟶ X''} {p : Z' ⟶ Z''} (e : K'.Seam K'' f p) :
    K.map K' g (𝟙 Y) ≫ p = K.map K'' (g ≫ f) (𝟙 Y) := by
  unfold Seam at e
  rw [map,Category.assoc,Category.assoc,e,grid_wideGrid_assoc]
  rfl

variable (K K') in
private def extension : (X ⟶ X') →+ (Z ⟶ Z') where
  toFun f := K.map K' f (𝟙 Y)
  map_zero' := map_zero₁ ..
  map_add' _ _ := map_add₁ ..

lemma Seam.reverse {f : X ⟶ X'} {p : Z ⟶ Z'} (e : K.Seam K' f p)
    [IsIso f] [IsIso p] (ht : K'.Tight) :
    K'.map K (CategoryTheory.inv f) (𝟙 Y) = CategoryTheory.inv p := by
  rw [← cancel_mono p,e.comp, IsIso.inv_hom_id, IsIso.inv_hom_id,ht.map_id]

lemma seam_span {f : X ⟶ X''} {g : X' ⟶ X''} {p : Z ⟶ Z''} {q : Z' ⟶ Z''}
    (e : K.Seam K'' f p) (e' : K'.Seam K'' g q) (ht : K''.Tight)
    {a : X'' ⟶ X} (h : ∃ b, a ≫ f + b ≫ g = 𝟙 _) :
    ∃ b, K''.map K a (𝟙 Y) ≫ p + b ≫ q = 𝟙 _ := by
  obtain ⟨b,hb⟩ := h
  refine ⟨K''.map K' b (𝟙 Y),?_⟩
  rw [e.comp,e'.comp,← map_add₁,hb,ht.map_id]

variable {R' : Type*} [Ring R'] (φ : R →+* R')
local notation "F" => Raw.baseChange φ

lemma Seam.push_error {f : X' ⟶ X''} {p : Z' ⟶ Z''} (e : K'.Seam K'' f p)
    {i : X ⟶ X''} {j : Z ⟶ Z''} (h : K.map K'' i (𝟙 Y) = j)
    (a : (F).obj X ⟶ (F).obj X') :
    (K.push φ).map (K''.push φ) ((F).map i - a ≫ (F).map f) (𝟙 _) =
      (F).map j - (K.push φ).map (K'.push φ) a (𝟙 _) ≫ (F).map p := by
  rw [← h,push_map, (F).map_id, (e.push φ).comp]
  exact map_sub ((K.push φ).extension (K''.push φ)) _ _

variable (K K') in
lemma denom {V : Subring R'} (m : ∀ x, φ x ∈ V)
    {a : (F).obj X ⟶ (F).obj X'} {d : ℕ} (ha : (d • a).over V) :
    (d • (K.push φ).map (K'.push φ) a (𝟙 _)).over V := by
  have h : (K.push φ).Over V := ⟨fun _ _ => m _,fun _ _ => m _⟩
  have h' : (K'.push φ).Over V := ⟨fun _ _ => m _,fun _ _ => m _⟩
  change (_ • ((K.push φ).extension (K'.push φ) a)).over V
  rw [← map_nsmul]
  exact h.map h' ha (fun _ _ => m _)

end BSD.Log.Knot

namespace BSD.P4.Anvil
open P2 P3.Vol _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log

section
variable {R : Realization} {I : Type} {u w : I → ℝ}
  {X X' Y Z Z' : I → Raw R.A}
  {K : ∀ i, Knot (X i) (Y i) (Z i)}
  {K' : ∀ i, Knot (X' i) (Y i) (Z' i)}
  (h : Knot.Tame R.plot (.basic u) K)
  (h' : Knot.Tame R.plot (.basic u) K')
  (y : R.plot.Good (.basic u) (VP.pmatrix Y))

variable (K K') in
abbrev extend {B : Type*} [Ring B] (φ : R.A →+* B)
    (f : ∀ i, (Raw.baseChange φ).obj (X i) ⟶ (Raw.baseChange φ).obj (X' i)) (i : I) :=
  ((K i).push φ).map ((K' i).push φ) (f i) (𝟙 _)

private lemma wt {m n : I → Log.Shape} {x : MF (fun _ => R.A) m n}
    (e : R.plot.Good (.basic u) x) :
    MWeight u (fun _ => 0) (fun i => (x i).map R.W.actArchA) :=
  R.W.plotA_tame_iff_weight.mp e.tame

private lemma knotQ (h : Knot.Tame R.plot (.basic u) K) :
    Knot.Tame R.W.plotAQ (.basic u) (fun i => (K i).push R.W.aAQ) :=
  ⟨R.W.plotAQ_good_aAQ_iff.mpr h.hom,R.W.plotAQ_good_aAQ_iff.mpr h.inv⟩

include h h' y

lemma good_extend {f} (e : Good u f) :
    Good u (extend K K' R.W.aAQ f) :=
  (knotQ h).map (knotQ h') e (R.W.plotAQ_good_aAQ_iff.mpr y)

lemma weight_extend {f} (e : MWeight u w (VP.matrices f)) :
    MWeight u w (VP.matrices (extend K K' R.W.actArchA f)) := by
  simpa only [add_zero,zero_add] using!
    ((wt h'.hom).mul (e.kron (wt y)) h'.hom.col).mul (wt h.inv) h.inv.row

end

open Ribbon

section seams
variable {C : Context} {D : C.R.Rect} {X X' Y Y' : Ribbon}

private lemma seamE {m : More C X D Y} {m' : More C X' D Y'}
    {f : X.wide C ⟶ X'.wide C} {g : Y.wide C ⟶ Y'.wide C}
    (w : m.Moves m' (𝟙 _) f g) (s : f.Over (C.inBlock (X.axes C)))
    {a} (x : (X.wide C).High a) (x' : (X'.wide C).High a) (b : f.Allows a a) :
    (X.peelE C D Y a).Seam (X'.peelE C D Y' a)
      (f.onE x x' b) (g.onE (m.high x) (m'.high x') (w.allows b)) :=
  .of_map m.cross (m.src.over_E x) m.over_specs
    (m.tightE x) (m'.tightE x') (s.onE x x' b) (w.onE x x' b)

private lemma seamB {m : More C X D Y} {m' : More C X' D Y'}
    {f : X.wide C ⟶ X'.wide C} {g : Y.wide C ⟶ Y'.wide C}
    (w : m.Moves m' (𝟙 _) f g) (s : f.Over (C.inBlock (X.axes C)))
    {v k l} (a : (f.localMap v).Allows k k) (b : (f.localMap v).Allows l l) :
    (X.peelB C D Y v k l).Seam (X'.peelB C D Y' v k l)
      ((f.localMap v).app a b)
      ((g.localMap v).app ((w.band v).allows a) ((w.band v).allows b)) :=
  .of_map m.cross (m.src.over_B v k l) m.over_specs
    (m.tightB ..) (m'.tightB ..) ((s.localMap v).app a b) ((w.band v).app a b)

variable (m : More C X D Y) (A : Primary) {q r : ℝ} (h : q ≤ r) {a : Wide.Pole (Place ℚ)}

private abbrev top (s : ℝ) := m.prim A s
variable (C D X Y) in
abbrev kE (s : ℝ) := (X.prim A s).peelE C D (Y.prim A s)
variable (C D X Y) in
abbrev kB (s : ℝ) := (X.prim A s).peelB C D (Y.prim A s)

private lemma moves :
    (top m A q).Moves (top m A r) (𝟙 _)
      ((m.src.shore A).inc h) ((m.tgt.shore A).inc h) :=
  (Switch.rise X ((Forge.plain A).rises h)).moves_same (top m A q) (top m A r)

private lemma seam_alpha (x : ((X.prim A q).wide C).High a) (y : ((X.prim A r).wide C).High a) :
    (kE C D X Y A q a).Seam (kE C D X Y A r a)
      ((m.src.shore A).alpha h x y)
      ((m.tgt.shore A).alpha h ((top m A q).high x) ((top m A r).high y)) :=
  seamE (moves m A h) (rise_over m.src ((Forge.plain A).rises h)) x y
    (((m.src.shore A).fits h).refl _)

lemma seam_band (v k l) :
    (kB C D X Y A q v k l).Seam (kB C D X Y A r v k l)
      ((m.src.shore A).alphaBand h v k l)
      ((m.tgt.shore A).alphaBand h v k l) :=
  seamB (moves m A h) (rise_over m.src ((Forge.plain A).rises h))
    (((m.src.shore A).fits h v).refl k) (((m.src.shore A).fits h v).refl l)

abbrev returnGap (v : X.Valid C) (A : Primary) {q r : ℝ} (h : q ≤ r) :=
  Tide.Regular.back (v.shore A).regular h

lemma return_eq (v k l) :
    ((kB C D X Y A r v k l).push C.R.W.aAQ).map ((kB C D X Y A q v k l).push C.R.W.aAQ)
      (returnGap m.src A h v k l) (𝟙 _) = returnGap m.tgt A h v k l := by
  let s := m.src.shore A
  let t := m.tgt.shore A
  have hm :
      ((kB C D X Y A q v k l).push C.R.W.aAQ).Seam ((kB C D X Y A r v k l).push C.R.W.aAQ)
        (s.rational.alphaBand h v k l) (t.rational.alphaBand h v k l) := by
    rw [Tide.push_alphaBand,Tide.push_alphaBand]
    exact (seam_band m A h v k l).push _
  have : IsIso (s.rational.alphaBand h v k l) := s.regular ..
  have : IsIso (t.rational.alphaBand h v k l) := t.regular ..
  exact hm.reverse (((top m A r).tightB ..).push _)

private abbrev underside (q r s : ℝ) :
    More C ((X.prim A s).minus q r A.height) D ((Y.prim A s).minus q r A.height) := m.tag _

variable {t : ℝ}

private lemma seam_mu
    (x : (((X.prim A t).minus q r A.height).wide C).High a) (y : ((X.prim A t).wide C).High a) :
    ((((X.prim A t).minus q r A.height).peelE C D ((Y.prim A t).minus q r A.height) a).push C.R.W.aAQ).Seam
      ((kE C D X Y A t a).push C.R.W.aAQ)
      ((Forge.plain A).muQ m.src A.height h x y)
      ((Forge.plain A).muQ m.tgt A.height h ((underside m A q r t).high x) ((top m A t).high y)) :=
  let i := (Forge.plain A).word t
  let op := Wrd.Unary.mu i h A.height
  let e := WW.muMat_equivariant i () q r A.height
  (seamE (m.unary_arrow op e) (unary_arrow_over m.src op e)
    x y ((mu_fits (top m A t).src h A.height).refl _)).push _

end seams

open Depth

section transfer
variable {C : Context} {I : Type} {u : I → ℝ} {X Y : I → Ribbon} {D : I → C.R.Rect}
  (y : Ribbon.Ctrl C u Y) (m : ∀ i, More C (X i) (D i) (Y i))
  (A : Primary) {q r : I → ℝ}

variable (pq : Lin u q) (pr : Lin u r) (h : q ≤ r)

include y m in
private lemma tameProjs :
    C.R.plot.Good (.basic u) (VP.pmatrix (fun i => C.specs.obj (D i))) :=
  y.good_specs m

private abbrev rimMore (s : I → ℝ) (i : I) :
    More C (rim X A s i) (D i) (rim Y A s i) :=
  top (m i) A (s i)

include y pq pr in
lemma band_more {v : I → Place ℚ} (mv : Moderate u (fun i => (v i).sizeR))
    {k l} (mk : Moderate u k) (ml : Moderate u l)
    (e : Good u (fun i => returnGap (m i).src A (h i) (v i) (k i) (l i))) :
    Good u (fun i => returnGap (m i).tgt A (h i) (v i) (k i) (l i)) :=
  (good_extend
    ((y.prim A pr).peelB (rimMore m A r) mv mk ml)
    ((y.prim A pq).peelB (rimMore m A q) mv mk ml)
    (tameProjs y m) e).congr fun i =>
      congrArg Proj.Hom.matrix (return_eq (m i) A (h i) (v i) (k i) (l i))

variable {a b : I → Wide.Pole (Place ℚ)}

include m in
lemma sec_iff (s) : Sec C (rim Y A s) a ↔ Sec C (rim X A s) a :=
  forall_congr' fun i => (rimMore m A s i).high_iff

variable (C X Y D) in
private abbrev splices (s : I → ℝ) (a : I → Wide.Pole (Place ℚ)) (i : I) :=
  kE C (D i) (X i) (Y i) A (s i) (a i)

include y m in
private lemma tame_splices (ps : Lin u q) (ma : Wide.SmallPole Place.sizeR u a)
    (s : Sec C (rim X A q) a) :
    Knot.Tame C.R.plot (.basic u) (splices C X Y D A q a) :=
  (y.prim A ps).peelE (rimMore m A q) ma s

include y pr in
lemma shrink_more {c : ℝ} (ma : Wide.SmallPole Place.sizeR u a)
    (mb : Wide.SmallPole Place.sizeR u b)
    (ha : Sec C (rim Y A r) a) (hb : Sec C (rim Y A q) b) (e : a ≤ b)
    (w : Shrink c u (fun i => (m i).src.shore A) h
      ((sec_iff m A r).mp ha) ((sec_iff m A q).mp hb) e) :
    Shrink c u (fun i => (m i).tgt.shore A) h ha hb e := by
  obtain ⟨f,t⟩ := w
  have p := (sec_iff m A r).mp ha
  have x := (sec_iff m A q).mp hb
  refine ⟨extend (splices C X Y D A r a) (splices C X Y D A q b) C.R.W.actArchA f,?_⟩
  have t' := weight_extend (tame_splices y m A pr ma p)
    (tame_splices y m A pr mb (fun i => (p i).mono (e i))) (tameProjs y m) t
  refine Eq.mp (congrArg (MWeight u _) (funext fun i => ?_)) t'
  exact congrArg Proj.Hom.matrix
    ((seam_alpha (m i) A (h i) (x i) ((p i).mono (e i))).push_error C.R.W.actArchA
      ((rimMore m A r i).laws.inc (p i) (e i)) (f i))

include y pr in
lemma moor_more {t : I → ℝ} (pt : Lin u t) (k : r ≤ t)
    (ma : Wide.SmallPole Place.sizeR u a) {fixed : Prop}
    (w : Moor u (fun i => (m i).src) A h k a fixed) :
    Moor u (fun i => (m i).tgt) A h k a fixed := by
  obtain ⟨hq,hr,ht,hμ,f,e,n,p⟩ := w
  refine ⟨(sec_iff m A _).mpr hq, (sec_iff m A _).mpr hr, (sec_iff m A _).mpr ht,
    fun i => (underside (m i) A _ _ _).high (hμ i),
    _,good_extend (tame_splices y m A pt ma ht)
      (tame_splices y m A pr ma hr) (tameProjs y m) e, fun z => ?_,fun i => ?_⟩
  · obtain ⟨d,hd,f⟩ := n z
    exact ⟨d,hd,fun i => Knot.denom _ _ _ (C.R.W.aAQ_mem) (f i)⟩
  · exact Knot.seam_span ((seam_alpha (m i) A (k i) (hr i) (ht i)).push C.R.W.aAQ)
      (seam_mu (m i) A (h i) (hμ i) (ht i))
      (((rimMore m A t i).tightE (ht i)).push _) (p i)

end transfer

/-! ## Run the bench estimates at a single axis -/

variable {C : Context} {I : Type} {X : I → Ribbon} {u v : I → ℝ}
  (A : Primary) {q r t : I → ℝ} (pq : Lin u q) (pr : Lin u r) (pt : Lin u t)
  (h : q ≤ r) (k : r ≤ t)
  {a b : I → Wide.Pole (Place ℚ)}

private lemma boost_good {R : Realization} {X Y : I → Raw R.W.AQ} {f : ∀ i, X i ⟶ Y i}
    (p : Poly v u) (w : Good u f) : Good v f :=
  let c := Poly.const v (Bound.scale 0 / Bound.scale 0)
  w.mono ⟨p,c,c⟩

private lemma boost_moor {x : ∀ i, (X i).Valid C} {fixed : Prop}
    (p : Poly v u) (w : Moor u x A h k a fixed) :
    Moor v x A h k a fixed := by
  obtain ⟨x,y,z,m,f,g,d,e⟩ := w
  exact ⟨x,y,z,m,f,boost_good p g,d,e⟩

private lemma boost_shrink {R : Realization} {T : I → Shore R} {c : ℝ} {ha hb} {e : a ≤ b}
    (p : Poly v u) (w : Shrink c u T h ha hb e) : Shrink c v T h ha hb e := by
  obtain ⟨f,x⟩ := w
  exact ⟨f,x.rescale p (.const ..) (.const ..)⟩

variable (C X q r t) in
abbrev bar : I → ℝ := fun i =>
  max (rim X A q i |>.ceil C)
    (max (twist X A q r r i |>.ceil C) (twist X A q r t i |>.ceil C))

include pq pr pt in
lemma bar_small (x : Ribbon.Ctrl C u X) : ExpLin u (bar C X A q r t) :=
  let e {s : I → ℝ} (p : Lin u s) :=
    x.tag ((x.prim A p).coeff.minus (fun _ => ()) pq pr A.height)
  (x.prim A pq).ceil.max ((e pr).ceil.max (e pt).ceil)

structure Mini (C : Context) (u : I → ℝ) (X : I → Ribbon) : Prop where
  geo : Ribbon.Geo u X
  valid i : (X i).Valid C
  lone i : (X i).leaves = ∅
  axes i : (X i).axes C ⊆ {(X i).star.root}

namespace Mini
variable (x : Mini C u X)

private abbrev shop : WX C where
  α := I
  I := Fin 1
  b := .basic u
  B i := C.model.block ⟨fun _ => (X i).star.root,fun _ _ _ => Subsingleton.elim ..⟩
  allows i := C.model.allows_block fun _ =>
    (x.valid i).subset ((X i).face_live _ (X i).star.root_mem)

private abbrev bench : x.shop.Bench where
  X := X
  p := ⟨0,[],by simp⟩
  light := Budget.light_basic _
  lays := ⟨.make (x.geo.mono ((Budget.basic u).v_lin)) x.valid (.inl (Budget.light_basic _))
      (fun i _ h => ⟨0,(Set.mem_singleton_iff.mp (x.axes i h)).symm⟩),
    fun _ => rfl,fun i => (x.lone i).symm⟩

include x

lemma ctrl : Ribbon.Ctrl C u X := ⟨x.geo,x.valid,
  x.bench.lays.ctrl.card.mono (Budget.light_basic _).u_poly⟩

private abbrev heat (p : Lin u q) : x.shop.Heat := ⟨q,p.mono x.shop.b.v_lin⟩
private abbrev cap (p : Wide.PoleCtrl u a) : x.shop.Cap := ⟨a,p.mono x.shop.b.v_lin⟩

include pq pr

lemma band {w : I → Place ℚ} (p : ExpLin u (Place.sizeR ∘ w))
    (hw : ∀ i, w i ≠ .infinite ()) {l n} (ml : ExpLin u l) (mn : ExpLin u n) :
    Good u (fun i => returnGap (x.valid i) A (h i) (w i) (l i) (n i)) :=
  let b := x.shop.b.v_lin
  boost_good (Budget.light_basic u).u_poly
    (x.bench.good_back (show x.heat pq ≤ x.heat pr from h)
      ⟨w,p.mono b⟩ hw ⟨l,ml.mono b⟩ ⟨n,mn.mono b⟩ A)

lemma shrink (ma : Wide.PoleCtrl u a) (mb : Wide.PoleCtrl u b)
    (ha hb) (e : a ≤ b) :
    Shrink C.bulkRate u (fun i => (x.valid i).shore A) h ha hb e :=
  boost_shrink h (Budget.light_basic u).u_poly
    (x.bench.shrink (show x.heat pq ≤ x.heat pr from h) A ha hb
      (show x.cap ma ≤ x.cap mb from e))

include pt in
lemma moor (ma : Wide.PoleCtrl u a) (d : ∀ i, bar C X A q r t i ≤ Wide.deg (a i))
    {fixed : Prop} (s : fixed → u = 0) :
    Moor u x.valid A h k a fixed := by
  have hq : Sec C (rim X A q) a := fun i => (max_le_iff.mp (d i)).1
  have hr : Sec C (twist X A q r r) a := fun i =>
    (max_le_iff.mp (max_le_iff.mp (d i)).2).1
  have ht : Sec C (twist X A q r t) a := fun i =>
    (max_le_iff.mp (max_le_iff.mp (d i)).2).2
  refine boost_moor A h k (Budget.light_basic u).u_poly
    (x.bench.moor A (show x.heat pq ≤ x.heat pr from h)
      (show x.heat pr ≤ x.heat pt from k) (b := x.cap ma) hq
      (fun i => high_of_minus (hr i)) (fun i => high_of_minus (ht i)) hr ht fun z => ?_)
  change ∃ c, ∀ i, (Budget.basic u).u i ≤ c
  rw [s z]
  exact ⟨_,fun _ => le_refl (Bound.scale 0 * (1 + |(0:ℝ)|))⟩

end Mini

variable (x : Ribbon.Ctrl C u X) (hx : ∀ i, (X i).leaves = ∅)

variable (C X) in
private abbrev crop (i : I) := (X i).crop C {(X i).star.root}

include hx

private lemma face (i : I) : ((X i).star.face : Set ℝ) ⊆ {(X i).star.root} := by
  rw [← (X i).insert_leaves,hx]
  simp

include x

private lemma more (i : I) :
    More C (crop C X i) ((X i).fringe C {(X i).star.root}) (X i) :=
  (x.valid i).more (face hx i)

private lemma mini : Mini C u (crop C X) := by
  have g := x.more_src (more x hx)
  refine ⟨g.toGeo,g.valid,hx,fun i => ?_⟩
  unfold crop
  rw [axes_crop _ _ (face hx i)]
  exact Set.inter_subset_right

private lemma tightMini
    (b : Controlled 0 (fun i => (X i).base (X i).star.root))
    (s : ExpLin 0 (fun i => (X i).scale))
    (d : ExpLin 0 (fun i => (X i).scale⁻¹)) :
    Mini C 0 (fun i => (crop C X i).tag 1) := by
  have g := mini x hx
  refine ⟨⟨?_,?_,.const _ 1,s,d⟩,fun i => (g.valid i).tag _,hx,g.axes⟩
  · refine ((b.comp Prod.fst).ite (.const _ C.R.ref)
      (fun i : I × ℝ => i.2 = (X i.1).star.root)).congr (fun ⟨i,r⟩ => ?_)
    change _ = ((X i).crop C _).base r
    rw [base_crop]
    by_cases h : r = (X i).star.root <;> simp [h]
  · refine (Spoke.Ctrl.zero _).congr fun ⟨i,r⟩ => (edge_of_notMem _ ?_).symm
    change r ∉ (X i).leaves
    simp [hx]

open Filter

omit x hx in
private lemma boosted {I : Type} {p : Prop} (u : I → ℝ)
    (h : ∀ᶠ v in boost u, Poly u v → Lin v u → p) : p := by
  obtain ⟨v,k,p,l⟩ := (h.and ((boost_poly u).and (boost_lin u))).exists
  exact k p l

lemma priced : Prices C.bulkRate u x.valid A where
  shrink {q r} pq pr h {a b} ma mb ha hb e := by
    apply boosted u
    filter_upwards [pq.boost, pr.boost, ma.boost, mb.boost] with v pq pr ma mb p l
    have y := x.mono l
    exact boost_shrink h p (shrink_more y (more y hx) A pr h
      ma.smallPole mb.smallPole ha hb e ((mini y hx).shrink A pq pr h ma mb _ _ e))
  band {q r} pq pr h {w} pw hw {k n} pk pn := by
    apply boosted u
    filter_upwards [pq.boost, pr.boost, pw.boost, pk.boost, pn.boost]
      with v pq pr pw pk pn p l
    have y := x.mono l
    exact boost_good p (band_more y (more y hx) A pq pr h pw.moderate pk.moderate pn.moderate
      ((mini y hx).band A pq pr h pw hw pk pn))
  flex {q r t} pq pr pt h k := by
    refine ⟨bar C (crop C X) A q r t, ?_,fun a ma d => Moor.dock (k := k) ?_⟩
    · apply boosted u
      filter_upwards [pq.boost, pr.boost, pt.boost] with v pq pr pt p l
      exact (bar_small A pq pr pt (mini (x.mono l) hx).ctrl).moderate.mono p
    · apply boosted u
      filter_upwards [pq.boost, pr.boost, pt.boost, ma.boost] with v pq pr pt ma p l
      have y := x.mono l
      exact boost_moor A h k p (moor_more y (more y hx) A pr h pt k ma.smallPole
        ((mini y hx).moor A pq pr pt h k ma d False.elim))
  fixed b s f {q r t} h k := by
    have z := tightMini x hx b s f
    obtain ⟨c,_,d⟩ := (bar_small A (.const _ q) (.const _ r) (.const _ t) z.ctrl).bound
    refine ⟨Real.exp (c * (1 + |(0:ℝ)|)), fun a e =>
      (moor_more x (more x hx) A (.const _ r) (fun _ => h) (.const _ t) (fun _ => k)
        (.const _ _ a) (boost_moor A _ _ (.const _ 0) ?_)).dock⟩
    exact z.moor A (.const _ q) (.const _ r) (.const _ t)
      (fun _ => h) (fun _ => k) (.const _ a)
      (fun i => (le_abs_self _).trans ((d i).trans e)) (fun _ => rfl)

omit x hx

lemma prices (C : Context) : ∃ c, Adequate C c :=
  ⟨_,C.one_le_bulkRate,fun g h A => priced A g h⟩

end BSD.P4.Anvil

end OAI.NumberTheory.BirchSwinnertonDyer
