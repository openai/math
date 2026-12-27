module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rays.Hatch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Shrink
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.StepTame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Ctrl.TameE
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.FatEpic

/-!
# Spotlighting one spoke

Pair → general ribbon via passing *up* to a fatter ribbon and
then a ribbon with other spokes removed, at a high enough pole,
**before applying the approximants** (at all precisions),
then pushing each result *down*.

Uses the place over two to fatten. The allowance for going up,
and the fee for coming back, are supported there.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Ribbon.Speed
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {C : Context}

variable {I : Type} {u v : I → ℝ} {X Y : I → Ribbon}
  (hx : Speed C u v X) (hy : Speed C u v Y)

include hx in
lemma fat_keep (f : ∀ i, (X i).Fat) (s : I → Set ℝ) :
    Speed C u v (fun i => (X i).keep (s i)) :=
  hx.of_axes (hx.toGeo.keep s) (fun i => (f i).valid (hx.valid i) _) fun _ => live_keep ..

end BSD.P4.Ribbon.Speed

/-! ## Adding spectators -/

namespace BSD.P4.Rays

open _root_.CategoryTheory CategoryTheory Depth RankCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Time Ribbon Wide Log

variable {C : Context}

private lemma rank_mkron {R : Type} [Ring R] (r : Rank R)
    {m n p q : Log.Shape} (f : Matrix m n R) (g : Matrix p q R) :
    r.mat (mkron f g) ≤ Fintype.card p * r.mat f := by
  classical
  let l (i : p) : Matrix (m * p : Log.Shape) m R :=
    Matrix.of fun j k => if k = j.1 then if i = j.2 then 1 else 0 else 0
  let w (i : p) : Matrix n (n * q : Log.Shape) R :=
    Matrix.of fun j k => if j = k.1 then g i k.2 else 0
  have e : mkron f g = ∑ i, (l i * (f * w i)) := by
    ext j k; simp [l,w, Matrix.sum_apply, Matrix.mul_apply, mkron]
  rw [e]
  refine (r.sum_le ..).trans ((Finset.sum_le_sum fun i _ => (r.mul_le_right ..).trans
    (r.mul_le_left ..)).trans ?_)
  simp

private lemma rank_map_diff {R : Type} [Ring R] (r : Rank R)
    {A B D E V W : Raw R} (K : Knot A B V) (L : Knot D E W)
    (f f' : A ⟶ D) (g : B ⟶ E) :
    r.raw (K.map L f g - K.map L f' g) ≤ Fintype.card E.shape * r.raw (f-f') := by
  have eq := K.map_add₁ L (f-f') f' g
  rw [sub_add_cancel, ← sub_eq_iff_eq_add] at eq
  rw [eq]
  unfold Rank.raw
  rw [Knot.map_matrix]
  exact (r.mul_le_left ..).trans ((r.mul_le_right ..).trans (rank_mkron ..))

private lemma dist_map_le {A B D E V W : Raw C.R.A}
    (K : Knot A B V) (L : Knot D E W) {f f' : A ⟶ D} (g : B ⟶ E)
    {ε} (h : dist f f' ≤ ε) :
    dist (K.map L f g) (K.map L f' g) ≤ Fintype.card E.shape * ε := by
  have eq {X Y : Raw C.R.A} (f g : X ⟶ Y) : C.R.rankA.raw (f - g) = dist f g :=
    C.R.rankA_raw _
  have p := rank_map_diff C.R.rankA K L f f' g
  rw [eq, eq] at p
  exact p.trans (mul_le_mul_of_nonneg_left h (by positivity))

private lemma Trial.more {x y : Ribbon} {D : C.R.Rect}
    (r : More C x D y) {a b j s ε}
    {ha : (x.wide C).High a} {ab : a ≤ b} {H}
    (h : Trial r.src j s ε ha ab H) (o : H.over (C.inBlock (x.axes C))) :
    Trial r.tgt j s (Fintype.card (C.specs.obj D).shape * ε) (r.high ha) ab
      ((x.peelE C D y a).map (x.peelE C D y b) H (𝟙 _)) := by
  intro y' hy' k c hc bc
  obtain ⟨x',p⟩ : ∃ x', More C x' D y' := ⟨_,r.after_shrink k hy'⟩
  have g := (r.shrink_iff p).mp k
  have hc' := p.high_iff.mp hc
  have z := h p.src g hc' bc
  have hb := ha.mono ab
  have e := g.restrict.moves_same r p
  have f := g.restrict.fits r.src p.src
  rw [← e.onE hb hc' (f.le bc), ← e.onE ha hc' (f.le (ab.trans bc)),
    (r.tightE hb).map_comp _ _ r.cross (r.src.over_E hb) o r.over_specs.id,
    Category.id_comp,p.star]
  constructor
  · intro t
    rw [← Knot.map_zero₁ (x.peelE C D y a) (x'.peelE C D y' c) (𝟙 _)]
    exact dist_map_le _ _ _ (z.neg t)
  · exact fun t => dist_map_le _ _ _ (z.pos t)

variable {I : Type} {u v j : I → ℝ} {X Y : I → Ribbon}
    {a : I → Pole (Place ℚ)}

private lemma Brood.more
    (hx : Speed C u v X) (hy : Speed C u v Y)
    {D : I → C.R.Rect} (r : ∀ i, More C (X i) (D i) (Y i))
    {ha : ∀ i, ((X i).wide C).High (a i)}
    {s b ε H} (h : Brood u hx.valid j s ha b ε H)
    (ma : SmallPole Place.sizeR u a)
    (mb : SmallPole Place.sizeR (daytime u) (fun p => b p.1 p.2)) :
    ∃ ε H, Brood u hy.valid j s (fun i => (r i).high (ha i)) b ε H := by
  let d i : ℝ := Fintype.card (C.specs.obj (D i)).shape
  have pos i : 0 ≤ d i := by unfold d; positivity
  have hb i n := (ha i).mono (h.le i n)
  refine ⟨_,_,h.le,h.mono,h.vanishes.mul ?_ pos, ?_, ?_,
    fun i n => Trial.more (ab := h.le i n) (r i) (h.trial i n) (h.over i n), ?_⟩
  · obtain ⟨_,p,c⟩ := hy.exists_ctrl
    have e := (Raw.goodObj_iff.mp ((c.good_specs r).mono p)).row
    have pu : Poly u (Budget.basic u).u :=
      ((Poly.const u 1).add (Poly.refl _).abs).congr (fun _ => (Budget.basic_u ..).symm)
    exact ((Budget.basic u).moderate (f := d) e).mono pu
  · have p := daytime_fst u
    obtain ⟨_,p₁,p₂,c⟩ :=
      ((boost_poly _).and ((boost_lin _).and
        ((hy.comp Prod.fst).mono p).ctrl_boost)).exists
    have sa := (ma.comp Prod.fst).mono (p.mono p₂.poly)
    exact ((c.peelE (fun _ => r _) sa (fun _ => ha _)).goodMap
      (c.peelE (fun _ => r _) (mb.mono p₂.poly) (fun _ => hb _ _))
      (h.tame.mono p₂.poly) (c.good_specs (fun _ => r _)).id).mono p₁
  · intro i n
    exact ((r i).overE (ha i)).map ((r i).overE (hb i n))
      (fun _ _ => C.inBlock_mono (r i).left (h.over i n _ _))
      (fun _ _ => C.inBlock_mono (r i).right ((r i).over_specs.id _ _))
  · intro i n m le
    rw [← (r i).laws.inc (hb i n) (h.mono i le),
      ((r i).tightE (hb i n)).map_comp _ _ (r i).cross
        ((r i).src.over_E (hb i n)) (h.over i n) (r i).over_specs.id,
      Category.id_comp]
    exact dist_map_le _ _ _ (h.gap i le)

lemma daytime_fee {R} (hr : SmallSet Place.sizeR u R)
    (hv : Poly u v) (c : ℝ) {m} (hm : Moderate u m)
    (ma : SmallPole Place.sizeR u a) :
    SmallPole Place.sizeR (daytime u)
      (fun p => a p.1 + tariff (.infinite ()) (R p.1) (v p.1) c (m p.1) p.2) :=
  let p := daytime_fst u
  ((ma.comp Prod.fst).mono p).add (small_tariff
    ((hr.comp Prod.fst).mono p) ((hv.comp Prod.fst).mono p) c
    ((hm.comp Prod.fst).mono p) (daytime_snd u).moderate)

lemma duoNest (hy : Speed C u v Y) (duo : ∀ i, Duo (Y i) (j i))
    {g : I → Ticks} (mg : Moderate u (fun i => (g i).loss)) :
    Nest hy j g (fun i => (Y i).reef) := by
  intro a ma ha
  have hx := hy.of_axes (hy.toGeo.crop C (fun i => (Y i).star.face))
    (fun i => (hy.valid i).crop _) (fun _ => axes_crop_sub ..)
  have r i := (hy.valid i).more le_rfl
  obtain ⟨c,_,_,h⟩ := pairNest hx (fun i => ⟨(duo i).leaves⟩)
    (fun _ => (axes_crop _ _ le_rfl).le.trans Set.inter_subset_right)
    mg a ma (fun i => (r i).high_iff.mp (ha i))
  have mb := daytime_fee hy.small_reef hy.poly c
    (moderate_displacement hy (fun i => (duo i).mem) mg) ma
  exact ⟨c,h.more hx hy r ma mb⟩

lemma duo_keep {x : Ribbon} {i} (hi : i ∈ x.leaves) : Duo (x.keep {i}) i where
  leaves := by
    obtain ⟨hi, ne⟩ := x.mem_leaves.mp hi
    ext j; simp [mem_leaves, keep, P3.Stars.Aster.Leaf]
    exact ⟨fun ⟨⟨_,e⟩,h⟩ => e.resolve_left h, by rintro rfl; exact ⟨⟨hi, .inr rfl⟩, ne⟩⟩

/-! ## Ascending to the pair and coming back -/

variable {x y : Ribbon}

variable {a b d e : Pole (Place ℚ)} {j : ℝ}

/-- Shrink tests downstairs lift to tests upstairs on the same spoke. -/
def Follows (C : Context) (j : ℝ) (y x : Ribbon) : Prop :=
  ∀ {x'}, x'.Valid C → x.Shrink x' →
    ∃ y', y'.Valid C ∧ y.Shrink y' ∧ Link C y' x' ∧
      y'.star.spoke j = x'.star.spoke j

private lemma Glyph.of_inc {y : Ribbon} {c d} (hc : (y.wide C).High c) (cd : c ≤ d)
    {s t ε} {A : Raw C.R.A} {f g : A ⟶ (y.wide C).E c}
    (h : Glyph s t ε (f ≫ (y.wide C).inc hc cd) (g ≫ (y.wide C).inc hc cd)) :
    Glyph s t ε f g := by
  let k := (y.frame C).pull hc cd .two
  simpa using h.post k.retraction

-- Abstract the commutative square calculation (private kernel defeq).
private lemma Glyph.descend
    {X Y X' Y' : Wide (Place ℚ) (Raw C.R.A)}
    {p : Y ⟶ X} {p' : Y' ⟶ X'} {r : X ⟶ X'} {r' : Y ⟶ Y'}
    (sq : r' ≫ p' = p ≫ r)
    {c c' i} {ha : X.High a} {hd : Y.High d} {hi : Y'.High i}
    {hc : X'.High c}
    (ab : a ≤ b) (de : d ≤ e) (cc : c ≤ c')
    {ep : p.Allows e b} (ep' : p'.Allows i c')
    {er : r.Allows b c} (er' : r'.Allows e i)
    {t : X.E a ⟶ Y.E d}
    (eq : t ≫ p.onE hd (ha.mono ab) (ep.mono de le_rfl) = X.inc ha ab)
    {H : Y.E d ⟶ Y.E e} {s v ε}
    (test : Glyph s v ε (H ≫ r'.onE (hd.mono de) hi er')
      (r'.onE hd hi (er'.mono de le_rfl))) :
    Glyph s v ε
      (((t ≫ H ≫ p.onE (hd.mono de) (ha.mono ab) ep) ≫ r.onE (ha.mono ab) hc er) ≫ X'.inc hc cc)
      (r.onE ha hc (er.mono ab le_rfl) ≫ X'.inc hc cc) := by
  rw [← Hom.inc_onE _ ha ab hc er, ← eq]
  have z := (test.post (p'.onE hi (hc.mono cc) ep')).pre t
  simp only [Category.assoc,Hom.onE_inc,Hom.onE_onE] at z ⊢
  rw [Hom.congr_onE sq,Hom.congr_onE sq] at z
  exact z

lemma Trial.lower (hx : x.Valid C) {hy : y.Valid C} (l : Link C y x) (f : Follows C j y x)
    {ha : (x.wide C).High a} (ab : a ≤ b)
    {hd : (y.wide C).High d} {de : d ≤ e} {s ε H}
    (test : Trial hy j s ε hd de H) (p : (res C y x).Allows e b)
    (t : (x.wide C).E a ⟶ (y.wide C).E d)
    (eq : t ≫ (res C y x).onE hd (ha.mono ab) (p.mono de le_rfl) = (x.wide C).inc ha ab) :
    Trial hx j s ε ha ab (t ≫ H ≫ (res C y x).onE (hd.mono de) (ha.mono ab) p) := by
  intro x' hx' r c hc bc
  obtain ⟨y',hy',w,m,sp⟩ := f hx' r
  obtain ⟨d',hd',ed⟩ := (y'.wide C).exists_high_ge e
  obtain ⟨q,fee⟩ := (res C y' x').fee
  obtain ⟨c',cc,qc⟩ := exists_ge_ge c (q.pay d')
  apply Glyph.of_inc hc cc
  have sq := ((w.restrict.link hy hy').comp m).trans (l.comp (r.restrict.link hx hx')).symm
  rw [← sp]
  exact Glyph.descend sq ab de cc (ep := p) (Hom.Fits.allows fee qc)
    (er := (r.restrict.fits hx hx').le bc) ((w.restrict.fits hy hy').le ed) eq
    (test hy' w hd' ed)

namespace Brood

variable {I : Type} {u j : I → ℝ} {X Y : I → Ribbon}
    (hx : ∀ i, (X i).Valid C) {hy : ∀ i, (Y i).Valid C}
    {a d : I → Pole (Place ℚ)} {b e : I → ℝ → Pole (Place ℚ)}
    {ha : ∀ i, ((X i).wide C).High (a i)}
    {hd : ∀ i, ((Y i).wide C).High (d i)}
    {s ε H} (h : Brood u hy j s hd e ε H)
include h

lemma lower
    (l : ∀ i, Link C (Y i) (X i))
    (follows : ∀ i, Follows C (j i) (Y i) (X i))
    (sub : ∀ i, (Y i).axes C ⊆ (X i).axes C)
    (r : ∀ i, (res C (Y i) (X i)).Over (C.inBlock ((X i).axes C)))
    (w : MapTame C.tame Place.sizeR u (fun i => res C (Y i) (X i)))
    (mb : SmallPole Place.sizeR (daytime u) (fun p => b p.1 p.2))
    (me : SmallPole Place.sizeR (daytime u) (fun p => e p.1 p.2))
    (ab : ∀ i n, a i ≤ b i n)
    (m : ∀ i, ∀ {n n' : ℝ}, |n| ≤ |n'| → b i n ≤ b i n')
    {t : ∀ i, ((X i).wide C).E (a i) ⟶ ((Y i).wide C).E (d i)}
    (o : ∀ i, (t i).over (C.inBlock ((X i).axes C)))
    (g : C.tame.GoodMap u t)
    (p : ∀ i n, (res C (Y i) (X i)).Allows (e i n) (b i n))
    (eq : ∀ i n, t i ≫ (res C (Y i) (X i)).onE (hd i) ((ha i).mono (ab i n))
      ((p i n).mono (h.le i n) le_rfl) = ((X i).wide C).inc (ha i) (ab i n)) :
    ∃ K, Brood u hx j s ha b ε K := by
  have he i n := (hd i).mono (h.le i n)
  have hb i n := (ha i).mono (ab i n)
  refine ⟨_, ab, m, h.vanishes, ?_, ?_,
    fun i n => Trial.lower (hy := hy i) (hx i) (l i) (follows i) (ab i n) (de := h.le i n)
      (h.trial i n) (p i n) (t i) (eq i n), ?_⟩
  · exact ((g.reindex Prod.fst).mono (daytime_fst u)).comp (h.tame.comp
      ((w Prod.fst (daytime_fst u)).onE me mb (fun _ => he _ _) (fun _ => hb _ _)
        (fun _ => p _ _)))
  · intro i n
    have q : (H i n).over (C.inBlock ((X i).axes C)) :=
      fun _ _ => C.inBlock_mono (sub i) (h.over i n _ _)
    exact (o i).comp (q.comp ((r i).onE (he i n) (hb i n) (p i n)))
  · intro i n n' le
    rw [Category.assoc, Category.assoc, Hom.onE_inc,
      ← Hom.inc_onE _ (he i n) (h.mono i le) (hb i n') (p i n'),
      ← Category.assoc (H i n)]
    exact (Glyph.pre_le ..).trans ((Glyph.post_le ..).trans (h.gap i le))

end Brood

/-! ## Two ascents: activating spokes, and resetting the width -/

private lemma follows_keep (fat : x.Fat) (C : Context) j :
    Follows C j (x.keep {j}) x := by
  intro z hz h
  have hk := hz.keep_of {j} (by
    rw [← h.width,← h.leaves]
    exact fun i e _ => (Spoke.mass_nonneg _).trans (fat i e).le)
  exact ⟨_,hk,h.keep _,(Restrict.keep ..).link hk hz,rfl⟩

private lemma follows_raise (x : Ribbon) (C : Context) j :
    Follows C j (x.raise .two) x := by
  intro z hz h
  have hv := hz.reset .two x.raised (by
    rw [← h.width, ← h.face]; exact x.raised_outside)
  have r := Reset.reset z .two x.raised (by
    rw [← h.width, ← h.leaves]; exact fun _ => x.raised_off)
  refine ⟨_,hv,⟨h.face,h.root,?_,h.coeff,h.scale,h.spoke⟩,r.symm.link hv hz,rfl⟩
  ext i
  rw [raise,base_reset,base_reset,h.base,h.width]

namespace Rook

local notation "ar" => (Place.infinite () : Place ℚ)
private abbrev push (z : ℝ) : Pole (Place ℚ) := Finsupp.single .two z

variable {I : Type} {u v j : I → ℝ} {X Y : I → Ribbon}

private lemma add_push {w z : I → ℝ} (hw : ExpLin v w) (hz : ExpLin v z) (c : ℝ) :
    ∃ c', ∀ (i : I) {R S : Finset (Place ℚ)}, R ⊆ S → .two ∈ S → ∀ m n,
      push (w i) + tariff ar R (v i) c m n + push (z i) ≤ tariff ar S (v i) c' m n := by
  obtain ⟨c',_,h⟩ := le_rate ((rate_expLin v c).add (hw.abs.add hz.abs))
  refine ⟨c', ?_⟩
  intro i R S sub mem m n
  refine (add_le_add (add_le_add le_rfl (tariff_mono sub le_rfl le_rfl le_rfl)) le_rfl).trans ?_
  intro p
  by_cases e : p = Place.two
  · have ne : Place.two ≠ ar := by simp [Place.two]
    subst p
    simpa only [push, Finsupp.add_apply, Finsupp.single_eq_same,tariff_bad mem ne]
      using (show w i + rate (v i) c + z i ≤ rate (v i) c' by
        linarith [h i, le_abs_self (w i),le_abs_self (z i)])
  · simp only [push, Finsupp.add_apply,Finsupp.single_eq_of_ne e,zero_add,add_zero]
    exact tariff_mono le_rfl
      ((le_add_of_nonneg_right (by positivity)).trans (h i)) le_rfl le_rfl _

private lemma ascend (hx : Speed C u v X) (hy : Speed C u v Y)
    (hj : ∀ i, j i ∈ (X i).leaves)
    (sp : ∀ i, (Y i).star.spoke (j i) = (X i).star.spoke (j i))
    {g : I → Ticks} (mg : Moderate u (fun i => (g i).loss))
    {R} (sub : ∀ i, R i ⊆ (X i).reefTwo) (sr : SmallSet Place.sizeR u R)
    (home : Nest hy j g R)
    (l : ∀ i, Link C (Y i) (X i))
    (follows : ∀ i, Follows C (j i) (Y i) (X i))
    (ax : ∀ i, (Y i).axes C ⊆ (X i).axes C)
    (ov : ∀ i, (res C (Y i) (X i)).Over (C.inBlock ((Y i).axes C ∪ (X i).axes C)))
    (tame : MapTame C.tame Place.sizeR u (fun i => res C (Y i) (X i)))
    {w z} (hw : ExpLin v w) (hz : ExpLin v z)
    (pay : ∀ i a, (res C (Y i) (X i)).Allows a (a + push (z i)))
    (split : ∀ {a}, SmallPole Place.sizeR u a → ∀ ha : ∀ i, ((X i).wide C).High (a i),
      let d i := a i + push (w i)
      ∃ hd : ∀ i, ((Y i).wide C).High (d i), ∃ t, C.tame.GoodMap u t ∧
        (∀ i, (t i).over (C.inBlock ((X i).axes C))) ∧
        ∀ i {b} (ab : a i ≤ b) p,
          t i ≫ (res C (Y i) (X i)).onE (hd i) ((ha i).mono ab) p =
          ((X i).wide C).inc (ha i) ab) :
    Nest hx j g (fun i => (X i).reefTwo) := by
  intro a ma ha
  obtain ⟨hd,t,gt,ot,eq⟩ := split ma ha
  have md := ma.add (SmallPole.single (.const _ Place.two.sizeR)
    (hw.moderate.mono hx.poly))
  obtain ⟨c,_,_,h⟩ := home _ md hd
  obtain ⟨c',fee⟩ := add_push hw hz c
  have mx := moderate_displacement hx hj mg
  have my : Moderate u (fun i => displacement (Y i) (j i) (g i)) :=
    mx.congr (fun i => by unfold displacement; rw [sp])
  have mb := daytime_fee hx.small_reefTwo hx.poly c' mx ma
  have me := daytime_fee sr hx.poly c my md
  refine ⟨c',_,h.lower hx.valid l follows ax (fun i => by
    simpa [Set.union_eq_self_of_subset_left (ax i)] using ov i) tame mb me
    (fun _ _ => le_add_of_nonneg_right tariff_nonneg)
    (fun _ _ _ le => add_le_add le_rfl (tariff_mono le_rfl le_rfl le_rfl le))
    ot gt ?_ (fun i _ => eq i _ _)⟩
  intro i n
  refine (pay i _).mono le_rfl ?_
  rw [add_assoc (a i), add_assoc (a i)]
  unfold displacement
  rw [sp]
  exact add_le_add le_rfl (fee i (sub i) ((X i).two_mem_reefTwo) _ _)

private lemma epic_eq (ep : Epic (res C y x)) (ha : (x.wide C).High a)
    (hd : ep.ceil ≤ deg d) (ad : a ≤ d) (ab : a ≤ b) (p : (res C y x).Allows d b) :
    ((x.wide C).inc ha ad ≫ (ep.split hd).section_) ≫
      (res C y x).onE (ep.x.trans hd) (ha.mono ab) p = (x.wide C).inc ha ab := by
  obtain ⟨c,bc,dc⟩ := exists_ge_ge b d
  have := (x.wide C).mono_inc (ha.mono ab) bc
  rw [← cancel_mono ((x.wide C).inc (ha.mono ab) bc),
    Category.assoc, Category.assoc, Hom.onE_inc,
    ← Hom.onE_inc _ (ep.x.trans hd) (ha.mono ad) (ep.fits.refl d) dc]
  rw [← Category.assoc (ep.split hd).section_, (ep.split hd).id]
  simp

private lemma roomy (hx : Speed C u v X) (hj : ∀ i, j i ∈ (X i).leaves)
    {g : I → Ticks} (mg : Moderate u (fun i => (g i).loss))
    (fat : ∀ i, (X i).Fat) (gap : Gapped v X) :
    Nest hx j g (fun i => (X i).reefTwo) := by
  have hy := hx.fat_keep fat (fun i => {j i})
  have r i := Restrict.keep (X i) {j i}
  let ep i := (fat i).epic (hx.valid i) {j i}
  obtain ⟨_,p,q,xc,yc⟩ :=
    ((boost_poly u).and (hx.poly.boost.and (hx.ctrl_boost.and hy.ctrl_boost))).exists
  have nn := hx.toGeo.bonus hx.leaves_card_v gap
  refine ascend hx hy hj (fun _ => rfl) mg ?_ hy.small_reef ?_
    (fun i => (r i).link (hy.valid i) (hx.valid i)) (fun i => follows_keep (fat i) C _)
    (fun _ => live_keep ..) (fun i => (r i).over (hy.valid i) (hx.valid i))
    ((restrict_tame yc xc r).mono p) nn (.const _ 0)
    (fun i a => by simpa [push] using (ep i).fits.refl a) ?_
  · rintro i (p|_) t
    · refine (X i).reef_subset_reefTwo (not_not.mp fun off => ?_)
      exact ((hy.valid i).off_reef.mpr
        (fun _ k => (hx.valid i).off_reef.mp off _ ((X i).leaves_keep _ k))) t
    · exact (hx.valid i).infinite_mem_reefTwo
  · exact duoNest hy (fun i => duo_keep (hj i)) mg
  · intro a ma ha d
    have high i : (ep i).ceil ≤ deg (d i) := by
      rw [Fat.epic_ceil]
      unfold d push
      rw [deg_add,deg_single]
      exact add_le_add (ha i) le_rfl
    have tame : Epic.Tame C.tame Place.sizeR u ep :=
      (xc.fat_epic fat (ExpLin.mono gap (q.comp _)) _).mono p
    have md : SmallPole Place.sizeR u d :=
      ma.add (.single (.const ..) (nn.moderate.mono hx.poly))
    have ad i : a i ≤ d i :=
      le_add_of_nonneg_right (Finsupp.single_nonneg.mpr (X i).bonus_nonneg)
    exact ⟨fun i => (ep i).x.trans (high i), _,
      (hx.wide_tame.here.inc ma md ha ad).comp (tame.here.split md high),
      fun i => ((hx.valid i).wide_over.inc (ha i) (ad i)).comp
        ((fat i).epic_over (hx.valid i) _ _ (high i)),
      fun i => epic_eq (ep i) (ha i) (high i) (ad i)⟩

lemma build (hx : Speed C u v X) (hj : ∀ i, j i ∈ (X i).leaves)
    {g : I → Ticks} (mg : Moderate u (fun i => (g i).loss)) :
    Nest hx j g (fun i => (X i).reefTwo) := by
  let Y i := (X i).raise .two
  have ax i : (Y i).axes C = (X i).axes C :=
    live_reset _ _ _ (X i).raised_outside
  have hy : Speed C u v Y := hx.of_axes (hx.toGeo.raise (.const ..))
    (fun i => (hx.valid i).raise _) (fun i => (ax i).le)
  have r i : (X i).Reset (Y i) .two := .raise ..
  obtain ⟨_,p,xc,yc⟩ := ((boost_poly u).and (hx.ctrl_boost.and hy.ctrl_boost)).exists
  let w i := |(X i).ceil C| + |(Y i).ceil C|
  have bw : ExpLin v w := hx.basic_ceil.abs.add hy.basic_ceil.abs
  have l i := (r i).symm.link (hy.valid i) (hx.valid i)
  refine ascend hx hy hj (fun _ => rfl) mg (fun _ => le_rfl)
    hy.small_reefTwo (roomy hy hj mg (fun i => (hx.valid i).fat_raise _)
      (hx.toGeo.gapped_raise (fun i => (hx.valid i).pos) _)) l
    (fun _ => follows_raise _ _ _) (fun i => (ax i).le)
    (fun i => (r i).symm.over (hy.valid i) (hx.valid i))
    ((reset_tame yc xc (fun i => (r i).symm)).mono p)
    bw (hx.toGeo.raiseFee hx.leaves_card_v (.const _ Place.two.size)) ?_ ?_
  · exact fun i a => ((r i).symm.fits (hy.valid i) (hx.valid i)).allows
      (by simp [resetShift,push,Y,raiseFee])
  · intro a ma ha d
    have md : SmallPole Place.sizeR u d :=
      ma.add (.single (.const ..) (bw.moderate.mono hx.poly))
    have hd i : ((Y i).wide C).High (d i) := by
      change (Y i).ceil C ≤ deg _
      unfold d push w
      rw [deg_add,deg_single]
      linarith [show (X i).ceil C ≤ _ from ha i, neg_le_abs ((X i).ceil C),
        le_abs_self ((Y i).ceil C)]
    have allow i : (res C (X i) (Y i)).Allows (a i) (d i) := by
      refine ((r i).fits (hx.valid i) (hy.valid i)).allows ?_
      have width : (X i).width ≤ (Y i).width := by
        unfold Y raise; rw [width_reset]; exact le_raised _
      simpa [resetShift, resetFee_zero _ _ width] using
        (show a i ≤ d i from le_add_of_nonneg_right
          (Finsupp.single_nonneg.mpr (by unfold w; positivity)))
    refine ⟨hd,_, ((reset_tame xc yc r).mono p).here.onE ma md ha hd allow, ?_, ?_⟩
    · intro i
      simpa [ax i] using ((r i).over (hx.valid i) (hy.valid i)).onE (ha i) (hd i) (allow i)
    · intro i b ab q
      rw [Hom.onE_onE,Hom.congr_onE (((r i).link (hx.valid i) (hy.valid i)).cancel (l i)),
        Hom.onE_id _ _ ab]

end Rook

end BSD.P4.Rays

end OAI.NumberTheory.BirchSwinnertonDyer
