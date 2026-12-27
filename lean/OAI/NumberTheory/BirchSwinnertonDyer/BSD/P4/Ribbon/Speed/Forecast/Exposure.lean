module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Doubling
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Band.BandEquiv

/-!
# Sampling a Laurent entry

At a moderate precision we interpolate the generator through
a sufficient depth, then apply the section approximation.
This gives both a tame entry approximant and a comparison,
in rank, to the true global column. From this we record
the entries by an actual depth arrow and obtain an
Atlantic morphism by the points preservation criterion.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P4.Ribbon.Speed

open Wide _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth RCat Atlantic G Rays Log Filter Topology

variable {C : Context} {I : Type} {u v m : I → ℝ} {X : I → Ribbon}
  {hx : Speed C u v X} {c : ℝ} {F : hx.Rules}
  {p : I → Place ℚ} {x y : I → ℤ} {N : I → ℕ}

open RankCat

namespace Forecast

private lemma interpolate (hx : Speed C u v X)
    (mp : Moderate u (fun i => (p i).sizeR)) (mx : Moderate u (fun i => x i))
    {D : I → ℤ} (md : Moderate u (fun i => D i)) :
    ∃ a, SmallPole Place.sizeR u a ∧ (∀ i, x i = -a i (p i)) ∧
    ∃ (ha : hx.High a)
      (φ : ∀ i, ((hx.valid i).atl.LA (p i)).obj (x i) ⟶ (hx.valid i).atl.wide.E (a i)),
        C.tame.GoodMap u φ ∧ ∀ i,
          Point.rate (D i) (localAt (p i) (plant _ (ha i) (φ i)) -
            Point.of (((hx.valid i).atl.LA (p i)).ιCore (x i))) = 0 := by
  let l i := max (x i) (D i)
  have ml : Moderate u (fun i => l i) := (mx.max md).congr (fun _ => Int.cast_max.symm)
  obtain ⟨q,mq,ne⟩ := scratch u p
  let z i := Finsupp.single (q i) ((hx.valid i).atl.wide.ceil + l i)
  let a i := anchor (z i) (p i) (x i)
  let b i := anchor (z i) (p i) (l i)
  have mz : SmallPole Place.sizeR u z :=
    .single mq ((hx.basic_ceil.moderate.mono hx.poly).add ml)
  have ma : SmallPole Place.sizeR u a := mz.anchor mp mx
  have mb : SmallPole Place.sizeR u b := mz.anchor mp ml
  have e i : (x i : ℝ) = -a i (p i) := anchor.depth ..
  have d i : (l i : ℝ) ≤ -b i (p i) := (anchor.depth ..).le
  have hb : hx.High b := by
    intro i
    unfold Data.High b anchor z
    rw [deg_update,deg_single,Finsupp.single_eq_of_ne (ne i)]
    linarith
  have ba i : Bump (p i) (b i) (a i) :=
    anchor.bump _ _ (Int.cast_le.mpr (le_max_left ..))
  have ha : hx.High a := fun i => (hb i).mono (ba i).le
  let s i := (hx.valid i).atl.frame.lift (hb i) (ba i) (e i) (d i)
  refine ⟨a,ma,e,ha,fun i =>
    (hx.valid i).atl.pin _ _ _ (ha i) (e i).le (s i), ?_, fun i => ?_⟩
  · exact (((hx.frame_tame.coords.band mp).proj mx ml).get
      (fun _ => ()) x (.const _ (0:ℤ)) mx).comp (hx.frame_tame.lift mp mb ma ml hb ba e d)
  · exact le_antisymm
      ((Point.rate_mono _ (le_max_right ..)).trans ((hx.valid i).atl.rate_pin ..).le)
      (Point.rate_nonneg ..)

/-- The (completed) Laurent entry recovered by extension of the rule. -/
def image (h : hx.Forecast m c F) (i) (p) (y x : ℤ) :=
  Point.post (((hx.valid i).atl.LA p).πCore y)
    ((h.modulus i p).send (Point.of (((hx.valid i).atl.LA p).ιCore x)))

variable (h : hx.Forecast m c F)

lemma sample (mm : Moderate u m)
    (mn : Moderate u (fun i => N i))
    (mp : Moderate u (fun i => (p i).sizeR))
    (mx : Moderate u (fun i => x i)) (my : Moderate u (fun i => y i)) :
    ∃ a, ∃ (ha : hx.High a)
      (φ : ∀ i, ((hx.valid i).atl.LA (p i)).obj (x i) ⟶ (hx.valid i).atl.wide.E (a i)),
      Relief u (fun i => N i) (fun i => Point.total (
        Point.post (((hx.valid i).atl.LA (p i)).πCore (y i))
          (localAt (p i) (pre (φ i) ((F i).put (ha i)))) - h.image i (p i) (y i) (x i))) ∧
      ∃ b, SmallPole Place.sizeR u b ∧
        (∀ i, b i (p i) = -(x i : ℝ) +
          tariff (.infinite ()) (X i).reefTwo (v i) c (m i) (N i) (p i)) ∧
        ∃ H, hx.Day N (fun i => pre (φ i) ((F i).put (ha i))) (b:=b) H := by
  have my' : Moderate u (fun i => ((y i + 1 : ℤ) : ℝ)) := by
    push_cast; exact my.add (.const ..)
  obtain ⟨D,e,md,_,me,b⟩ := h.resolution mm mn mp my'
  obtain ⟨a,ma,xa,ha,φ,mφ,l⟩ := interpolate hx mp mx md
  obtain ⟨H,d⟩ := h.exact_fee mm mn ma ha
  refine ⟨a,ha,φ,me.of_le (fun i => ?_), _,ma.add (hx.small_fee c mm mn),
    (fun i => ?_), _,d.high,(mφ.mono (poly_noon ..)).comp d.tame,
    d.error.of_le fun i => ?_⟩
  · let g := h.modulus i (p i)
    rw [image, ← g.send_plant (ha i), ← map_sub, ← map_sub,
      ← mask_πCore _ (RCat.lt _ (y i+1)) (show y i < y i + 1 by omega),Point.post_comp]
    refine (Point.total_post ..).trans ?_
    rw [Point.total_prefix]
    exact (g.rate_send (fun a w => b i a w) _).trans (by rw [l,zero_add])
  · rw [Finsupp.add_apply, xa,neg_neg]
  · rw [← pre_plant,dist_eq_norm_sub,← map_sub, dist_eq_norm_sub]
    exact norm_pre ..

local notation "κ" => RCat.core C.tame Regime.L

lemma approximants (mm : Moderate u m)
    (mn : Moderate u (fun i => N i))
    (mp : Moderate u (fun i => (p i).sizeR))
    (mx : Moderate u (fun i => x i)) (my : Moderate u (fun i => y i)) :
    ∃ g, C.tame.GoodMap (noon u N) g ∧
      Relief u (fun i => N i) (fun i =>
        Point.total (Point.of ((κ).map (g i)) - h.image i (p i) (y i) (x i))) ∧
      ∀ i, y i + 1 + tariff (.infinite ()) (X i).reefTwo
        (v i) c (m i) (N i) (p i) ≤ x i → g i = 0 := by
  obtain ⟨a,ha,φ,k,b,mb,e,H,d⟩ := h.sample mm mn mp mx my
  refine ⟨_, d.tame.comp (((hx.frame_tame.coords.expand mp mb d.high).get
    y (fun _ => ()) my (.const _ (0:ℤ))).mono (poly_noon ..)),
    (d.error.add k).of_le (fun i => ?_), fun i z => ?_⟩
  · let π := ((hx.valid i).atl.LA (p i)).πCore (y i)
    let w := pre (φ i) ((F i).put (ha i))
    rw [← sub_add_sub_cancel _ (Point.post π (localAt (p i) w)) (h.image ..)]
    refine (Point.total_add ..).trans (add_le_add ?_ le_rfl)
    rw [dist_eq_norm_sub,← total_localAt (p i)]
    refine le_trans ?_ (Point.total_post _ π)
    rw [map_sub,map_sub,localAt_plant,Point.post_of,Category.assoc,core_output,
      ← Functor.map_comp]
    exact le_rfl
  · change H i ≫ (hx.valid i).atl.expand (p i) (d.high i) (y i) () = 0
    have hk : ((y i + 1 : ℤ):ℝ) ≤ -b i (p i) := by rw [e]; push_cast at *; linarith
    have hz : (hx.valid i).atl.expand (p i) (d.high i) (y i) () = 0 :=
      by_contradiction fun n => (show y i < y i + 1 by omega).not_ge
        ((hx.valid i).atl.expand_allows _ _ hk n le_rfl)
    rw [hz,Limits.comp_zero]

lemma la_tame (hx : Speed C u v X) (mp : Moderate u (fun i => (p i).sizeR)) :
    RTame C.tame u (fun i => ((hx.valid i).atl.band (p i)).LA) :=
  (hx.frame_tame.coords.band mp).LA

private lemma realize_limits {R S : I → Raw C.R.A}
    (tr : C.tame.GoodObj u R) (ts : C.tame.GoodObj u S)
    (U : ∀ i, Point (R i) ((κ).obj (S i)))
    {g : ∀ a : I × ℕ, R a.1 ⟶ S a.1}
    (t : C.tame.GoodMap (noon (Relief.cost u) Prod.snd) g)
    (d : Relief (Relief.cost u) Relief.step (fun a =>
      Point.total (Point.of ((κ).map (g a)) - U a.1))) :
    ∃ f, C.tame.GoodMap u f ∧ ∀ i, U i = Point.of ((κ).map (f i)) := by
  have e : Poly (Relief.cost u) (fun a => u a.1) :=
    (Poly.refl _).of_le' fun _ => le_add_of_nonneg_right (ell_nonneg _)
  have ms : Moderate (Relief.cost u) (fun a => a.2) :=
    (Poly.refl _).of_le' fun _ =>
      (abs_of_nonneg (ell_nonneg _)).le.trans (le_add_of_nonneg_left (abs_nonneg _))
  have t' := t.mono (((((poly_noon (fun a : I × ℕ => u a.1) Prod.snd).abs.add
      (poly_noon_right _ _).moderate.ell).abs).add (poly_noon_right _ _)))
  have ms' : Moderate (Relief.cost u) (fun a => ((a.2+1:ℕ):ℝ)) := by
    push_cast; exact ms.add (.const ..)
  have d' := (d.reindex (fun a : I × ℕ => (a.1,a.2+1)) (e.abs.add ms'.ell)).shift
    (M:=Relief.step) (fun _ => Nat.cast_le.mpr (Nat.le_succ _))
  have k : Relief (Relief.cost u) Relief.step
      (fun a => rk (g (a.1,a.2+1) - g a)) := by
    refine (d'.add d).of_le ?_
    rintro ⟨i,j⟩
    rw [← Point.total_of_core (T:=C.tame) (r:=.L),Functor.map_sub,map_sub,
      ← sub_add_sub_cancel _ (U i)]
    refine (Point.total_add ..).trans (add_le_add le_rfl ?_)
    rw [← neg_sub,Point.total_neg]
  obtain ⟨f,tf,_,w⟩ := Relief.complete tr ts
    (f:=fun i n => g (i,n)) t' k
  refine ⟨f,tf,fun i => ?_⟩
  have z : Relief (fun n => Relief.cost u (i,n)) (fun n => (n:ℝ))
      (fun _ => Point.total (U i - Point.of ((κ).map (f i)))) := by
    refine ((d.add w).comp (fun n => (i,n))).of_le fun n => ?_
    rw [← Point.total_of_core (T:=C.tame) (r:=.L),Functor.map_sub,map_sub,
      ← sub_add_sub_cancel (U i) (Point.of ((κ).map (g (i,n))))]
    refine (Point.total_add ..).trans (add_le_add ?_ le_rfl)
    rw [← neg_sub,Point.total_neg]
  rw [← sub_eq_zero,← Point.total_eq_zero]
  exact tendsto_nhds_unique tendsto_const_nhds (z.tendsto_zero
    (fun _ => Point.total_nonneg ..) ((Poly.const (fun n : ℕ => Bound.ell n) |u i|).add (Poly.refl _))
    tendsto_natCast_atTop_atTop)

lemma realizes (mm : Moderate u m)
    (mp : Moderate u (fun i => (p i).sizeR))
    (mx : Moderate u (fun i => x i)) (my : Moderate u (fun i => y i)) :
    ∃ g, C.tame.GoodMap u g ∧
      ∀ i, h.image i (p i) (y i) (x i) = Point.of ((κ).map (g i)) := by
  have e : Poly (Relief.cost u) (fun a => u a.1) :=
    (Poly.refl _).of_le' fun _ => le_add_of_nonneg_right (ell_nonneg _)
  have ms : Moderate (Relief.cost u) (fun a => a.2) :=
    (Poly.refl _).of_le' fun _ =>
      (abs_of_nonneg (ell_nonneg _)).le.trans (le_add_of_nonneg_left (abs_nonneg _))
  obtain ⟨g,t,d,_⟩ := (h.test Prod.fst e).approximants
    ((mm.comp Prod.fst).mono e) ms ((mp.comp Prod.fst).mono e)
    ((mx.comp Prod.fst).mono e) ((my.comp Prod.fst).mono e)
  have a := la_tame hx mp
  exact realize_limits (a.get x mx) (a.get y my) _ t d

/-- The charge incurred for propagation, after displacement. -/
def gap (v c m : ℝ) (y x : ℤ) : ℝ :=
  (max ((x : ℝ) - y) 0 - |m|) / rate v c

/-- Far-entry estimate. -/
lemma decay (mm : Moderate u m)
    (mp : Moderate u (fun i => (p i).sizeR))
    (mx : Moderate u (fun i => x i)) (my : Moderate u (fun i => y i)) (hc : 0 ≤ c) :
    ∃ P : Growth, ∀ i, let δ := gap (v i) c (m i) (y i) (x i)
      δ ≤ 2 ∨ Point.total (h.image i (p i) (y i) (x i)) ≤ Real.exp (P |u i| - δ) := by
  let δ i := gap (v i) c (m i) (y i) (x i)
  have md : Moderate u δ := (((mx.sub my).max (.const _ 0)).sub mm.abs).of_le fun i => by
    unfold δ
    rw [gap,abs_div,abs_of_pos (rate_pos ..)]
    exact div_le_self (abs_nonneg _) (rate_one_le _ hc)
  let N i := ⌊max (δ i - 2) 0⌋₊
  have n i : (N i : ℝ) ≤ max (δ i - 2) 0 := Nat.floor_le (le_max_right ..)
  have mn : Moderate u (fun i => N i) :=
    (((md.sub (.const u 2)).max (.const u 0))).of_le'
      fun i => (abs_of_nonneg (Nat.cast_nonneg _)).le.trans (n i)
  obtain ⟨g,_,⟨P,e⟩,z⟩ := h.approximants mm mn mp mx my
  refine ⟨P + Growth.const 3, ?_⟩
  intro i
  refine or_iff_not_imp_left.mpr fun k => ?_
  have big : 2 < δ i := lt_of_not_ge k
  specialize n i
  rw [max_eq_left (by linarith)] at n
  have zp : g i = 0 := by
    refine z i ((add_le_add le_rfl tariff_le).trans ?_)
    rw [abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) _)]
    have b : (N i : ℝ) + 2 ≤ δ i := by linarith
    have d := (le_div_iff₀ (rate_pos ..)).mp b
    rw [le_sub_iff_add_le,le_max_iff] at d
    rcases d with d|d
    · linarith [rate_one_le (v i) hc]
    exact (d.not_gt (by have := rate_pos (v i) c; positivity)).elim
  specialize e i
  beta_reduce at e
  rw [zp,Functor.map_zero,map_zero,zero_sub,Point.total_neg] at e
  have gt : δ i - 2 < N i + (1:ℝ) :=
    (le_max_left ..).trans_lt (Nat.lt_floor_add_one _)
  refine e.trans (Real.exp_le_exp.mpr ?_)
  rw [Growth.add_apply,Growth.const_apply]
  unfold δ at gt
  norm_num
  linarith

lemma image_zero (i) (p) (y x : ℤ)
    (k : ∀ N : ℕ, y + 1 + tariff (.infinite ()) (X i).reefTwo
      (v i) c (m i) N p ≤ x) :
    h.image i p y x = 0 := by
  let w (n : ℕ) := Bound.ell n
  obtain ⟨g,_,e,z⟩ := (h.test (fun _ => i) (.const w _)).approximants
    (.const ..) (N:=fun n => n) (Poly.refl w)
    (p:=fun _ => p) (.const ..) (x:=fun _ => x) (.const ..) (y:=fun _ => y) (.const ..)
  have d : Relief w (fun n => n) (fun _ => Point.total (h.image i p y x)) :=
    e.congr fun n => by rw [z _ (k _),Functor.map_zero,map_zero,
      zero_sub,Point.total_neg]; rfl
  exact (Point.total_eq_zero _).mp (tendsto_nhds_unique tendsto_const_nhds
    (d.tendsto_zero (fun _ => Point.total_nonneg ..) (.refl _) tendsto_natCast_atTop_atTop))

/-- Matrix recording the projected entries. -/
def Records (h : hx.Forecast m c F) (i) (p : Place ℚ)
    (f : Mat ((hx.valid i).atl.band p).LA ((hx.valid i).atl.band p).LA) : Prop :=
  ∀ y x, h.image i p y x = Point.of ((κ).map (f y x))

lemma records_exists (i) (p) : ∃ f, h.Records i p f := by
  have a (y x : ℤ) : ∃ g, h.image i p y x = Point.of ((κ).map g) := by
    obtain ⟨g,_,hg⟩ := (h.test (fun _ : Unit => i) (.refl _)).realizes
      (.const ..) (p:=fun _ => p) (.const ..) (x:=fun _ => x) (.const ..)
      (y:=fun _ => y) (.const ..)
    exact ⟨_,hg ()⟩
  choose f t using a
  exact ⟨.of f,t⟩

lemma charge (hc : 0 ≤ c) (mm : Moderate u m)
    (mp : Moderate u (fun i => (p i).sizeR))
    (mx : Moderate u (fun i => x i)) (my : Moderate u (fun i => y i))
    {g : ∀ i, ((hx.valid i).atl.LA (p i)).obj (x i) ⟶ ((hx.valid i).atl.LA (p i)).obj (y i)}
    (w : ∀ i, h.image i (p i) (y i) (x i) = Point.of ((κ).map (g i))) :
    C.tame.GoodMap u g ∧ Charged u (fun i => |m i| / rate (v i) c +
      (beam (v i) c).phi (x i) (y i)) g := by
  obtain ⟨_,t,r⟩ := h.realizes mm mp mx my
  refine ⟨t.congr fun i => (κ).map_injective
    (Point.of_injective ((r i).symm.trans (w i))),?_⟩
  obtain ⟨P,b⟩ := h.decay mm mp mx my hc
  refine ⟨Growth.const 2 + (Growth.id + P), fun i t ht hr => ?_⟩
  beta_reduce
  rw [beam_phi, ← sub_eq_add_neg, neg_sub, ← sub_div,
    Growth.add_apply,Growth.const_apply,Growth.add_apply,Growth.id_apply,
    max_eq_right (show 0 ≤ |u i| + t by linarith [abs_nonneg (u i)])]
  norm_num
  change gap (v i) c (m i) (y i) (x i) ≤ _
  have np := P.nonneg |u i|
  have pp := P.mono (show |u i| ≤ |u i| + t by linarith)
  have nn := abs_nonneg (u i)
  rcases b i with d|d
  · linarith
  rw [w,Point.total_of_core] at d
  linarith [Real.exp_lt_exp.mp (hr.trans_le d)]

lemma shift (hc : 0 ≤ c) (mm : Moderate u m)
    (mp : Moderate u (fun i => (p i).sizeR))
    {f : ∀ i, Mat ((hx.valid i).atl.band (p i)).LA ((hx.valid i).atl.band (p i)).LA}
    (k : ∀ i, h.Records i (p i) (f i)) :
    Rays.Shift C.tame u (fun i => beam (v i) c) (fun i => |m i|) f := by
  let A i := ((hx.valid i).atl.band (p i)).LA
  let r (e : MEntry A A) := e.i
  have b : Poly (Entry.param u) (fun e => u (r e)) := Entry.poly u
  have z := (h.test r b).charge hc ((mm.comp r).mono b)
    ((mp.comp r).mono b) (x:=fun e => e.x) (Entry.moderate_x u)
    (y:=fun e => e.y) (Entry.moderate_y u)
    (g:=fun e => f _ e.y e.x) (fun e => k _ _ _)
  exact ⟨la_tame hx mp,la_tame hx mp,z.1,z.2⟩

lemma records_local (hc : 0 ≤ c) (i) (p) :
    ∃ g : (hx.valid i).atl.LA p ⟶ (hx.valid i).atl.LA p, h.Records i p g.mat := by
  obtain ⟨f,k⟩ := h.records_exists i p
  have d := (h.test (fun _ : Unit => i) (.const (fun _ => 0) _)).shift hc
    (.const ..) (p:=fun _ => p) (.const ..) (f:=fun _ => f) (fun _ => k)
  have z : IsRMap C.tame .L f := ⟨_, d.rwt_of_const⟩
  exact ⟨z.toHom,k⟩

namespace Records
variable {h} {i : I} {q : Place ℚ}
  {f : Mat ((hx.valid i).atl.band q).LA ((hx.valid i).atl.band q).LA}
    (hf : h.Records i q f)

include hf

lemma allows {k l : ℤ}
    (s : ∀ N : ℕ, l + tariff (.infinite ()) (X i).reefTwo
      (v i) c (m i) N q ≤ k) :
    f.Allows k l := by
  intro (y : ℤ) (x : ℤ) ne (e : k ≤ x)
  change l ≤ y
  by_contra! b
  refine ne ((κ).map_injective (Point.of_injective ?_))
  rw [← hf y x,Functor.map_zero,map_zero]
  refine h.image_zero i q y x fun N => le_trans (add_le_add ?_ le_rfl)
    ((s N).trans (Int.cast_le.mpr e))
  exact_mod_cast (show y + 1 ≤ l by omega)

lemma permits (ne : q ≠ .infinite ()) {k l : ℤ}
    (s : l + rate (v i) c ≤ k) :
    f.Allows k l :=
  hf.allows fun _ => (add_le_add le_rfl (tariff_other_le ne)).trans s

lemma away (e : q ∉ (X i).reefTwo) :
    f.Allows 0 0 :=
  hf.allows fun _ => by rw [tariff_off e,add_zero]

lemma literal (ne : q ≠ .infinite ()) : f.Literal :=
  ⟨fun k => ⟨_, hf.permits ne
    (le_sub_iff_add_le.mp (Int.floor_le (k - rate (v i) c)))⟩,
   fun _ => ⟨_, hf.permits ne (Int.le_ceil _)⟩⟩

end Records

variable (i : I)

private lemma expands {p : Place ℚ}
    {f : (hx.valid i).atl.LA p ⟶ (hx.valid i).atl.LA p}
    (k : h.Records i p f.mat) {a} (ha : (hx.valid i).atl.wide.High a) :
    localAt p ((F i).put ha) = Point.of ((hx.valid i).atl.expand p ha ≫ f) := by
  have g := h.modulus i p
  rw [← g.sends_expand, g.send_post f (fun x y => k y x),Point.post_of]

private lemma large
    {f : ∀ p, (hx.valid i).atl.LA p ⟶ (hx.valid i).atl.LA p}
    (k : ∀ p, h.Records i p (f p).mat) :
    ∀ᶠ s in atTop, ∀ hs, Preserves f s 0 0 hs := by
  filter_upwards [eventually_ge_atTop (X i).reefTwo] with s hs' hs
  refine Preserves.of_points _ _ fun a ha cov =>
    ⟨_,?_,fun p => h.expands i (k p) ha⟩
  let w (n : ℕ) := Bound.ell n
  obtain ⟨H,d⟩ := (h.test (fun _ => i) (.const w _)).exact_fee
    (.const ..) (N:=fun n => n) (Poly.refl w)
    (.const _ _ a) (fun _ => ha)
  refine (isClosed_window ..).mem_of_tendsto
    (d.error.tendsto (.refl _) tendsto_natCast_atTop_atTop)
    (.of_forall fun n => mem_window _ _ _ _ (d.high n) ?_ _)
  intro p ep
  rw [Finsupp.add_apply, tariff_off (show p ∉ (X i).reefTwo from fun t => ep (hs' t)), add_zero]
  exact cov ep

lemma records_atl (hc : 0 ≤ c) :
    ∃ g : (hx.valid i).atl ⟶ (hx.valid i).atl, ∀ p,
      h.Records i p (g.localMap p).mat := by
  choose f k using h.records_local hc i
  let s := (hx.valid i).atl.coords.band
  refine ⟨⟨f,fun p ne => (s p).fromLaurent (s p) ⟨_,(k p).literal ne⟩,
    fun p _ => by rw [Band.Coords.laurent_fromLaurent], ?_,h.large i k⟩, k⟩
  filter_upwards [(X i).reefTwo.finite_toSet.compl_mem_cofinite] with p hp ne
  rw [← Int.cast_zero, Band.Coords.fromLaurent_allows]
  exact (k p).away hp

lemma rule_of_records {g : (hx.valid i).atl ⟶ (hx.valid i).atl}
    (k : ∀ p, h.Records i p (g.localMap p).mat) : rule g = F i := by
  refine Rule.ext ?_
  funext a ha
  apply localAt_injective (.infinite ())
  rw [rule_put,localAt_act,localAt_plant,(κ).map_id,Category.id_comp,Point.post_of,
    h.expands i (k _)]

lemma records_rule {g : (hx.valid i).atl ⟶ (hx.valid i).atl}
    (e : rule g = F i) (p : Place ℚ) :
    h.Records i p (g.localMap p).mat := by
  let h' := h.mono (le_max_left c 0)
  obtain ⟨f,k⟩ := h'.records_atl i (le_max_right ..)
  have ef := h'.rule_of_records i k
  rw [rule_injective (e.trans ef.symm)]
  exact k p

include h in
lemma realize :
    ∃ f : hx.Arrows, ∀ i, rule (f i) = F i := by
  have h' := h.mono (le_max_left c 0)
  choose f k using fun i => h'.records_atl i (le_max_right ..)
  exact ⟨f, fun i => h'.rule_of_records i (k i)⟩

include h in
lemma press {g : hx.Arrows}
    (e : ∀ i, rule (g i) = F i) (mm : Moderate u m) (nn : ∀ i, 0 ≤ m i) :
    Pressure u v m g := by
  obtain ⟨b,hb,r⟩ := le_rate ((rate_expLin v c).add (.const v 2))
  let d := max c b
  have hd := hb.trans (le_max_right c b)
  refine ⟨d,hd,?_,?_⟩
  · intro L s w larger p mp
    have h' := (h.mono (le_max_left c b)).test s larger
    simpa only [abs_of_nonneg (nn _)] using
      h'.shift hd ((mm.comp s).mono larger) mp
        (f:=fun j => ((g (s j)).localMap (p j)).mat)
        (fun j => h'.records_rule j (e _) _)
  · intro i p ne k
    refine Band.Hom.Allows.mono ?_ (Int.floor_le _) (Int.le_ceil _)
    rw [Hom.finite_allows]
    apply (h.records_rule i (e i) p).permits ne
    have s := (r i).trans (rate_mono _ (le_max_right c b))
    change rate (v i) c + 2 ≤ rate (v i) d at s
    linarith [Int.lt_floor_add_one k,Int.ceil_lt_add_one (k - rate (v i) d)]

end Forecast
end BSD.P4.Ribbon.Speed

end OAI.NumberTheory.BirchSwinnertonDyer
