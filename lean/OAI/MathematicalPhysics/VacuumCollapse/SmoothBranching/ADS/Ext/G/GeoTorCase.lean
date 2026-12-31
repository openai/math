module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorGGeoTorCross
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Packing optical fields at launch

AdS normalization. This includes a descent of frequency data
through squaring, elastic widths, cutoffs, periods and symmetries.
Also prepare for encoding optical solutions in this format.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped KArith

open ZoomCalc Set
open scoped FastAdd

/-!
## Through the perfect square

Even functions on width `w` descend through `x ↦ x²` with a refined width:
`2*w` at zero improving to `w` in regular regions. Uses Seeley's extrapolator.
-/

section

variable [Zoom]

namespace Tor

variable {p w : ℝ} {x y : K}

def stern (w : ℝ) : Mesh K where
  s := univ
  hood x := {y | y.sqrt ∈ disc w x.sqrt ∧ (-y).sqrt ∈ disc w (-x).sqrt}
  cost := 2*w
  self _ := ⟨mem_disc_self, mem_disc_self⟩

private theorem sqrt_le (x y : K) :
    x.sqrt - y.sqrt ≤ |x - y|.sqrt := by
  rw [sub_le_iff_le_add, K.sqrt_le_left (add_nonneg (K.sqrt_nonneg _) (K.sqrt_nonneg _)),
    add_sq, K.sq_sqrt (abs_nonneg _), K.sq_sqrt']
  calc
    _ = x - y + y := by ring
    _ ≤ _ := add_le_add ((le_abs_self _).trans (le_add_of_nonneg_right
      (mul_nonneg (mul_nonneg (by norm_num) (K.sqrt_nonneg _)) (K.sqrt_nonneg _)))) (le_max_left ..)

theorem high_sqrt_sub (h : High (2*w) (x-y)) : High w (x.sqrt - y.sqrt) :=
  (h.abs.sqrt.mono (by linarith : w ≤ (2*w)/2)).of_abs_le ((abs_sub_le_iff.mpr
    ⟨sqrt_le x y, by rw [abs_sub_comm]; exact sqrt_le y x⟩).trans (le_abs_self _))

theorem cozy_stern : (stern w).Cozy where
  sub _ := subset_univ _
  eq _ hy := by
    ext
    change (_ ∈ disc _ _ ∧ _ ∈ disc _ _) ↔ _
    rw [disc_eq hy.1, disc_eq hy.2]
    rfl
  disc _ _ hy := ⟨high_sqrt_sub hy, high_sqrt_sub (by rw [neg_sub_neg]; exact .sub_symm hy)⟩

theorem stern_move (hp : p ≤ 2*w) (hx : Price p x) (hy : y ∈ (stern w).hood x) :
    High (w+p/2) (y-x) := by
  have move {x y : K} (hx : Price p x) (hy : High w (y.sqrt - x.sqrt)) :
      High (w+p/2) (max y 0 - max x 0) := by
    have : Price (p/2) y.sqrt := add_sub_cancel x.sqrt y.sqrt ▸
      hx.sqrt.add (hy.price.mono (by linarith))
    rw [← K.sq_sqrt', ← K.sq_sqrt', sq_sub_sq, mul_comm]
    exact hy.mul_price (this.add hx.sqrt)
  have eq (z : K) : z = max z 0 - max (-z) 0 := (posPart_sub_negPart z).symm
  rw [eq y, eq x, sub_sub_sub_comm]
  exact (move hx hy.1).sub (move hx.neg hy.2)

private theorem high_stern (hp : p ≤ 2*w) (hx : Price p x) (hy : y ∈ (stern w).hood x) :
    High p (y-x) :=
  (stern_move hp hx hy).mono (by linarith)

variable {B R : Type}
variable [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

def glide (f : K → B) : K → B :=
  seeZ (fun x => f x.sqrt)

theorem glide_eq (f : K → B) (hx : 0 ≤ x) : glide f x = f x.sqrt := by
  unfold glide seeZ
  simp only [max_eq_right hx, max_eq_left (neg_nonpos.mpr hx), mul_zero, add_zero]
  exact Seeley.eval_const _

open Seeley (eval)

private def hook (x t : K) := K.sqrt (max 0 x + t * max 0 (-x))

private theorem hook_eq {s : K} (hs : 0 ≤ s) (x : K) :
    hook x s = x.sqrt + s.sqrt * (-x).sqrt := by
  unfold hook
  rcases le_total 0 x with hx|hx
  · rw [max_eq_right hx, max_eq_left (neg_nonpos.mpr hx), K.sqrt_nonpos (neg_nonpos.mpr hx),
      mul_zero, add_zero, mul_zero, add_zero]
  · rw [max_eq_left hx, max_eq_right (neg_nonneg.mpr hx), K.sqrt_nonpos hx, zero_add, zero_add,
      K.sqrt_mul hs]

private theorem hook_path [ElemTheory] {g} (h : (stern w).pad.Path g)
    (h0 : Low (2*w) (g 0)) {s : K} (hs : s ∈ Icc 0 1) :
    (Mesh.disc w univ).pad.Path (fun t => hook (g t) s) := by
  obtain ⟨q,hq⟩ := exists_exact h0.ne_zero
  have m ⦃t⦄ (ht : t ∈ delta) := high_stern (hq.price.le h0) hq.price (h.plot.2 ht)
  simp_rw [hook_eq hs.1]
  refine ⟨⟨(hol_sqrt hq.low h.plot.1 m).add ((Arc.const _).mul (hol_sqrt hq.neg.low h.plot.1.neg
    (fun _ ht => ?_))), ?_⟩, fun _ _ => mem_univ _⟩
  · rw [mem_disc, neg_sub_neg]
    exact (m ht).sub_symm
  intro t ht
  change High w (_ - _)
  rw [add_sub_add_comm, ← mul_sub]
  have : Price 0 s := Price.one.of_abs_le (by rw [abs_of_nonneg hs.1, abs_one]; exact hs.2)
  exact .add (h.plot.2 ht).1 ((this.sqrt.mul_high (h.plot.2 ht).2).mono (by linarith))

private theorem arc_near [KSee] [ArcTheory] {g : K → K} (h : (stern w).pad.Path g)
    (h0 : High (2*w) (g 0)) {f : K → B}
    (hf : ∀ {z}, (Mesh.disc w univ).pad.Path z → Arc (fun t => f (z t)))
    (he : ∀ s, f (-s) = f s) :
    Arc (fun t => glide f (g t)) := by
  let b := mon w
  have b0 : ExactPrice w b := .mon _
  have b2 : ExactPrice (2*w) (b^2) := by simpa only [Nat.cast_ofNat] using b0.pow 2
  have sc : Arc (fun t => glide f (b^2 * t)) := by
    apply arc_seeZ (sq_nonneg _)
    have m : (Mesh.disc w univ).pad.Path (fun t => b*t) := by
      refine ⟨⟨(Arc.const _).mul .id, fun _ ht => ?_⟩, fun _ _ => mem_univ _⟩
      change High w (_ - _)
      dsimp only
      rw [mul_zero, sub_zero]
      exact (b0.price.mul_high ht).mono (by linarith)
    refine (hf m).congr fun t _ => ?_
    rw [← mul_pow, K.sqrt_sq_eq_abs]
    rcases abs_choice (b*t) with h|h
    · rw [h]
    · rw [h, he]
  refine (sc.comp (h.plot.1.mul (Arc.const (b^2)⁻¹)) ?_).congr fun _ _ => by
    dsimp only
    rw [mul_left_comm, mul_inv_cancel₀ b2.ne_zero, mul_one]
  intro t ht
  have : High (2*w) (g t) :=
    add_sub_cancel (g 0) (g t) ▸ h0.add (high_stern le_rfl h0.price (h.plot.2 ht))
  exact (this.mul_price b2.low.inv).mono (by linarith)

private theorem left : (0 : K) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩

variable [Reps B R] [AddCommGroup R] [Module ℝ R] [RepsCart B R] [KSeeGeometry]

private theorem price_eval [GenericTheory] {f : K → B} (hf : LiftsOn f (Icc 0 1))
    (h : ∀ t ∈ Icc 0 1, Price p (f t)) : Price p (eval f) := by
  have l := hf.sub (.const (f 0))
  have a := h _ left
  have b := fun t ht => (h t ht).sub a
  exact a.add (((price_integralZ_finite seeley_spec.price_pos l b).sub
    (price_integralZ_finite seeley_spec.price_neg l b)).mono (zero_add _).symm.le)

private theorem arc_eval [IntegrationTheory] {f : K → K → B}
    (hf : ∀ t ∈ delta, LiftsOn (f t) (Icc 0 1))
    (h : ∀ s ∈ Icc 0 1, Arc (fun t => f t s)) :
    Arc (fun t => eval (f t)) := by
  have a := h _ left
  have b := fun s hs => (h s hs).sub a
  have l := fun t ht => (hf t ht).sub (.const (f t 0))
  exact a.add ((arc_integralZ_finite b l).sub (arc_integralZ_finite b l))

variable [IntegrationTheory] [ElemTheory] [ArcTheory] [GenericTheory] [KSee]
variable {X U : Type} [Reps X U] {P : Pad X}

/-- Descent through the square, retaining the graded width. -/
theorem fringe_glide {f : X → K → B}
    (h : Fringe (P.prod (Mesh.disc w univ).pad) p (Function.uncurry f))
    (he : ∀ x ∈ P.s, ∀ s, f x (-s) = f x s) :
    Fringe (P.prod (stern w).pad) p (fun a => glide (f a.1) a.2) := by
  have l : LiftsOn (fun a => f a.1.1 (hook a.1.2 a.2))
      (((P.prod (stern w).pad).s) ×ˢ Icc 0 1) :=
    h.lift.comp (LiftsOn.id.fst.fst.pair
      (((LiftsOn.const 0).max LiftsOn.id.fst.snd).add
        (LiftsOn.id.snd.mul ((LiftsOn.const 0).max LiftsOn.id.fst.snd.neg))).sqrt)
      (fun _ ha => ⟨ha.1.1, mem_univ _⟩)
  have s {x} (hx : x ∈ P.s) (y) : LiftsOn (fun t => f x (hook y t)) (Icc 0 1) :=
    l.comp ((LiftsOn.const (x,y)).pair .id) (fun _ ht => ⟨⟨hx, mem_univ _⟩,ht⟩)
  refine ⟨Seeley.liftsOn_eval (f := fun (a : X × K) s => f a.1 (hook a.2 s)) l, fun {a} ha =>
    price_eval (s ha.1 _) (fun t _ => h.price (x := (_,hook a.2 t)) ⟨ha.1, mem_univ _⟩), ?_⟩
  intro g hg
  by_cases e : High (2*w) (g 0).2
  · refine arc_diag (fun t u => glide (f (g t).1) (g u).2) (fun _ ht => ?_) (fun _ _ => ?_)
    · exact arc_near hg.snd e (fun hz => h.arc
        (Pad.Path.pair (.const (hg.fst.maps ht)) hz)) (he _ (hg.fst.maps ht))
    · exact arc_eval (fun _ ht => s (hg.fst.maps ht) _)
        (fun _ _ => h.arc (hg.fst.pair (.const (mem_univ _))))
  · exact arc_eval (fun _ ht => s (hg.fst.maps ht) _)
      (fun _ hs => h.arc (hg.fst.pair (hook_path hg.snd e hs)))

end Tor

end

/-!
## Globalizing phase-space fields

Forms an actual optical storage field from a homogeneous field
on one of the customary windows. Cutoff, then dummy fold.
The result has slower time and longitude widths when those are
available on input. Keeps prescribed symmetries, including deck
and (when specified) short screw.
-/

section

variable [Zoom]

namespace Tor

open TS
variable {b : Ticks K} {t φ : K}

/-- Symmetries by shifts in time and longitude. -/
def Ward := K → K → Prop

instance : CoeFun Ward (fun _ => K → K → Prop) where
  coe S := S

namespace Ward

def all : Ward := fun _ _ => True

def deck (b : Ticks K) : Ward :=
  fun t φ => Slides (b.period/b.m) t ∧ Slides (2*K.pi) φ

def sail (b : Ticks K) : Ward :=
  fun t φ => ∃ j k, IntK j ∧ IntK k ∧ t = j*b.step/b.m ∧ φ = j*b.yaw*K.pi+k*(2*K.pi)

def Cover (S : Ward) (b : Ticks K) : Prop :=
  ∀ ⦃t φ⦄, deck b t φ → S t φ

theorem sail_screw {j : K} (h : IntK j) :
    sail b (j*b.step/b.m) (j*b.yaw*K.pi) :=
  ⟨_,0,h,.zero,rfl,by rw [zero_mul, add_zero]⟩

theorem sail_cover (h : b.Good) : (sail b).Cover b := by
  have l : b.lam ≠ 0 := by karith [h.lam_mem.1]
  have p : K.pi ≠ 0 := by karith [pi_bounds.1]
  have n : b.beats ≠ 0 := by karith [h.beats_ge]
  have k : IntK b.beats := by
    rw [show b.beats = b.beats/2 + b.beats/2 by ring]
    exact h.beats_int.add h.beats_int
  rintro _ _ ⟨⟨i,hi,rfl⟩,j,hj,rfl⟩
  refine ⟨_,_,hi.mul k,hj.sub (hi.mul h.yaw_int),?_,?_⟩
  · rw [Ticks.step, mul_assoc, mul_div_cancel₀ _ n, mul_div_assoc]
  · rw [h.period_eq]
    field_simp
    ring

theorem deck_slide (h : deck b t φ) : Slides b.trueOpt (slide t φ) :=
  ⟨h.1,.vec3 h.2 .zero .zero,.zero⟩

/-- Also requiring degree-one homogeneity. -/
inductive Uses (S : Ward) : Motion → Prop
  | shift {u v} : S u v → Uses S (Motion.shift u v)
  | scale {x} (h : 0 < x) : Uses S (Motion.scale h)

abbrev axes (S : Ward) := Set.ofPred S.Uses

def Sym (S : Ward) (f : TS K → K) : Prop :=
  ∀ ⦃t φ⦄, S t φ → ∀ z, f (z + slide t φ) = f z

def Beat (S : Ward) (f : K × K → K) : Prop :=
  ∀ ⦃t φ⦄, S t φ → ∀ x, f (x + (t,0)) = f x

variable {S : Ward}

theorem Uses.e {m} (h : S.Uses m) : m.e = 1 := by cases h <;> rfl

theorem Uses.d {m} (h : S.Uses m) : m.d = 1 := by cases h <;> rfl

theorem Cover.seam (h : S.Cover b) : S.Uses (Motion.shift 0 (2*K.pi)) :=
  .shift (h ⟨.zero, .self _⟩)

theorem Sym.tiles {f} (h : S.Sym f) (c : S.Cover b) :
    Tiles b.trueOpt f := by
  intro d hd
  rw [(Ticks.drift_trueOpt hd).eq_slide]
  exact h (c ⟨hd.1,hd.2.1 0⟩)

theorem Beat.tiles {f} (h : S.Beat f) (c : S.Cover b) :
    Tiles b.trueFreq f := by
  rintro ⟨u,v⟩ hd
  rw [show v = 0 from hd.2.eq_zero]
  exact h (c (φ := 0) ⟨hd.1,.zero⟩)

end Ward

namespace Ribbon

variable {P : Pad (TS K)} {S : Ward} {p : ℝ} {f : TS K → K}

theorem lofted (h : Ribbon P S.axes p f) : Lofted P.s f :=
  lofted_iff.mpr fun _ h' => h.law (Ward.Uses.scale h')

theorem slide_eq (h : Ribbon P S.axes p f) (v : S t φ) {z}
    (hx : z ∈ P.s) (hy : z + slide t φ ∈ P.s) :
    f (z + slide t φ) = f z :=
  shift_law.mp (h.law (Ward.Uses.shift v)) hx hy

theorem deck (h : Fringe P p f) (l : Lofted P.s f) (t : TilesOn b.trueOpt P.s f) :
    Ribbon P (Ward.deck b).axes p f := by
  refine ⟨h, ?_⟩
  rintro _ (⟨v⟩|⟨k⟩)
  · exact shift_law.mpr fun _ hx _ => t (Ward.deck_slide v) hx
  exact lofted_iff.mp l k

end Ribbon

section

variable [ArcTheory] [ElemTheory]
variable {A B : Type} [Reps A B] {P : Pad A} {τ ν' w : ℝ}

theorem Light.fold {y} (h : Light P w y) (l : 0 ≤ w) :
    Star P w (fun a => G.fold (y a)) :=
  ⟨⟨lifts_fold.comp h.lift (mapsTo_univ ..),
    fun hg => hol_fold _ (h.arc hg) (fun _ ht => (h.change hg ht).mono l),
    fun hg _ ht => high_fold l (h.change hg ht)⟩, fun _ => price_fold _⟩

theorem Fee.fold {z} (h : Fee P τ ν' w z) (l : 0 ≤ w) :
    Fee P τ ν' w (fun a => foldOpt (z a)) where
  rad := (h.rad.fold l).toLight
  y := (h.y.fold l).toLight
  p := Light.pi fun i => ((h.p.apply i).fold l).toLight
  t := h.t
  lon := h.lon

end

theorem fold_slide (z : TS K) (t φ : K) :
    foldOpt (z + slide t φ) = foldOpt z + slide t φ := by
  have d := slide_drift t φ
  unfold foldOpt
  rw [d.add_p]
  refine Prod.ext rfl (Prod.ext (funext (three rfl ?_ ?_)) (add_zero _).symm)
  · change fold _ = fold _ + 0
    rw [d.add_r, add_zero]
  · change fold _ = fold _ + 0
    rw [d.add_y, add_zero]

def halfway (x y : K) := (x+y)/2

theorem Room.front {x y} (h : Room x y) : Room x (halfway x y) := by
  refine ⟨by unfold halfway; karith [h.lt], ?_⟩
  rw [show halfway x y - x = 0.5*(y-x) by unfold halfway; karith]
  exact ((low_coin (by karith)).mul h.low).mono (zero_add _).le

theorem Room.rear {x y} (h : Room x y) : Room (halfway x y) y := by
  refine ⟨by unfold halfway; karith [h.lt], ?_⟩
  rw [show y - halfway x y = halfway x y - x by unfold halfway; karith]
  exact h.front.low

/-- Work to aperture x to retain through y. -/
structure Reserve (x y : K) : Prop extends Room x y where
  size : |y| ≤ 8

def margin (x y : K) := 0.0001*(halfway x y - x)

namespace Reserve
variable {x y : K} (h : Reserve x y)
include h

theorem le : x ≤ y := h.lt.le

theorem pos : 0 < margin x y :=
  mul_pos (by karith) (sub_pos.mpr h.toRoom.front.lt)

theorem ample : Low 0 (margin x y) :=
  ((low_coin (by karith)).mul h.toRoom.front.low).mono (zero_add _).le

end Reserve

end Tor

theorem Fringe.store {A B R S : Type} [Deck A] [Add A] [Sub A] [Prices A] [Prices B]
    [Arcs A] [Arcs B] [Reps A R] [Reps B S] {f : A → B} {M : Mesh A}
    {p r : ℝ} {b : A} (h : Fringe M.pad p f) (m : M.Cozy) (g : M.s = univ)
    (t : Tiles b f) (l : M.cost ≤ r) : Stored p r b f where
  price _ := h.price (g.ge (mem_univ _))
  hol x :=
    have hx : x ∈ M.s := g.symm ▸ mem_univ _
    (h.hol m hx).mono fun _ hy => m.disc hx ((mem_disc.mp hy).mono l)
  tile := t
  lift := h.lift.mono g.ge

namespace Tor

namespace Desk
open TS

variable (D : Desk)

abbrev total := sweep D.τ D.φ D.w univ

theorem cozy_total : D.total.Cozy :=
  sweep_cozy D.rates fun _ _ _ _ => mem_univ _

/-- Cutoff. -/
def filter (j : Booth.Span) (k : K) :=
  (j.window D.e).tint D.b false (margin D.e k)

/-- Cutoff and wrap. -/
def file (j : Booth.Span) (k : K) (f : TS K → K) (z : TS K) :=
  D.filter j k (foldOpt z) * f (foldOpt z)

variable {D} {m : Bool} {j : Booth.Span} {k : K} {z : TS K}

section
variable (g : Reserve D.e k)
include g

theorem in_filter (h : D.filter j k z ≠ 0) : D.At false j z :=
  Booth.Thick.of_fit (Caliper.tint_support g.pos h)

theorem file_eq (f) (hz : D.b.Thick k false j z) : D.file j k f z = f z := by
  have b := D.box (hz.mono g.le)
  have a := g.toRoom.rear
  rw [file,b.fold,filter, Caliper.tint_one g.pos (j.fitsIn g.toRoom.front.lt.le) b
    (hz.at_fit a.lt a.low), one_mul]

variable [ArcTheory] [ElemTheory]

theorem filter_hem :
    Hem D.total.pad (D.grid false j).s 0 (D.filter j k) :=
  ⟨Caliper.fringe_tint _ Fee.id.toSightline D.rates.nonneg (by simp)
    D.look.val.low (D.look.val.price.mono D.look.nonneg) g.ample D.rates.nonneg
    ((zero_add _).le.trans D.look.le), fun _ hn => not_ne_iff.mp fun h => hn (in_filter g h)⟩

omit g in
theorem still : D.total.pad.Still (D.grid m j).s :=
  (D.cozy_total.sat (fun _ _ hx => D.cozy.sub hx)).still

end

variable {S : Ward} {f : TS K → K} {p : ℝ}
variable (h : Ribbon (D.pool false j) S.axes p f) (g : Reserve D.e k)
include h g

theorem filter_sym : S.Sym (fun z => D.filter j k z * f z) := by
  intro t φ v z
  have d := slide_drift t φ
  have : D.filter j k (z + slide t φ) = D.filter j k z :=
    Caliper.tint_add _ _ _ _ d z
  dsimp only
  rw [this]
  by_cases x : D.filter j k z = 0
  · rw [x,zero_mul,zero_mul]
  have hz := in_filter g x
  rw [h.slide_eq v hz (hz.drift d)]

theorem file_sym : S.Sym (D.file j k f) := by
  intro t φ v z
  rw [file, file, fold_slide]
  exact filter_sym h g v _

theorem file_rehom (hz : D.b.Thick k false j z) :
    G.rehom (D.file j k f) z = f z := by
  change -_ * D.file j k f z.west = _
  have x := hz.west g.size
  have pos := neg_pos.mpr hz.crown.west
  have e : f z.west = _ * _ :=
    h.lofted (hz.mono g.le) (inv_pos.mpr pos) (x.mono g.le)
  rw [file_eq g _ x,e,mul_inv_cancel_left₀ pos.ne']

variable [ArcTheory] [ElemTheory]

theorem file_clean (hz : D.b.Thick k false j z) (nt : NoTilt f z.foot) :
    G.clean (D.file j k f) z = f z - f z.foot := by
  have c : D.b.Look k D.s D.w := { D.look with aperture := g.size }
  simp only [G.clean,file_rehom h g hz,file_rehom h g hz.foot]
  rw [difZ_congr (((c.sweep D.rates).around hz.foot).mono (fun _ hy => file_rehom h g hy)),
    sub_sub, ← TS.jet, nt.jet (h.holAt D.cozy (hz.foot.mono g.le))]

theorem file_fringe : Fringe D.total.pad p (D.file j k f) :=
  (((filter_hem g).mul_cut (h.toFringe.restrict (fun _ h' =>
    ⟨h'.plot, fun _ ht => (h'.maps ht).2⟩)) still).toFringe.mono (zero_add _).ge).comp
    ((Fee.id.fold D.rates.nonneg).map (mapsTo_univ ..))

theorem file_store (c : S.Cover D.b.toTicks) {r} (hr : D.w ≤ r) :
    Stored p r D.b.optPer (D.file j k f) :=
  (file_fringe h g).store D.cozy_total rfl (((filter_sym h g).tiles c).wrap D.b.wrap_opt) hr

end Desk
end Tor

end

/-!
## Globalizing frequency

A homogeneous target with rotationally invariant restriction to
the central cylinder yields a frequency as a function of time
and inclination. We descend smoothly through the center, keeping
width accurately in phase space (including for derivatives in
inclination). We also keep width in inclination away from the
center.
-/

section

variable [Zoom]

namespace Tor
open TS

/-! ### Score: widths after descent, with argument folded -/

def drum (x : K) : K := 1 - (fold x)^2

def score (τ w : ℝ) : Mesh (K × K) where
  s := univ
  hood x := {y | y ∈ (thin τ w univ).hood x ∧
    drum y.2 ∈ (stern w).hood (drum x.2)}
  cost := 2*w
  self _ := ⟨Mesh.self _ _, Mesh.self _ _⟩

variable {τ w p : ℝ}

theorem cozy_thin (h : τ ≤ w) : (thin τ w univ).Cozy where
  sub _ := subset_univ _
  eq _ hy := by
    ext
    change (_ ∈ disc _ _ ∧ _ ∈ disc _ _) ↔ _
    rw [disc_eq hy.1, disc_eq hy.2]
    rfl
  disc _ _ hy := ⟨(mem_disc.mp hy).fst.mono h,(mem_disc.mp hy).snd⟩

theorem score_thin : score τ w ≤ thin τ w univ :=
  ⟨.rfl,fun _ _ _ h => h.1⟩

section
open scoped RealArith
variable [ArcTheory] [ElemTheory]

theorem thin_score (hw : 0 ≤ w) :
    thin τ (2*w) univ ≤ score τ w := by
  have i : w ≤ 2*w := by rarith [hw]
  refine ⟨.rfl,fun x _ y h => ⟨⟨h.1,h.2.mono i⟩,cozy_stern.disc (mem_univ _) ?_⟩⟩
  change High (2*w) (_ - _)
  rw [drum,drum,sub_sub_sub_cancel_left,sq_sub_sq]
  exact (((price_fold _).add (price_fold _)).mul_high
    (high_fold (hw.trans i) h.2.sub_symm)).mono (zero_add _).ge

theorem cozy_score (hw : 0 ≤ w) (l : τ ≤ w) : (score τ w).Cozy where
  sub _ := subset_univ _
  eq _ hy := by
    ext
    change (_ ∈ _ ∧ _ ∈ _) ↔ _
    rw [(cozy_thin l).eq (mem_univ _) hy.1, cozy_stern.eq (mem_univ _) hy.2]
    rfl
  disc hx _ hy := (thin_score hw).2 hx
    ((cozy_thin (show τ ≤ 2*w by rarith [hw,l])).disc hx hy)

end

section
variable {S : Set (K × K)}

theorem time_thin : Light (thin τ w S).pad τ Prod.fst :=
  ⟨LiftsOn.id.fst,fun h => h.plot.1.fst, fun h _ ht => (h.plot.2 ht).1⟩

theorem axis_thin : Light (thin τ w S).pad w Prod.snd :=
  ⟨LiftsOn.id.snd,fun h => h.plot.1.snd, fun h _ ht => (h.plot.2 ht).2⟩

variable [ArcTheory] [ElemTheory]

theorem drum_thin (hw : 0 ≤ w) :
    Star (thin τ w S).pad w (fun x => drum x.2) :=
  Star.one.sub ((axis_thin.fold hw).pow 2)

theorem thin_open (hw : 0 ≤ w) :
    (thin τ w {x | x.2 ∈ Icc 0.069 0.81}).pad ≤ (score τ w).pad := by
  have l (x : K × K) (hx : x.2 ∈ Icc 0.069 0.81) : Low 0 (drum x.2) := by
    rw [drum,fold_small (by rw [abs_le]; constructor <;> karith [hx.1,hx.2])]
    apply low_coin
    have s := sq_le_sq₀ (show 0 ≤ x.2 by karith [hx.1]) (show 0 ≤ 0.81 by karith) |>.mpr hx.2
    karith [s]
  intro g h
  exact ⟨⟨h.plot.1, fun _ ht => ⟨h.plot.2 ht,
    ((drum_thin hw).sqrt hw l).change h ht,
    ((drum_thin hw).neg.sqrt hw (fun x hx => (l x hx).neg)).change h ht⟩⟩,
    mapsTo_univ ..⟩

end

theorem fold_c {z : TS K} (h : z.Crown) : fold z.c = z.c :=
  fold_small (by rw [abs_of_pos h.c_pos]; exact h.c_le.trans (by karith))

theorem drum_c {z : TS K} (h : z.Crown) :
    drum z.c = (KC.mk z.u z.v).normSq := by
  rw [drum, fold_c h, KC.normSq_apply,KC.mk_re, KC.mk_im]
  karith [h.circle]

theorem stern_norm {x y : KC} (h : High w (y-x)) :
    y.normSq ∈ (stern w).hood x.normSq := by
  have t (a b : KC) : a.abs - b.abs ≤ (a-b).abs :=
    sub_le_iff_le_add.mpr (by simpa only [sub_add_cancel] using KC.abs_add_le (a-b) b)
  refine ⟨h.norm.of_abs_le ((abs_sub_le_iff.mpr ⟨t y x, ?_⟩).trans (le_abs_self _)), ?_⟩
  · rw [← KC.abs_neg (y-x), neg_sub]
    exact t x y
  · simp only [K.sqrt_nonpos (neg_nonpos.mpr (KC.normSq_nonneg _))]
    exact mem_disc_self

theorem Desk.to_score [ArcTheory] [ElemTheory] (D : Desk) {m j} :
    (D.pool m j).Map (score D.τ D.w).pad (fun z => (z.1,z.c)) where
  lift := D.fee.t.lift.pair D.c.lift
  path h := by
    refine ⟨⟨(D.fee.t.arc h).pair (D.c.arc h), fun t ht => ⟨⟨D.fee.t.change h ht,
      D.c.change h ht⟩,?_⟩⟩, mapsTo_univ ..⟩
    simp only [drum_c (D.crown h.zero), drum_c (D.crown (h.maps ht))]
    apply stern_norm
    rw [high_kc_iff,KC.sub_re,KC.sub_im,KC.mk_re,KC.mk_re,KC.mk_im,KC.mk_im]
    exact ⟨D.sky.u.change h ht,D.sky.v.change h ht⟩

namespace Desk

/-! ### Sampling the invariant function -/

variable (D : Desk)

def line := 0.0575 + 0.0001*D.e

theorem line_range : D.line ∈ Icc 0.056 1 := by
  obtain ⟨l,h⟩ := abs_le.mp D.look.aperture
  constructor <;> unfold line <;> karith [l,h]

/-- Odd, globally bounded. -/
def reed (u : K) := 0.5 * (fold u - fold (-u))

def gate (k u : K) :=
  guardLow (0.1 * margin D.e k) (D.line^2) (1-u^2)

def bend (k u : K) :=
  reed u * D.gate k (reed u)

def sample (k t u : K) :=
  dial t 0 (D.bend k u) 0 (-1) 3 0

theorem bend_neg (k u) : D.bend k (-u) = -D.bend k u := by
  have : reed (-u) = - reed u := by unfold reed; rw [neg_neg]; ring
  rw [bend,bend,this,gate,neg_sq,neg_mul]
  rfl

variable {D} {k : K} (g : Reserve D.e k)
include g

theorem bend_sq (u : K) :
    D.line^2 ≤ 1-(D.bend k u)^2 := by
  unfold bend
  have n : 0 ≤ D.line := (by karith : (0:K) ≤ 0.056).trans D.line_range.1
  by_cases h : D.gate k (reed u) = 0
  · simpa [h] using pow_le_pow_left₀ n D.line_range.2 2
  rw [mul_pow]
  exact (low_support (mul_pos (by karith) g.pos) h).trans (sub_le_sub_left
    (mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀
      (K.smoothTransition.nonneg _) (K.smoothTransition.le_one _))) _)

theorem bend_exact {z} (hz : D.b.Deep k z) :
    D.bend k (drum z.c).sqrt = (drum z.c).sqrt := by
  have n : 0 ≤ drum z.c := by rw [drum_c hz.crown]; exact KC.normSq_nonneg _
  have l : |(drum z.c).sqrt| ≤ 10000 := by
    rw [abs_of_nonneg (K.sqrt_nonneg _),K.sqrt_le_left (by karith),drum]
    karith [sq_nonneg (fold z.c)]
  have m : D.line + margin D.e k ≤ z.c := by
    have x := hz.c.push g.pos.le g.ample
    unfold line
    unfold margin halfway at *
    karith [x]
  have r : reed (drum z.c).sqrt = (drum z.c).sqrt := by
    rw [reed,fold_small l,fold_small (by rwa [abs_neg])]
    ring
  rw [bend,r,gate,low_one (mul_pos (by karith) g.pos),mul_one]
  rw [K.sq_sqrt n,drum,fold_c hz.crown,sub_sub_cancel]
  refine LE.le.trans ?_ (pow_le_pow_left₀ (by karith [g.pos,D.line_range.1]) m 2)
  karith [D.line_range.1*g.pos, g.pos, sq_nonneg (margin D.e k)]

theorem disk (u) : Disk (D.bend k u) 0 := by
  have s := (pow_le_pow_left₀ (by karith) D.line_range.1 2).trans (bend_sq g u)
  exact ⟨by karith [s],low_coin (by karith [s])⟩

theorem aim (t u) : (D.sample k t u).Aimed 0 (D.bend k u) 0 :=
  (disk g u).dial (by karith) (.neg .one) ..

theorem sample_inside (t u) : D.Deep (D.sample k t u) := by
  have a := aim g t u
  have l : 0 ≤ D.line := (by karith : (0:K) ≤ 0.056).trans D.line_range.1
  have m := (abs_le.mp D.look.aperture).2
  have e : (D.sample k t u).foot = D.sample k t u := rfl
  refine ⟨a.crown, .of_le ?_, .of_le ?_, .of_le ?_, .of_le ?_, .of_le ?_⟩
  · change _ ≤ - -1
    karith [m]
  · change - -1 ≤ _
    karith [m]
  · change D.line ≤ _
    rw [← sq_le_sq₀ l a.crown.c_pos.le, a.c, (disk g u).cap_sq]
    simpa using bend_sq g u
  · rw [← e, Booth.rSlot_foot, abs_zero]
    exact (Booth.Span.bounds _ D.look.aperture).1
  · rw [← e, Booth.pSlot_foot, abs_zero]
    karith [m]

theorem sample_c {z} (hz : D.b.Deep k z) (t) :
    (D.sample k t (drum z.c).sqrt).c = z.c := by
  have n : 0 ≤ drum z.c := by rw [drum_c hz.crown]; exact KC.normSq_nonneg _
  rw [(aim g _ _).c, bend_exact g hz, cap, K.sq_sqrt n, drum, fold_c hz.crown,
    sub_sub_cancel]
  simpa using K.sqrt_sq hz.crown.c_pos.le

variable [ArcTheory] [ElemTheory] {A R : Type} [Reps A R] {P : Pad A} {u t : A → K}

theorem sample_map (ht : Light P D.τ t) (hu : Light P D.w u) :
    P.Map D.deep (fun x => D.sample k (t x) (u x)) := by
  have w := D.rates.nonneg
  have a : Star P D.w (fun x => reed (u x)) :=
    (Star.const (Price.one.of_abs_le (by rw [abs_one,abs_le]; constructor <;> karith))).mul
      ((hu.fold w).sub (hu.neg.fold w))
  have l : Low 0 (0.1 * margin D.e k) :=
    ((low_coin (by karith)).mul g.ample).mono (zero_add _).le
  have b : Beam P D.w (fun x => D.bend k (u x)) (fun _ => 0) :=
    ⟨fun _ => disk g _, w, a.mul (((Star.one.sub (a.pow 2)).toLight.sub
      (.const _)).div_const l (add_zero _).le |>.smoothTransition w), .zero⟩
  have f := (b.dial (.const 0) (.const 0) (.neg .one) (.const 3)
    (.const 0)).fee D.rates
  have m : Fee P D.τ D.φ D.w (fun x => D.sample k (t x) (u x)) :=
    ⟨⟨f.rad,f.y,f.p⟩,ht,f.lon⟩
  exact m.map (fun _ _ => sample_inside g _ _)

end Desk

/-- Frequency data, still on phase space. -/
structure Choir (D : Desk) (S : Ward) (p : ℝ) (h : TS K → K) : Prop
    extends Fringe D.deep p h where
  same {z y} : D.Deep z → D.Deep y → z.1 = y.1 → z.c = y.c → h z = h y
  shift {z} : D.Deep z → ∀ ⦃t φ⦄, S t φ → h (z + slide t φ) = h z

/-- Stored frequency data. -/
structure Song (D : Desk) (S : Ward) (p : ℝ) (f : K × K → K) : Prop
    extends Fringe (score D.τ D.w).pad p f where
  beat : S.Beat f
  tile : Tiles D.b.freqPer f

def Desk.music (D : Desk) (k : K) (h : TS K → K) (x : K × K) :=
  glide (fun u => h (D.sample k x.1 u)) (drum x.2)

variable {D : Desk} {S : Ward} {h : TS K → K} {k : K}

namespace Choir

variable (j : Choir D S p h) (g : Reserve D.e k)
include j g

open Desk

theorem music_eq {z} (hz : D.b.Deep k z) :
    D.music k h (z.1,z.c) = h z :=
  (glide_eq _ (by rw [drum_c hz.crown]; exact KC.normSq_nonneg _)).trans
    (j.same (sample_inside g _ _) (hz.mono g.le) rfl (sample_c g hz _))

theorem even (t u) : h (D.sample k t (-u)) = h (D.sample k t u) :=
  j.same (sample_inside g _ _) (sample_inside g _ _) (Eq.trans (b:=t) rfl rfl) (by
    rw [(aim g _ _).c, (aim g _ _).c, bend_neg, cap, neg_sq]; rfl)

theorem delay {t φ} (v : S t φ) (x) :
    (fun u => h (D.sample k (x+t) u)) = (fun u => h (D.sample k x u)) := by
  funext u
  have d := slide_drift t φ
  rw [← j.shift (sample_inside g x u) v]
  exact j.same (sample_inside g _ _) ((sample_inside g _ _).drift d) rfl (by
    rw [d.c_add,(aim g _ _).c,(aim g _ _).c])

theorem music_beat : S.Beat (D.music k h) := by
  intro t φ v x
  simp only [music, Prod.fst_add, Prod.snd_add, add_zero, j.delay g v]

theorem music_tile (c : S.Cover D.b.toTicks) : Tiles D.b.freqPer (D.music k h) := by
  intro t ht x
  have v := c (φ := 0) ⟨ht.1,.zero⟩
  simp only [music, Prod.fst_add, Prod.snd_add, j.delay g v, drum, tiles_fold ht.2]

variable [ArcTheory] [ElemTheory] [IntegrationTheory] [GenericTheory] [KSeeGeometry] [KSee]

theorem sing (c : S.Cover D.b.toTicks) : Song D S p (D.music k h) := by
  let P : Pad K := (Mesh.disc D.τ univ).pad
  have a := fringe_glide (P := P) (w := D.w) (f := fun t u => h (D.sample k t u))
    (j.toFringe.comp (sample_map g (Light.id.comp (.fst .id)) (Light.id.comp (.snd .id))))
    (fun t _ => j.even g t)
  have l : (score D.τ D.w).pad ≤ (thin D.τ D.w univ).pad := Mesh.pad_mono score_thin
  have d := (drum_thin D.rates.nonneg).toLight.comp (.of_le l)
  exact ⟨a.comp (((time_thin.comp (.of_le l)).map (mapsTo_univ ..)).pair
    ⟨d.lift,fun h => ⟨⟨d.arc h,fun _ ht => (h.plot.2 ht).2⟩,mapsTo_univ ..⟩⟩),
    j.music_beat g,j.music_tile g c⟩

end Choir

/-! ### Quotient of foot data -/

theorem polar {x y r : K} (hr : 0 ≤ r) (e : r^2 = x^2+y^2) :
    ∃ t, r*K.cos t = x ∧ r*K.sin t = y := by
  have go {x y} (e : r^2 = x^2+y^2) (hx : 0 < x) :
      ∃ t, r*K.cos t = x ∧ r*K.sin t = y := by
    have h : K.sqrt (1+(y/x)^2) = r/x := by
      refine K.sqrt_eq (div_nonneg hr hx.le) ?_
      rw [div_pow, e, add_div, div_self (pow_pos hx _).ne', div_pow]
    have n : r ≠ 0 := fun g => by karith [e, sq_pos_of_pos hx, sq_nonneg y,g*r]
    refine ⟨K.arctan (y/x), ?_⟩
    rw [K.sin_arctan', K.cos_arctan,h,one_div,inv_div,mul_left_comm r (y/x),
      mul_div_cancel₀ _ n,div_mul_cancel₀ _ hx.ne']
    exact ⟨rfl,rfl⟩
  rcases lt_trichotomy 0 x with p|p|p
  · exact go e p
  · subst x
    rw [sq (0:K),zero_mul,zero_add,sq_eq_sq_iff_eq_or_eq_neg] at e
    rcases e with e|e
    · exact ⟨K.pi/2,by simp [e]⟩
    · exact ⟨-(K.pi/2),by simp [e]⟩
  · obtain ⟨t,a,b⟩ := go (y := -y) (by simpa only [neg_sq]) (neg_pos.mpr p)
    exact ⟨t+K.pi, by simp [K.sin_add, K.cos_add,a,b]⟩

theorem to_axis {z : TS K} (h : z.Crown) :
    ∃ j k, z.rotor j k =
      dial z.1 0 (drum z.c).sqrt 0 (z.2.2 0) (z.2.1 1) (z.2.2 1) := by
  have e : (drum z.c).sqrt^2 = z.u^2 + z.v^2 := by
    rw [drum_c h, K.sq_sqrt (KC.normSq_nonneg _), KC.normSq_apply,KC.mk_re,KC.mk_im]
  obtain ⟨t,a,b⟩ := polar (K.sqrt_nonneg _) e
  refine ⟨t,-(z.L-t),?_⟩
  rw [rotor,add_neg_cancel,← a,← b]
  congr 1
  · karith [K.sin_sq_add_cos_sq t * (drum z.c).sqrt]
  · ring

def frequency (H : TS K → K) (z : TS K) : K :=
  H z.foot / z.I

structure Anthem (D : Desk) (S : Ward) (p : ℝ) (H : TS K → K) : Prop
    extends Ribbon D.deep S.axes p H where
  flat {z} : D.Deep z → NoTilt H z.foot
  rot {z} : D.Deep z → ∀ j k, H (z.foot.rotor j k) = H z.foot

namespace Anthem

variable {H : TS K → K} (m : Anthem D S p H)
include m

theorem canonical {z} (hz : D.Deep z) :
    frequency H z = z.c * H (dial z.1 0 (drum z.c).sqrt 0 (-1) 3 0) := by
  have w := hz.west D.look.aperture
  have n := neg_pos.mpr hz.crown.west
  have s := inv_pos.mpr n
  obtain ⟨j,k,e⟩ := to_axis w.foot.crown
  rw [show z.west.foot.2.2 0 = -1 from west_eq hz.crown.west.ne,
      show z.west.foot.c = z.c from c_rise z s] at e
  have y : H z.west.foot = (-z.2.2 0)⁻¹ * H z.foot := by
    unfold west at *
    rw [foot_rise]
    exact m.lofted hz.foot s (foot_rise z _ ▸ w.foot)
  change _ = dial z.1 0 _ 0 (-1) 3 0 at e
  rw [← e,m.rot w,y,frequency, div_eq_iff hz.crown.I_pos.ne',
    mul_right_comm z.c,hz.crown.c_mul,mul_inv_cancel_left₀ n.ne']

theorem choir [ArcTheory] [ElemTheory] : Choir D S p (frequency H) where
  toFringe := by
    unfold frequency; simp only [div_eq_mul_inv]
    exact (m.toFringe.comp D.foot).mulK0 D.invI.fringe
  same hx hy e f := by rw [m.canonical hx,m.canonical hy,e,f]
  shift hx t φ v := by
    have d := slide_drift t φ
    rw [frequency,d.I_add,d.foot_add,m.slide_eq v hx.foot (hx.foot.drift d)]
    rfl

end Anthem

namespace Choir

variable {h' : TS K → K}

theorem sub (j : Choir D S p h) (j' : Choir D S p h') :
    Choir D S p (fun z => h z - h' z) where
  toFringe := j.toFringe.sub j'.toFringe
  same x y e f := congrArg₂ _ (j.same x y e f) (j'.same x y e f)
  shift x _ _ v := congrArg₂ _ (j.shift x v) (j'.shift x v)

theorem reprice (j : Choir D S p h) {q} (l : ∀ z, D.Deep z → Price q (h z)) :
    Choir D S q h :=
  { j with toFringe := j.toFringe.reprice l }

end Choir

namespace Song

variable {f f' : K × K → K} (m : Song D S p f)
include m

theorem add (m' : Song D S p f') : Song D S p (f + f') :=
  ⟨m.toFringe.add m'.toFringe,fun _ _ v x => congrArg₂ (· + ·) (m.beat v x) (m'.beat v x),
    fun _ i x => congrArg₂ (· + ·) (m.tile i x) (m'.tile i x)⟩

theorem mono {q} (l : q ≤ p) : Song D S q f :=
  { m with toFringe := m.toFringe.mono l }

variable [ArcTheory] [ElemTheory]

theorem choir : Choir D S p (fun z => f (z.1,z.c)) where
  toFringe := m.toFringe.comp D.to_score
  same _ _ e g := congrArg _ (Prod.ext e g)
  shift {z} _ t φ v := by
    rw [(slide_drift t φ).c_add]
    change f (z.1+t,z.c) = _
    simpa only [Prod.mk_add_mk,add_zero] using m.beat v (z.1,z.c)

end Song

end Tor

end

/-!
## Stowing a normalization

Keep generator and target on a slightly narrower aperture and
extend to global optical fields with dummy periods.
Also, consequences of inversion on the thick domains in the
form needed for assembly.
-/

section

section
variable [Zoom]

def Tor.spur (f : K × K → K) (x) := -difZ f x (0,1)

theorem Tor.spur_add [ArcTheory] {f g} {x} (h : HolAt f x) (k : HolAt g x) :
    spur (f+g) x = spur f x + spur g x := by
  unfold spur
  rw [show f+g = fun y => f y + g y from rfl,h.difZ_add k,neg_add]

theorem Fringe.spur [ArcTheory] {M : Mesh (K × K)} {p f}
    (h : Fringe M.pad p f) (c : M.Cozy) :
    Fringe M.pad (p-M.cost) (Tor.spur f) :=
  (h.diff c (.pair .zero .one)).neg

theorem Tor.grad_congr {f g : TS K → K} {z} (h : f =ᶠ[nhdsZ z] g) :
    gradTS f z = gradTS g z := by simp only [gradTS,difZ_congr h]

theorem TS.of_slide (t φ : K) : TS.of t φ 0 0 0 0 0 = TS.slide t φ :=
  Prod.ext rfl (Prod.ext rfl (funext (TS.three rfl rfl rfl)))

variable {A B : Type} [Deck A] [Add A] [Sub A] [Prices A] [Arcs A] [Reps A B]
variable {f g : A → K} {p q r : ℝ} {b : A}

private theorem storeAdd (h : Stored p r b f) (k : Stored p r b g) :
    Stored p r b (f+g) :=
  ⟨fun x => (h.price x).add (k.price x), fun x => (h.hol x).add (k.hol x),
    fun _ i x => by simp only [Pi.add_apply,h.tile i,k.tile i], h.lift.add k.lift⟩

private theorem storeMono (h : Stored p r b f) (l : q ≤ p) : Stored q r b f :=
  { h with price := fun x => (h.price x).mono l }

end

variable [Request] [Design] [Block]

namespace Tor
open TS

theorem toFace : 2*Aurora.width ≤ faceRate := by unfold faceRate; price []
theorem width_le : Aurora.width ≤ faceRate := by unfold faceRate; price []

variable {b : Booth K} {e : K} {τ p : ℝ}
variable {F L : TS K → K} {f : K × K → K}

/-- Testament made from a triple, everything else as in the launch data. -/
def bundle [Aria] (F L : TS K → K) (f : K × K → K) : Testament K :=
  ⟨{ Aria.booth with freq := f }, F, L⟩

namespace Cargo
variable (h : Cargo τ p b e F L f)
include h

theorem add {F' L' f'} (k : Cargo τ p b e F' L' f') :
    Cargo τ p b e (F+F') (L+L') (f+f') :=
  ⟨storeAdd h.face k.face, storeAdd h.loft k.loft, storeAdd h.freq k.freq,
    h.face_slow.add k.face_slow, h.loft_slow.add k.loft_slow,
    h.freq_slow.add k.freq_slow, h.phase.add k.phase⟩

theorem mono {q} (l : q ≤ p) : Cargo τ q b e F L f :=
  ⟨storeMono h.face l, storeMono h.loft l, storeMono h.freq l,
    h.face_slow.mono l,h.loft_slow.mono l,h.freq_slow.mono l,h.phase.mono l⟩

theorem narrow {k} (hs : 0 < b.scale) (l : e ≤ k) : Cargo τ p b k F L f :=
  { h with phase := h.phase.restrict (Mesh.pad_mono (sweep_mono (Booth.far_mono hs l))) }

theorem refreq (g) : Cargo τ p { b with freq := g } e F L f :=
  ⟨h.face,h.loft,h.freq,h.face_slow,h.loft_slow,h.freq_slow,h.phase⟩

end Cargo

variable [Aria]

theorem SetUp.cargo (h : SetUp b) :
    Cargo τ p b e F L f ↔ Cargo τ p Aria.booth e F L f := by
  rw [show b = _ from h]
  exact ⟨fun i => i.refreq Aria.booth.freq, fun i => i.refreq _⟩

variable [Aurora] [Aurora.Sound] [Aria.Sound] [ArcTheory] [ElemTheory]
variable {a : Note} {k : K} {S : Ward} {A H : TS K → K}

/-- A stowed pair, keeping both fields through k. -/
structure Packed (a : Note) (k : K) (S : Ward) (p : ℝ)
    (A H F L : TS K → K) (f : K × K → K) : Prop where
  cargo : Cargo a.τ p Aria.booth k F L f
  fixed {t φ} : S t φ → Fixed (bundle F L f) t φ
  song : Song a.desk S p f
  face {z} : Aria.booth.Flat k z → rehom F z = A z
  freq {z} : Aria.booth.Deep k z → z.I * f (z.1,z.c) = H z.foot
  loft {z} : Aria.booth.Deep k z → clean L z = H z - H z.foot

omit [ElemTheory] in
theorem Packed.target (h : Packed a k S p A H F L f)
    {z} (hz : Aria.booth.Deep k z) :
    z.I * f (z.1,z.c) + clean L z = H z := by
  rw [h.freq hz,h.loft hz,add_sub_cancel]

omit [ElemTheory] in
theorem Note.far_mono (a : Note) (hk : |k| ≤ 8) (l : a.e ≤ k) :
    (Tor.slow a.τ (Aria.booth.Far k)).pad ≤ a.desk.deep :=
  Mesh.pad_mono (sweep_mono (fun _ hz => (Booth.of_far Aria.scale_pos hk hz).mono l))

theorem pack_song (g : Reserve a.e k) (c : S.Cover Aria.booth.toTicks)
    (x : Ribbon a.desk.flat S.axes p A) (y : Anthem a.desk S p H)
    (m : Song a.desk S p f)
    (i : ∀ z, Aria.booth.Deep k z → f (z.1,z.c) = frequency H z) :
    ∃ F L, Packed a k S p A H F L f := by
  refine ⟨_,_,⟨Desk.file_store x g c width_le,Desk.file_store y.toRibbon g c width_le,
    m.toFringe.store (cozy_score width_pos.le a.desk.rates.t) rfl m.tile toFace,
    Desk.file_fringe x g,Desk.file_fringe y.toRibbon g,
    m.toFringe.restrict (Mesh.pad_mono (thin_score width_pos.le)),
    m.choir.toFringe.restrict (a.far_mono g.size g.le)⟩,?_,m,
    Desk.file_rehom x g,?_,fun hz => Desk.file_clean y.toRibbon g hz (y.flat (hz.mono g.le))⟩
  · intro _ _ v
    exact ⟨fun z => by rw [of_slide]; exact Desk.file_sym x g v z,
      fun z => by rw [of_slide]; exact Desk.file_sym y.toRibbon g v z,m.beat v⟩
  intro z hz
  rw [i z hz,frequency,mul_div_cancel₀ _ hz.crown.I_pos.ne']

theorem pack [IntegrationTheory] [GenericTheory] [KSeeGeometry] [KSee]
    (g : Reserve a.e k) (c : S.Cover Aria.booth.toTicks)
    (x : Ribbon a.desk.flat S.axes p A) (y : Anthem a.desk S p H) :
    ∃ F L f, Packed a k S p A H F L f :=
  let ⟨_,_,h⟩ := pack_song g c x y (y.choir.sing g c) (fun _ => y.choir.music_eq g)
  ⟨_,_,_,h⟩

/-! ### From local solution to form -/

abbrev Note.set (a : Note) (h : |k| ≤ 8) : Note :=
  { a with e := k, aperture := h }

omit [ElemTheory] in
theorem Script.set (j : Script a A) (h : |k| ≤ 8) (l : a.e ≤ k) :
    Script (a.set h) A :=
  ⟨j.fringe.restrict (Mesh.pad_mono (sweep_mono (fun _ hx => Booth.Thick.mono hx l))),
    fun _ hx => j.gradient _ (hx.mono l)⟩

theorem Note.grad {B} (a : Note) (e : ∀ z, a.desk.Flat z → B z = A z)
    {z} (hz : a.desk.Flat z) : gradTS B z = gradTS A z :=
  grad_congr ((a.desk.cozy.around hz).mono (fun _ => e _))

structure Engine (a : Note) (k : K) (A F : TS K → K) : Prop where
  script : Script a A
  face : ∀ z, Aria.booth.Flat k z → rehom F z = A z
  le : a.e ≤ k
  size : |k| ≤ 6

namespace Engine

variable (h : Engine a k A F) {z : TS K}
include h

section
omit [ElemTheory]

theorem k0 : |k| ≤ 8 := h.size.trans (by karith)

theorem k1 : |k+1| ≤ 8 := (abs_add_le ..).trans (by rw [abs_one]; karith [h.size])

theorem k2 : |k+2| ≤ 8 :=
  (abs_add_le ..).trans (by rw [abs_of_pos (by karith : (0:K)<2)]; karith [h.size])

end

theorem gradient (z) (hz : z ∈ Aria.booth.Wide k) :
    Price polish (gradTS (rehom F - Aria.booth.initialA) z) := by
  have w := Booth.of_wide Aria.scale_pos h.k0 hz
  have x := w.mono h.le
  rw [(a.set h.k0).grad (A := A - Aria.booth.initialA)
      (fun _ v => congrArg₂ (· - ·) (h.face _ v) rfl) w,
    gradTS_sub (h.script.hol x) (a.desk.initialA.holAt a.desk.cozy x)]
  exact h.script.gradient _ x

theorem grad_eq (hz : Aria.booth.Hole k z) :
    gradTS (rehom F) z = gradTS A z :=
  (a.set h.k0).grad h.face (hz.flat (a.set h.k0).desk.look)

theorem cast_eq (hz : Aria.booth.Hole k z) :
    z.castTo (rehom F) = z.castTo A := by
  rw [castTo,h.grad_eq hz]
  rfl

theorem proj_reg : Fringe (slow a.τ (Aria.booth.Far (k+1))).pad 0
    (fun z => project A z - z) :=
  (h.script.proj_diff.restrict (a.far_mono h.k1 (by karith [h.le]))).mono spin_cost.le

theorem right (z) (hz : z ∈ Aria.booth.Far (k+1)) :
    project A z ∈ Aria.booth.Shore k ∧ (project A z).castTo (rehom F) = z := by
  have r : Room k (k+1) := room (by karith)
  have s := h.script.set h.k1 (h.le.trans r.lt.le)
  have w := Booth.of_far Aria.scale_pos h.k1 hz
  have m := s.land w
  rw [h.cast_eq (m.mono r.lt.le)]
  exact ⟨m.shore Aria.scale_pos h.k0 r.lt r.low,s.right w⟩

theorem left (z) (hz : z ∈ Aria.booth.Shore (k+2)) :
    z.castTo (rehom F) ∈ Aria.booth.Far (k+1) ∧ project A (z.castTo (rehom F)) = z := by
  have r : Room (k+1) (k+2) := room (by karith)
  have l : k ≤ k+2 := by karith
  have s := h.script.set h.k2 (h.le.trans l)
  have w := Booth.of_shore Aria.scale_pos h.k2 hz
  rw [h.cast_eq (w.mono l)]
  have y : Aria.booth.Deep (k+2) (z.castTo A) := s.cast.maps w
  exact ⟨y.far Aria.scale_pos h.k1 r.lt r.low, s.left w⟩

theorem equation {sky : KV 4 → KMat 4 4}
    (r : ∀ z, a.desk.Hole z →
      OpticK.root (sky z.loc) (z.2.2 + (gradTS A z).2.1) + (gradTS A z).1 - H (z.castTo A) = 0)
    (t : ∀ z, Aria.booth.Deep k z → z.I * f (z.1,z.c) + clean L z = H z) (z)
    (hz : z ∈ Aria.booth.Shore k) :
    (bundle F L f).pkl sky (rehom F) (clean L) z = 0 := by
  have w := Booth.of_shore Aria.scale_pos h.k0 hz
  rw [Booth.pkl,h.grad_eq w]
  have e := r z (w.mono h.le)
  rw [← t _ ((h.script.set h.k0 h.le).cast.maps w)] at e
  exact e

end Engine

/-! ### Frequency regularity -/

namespace Note

abbrev musicPad (a : Note) := (score a.τ Aurora.width).pad

theorem phase {k} (hk : |k| ≤ 8) (l : a.e ≤ k)
    (h : Fringe a.musicPad p f) :
    Fringe (Tor.slow a.τ (Aria.booth.Far k)).pad p (fun z => f (z.1,z.c)) :=
  (h.comp a.desk.to_score).restrict (a.far_mono hk l)

end Note

end Tor

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G
