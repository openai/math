module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Entropy.Features
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Model
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum.ShapeOutput.Packets
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Split
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The spectral realization

Box realizations indexed by radial spans, on an ambient with global
radial cutoffs determined by the boxes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Subobject
open scoped ENNReal

namespace BSD.P2.Spectrum.Output
open Grid Entropy Ops Probe RAb SharedCat

variable {d : Type} [Fintype d] {Q : Probe.{0}} {P : Presentation d}
  (s : Output P Q) {U : Q.C}

variable {I J L : Span} {A B : Box d}

def rad (I : Span) : NonemptyInterval ℝ :=
  ⟨(I.lo,I.hi),I.valid⟩

def density (n : ℕ) (I : Span) : ℝ :=
  ((I.lo ^ n)⁻¹ - (I.hi ^ n)⁻¹) / n

lemma density_nonneg (n I) : 0 ≤ density n I :=
  div_nonneg (sub_nonneg.mpr (inv_anti₀ (pow_pos I.pos n)
    (pow_le_pow_left₀ I.pos.le I.valid n))) (by positivity)

lemma density_pos {n : ℕ} (hn : 0 < n) (h : I.lo < I.hi) : 0 < density n I :=
  div_pos (sub_pos.mpr ((inv_lt_inv₀ (pow_pos I.hip n) (pow_pos I.pos n)).mpr
    (pow_lt_pow_left₀ h I.pos.le hn.ne'))) (by positivity)

lemma density_resize (n : ℕ) {x : ℝ} (hx : 0 < x) (I : Span) :
    density n (I.resize hx) * x ^ n = density n I := by
  simp only [density, Span.resize, mul_pow, mul_inv_rev]
  rw [← sub_mul, div_mul_eq_mul_div, mul_assoc, inv_mul_cancel₀ (pow_pos hx n).ne',mul_one]

lemma density_scale (n : ℕ) (q : Rate) (I) :
    density n (q • I) * q.r ^ n = density n I := density_resize _ q.pos _

lemma has_density (n : ℕ) (hn : 0 < n) : ∃ I, density n I = 1 := by
  have h : 0 < density n octave := density_pos hn (by norm_num)
  let x := density n octave ^ (n : ℝ)⁻¹
  have xp : 0 < x := Real.rpow_pos_of_pos h _
  refine ⟨octave.resize xp, mul_right_cancel₀ (pow_pos xp n).ne' ?_⟩
  rw [density_resize,one_mul]
  exact (Real.rpow_inv_natCast_pow h.le hn.ne').symm

def plate (I : Span) (A : Box d) := s.region (.make (rad I) I.pos A)

lemma part_plate (I A) : (s.plate I A).part = s.packet (.make (rad I) I.pos A) :=
  s.part_region _

lemma fin_plate (I A) : esize (s.plate I A) ≠ ∞ := s.fin_region _

lemma size_plate (I A) :
    rsize (s.plate I A) = density (Fintype.card d) I * A.vol := by
  have := s.nonempty
  rw [plate,s.size_region]
  exact Band.mass_make ..

lemma plate_mono (ij : I ≤ J) (ab : A ≤ B) : s.plate I A ≤ s.plate J B := by
  exact s.region_mono (Band.make_mono ⟨ij.1,ij.2⟩ ab)

lemma plate_mul {x y : s.X U} (hx : (s.plate I A).part x) (hy : (s.plate J B).part y) :
    (s.plate (I+J) (A+B)).part (x*y) := by
  rw [part_plate] at hx hy ⊢
  refine s.mono ?_ (s.packet_mul hx hy)
  exact Band.make_add

lemma plate_shift (l I A) :
    push (s.op (MvPolynomial.X l)) (s.plate I A) ≤ s.plate I (A + P.shift l) := by
  rw [push_mem_iff,part_plate,part_plate]
  exact fun _ _ h ↦ s.mono Band.make_shift (s.packet_shift l h)

lemma separate (h : I.hi ≤ J.lo) : s.plate I A ⊓ s.plate J B = ⊥ := by
  exact s.region_separate_rad (fun _ hx ↦ hx.1.2) (fun _ hx ↦ h.trans hx.1.1)

lemma split (h : I.Split J L) (A) :
    s.plate I A = s.plate J A ⊔ s.plate L A := by
  apply s.region_union
  simp only [Band.pts_make,rad]
  rw [← Set.union_prod,← h.left,← h.right,h.mid,
    Set.Icc_union_Icc_eq_Icc (h.mid ▸ J.valid) L.valid]

lemma cover_plate (x : s.X U) :
    Loc (fun f ↦ ∃ I A, (s.plate I A).part (s.X.res f x)) := by
  apply (s.cover x).mono
  rintro V f ⟨b,h⟩
  obtain ⟨I,hI,A,i⟩ := b.exists_le_make
  refine ⟨⟨_,_,hI,I.fst_le_snd⟩,A,?_⟩
  rw [part_plate]
  exact s.mono i h

def hull (I J : Span) : Span :=
  ⟨min I.lo J.lo,max I.hi J.hi,lt_min I.pos J.pos,
    (min_le_left ..).trans (I.valid.trans (le_max_left ..))⟩

lemma hull_left : I ≤ hull I J := ⟨min_le_left ..,le_max_left ..⟩
lemma hull_right : J ≤ hull I J := ⟨min_le_right ..,le_max_right ..⟩

structure Zone where
  has : Span → Prop
  closed {I J : Span} : has I → has J → has (hull I J)

def below (a : ℝ) : Zone :=
  ⟨fun I ↦ I.hi ≤ a, fun h g ↦ sup_le h g⟩

def above (a : ℝ) : Zone :=
  ⟨fun I ↦ a ≤ I.lo, fun h g ↦ le_inf h g⟩

def allZone : Zone :=
  ⟨fun _ ↦ True, fun _ _ ↦ trivial⟩

def wave (Z : Zone) :=
  ⨆ i : {I // Z.has I} × Box d, s.plate i.1.val i.2

variable {Z Z' Z'' : Zone}

lemma wave_le {C} (h : ∀ I, Z.has I → ∀ A, s.plate I A ≤ C) : s.wave Z ≤ C :=
  iSup_le fun i ↦ h _ i.1.2 _

lemma le_wave (hi : Z.has I) : s.plate I A ≤ s.wave Z :=
  le_iSup (fun i : {I // Z.has I} × Box d ↦ s.plate i.1.val i.2) (⟨I,hi⟩,A)

lemma wave_mono (h : ∀ i, Z.has i → Z'.has i) : s.wave Z ≤ s.wave Z' :=
  s.wave_le fun _ hi _ ↦ s.le_wave (h _ hi)

lemma wave_all : s.wave allZone = ⊤ := by
  apply top_unique
  rw [← part_le_iff]
  intro U x _
  refine (s.wave _).part.of_loc ((s.cover_plate x).mono ?_)
  rintro V f ⟨I,A,h⟩
  exact part_mono (s.le_wave trivial) h

lemma wave_shift (l Z) : push (s.op (MvPolynomial.X l)) (s.wave Z) ≤ s.wave Z := by
  rw [push_le_iff_le_pull]
  exact s.wave_le fun _ hi _ ↦ push_le_iff_le_pull.mp ((s.plate_shift ..).trans (s.le_wave hi))

lemma wave_loc {x : s.X U} (hx : (s.wave Z).part x) :
    x = 0 ∨ Loc (fun f ↦ ∃ I A, Z.has I ∧ (s.plate I A).part (s.X.res f x)) := by
  have hd : Directed (· ≤ ·) (fun i : {I // Z.has I} × Box d ↦ s.plate i.1.val i.2) := by
    intro i j
    exact ⟨⟨⟨_,Z.closed i.1.prop j.1.prop⟩,i.2 ⊔ j.2⟩,
      s.plate_mono hull_left le_sup_left, s.plate_mono hull_right le_sup_right⟩
  cases isEmpty_or_nonempty ({I // Z.has I} × Box d) with
  | inl e =>
    left
    rw [wave,iSup_of_empty,part_bot] at hx
    exact hx
  | inr e =>
    right
    rw [wave,part_iSup _ hd,Part.iSup_apply] at hx
    exact hx.mono fun _ ⟨j,h⟩ ↦ ⟨_,_,j.1.prop,h⟩

lemma wave_mul (h : ∀ I J, Z.has I → Z'.has J → Z''.has (I+J))
    {x y : s.X U} (hx : (s.wave Z).part x) (hy : (s.wave Z').part y) :
    (s.wave Z'').part (x*y) := by
  rcases s.wave_loc hx with rfl|locx
  · simp
  rcases s.wave_loc hy with rfl|locy
  · simp
  refine (s.wave _).part.of_loc ((locx.and locy).mono ?_)
  rintro V f ⟨⟨I,A,hi,hx⟩,⟨J,B,hj,hy⟩⟩
  rw [s.res_mul]
  exact part_mono (s.le_wave (h _ _ hi hj)) (s.plate_mul hx hy)

lemma isCompl (a) : IsCompl (s.wave (below a)) (s.wave (above a)) := by
  constructor
  · rw [disjoint_iff_inf_le,← part_le_iff,part_inf]
    rintro U x ⟨h,g⟩
    rcases s.wave_loc h with rfl|loc
    · simp
    rcases s.wave_loc g with rfl|loc'
    · simp
    refine (part _).of_loc ((loc.and loc').mono ?_)
    rintro V f ⟨⟨I,A,hi,h⟩,⟨J,B,hj,g⟩⟩
    rw [← s.separate (A := A) (B := B) (le_trans hi hj),part_inf]
    exact ⟨h,g⟩
  · rw [codisjoint_iff_le_sup,← s.wave_all]
    refine s.wave_le (fun I _ A ↦ ?_)
    rcases le_total I.hi a with h|h
    · exact le_sup_of_le_left (s.le_wave h)
    rcases le_total a I.lo with k|k
    · exact le_sup_of_le_right (s.le_wave k)
    have e : I.Split ⟨_,_,I.pos,k⟩ ⟨_,_,I.pos.trans_le k,h⟩ := ⟨rfl,rfl,rfl⟩
    rw [s.split e]
    exact sup_le_sup (s.le_wave le_rfl) (s.le_wave le_rfl)

def low (a : ℝ) : s.X ⟶ s.X := splitProj (s.isCompl a)

lemma low_shift (a l) :
    s.op (MvPolynomial.X l) ≫ s.low a = s.low a ≫ s.op (MvPolynomial.X l) :=
  ((comm_splitProj_iff ..).mpr ⟨s.wave_shift ..,s.wave_shift ..⟩).symm

variable {a b : ℝ} {x : s.X U}

lemma mem_above : (s.wave (above a)).part x ↔ s.low a x = 0 := by
  rw [← kernel_splitProj (s.isCompl a),part_kernel]
  rfl

lemma mem_below : (s.wave (below a)).part x ↔ s.low a x = x := by
  rw [← kernel_splitProj (s.isCompl a).symm,part_kernel,splitProj_symm (s.isCompl a)]
  rw [eq_comm]; simp [low,sub_eq_zero]

lemma low_low (a) (x : s.X U) : s.low a (s.low a x) = s.low a x := by
  change (s.low a ≫ s.low a) x = _
  rw [low,splitProj_idem]

lemma tandem (a b) (x : s.X U) : s.low a (s.low b x) = s.low (min a b) x := by
  rcases le_total a b with h|h
  · have e : s.wave (above b) ≤ s.wave (above a) := s.wave_mono fun _ ↦ h.trans
    have m := s.mem_above.mp (part_mono e
      (s.mem_above.mpr (show s.low b (s.low b x - x) = 0 by simp [s.low_low])))
    simpa [h,sub_eq_zero] using m
  · have e : s.wave (below b) ≤ s.wave (below a) := s.wave_mono fun _ g ↦ le_trans g h
    rw [min_eq_right h]
    exact s.mem_below.mp (part_mono e (s.mem_below.mpr (s.low_low ..)))

abbrev ray : Radiant Q where
  X := s.X
  comm := s.comm
  assoc := s.assoc
  distrib := s.distrib
  square := s.square
  res_mul := s.res_mul
  low := s.low
  tandem := s.tandem
  below_mul := by
    simp only [← s.mem_below]
    exact fun hx hy ↦ s.wave_mul (fun _ _ h g ↦ add_le_add h g) hx hy
  above_mul := by
    simp only [← s.mem_above]
    exact fun hx hy ↦ s.wave_mul (fun _ _ h g ↦ add_le_add h g) hx hy
  ideal := by
    intro U a x hx y
    rw [← s.mem_above] at hx ⊢
    refine s.wave_mul (Z' := allZone) (fun I J h _ ↦ le_trans h ?_) hx (by simp [s.wave_all,part_top])
    simpa using J.pos.le

lemma support (I A) : s.plate I A ≤ s.ray.region I := by
  rw [← part_le_iff]
  intro U x hx
  exact Radiant.region_mem.mpr
    ⟨s.mem_above.mp (part_mono (s.le_wave le_rfl) hx),
      s.mem_below.mp (part_mono (s.le_wave le_rfl) hx)⟩

lemma flows (A) : s.ray.Flows (fun I ↦ s.plate I A) :=
  .of_split (fun _ ↦ s.fin_plate _ _) (fun _ ↦ s.support _ _)
    (fun _ _ h ↦ s.plate_mono h le_rfl) (fun _ _ _ h ↦ s.split h A)

lemma radial_plate (I A) : s.ray.Radial (s.plate I A) := (s.flows A).radial _

def realization (I : Span) : Realization P Finset.univ s.X where
  density := density (Fintype.card d) I
  W := s.plate I
  eval := s.op
  density_nonneg := density_nonneg ..
  W_compare h := s.plate_mono le_rfl (fun i ↦ h i (Finset.mem_univ _))
  fin_W := s.fin_plate I
  size_W := s.size_plate I
  W_separate {_ _ i} _ h :=
    s.region_separate_space i (fun _ hx ↦ hx.2.2 i) (fun _ hx ↦ h.trans (hx.2.1 i))
  eval_rel _ := s.rel _
  bounds_X _ := s.plate_shift _ _

lemma intertwines_low (I a) :
    Intertwines (s.realization I) (s.realization I) (s.ray.low a) where
  push_W _ := s.radial_plate ..
  comm_X _ := s.low_shift ..

lemma intertwines_cut (I J) :
    Intertwines (s.realization J) (s.realization I) (s.ray.cut I) where
  push_W A := (s.flows A).play I J
  comm_X _ := by
    rw [Radiant.cut,Preadditive.comp_sub,Preadditive.sub_comp]
    exact congrArg₂ (· - ·) (s.low_shift ..) (s.low_shift ..)

lemma intertwines_id (ij : I ≤ J) :
    Intertwines (s.realization I) (s.realization J) (𝟙 s.X) where
  push_W _ := (push_id _).trans_le (s.plate_mono ij le_rfl)
  comm_X _ := by rw [Category.comp_id,Category.id_comp]; rfl

end BSD.P2.Spectrum.Output

namespace BSD.P2.Spectrum.Output

/-!
# Boxes and truncated cones of the spectral realization
-/

open Grid Entropy Ops SharedCat Probe RAb

structure SectionBox (d : Type) where
  x : d → ℝ
  pos : ∀ i, 0 < x i
  box : Rate → Box d
  eq : ∀ a i, box a i = seg 0 (a.r * x i)

variable {d : Type}

namespace SectionBox

variable (b : SectionBox d) {I J : Span}

def vector (t : ℝ) : d → ℝ := fun i ↦ t * b.x i

lemma monotone : Monotone b.vector := fun _ _ h i ↦ mul_le_mul_of_nonneg_right h (b.pos i).le

lemma vector_nn {t} (h : 0 ≤ t) : 0 ≤ b.vector t := fun i => mul_nonneg h (b.pos i).le

lemma lo (a) : (b.box a).lo = 0 := by ext i; rw [Box.lo,b.eq]; rfl

lemma hi (a) : (b.box a).hi = b.vector a.r := by
  ext i; rw [Box.hi,b.eq]; exact seg_snd (b.vector_nn a.pos.le i)

lemma mono : Monotone b.box := by
  intro a r h
  rw [Box.le_iff,b.lo,b.lo,b.hi,b.hi]
  exact ⟨le_rfl,b.monotone (Rate.le.mpr h)⟩

lemma add (a r) : b.box a + b.box r = b.box (a+r) := by
  funext i
  rw [Pi.add_apply,b.eq,b.eq,b.eq,
    seg_add_seg (mul_nonneg a.pos.le (b.pos i).le) (mul_nonneg r.pos.le (b.pos i).le),
    add_zero,Rate.add,add_mul]

def cone (g : Slope) (I : Span) : Band d where
  pts := {p | p.1 ∈ Set.Icc I.lo I.hi ∧ p.2 ∈ Set.Icc 0 (b.vector (g.val * p.1))}
  pos := fun _ h ↦ I.pos.trans_le h.1.1
  compact := by
    refine (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset ?_
      (fun _ h ↦ ⟨h.1,h.2.1,h.2.2.trans (b.monotone
        (mul_le_mul_of_nonneg_left h.1.2 g.prop.le))⟩)
    exact (isClosed_Icc.preimage continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le continuous_snd (by unfold vector; fun_prop)))
  convex := by
    rintro ⟨r,x⟩ ⟨hr,lx,hx⟩ ⟨t,y⟩ ⟨ht,ly,hy⟩ c d hc hd cd
    refine ⟨convex_Icc I.lo I.hi hr ht hc hd cd, add_nonneg (smul_nonneg hc lx) (smul_nonneg hd ly), ?_⟩
    intro i
    change c * x i + d * y i ≤ g.val * (c*r+d*t) * _
    exact (add_le_add (mul_le_mul_of_nonneg_left (hx i) hc)
      (mul_le_mul_of_nonneg_left (hy i) hd)).trans (by dsimp [vector]; exact le_of_eq (by ring))

lemma cone_mono (g) : Monotone (b.cone g) :=
  fun _ _ h _ hx ↦ ⟨⟨h.1.trans hx.1.1,hx.1.2.trans h.2⟩,hx.2⟩

lemma cone_add (g I J) : b.cone g I + b.cone g J ≤ b.cone g (I+J) := by
  rintro _ ⟨⟨r,x⟩,⟨hr,lx,hx⟩,⟨t,y⟩,⟨ht,ly,hy⟩,rfl⟩
  refine ⟨⟨add_le_add hr.1 ht.1,add_le_add hr.2 ht.2⟩, add_nonneg lx ly,(add_le_add hx hy).trans ?_⟩
  intro i; dsimp [vector]; exact le_of_eq (by ring)

lemma cone_inner {g : Slope} {a : Rate} (h : a.r ≤ g.val * I.lo) :
    Band.make (rad I) I.pos (b.box a) ≤ b.cone g I := by
  rintro p ⟨hr,lx,hx⟩
  rw [b.lo] at lx; rw [b.hi] at hx
  exact ⟨hr,lx,hx.trans (b.monotone (h.trans (mul_le_mul_of_nonneg_left hr.1 g.prop.le)))⟩

lemma cone_outer {g : Slope} {a : Rate} (h : g.val * I.hi ≤ a.r) :
    b.cone g I ≤ Band.make (rad I) I.pos (b.box a) := by
  rintro p ⟨hr,lx,hx⟩
  rw [Band.pts_make,b.lo,b.hi]
  exact ⟨hr,lx,hx.trans (b.monotone ((mul_le_mul_of_nonneg_left hr.2 g.prop.le).trans h))⟩

lemma cone_split (g) {K} (h : I.Split J K) :
    (b.cone g I).pts = (b.cone g J).pts ∪ (b.cone g K).pts := by
  ext p
  rw [Set.mem_union]
  simp only [cone, _root_.Set.mem_ofPred]
  rw [← or_and_right,← Set.mem_union]
  rw [← h.left,← h.right,h.mid,Set.Icc_union_Icc_eq_Icc (h.mid ▸ J.valid) K.valid]

variable [Fintype d]

/-- The transverse volume at radial frequency r for slope 1. -/
def area (r : ℝ) := r ^ Fintype.card d * ∏ i, b.x i

lemma area_eq (r) : b.area r = ∏ i, b.vector r i := by
  simp [area,vector,Finset.prod_mul_distrib]

lemma area_mul (r t) : b.area (r*t) = t ^ Fintype.card d * b.area r := by
  rw [area,area,mul_pow]; ring

lemma vol (a) : (b.box a).vol = b.area a.r := by
  rw [b.area_eq]
  refine Finset.prod_congr rfl (fun i _ ↦ ?_)
  rw [b.eq,seg_length,sub_zero]
  exact max_eq_left (b.vector_nn a.pos.le i)

open MeasureTheory

lemma slice (g : Slope) (I : Span) (r : ℝ) :
    (∫ y, (b.cone g I).pts.indicator Band.weight (r,y)) =
      (Set.Icc I.lo I.hi).indicator (fun t => b.area g.val * t⁻¹) r := by
  by_cases h : r ∈ Set.Icc I.lo I.hi
  · have hr := I.pos.trans_le h.1
    let n := Fintype.card d
    let A := Set.Icc 0 (b.vector (g.val * r))
    have e : (fun y => (b.cone g I).pts.indicator Band.weight (r,y)) =
        A.indicator (fun _ => r ^ (-((n:ℤ)+1))) := by
      funext y
      by_cases hy : y ∈ A
      · rw [Set.indicator_of_mem (show (r,y) ∈ (b.cone g I).pts from ⟨h,hy⟩),Set.indicator_of_mem hy]
        rfl
      · rw [Set.indicator_of_notMem hy,Set.indicator_of_notMem (fun h => hy h.2)]
    rw [e, integral_indicator measurableSet_Icc, setIntegral_const,smul_eq_mul,
      Set.indicator_of_mem h, measureReal_def,Real.volume_Icc_pi_toReal
        (b.vector_nn (mul_nonneg g.prop.le hr.le))]
    simp only [Pi.zero_apply,sub_zero]
    rw [← b.area_eq,b.area_mul,zpow_neg,
      show (n : ℤ)+1 = Int.ofNat (n+1) by rfl, Int.ofNat_eq_natCast, zpow_natCast,pow_succ]
    change r ^ n * b.area g.val * (r ^ n * r)⁻¹ = _
    field_simp
  · have hh (y) : (r,y) ∉ (b.cone g I).pts := fun h' => h h'.1
    simp [hh,h]

lemma mass (g : Slope) (I : Span) :
    (b.cone g I).mass = b.area g.val * Real.log (I.hi/I.lo) := by
  have ig := (integrable_indicator_iff (b.cone g I).meas).mpr (b.cone g I).integ
  rw [Measure.volume_eq_prod] at ig
  rw [Band.mass, ← integral_indicator (b.cone g I).meas,Measure.volume_eq_prod,
    integral_prod _ ig]
  simp_rw [b.slice]
  rw [integral_indicator measurableSet_Icc,integral_const_mul,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le I.valid, integral_inv]
  rw [Set.uIcc_of_le I.valid]
  exact fun h => I.pos.not_ge h.1

variable {Q : Probe.{0}} {P : Presentation d} (s : Output P Q)

def trays : Trays s.ray where
  roof a I := (s.realization I).roof (b.box a)
  flows _ := s.flows _
  nest h _ := s.plate_mono le_rfl (b.mono h)
  product a r I J := by
    rw [← b.add]
    exact fun _ _ _ => s.plate_mul
  scale q a I := by
    change rsize (s.plate _ _) = rsize (s.plate _ _)
    rw [s.size_plate,s.size_plate,b.vol,b.vol,Rate.mul,mul_comm q.r,b.area_mul,
      ← mul_assoc,density_scale]
  cone g I := s.region (b.cone g I)
  cone_flows g := by
    refine .of_split (fun _ => s.fin_region _) ?_
      (s.region_mono.comp (b.cone_mono g)) (fun _ _ _ h => s.region_union (b.cone_split g h))
    intro I
    obtain ⟨r,h⟩ := exists_rat_gt (g.val * I.hi)
    let a : Rate := ⟨r,Rat.cast_pos.mp ((mul_pos g.prop I.hip).trans h)⟩
    exact le_trans (s.region_mono (b.cone_outer (a := a) h.le)) (s.support I (b.box a))
  cone_product g I J := by
    intro U x y hx hy
    rw [s.part_region] at hx hy ⊢
    exact s.mono (b.cone_add ..) (s.packet_mul hx hy)
  cone_inner h := s.region_mono (b.cone_inner h)
  cone_outer h := s.region_mono (b.cone_outer h)
  cone_volume := ⟨b.area, by unfold area; fun_prop, fun _ _ =>
    (s.size_region _).trans (b.mass ..)⟩

end SectionBox

/-- Boxes across all bands and transverse dilations, together with their cones. -/
def trays [Fintype d] {Q : Probe.{0}} {P : Presentation d}
    (s : Output P Q) (box : Rate → Box d) (x : d → ℝ) (pos : ∀ i, 0 < x i)
    (eq : ∀ a i, box a i = seg 0 (a.r * x i)) :
    Trays s.ray :=
  SectionBox.trays ⟨x,pos,box,eq⟩ s

end BSD.P2.Spectrum.Output

end OAI.NumberTheory.BirchSwinnertonDyer
