module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Raw.FilterMap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Sync.Ash.Product
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Raw.UL
import OAI.NumberTheory.BirchSwinnertonDyer.Cross

/-!
# Ultramixtures and shades

The sample metric construction is first mixed (here); the synchronized
cone will live in the ray boundary of that geometry.

We use finite quadrature already at the sites via a secondary ultrafilter.
Thus at each index we only ever deal with actual finite products.
This also makes it easy to consider all the *shaded* geometries given by
reweighting by uniformly bounded densities. In particular testing volumes
in these shades lets us detect non-centering, since the cross-term factors
at each site. This is the role of `Strong` in the abstract matching lemma.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Sync

open _root_.Filter Filter Topology CategoryTheory MonoidalCategory CAT H2

variable {R : Rig} {A B C : R}

/-- Indexing and sample geometry for mixtures. -/
structure Bowl (R : Rig) where
  I : Type
  Ω : Type
  u : Ultrafilter I
  X : I → Ω → Raw R
  [geo (i w) : (X i w).Geo]
  [factor (i w) : (X i w).Factor]

namespace Bowl

attribute [instance] geo factor

variable (D : Bowl R)

abbrev Ink := D.I → Ash D.Ω

abbrev Choir (A : R) := ∀ i w, (D.X i w).pt A

variable (m : D.Ink)

def mixSpace : Raw R := Raw.ul D.u fun i => (m i).product (D.X i)

instance : (D.mixSpace m).Geo := inferInstanceAs (Raw.ul _ _).Geo

theorem obeys {L : Law} (h : ∀ i w, (D.X i w).Obeys L) :
    (D.mixSpace m).Obeys L :=
  Raw.obeys_ul (.of_forall fun i => (m i).product_obeys (h i))

def blend (x : D.Choir A) : (D.mixSpace m).pt A :=
  Raw.mkUL D.u _ fun i => (m i).pile _ (x i)

variable {D m}

/-- A well-defined blend. -/
def Sung (a : (D.mixSpace m).pt A) (x : D.Choir A) : Prop :=
  Raw.Seat a fun i => (m i).pile _ (x i)

variable {a a' : (D.mixSpace m).pt A} {b : (D.mixSpace m).pt B}
  {x x' : D.Choir A} {y : D.Choir B}

theorem sung_zero : Sung (0 : (D.mixSpace m).pt A) (fun _ _ => 0) := Raw.seat_zero

theorem exists_sung (a : (D.mixSpace m).pt A) : ∃ x, Sung a x := by
  choose x hx using fun i => (m i).pile_surj (Raw.row a i)
  exact ⟨x, (Raw.seat a).congr (.of_forall fun i => (hx i).symm)⟩

def voices (a : (D.mixSpace m).pt A) := (exists_sung a).choose

theorem sung (a : (D.mixSpace m).pt A) : Sung a (voices a) := (exists_sung a).choose_spec

theorem sung_of_bound {c : ℝ}
    (h : ∀ᶠ i in (D.u : Filter D.I), m i (fun w => dist 0 (x i w) ^ 2) ≤ c) :
    Sung (D.blend m x) x := by
  refine Raw.seat_mk ⟨√c,h.mono fun i hi => ?_⟩
  rw [dist_comm]
  exact Real.le_sqrt_of_sq_le
    (((m i).pile_dist (fun _ => 0) (x i)).trans_le hi)

namespace Sung
variable (h : Sung a x)
include h

theorem seat : Raw.Seat a fun i => (m i).pile _ (x i) := h

theorem blend_eq : D.blend m x = a := h.seat.mk_eq

theorem unique (k : Sung a' x) : a = a' := h.seat.unique k

theorem congr (e : ∀ᶠ i in (D.u : Filter D.I), ∀ w ∈ (m i).support, x i w = x' i w) : Sung a x' :=
  h.seat.congr (e.mono fun _ g => Ash.Bin.ext fun w => g _ w.2)

theorem eq_of_ae (k : Sung a' x')
    (e : ∀ᶠ i in (D.u : Filter D.I), ∀ w ∈ (m i).support, x i w = x' i w) : a = a' :=
  (h.congr e).unique k

theorem le (k : Sung a' x')
    (e : ∀ᶠ i in (D.u : Filter D.I), ∀ w ∈ (m i).support, x i w ≤ x' i w) : a ≤ a' :=
  h.seat.le k.seat (e.mono fun _ g w => g _ w.2)

theorem dist_lim (k : Sung a' x') :
    Tendsto (fun i => m i (fun w => dist (x i w) (x' i w) ^ 2)) D.u
      (𝓝 (dist a a' ^ 2)) :=
  ((h.seat.dist_lim k.seat).pow 2).congr' (.of_forall fun _ => Ash.pile_dist ..)

theorem vol_lim :
    Tendsto (fun i => m i (fun w => vol (x i w))) D.u (𝓝 (vol a)) :=
  h.seat.vol_lim.congr' (.of_forall fun _ => Ash.pile_vol ..)

theorem cross_lim (k : Sung b y) :
    Tendsto (fun i => m i (fun w => vol (x i w) * vol (y i w))) D.u (𝓝 (cross 0 a 0 b)) := by
  refine (sung_zero.seat.cross_lim h.seat sung_zero.seat k.seat).congr' ?_
  filter_upwards with i
  simp only [Ash.pile_cross, Raw.Factor.eq, vol_zero, sub_zero]

theorem act (e : A ≅ B) : Sung (e ◃ a) (fun i w => e ◃ x i w) := h.seat.act e

theorem ten (k : Sung b y) : Sung (a ⊗ₛ b) (fun i w => x i w ⊗ₛ y i w) := by
  have g := h.seat.ten k.seat
  exact g

theorem blk (k : Sung b y) (s : SumFrame A B C) :
    Sung s⟬a,b⟭ (fun i w => s⟬x i w,y i w⟭) := h.seat.blk k.seat s

theorem sup (k : Sung a' x') : Sung (a ⊔ a') (fun i w => x i w ⊔ x' i w) := by
  have g := h.seat.sup k.seat
  exact g

theorem inf (k : Sung a' x') : Sung (a ⊓ a') (fun i w => x i w ⊓ x' i w) := by
  have g := h.seat.inf k.seat
  exact g

theorem shift (t) : Sung (shift t a) (fun i w => shift t (x i w)) := h.seat.shift t

theorem mix (k : Sung a' x') (t) : Sung (mix t a a') (fun i w => mix t (x i w) (x' i w)) :=
  (h.seat.mix k.seat t).congr (.of_forall fun i => (Ash.pile_mix _ t (x i) (x' i)).symm)

theorem crop (k : Sung a' x') (t) :
    Sung (crop a t a') (fun i w => crop (x i w) t (x' i w)) :=
  (k.sup (h.shift _)).inf (h.shift _)

end Sung

/-- Shaded mixtures. No normalization of distances; literal probability
reweighting, dominated by a constant. Includes conditioning at each place. -/
structure Shade (D : Bowl R) (m : D.Ink) where
  ink : D.Ink
  sub : ∃ c, ∀ i, (m i).Under (ink i) c

namespace Shade
variable (s : D.Shade m)

lemma complement : ∃ (t : D.Shade m) (c : ℝ), 0 < c ∧
    ∀ i f, s.ink i f + c * t.ink i f = (c+1) * m i f := by
  obtain ⟨c,h⟩ := s.sub
  choose p hp he using fun i => Ash.Under.complement (@h i)
  have : Nonempty D.I := (eventually_true (f := D.u)).exists.nonempty
  exact ⟨⟨p,_,hp⟩, c, Ash.Under.pos (@h (Classical.arbitrary _)), he⟩

private theorem exists_image (h : Sung a x) : Sung (D.blend s.ink x) x := by
  obtain ⟨c,hc⟩ := s.sub
  refine sung_of_bound (c := c * (dist 0 a ^ 2 + 1)) ?_
  filter_upwards [(sung_zero.dist_lim h).eventually (ge_mem_nhds (lt_add_one _))] with i hi
  exact ((hc i) (fun _ => sq_nonneg _)).trans (mul_le_mul_of_nonneg_left hi (Ash.Under.pos (@hc i)).le)

private theorem bound_image {c} (hc : ∀ i, (m i).Under (s.ink i) c)
    (h : Sung a x) (k : Sung a' x') :
    dist (D.blend s.ink x) (D.blend s.ink x') ≤ √c * dist a a' := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  exact le_of_tendsto_of_tendsto' ((s.exists_image h).dist_lim (s.exists_image k))
    ((h.dist_lim k).const_mul _) (fun i => by
      rw [Real.sq_sqrt (Ash.Under.pos (@hc i)).le]
      exact hc i (fun _ => sq_nonneg _))

def fade (a : (D.mixSpace m).pt A) : (D.mixSpace s.ink).pt A :=
  D.blend s.ink (voices a)

theorem fade_sung (h : Sung a x) : Sung (s.fade a) x := by
  obtain ⟨c,hc⟩ := s.sub
  have eq := s.bound_image hc (sung a) h
  rw [dist_self,mul_zero,dist_le_zero] at eq
  rw [fade, eq]
  exact s.exists_image h

def project : (D.mixSpace m).FilterMap (D.mixSpace s.ink) where
  map := s.fade
  bound := by
    obtain ⟨c,hc⟩ := s.sub
    exact ⟨_,fun a b => s.bound_image hc (sung a) (sung b)⟩
  map_zero _ := (s.fade_sung sung_zero).unique sung_zero
  map_act e a := (s.fade_sung ((sung a).act e)).unique ((s.fade_sung (sung a)).act e)
  map_shift t a := (s.fade_sung ((sung a).shift t)).unique ((s.fade_sung (sung a)).shift t)
  map_blk p a b := (s.fade_sung ((sung a).blk (sung b) p)).unique
    ((s.fade_sung (sung a)).blk (s.fade_sung (sung b)) p)
  map_ten a b := (s.fade_sung ((sung a).ten (sung b))).unique
    ((s.fade_sung (sung a)).ten (s.fade_sung (sung b)))
  map_sup a b := (s.fade_sung ((sung a).sup (sung b))).unique
    ((s.fade_sung (sung a)).sup (s.fade_sung (sung b)))
  map_inf a b := (s.fade_sung ((sung a).inf (sung b))).unique
    ((s.fade_sung (sung a)).inf (s.fade_sung (sung b)))
  map_mix t a b := (s.fade_sung ((sung a).mix (sung b) t)).unique
    ((s.fade_sung (sung a)).mix (s.fade_sung (sung b)) t)
end Shade

theorem Sung.project (h : Sung a x) (s : D.Shade m) :
    Sung (s.project.map a) x := s.fade_sung h

section Center

variable (h : vol a = 0) (k : ∀ s : D.Shade m, vol (s.project.map a) = 0)
include h k

private theorem cross_bounded (hx : Sung a x) (hy : Sung b y)
    {c : ℝ} (hc : 0 < c) (r : ∀ i w, |vol (y i w)| ≤ c) :
    cross 0 a 0 b = 0 := by
  choose n hsub he using fun i => (m i).tilt hc (r i)
  let s : D.Shade m := ⟨n,_,hsub⟩
  have e := ((((hx.project s).vol_lim.sub hx.vol_lim).const_mul (2*c)).add
    (hx.vol_lim.mul hy.vol_lim))
  rw [h,k,sub_self,mul_zero,zero_mul,add_zero] at e
  exact tendsto_nhds_unique_of_eventuallyEq (hx.cross_lim hy) e
    (.of_forall fun i => he i _)

theorem centered (ha : Near 0 a) : Centered a := by
  have hlim := ((show Continuous (fun z : (D.mixSpace m).pt A => cross 0 a 0 z) by
    fun_prop).tendsto a).comp ha.tendsto_crop
  refine tendsto_nhds_unique_of_eventuallyEq hlim tendsto_const_nhds ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  refine cross_bounded h k (sung a) (sung_zero.crop (sung a) t) ht fun i w => ?_
  rw [abs_le]
  have lo : shift (-t) 0 ≤ crop 0 t (voices a i w) :=
    le_inf le_sup_right (shift_mono (neg_le_self ht.le) le_rfl)
  have hi : crop 0 t (voices a i w) ≤ shift t 0 := inf_le_right
  exact ⟨by simpa using vol_mono lo, by simpa using vol_mono hi⟩

end Center

end Bowl
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Sync
