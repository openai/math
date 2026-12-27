module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Grade

/-!
# Independent rectangles and their bands
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore

open SharedCat
open scoped Classical

variable {L K M : Type*} [Lattice L] [BoundedOrder L] [Lattice K] [BoundedOrder K]
  [Lattice M] [BoundedOrder M]
variable {b : L → ℝ} {c : K → ℝ} {d : M → ℝ} (r : Rect b c d)
variable (B : Band L)


lemma strict_eq_of_le {α β : Type*} [PartialOrder α] [Preorder β]
    {f : α → β} (hf : StrictMono f) {x y} (hxy : x ≤ y) (h : f y ≤ f x) : x = y :=
  hxy.eq_or_lt.resolve_right fun h' => (hf h').not_ge h

namespace Band
variable (i : BoundedLatticeHom L K)

@[expose] def mapHom : BoundedLatticeHom B.lat (B.map i).lat where
  toFun x := ⟨i x,OrderHomClass.monotone i x.lo_le,OrderHomClass.monotone i x.le_hi⟩
  map_inf' _ _ := lat.ext (map_inf i ..)
  map_sup' _ _ := lat.ext (map_sup i ..)
  map_top' := rfl
  map_bot' := rfl

@[simp] lemma coe_mapHom (x : B.lat) : (B.mapHom i x : K) = i x := rfl

lemma proj_map (x) : (B.map i).proj (i x) = B.mapHom i (B.proj x) := by
  apply lat.ext
  simp

lemma gr_pushL (f : SimpleScore L) : (B.map i).gr (f.pushL i) = (B.gr f).pushL (B.mapHom i) :=
  ext fun _ => proj_map ..

end Band

namespace Rect

lemma inf_sup_volume (hc : IsMod c) (hd : IsMod d) (x y z) :
    d ((r.left x ⊓ r.right y) ⊔ (r.left x ⊓ r.right z)) =
      d (r.left x ⊓ r.right (y ⊔ z)) := by
  have h := hd (r.left x ⊓ r.right y) (r.left x ⊓ r.right z)
  rw [inf_inf_inf_comm,inf_idem,← map_inf] at h
  simp only [r.volume] at h ⊢
  linarith only [h,congrArg (b x * ·) (hc y z)]

lemma sup_volume (hd : IsMod d) (x y) :
    d (r.left x ⊔ r.right y) = b x * c ⊤ + (b ⊤ - b x) * c y := by
  have h := hd (r.left x) (r.right y)
  rw [r.volume,r.left_volume,r.right_volume] at h
  linarith only [h]

lemma sup_inf_volume (hc : IsMod c) (hd : IsMod d) (x y z) :
    d ((r.left x ⊔ r.right y) ⊓ (r.left x ⊔ r.right z)) =
      d (r.left x ⊔ r.right (y ⊓ z)) := by
  have h := hd (r.left x ⊔ r.right y) (r.left x ⊔ r.right z)
  rw [sup_sup_sup_comm, sup_idem, ← map_sup] at h
  simp only [r.sup_volume hd] at h ⊢
  linarith only [h,congrArg ((b ⊤ - b x) * ·) (hc y z)]

private lemma sup_congr (hd : IsVol d) {x y} (h : x ≤ y) (he : d x = d y) (z) :
    d (x ⊔ z) = d (y ⊔ z) := by
  refine le_antisymm (hd.mono (sup_le_sup h le_rfl)) ?_
  linarith only [he,hd.modular x z,hd.modular y z,
    hd.mono (inf_le_inf h (le_refl z))]

@[expose] def projRight (y) := (B.map r.left).proj (r.right y)

lemma isMap_projRight : IsMap (r.projRight B) where
  mono := (B.map r.left).isMap_proj.mono.comp (OrderHomClass.monotone r.right)
  bot := by rw [projRight,map_bot,(B.map r.left).isMap_proj.bot]
  top := by rw [projRight,map_top,(B.map r.left).isMap_proj.top]

lemma projRight_volume (hd : IsMod d) (y) :
    (B.map r.left).grFn d (r.projRight B y) = B.diff b * c y := by
  rw [projRight,Band.grFn_proj _ hd,inf_comm,inf_comm (r.right y)]
  simp [r.volume,Band.diff,sub_mul]

lemma projRight_sup_volume (hc : IsMod c) (hd : IsVol d) (y z) :
    (B.map r.left).grFn d (r.projRight B y ⊔ r.projRight B z) =
      B.diff b * c (y ⊔ z) := by
  rw [← projRight_volume _ _ hd.modular]
  unfold Band.grFn
  congr 1
  simp only [Band.lat.coe_sup,projRight,Band.coe_proj,Band.map_lo,Band.map_hi]
  rw [sup_sup_sup_comm,sup_idem]
  rw [inf_comm (r.right y),inf_comm (r.right z),inf_comm (r.right (y ⊔ z))]
  apply sup_congr hd _ (r.inf_sup_volume hc hd.modular ..)
  rw [map_sup]
  exact sup_le (inf_le_inf le_rfl le_sup_left) (inf_le_inf le_rfl le_sup_right)

lemma projRight_inf_volume (hc : IsMod c) (hd : IsVol d) (y z) :
    (B.map r.left).grFn d (r.projRight B y ⊓ r.projRight B z) =
      B.diff b * c (y ⊓ z) := by
  have h := (hd.grFn (B.map r.left)).modular (r.projRight B y) (r.projRight B z)
  rw [r.projRight_sup_volume B hc hd,r.projRight_volume B hd.modular,
      r.projRight_volume B hd.modular] at h
  linarith only [h,congrArg (B.diff b * ·) (hc y z)]

/-- Pair law of right flags, sliced by an interval in the left factor.
Doesn't require strictness. -/
lemma pair_gr_right (hc : IsVol c) (hd : IsVol d) (f g : SimpleScore K) :
    ((B.map r.left).gr (f.pushL r.right)).pair
        ((B.map r.left).gr (g.pushL r.right)) ((B.map r.left).grFn d) =
      B.diff b • f.pair g c := by
  apply FiniteLaw.ext_rect
  intro x y
  rw [pair_rect,Band.grFn_bot,FiniteLaw.smul_apply,pair_rect,hc.bot,sub_zero,sub_zero]
  exact r.projRight_inf_volume B hc.modular hd _ _

section Strict

lemma inf_sup (hc : IsMod c) (hd : IsSize d) (x y z) :
    r.left x ⊓ r.right (y ⊔ z) =
      (r.left x ⊓ r.right y) ⊔ (r.left x ⊓ r.right z) := by
  symm
  refine strict_eq_of_le hd.strictMono ?_ (r.inf_sup_volume hc hd.modular x y z).ge
  rw [map_sup]
  exact sup_le (inf_le_inf le_rfl le_sup_left) (inf_le_inf le_rfl le_sup_right)

lemma sup_inf (hc : IsMod c) (hd : IsSize d) (x y z) :
    r.left x ⊔ r.right (y ⊓ z) =
      (r.left x ⊔ r.right y) ⊓ (r.left x ⊔ r.right z) := by
  refine strict_eq_of_le hd.strictMono ?_ (r.sup_inf_volume hc hd.modular x y z).le
  rw [map_inf]
  exact le_inf (sup_le_sup le_rfl inf_le_left) (sup_le_sup le_rfl inf_le_right)

@[expose] def rightHom (hc : IsMod c) (hd : IsSize d) :
    BoundedLatticeHom K (B.map r.left).lat where
  toFun := r.projRight B
  map_top' := (r.isMap_projRight B).top
  map_bot' := (r.isMap_projRight B).bot
  map_sup' y z := by
    symm
    have hm := (r.isMap_projRight B).mono
    refine strict_eq_of_le (hd.grFn _).strictMono (sup_le (hm le_sup_left) (hm le_sup_right)) ?_
    rw [r.projRight_sup_volume B hc hd.vol,r.projRight_volume B hd.modular]
  map_inf' y z := by
    have hm := (r.isMap_projRight B).mono
    refine strict_eq_of_le (hd.grFn _).strictMono (le_inf (hm inf_le_left) (hm inf_le_right)) ?_
    rw [r.projRight_inf_volume B hc hd.vol,r.projRight_volume B hd.modular]

variable [IsModularLattice M]

lemma band_corner (x : B.lat) (y) :
    ((B.mapHom r.left x ⊓ r.projRight B y : (B.map r.left).lat) : M) =
      (r.right y ⊓ r.left x) ⊔ r.left B.lo := by
  simp only [Band.lat.coe_inf,Band.coe_mapHom,projRight,Band.coe_proj,Band.map_lo,Band.map_hi]
  have hm := OrderHomClass.monotone r.left
  rw [← inf_sup_assoc_of_le _ (hm x.lo_le),inf_comm (r.left (x:L)),inf_assoc,
      inf_eq_right.mpr (hm x.le_hi)]

lemma band_volume (hd : IsMod d) (x : B.lat) (y) :
    (B.map r.left).grFn d (B.mapHom r.left x ⊓ r.projRight B y) =
      B.grFn b x * c y := by
  have h := hd (r.left x ⊓ r.right y) (r.left B.lo)
  have he : (r.left x ⊓ r.right y) ⊓ r.left B.lo = r.left B.lo ⊓ r.right y := by
    rw [inf_comm _ (r.left B.lo), ← inf_assoc,
      inf_eq_left.mpr (OrderHomClass.monotone r.left x.lo_le)]
  rw [he,r.volume,r.volume] at h
  rw [Band.grFn,band_corner,Band.map_lo,inf_comm,Band.grFn]
  linarith only [h]

@[expose] def band (hc : IsMod c) (hd : IsSize d) :
    Rect (B.grFn b) c ((B.map r.left).grFn d) where
  left := B.mapHom r.left
  right := r.rightHom B hc hd
  volume := r.band_volume B hd.modular

lemma proj_inf (hb : IsMod b) (hd : IsSize d) (x y) :
    (B.map r.left).proj (r.left x ⊓ r.right y) =
      (B.map r.left).proj (r.left x) ⊓ (B.map r.left).proj (r.right y) := by
  rw [Band.proj_map]
  apply Band.lat.ext
  rw [show (B.map r.left).proj (r.right y) = r.projRight B y from rfl,band_corner]
  have h : r.right y ⊓ r.left ((x ⊓ B.hi) ⊔ B.lo) =
      (r.right y ⊓ r.left (x ⊓ B.hi)) ⊔ (r.right y ⊓ r.left B.lo) :=
    r.swap.inf_sup hb hd ..
  rw [Band.coe_proj,Band.coe_proj,h,sup_assoc,sup_eq_right.mpr (show r.right y ⊓ r.left B.lo ≤ r.left B.lo from inf_le_right),
    map_inf,Band.map_lo,Band.map_hi,inf_comm (r.left x) (r.right y),inf_assoc]

lemma proj_sup (hb : IsMod b) (hd : IsSize d) (x y) :
    (B.map r.left).proj (r.left x ⊔ r.right y) =
      (B.map r.left).proj (r.left x) ⊔ (B.map r.left).proj (r.right y) := by
  apply le_antisymm _ (sup_le ((B.map r.left).isMap_proj.mono le_sup_left)
    ((B.map r.left).isMap_proj.mono le_sup_right))
  have h : r.right y ⊔ r.left (x ⊓ B.hi) =
      (r.right y ⊔ r.left x) ⊓ (r.right y ⊔ r.left B.hi) :=
    r.swap.sup_inf hb hd ..
  rw [← Band.lat.coe_le]
  simp only [Band.lat.coe_sup,Band.coe_proj,Band.map_lo,Band.map_hi]
  apply sup_le _ (le_sup_right.trans le_sup_left)
  apply le_trans (b := (r.left x ⊓ r.left B.hi) ⊔ (r.right y ⊓ r.left B.hi))
  · rw [← sup_inf_assoc_of_le _ inf_le_right,sup_comm _ (r.right y),
      ← map_inf,sup_comm (r.left (x ⊓ B.hi)),h]
    exact le_inf (le_inf inf_le_left (inf_le_right.trans le_sup_right)) inf_le_right
  · exact sup_le_sup le_sup_left le_sup_left

lemma band_left (hc : IsMod c) (hd : IsSize d) :
    (r.band B hc hd).left = B.mapHom r.left := rfl

lemma band_right (hc : IsMod c) (hd : IsSize d) (y) :
    (r.band B hc hd).right y = (B.map r.left).proj (r.right y) := rfl

lemma gr_left (hc : IsMod c) (hd : IsSize d) (f : SimpleScore L) :
    (B.map r.left).gr (f.pushL r.left) = (B.gr f).pushL (r.band B hc hd).left :=
  Band.gr_pushL ..

lemma gr_right (hc : IsMod c) (hd : IsSize d) (g : SimpleScore K) :
    (B.map r.left).gr (g.pushL r.right) = g.pushL (r.band B hc hd).right := rfl

lemma reads_gr (hb : IsMod b) (hd : IsSize d)
    {f : SimpleScore L} {g : SimpleScore K} {u : SimpleScore M} {φ}
    (hu : Reads (f.pushL r.left) (g.pushL r.right) u φ) :
    Reads ((B.map r.left).gr (f.pushL r.left)) ((B.map r.left).gr (g.pushL r.right))
      ((B.map r.left).gr u) φ where
  low _ hx _ hy := by
    have h := (B.map r.left).isMap_proj.mono
      (hu.low _ (jumps_gr _ _ hx) _ (jumps_gr _ _ hy))
    rw [level_pushL, level_pushL,r.proj_inf B hb hd] at h
    exact h
  high _ hx _ hy := by
    have h := (B.map r.left).isMap_proj.mono
      (hu.high _ (jumps_gr _ _ hx) _ (jumps_gr _ _ hy))
    simpa only [Band.strict_gr,strict_pushL,r.proj_sup B hb hd] using h

lemma band_reads (hb : IsMod b) (hc : IsMod c) (hd : IsSize d)
    {f : SimpleScore L} {g : SimpleScore K} {u : SimpleScore M} {φ}
    (hu : Reads (f.pushL r.left) (g.pushL r.right) u φ) :
    Reads ((B.gr f).pushL (r.band B hc hd).left) (g.pushL (r.band B hc hd).right)
      ((B.map r.left).gr u) φ := by
  rw [← gr_left, ← gr_right]
  exact r.reads_gr B hb hd hu

lemma gr_sum (hb : IsMod b) (hc : IsMod c) (hd : IsSize d)
    (f : SimpleScore L) (g : SimpleScore K) :
    (B.map r.left).gr (r.sum f g) = (r.band B hc hd).sum (B.gr f) g := by
  unfold sum
  exact (r.band_reads B hb hc hd (Reads.fst.add Reads.snd)).unique (Reads.fst.add Reads.snd)

end Strict
end Rect

section Product
variable {ι : Type*} [Fintype ι] (s : Series L ι)

@[expose] def Series.mapHom (i : BoundedLatticeHom L K) :
    BoundedLatticeHom s.lat (s.map i).lat where
  toFun x j := (s.band j).mapHom i (x j)
  map_top' := rfl
  map_bot' := rfl
  map_inf' _ _ := funext fun j => map_inf ((s.band j).mapHom i) ..
  map_sup' _ _ := funext fun j => map_sup ((s.band j).mapHom i) ..

lemma Series.grShift_pushL (z : ι → ℝ) (i : BoundedLatticeHom L K) (f : SimpleScore L) :
    (s.map i).grShift z (f.pushL i) = (s.grShift z f).pushL (s.mapHom i) :=
  ext fun _ => funext fun j => (s.band j).proj_map ..

namespace Rect
variable [IsModularLattice M] (hc : IsMod c) (hd : IsSize d)

@[expose] def series : Rect (s.grFn b) c ((s.map r.left).grFn d) where
  left := s.mapHom r.left
  right := {
    toFun y i := (r.band (s.band i) hc hd).right y
    map_top' := funext fun i => map_top (r.band (s.band i) hc hd).right
    map_bot' := funext fun i => map_bot (r.band (s.band i) hc hd).right
    map_inf' _ _ := funext fun i => map_inf (r.band (s.band i) hc hd).right ..
    map_sup' _ _ := funext fun i => map_sup (r.band (s.band i) hc hd).right ..
  }
  volume x y := by
    unfold Series.grFn piFn
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => (r.band (s.band i) hc hd).volume (x i) y

lemma series_left : (r.series s hc hd).left = s.mapHom r.left := rfl

lemma grShift_left (z : ι → ℝ) (f : SimpleScore L) :
    (s.map r.left).grShift z (f.pushL r.left) =
      (s.grShift z f).pushL (r.series s hc hd).left :=
  Series.grShift_pushL ..

lemma series_sum_eval (f : SimpleScore s.lat) (g : SimpleScore K) (i : ι) :
    ((r.series s hc hd).sum f g).pushL (evalHom i) =
      (r.band (s.band i) hc hd).sum (f.pushL (evalHom i)) g := by
  unfold sum
  rw [pushL_add]
  rfl

lemma grShift_sum (hb : IsMod b) (z : ι → ℝ) (f : SimpleScore L) (g : SimpleScore K) :
    (s.map r.left).grShift z (r.sum f g) =
      (r.series s hc hd).sum (s.grShift z f) g := by
  apply pi_ext
  intro i
  rw [series_sum_eval,Series.eval_grShift,Series.eval_grShift]
  change (((s.band i).map r.left).gr _).shift _ = _
  rw [r.gr_sum _ hb hc hd,sum,sum,pushL_shift,shift_add]

end Rect
end Product

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore
