module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Realization
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Refs
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Subobject

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Cut
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Neutral
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Binary

/-!
# Vertical reconstruction

The model produces an intermediate `View`: for every nonnegative local
reference tuple we have a full sublattice of the new metadata-free bundle,
whose degree on matched cuts varies via charges. We extract the shift places
and the needed specialization rules from just this.

For a reference supported at one place, `View.test` expresses the
local gap as a directed distance in the reduction, up to the array
and place weights. For a generic indicator x matched to a cut U,
take the local specialization of t x as the reference. Then the
gap vanishes. Inclusion and equality of sizes identify the reference
subobject with the specialization of U.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Opposite MonoidalCategory Functor.LaxMonoidal
  Functor.OplaxMonoidal Subobject
open SharedCat CAT H2 P2.H

variable {P : Places} {R : Rig} {A : Arith.{0}}

@[expose] public section

namespace Refs

variable (S : HSystem P R)

def const (v : P) (t : ℝ) (X : R) : Refs S X :=
  single v (shift t 0) (bound_shift _ t)

variable {S} {X Y : R}

lemma const_ten (v : P) (s t : ℝ) :
    ((const S v s X).ten (const S v t (𝟙_ R))).act (ρ_ X) = const S v (s+t) X := by
  ext u
  rcases eq_or_ne u v with rfl | h
  · simp [const, Raw.shift_ten, Raw.ten_shift, Raw.act_shift, add_comm]
  · simp [const, h]

lemma single_nonneg {v : P} {x : (S.loc v).pt X} (hx : 0 ≤ x) {h} :
    0 ≤ single v x h := by
  intro u
  rcases eq_or_ne u v with rfl | e
  · simpa
  · simp [e]

lemma const_nonneg (v : P) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ const S v t X :=
  single_nonneg (le_shift_self ht _)

lemma act_nonneg (e : X ≅ Y) {z : Refs S X} (hz : 0 ≤ z) :
    0 ≤ z.act e := fun v => by simpa using Raw.act_mono _ e (hz v)

lemma ten_nonneg {z : Refs S X} {w : Refs S Y} (hz : 0 ≤ z) (hw : 0 ≤ w) :
    0 ≤ z.ten w := by simpa using ten_mono hz hw

lemma blk_nonneg {Z : R} (s : SumFrame X Y Z)
    {z : Refs S X} {w : Refs S Y} (hz : 0 ≤ z) (hw : 0 ≤ w) :
    0 ≤ z.blk s w := fun v => by simpa using Raw.blk_mono s (hz v) (hw v)

end Refs

structure View (S : HSystem P R) (A : Arith.{0}) extends Horizontal S.toSystem S.h A where
  L {X : R} : Refs S X → Subobject (F.obj (op X))
  L_zero (X : R) : L (0 : Refs S X) = ⊤
  full {X : R} {z : Refs S X} (hz : 0 ≤ z) : liftCut (L z) = ⊤
  L_carry {X Y : R} {z : Refs S X} {w : Refs S Y} {f : X ⟶ Y}
      (hz : 0 ≤ z) (hw : 0 ≤ w) (hf : (Refs.pred S).carry z f w) :
      (L w).MapsTo (F.map f.op) (L z)
  L_ten {X Y : R} {z : Refs S X} {w : Refs S Y}
      (hz : 0 ≤ z) (hw : 0 ≤ w) :
      L (z.ten w) = ((L z).tensor (L w)).push (μ F (op X) (op Y))
  invertible (v : P) {t : ℝ} (ht : 0 ≤ t) :
      (tensorRight (L (Refs.const S v t (𝟙_ R)) : A.C)).IsEquivalence
  degree {X : R} {z : Refs S X} (hz : 0 ≤ z)
      {x : S.gen.pt X} {U} (hx : Matches x U) :
      subdeg (sat U ⊓ L z) = cutDeg U + wt X * (z.charge x - z.volume)

end

namespace View

variable {S : HSystem P R} (r : View S A) {X Y : R} {s t : ℝ}

lemma L_anti {z w : Refs S X} (hz : 0 ≤ z) (h : z ≤ w) : r.L w ≤ r.L z := by
  simpa [MapsTo.id_iff] using r.L_carry hz (hz.trans h) ((Refs.pred S).carry_id.mpr h)

lemma L_act {z : Refs S X} (hz : 0 ≤ z) (e : X ≅ Y) :
    r.L (z.act e) = (r.L z).push (r.F.map e.inv.op) := by
  have h₁ := r.L_carry hz (Refs.act_nonneg e hz) (z.trans e).hom
  have h₂ := r.L_carry (Refs.act_nonneg e hz) hz (z.trans e).inv
  refine le_antisymm ?_ h₂.push_le
  simpa [← push_comp, ← Functor.map_comp, ← op_comp] using
    push_mono (r.F.map e.inv.op) h₁.push_le

lemma subdeg_L {z : Refs S X} (hz : 0 ≤ z) : subdeg (r.L z) = -(wt X * z.volume) := by
  simpa [cutDeg_top, deg_eq_zero] using r.degree hz (r.matches_zero X)

/-! ### Scalar references give the shift place -/

lemma iso_of_liftCut_top {X : A.C} {T : Subobject X} (h : liftCut T = ⊤) :
    IsIso (A.η.map T.arrow) := by
  rw [liftCut_eq_mk, ← imageSubobject_mono, image_eq_top_iff] at h
  exact isIso_of_mono_of_epi _

lemma tensor_depth {X : A.C} (T : Subobject X) (d : Depth A) :
    d.onSub T = (T.tensor d.sub).push (ρ_ X).hom := by
  unfold Depth.onSub Depth.down Depth.tr
  rw [Subobject.tensor,
      ← image_comp, ← image_comp, tensorHom_def', Category.assoc, Category.assoc,
      rightUnitor_naturality]

variable (v : P)

/-- On the unit, the subobject corresponding to a nonnegative scalar
reference is a depth. -/
def depth (t : ℝ) : Depth A where
  sub := (r.L (Refs.const S v (max t 0) (𝟙_ R))).push (η r.F)
  full := by
    apply iso_of_liftCut_top
    rw [liftCut_push, r.full (Refs.const_nonneg v (le_max_right ..)), pushCut,
        push_top, image_eq_top_iff]
    infer_instance
  isEquivalence := by
    rw [push, imageSubobject_mono]
    have := r.invertible v (le_max_right t 0)
    exact Functor.isEquivalence_of_iso
      ((tensoringRight A.C).mapIso (underlyingIso _)).symm

lemma sub_depth (ht : 0 ≤ t) :
    (r.depth v t).sub = (r.L (Refs.const S v t (𝟙_ R))).push (η r.F) := by
  simp [depth, max_eq_left ht]

lemma cost_depth (t : ℝ) : (r.depth v t).cost = P.weight v * max t 0 := by
  change -subdeg ((r.L _).push _) = _
  rw [subdeg_push_mono, r.subdeg_L (Refs.const_nonneg v (le_max_right ..))]
  simp [Refs.const]

lemma L_add (X : R) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    r.L (Refs.const S v (s+t) X) = (r.depth v t).onSub (r.L (Refs.const S v s X)) := by
  rw [tensor_depth, Functor.LaxMonoidal.right_unitality r.F, push_comp, push_comp,
      push_tensor_whiskerLeft, r.sub_depth v ht, ← push_comp (η _)]
  simp only [Functor.Monoidal.η_ε, push_id]
  rw [← Refs.const_ten, r.L_act (Refs.ten_nonneg (Refs.const_nonneg v hs)
    (Refs.const_nonneg v ht)), r.L_ten (Refs.const_nonneg v hs) (Refs.const_nonneg v ht)]
  rfl

def place : Shift A where
  weight := P.weight v
  weight_pos := P.pos v
  toFun := r.depth v
  of_nonpos' s hs := by rw [← Depth.cost_eq_zero, r.cost_depth, max_eq_right hs, mul_zero]
  cost_apply' := r.cost_depth v
  map_add' s t hs ht := by
    apply Depth.ext
    rw [r.sub_depth _ (add_nonneg hs ht), r.L_add _ _ hs ht, ← Depth.onSub_push,
        ← r.sub_depth _ hs, Depth.add_sub]

lemma down_place (X : R) (ht : 0 ≤ t) :
    (r.place v t).down (r.F.obj (op X)) = r.L (Refs.const S v t X) := by
  have e : Refs.const S v 0 X = 0 := by
    ext u
    rcases eq_or_ne u v with rfl | h
    · simp [Refs.const]
    · simp [Refs.const, h]
  simpa [e, r.L_zero, place] using (r.L_add v X le_rfl ht).symm

/-! ### Coprimality

Evaluate the degree law for the diagonal in two instances of the
same array. If we vary the first and second lattice on disjoint sets
of places, charge (and hence degree) on this diagonal varies
additively. But diagonal-meet is the meet of the lattices; thus its
degree is the sum of the two degrees. -/

lemma pull_diag (d : SumFrame X X Y) {z w : Refs S X} (hz : 0 ≤ z) (hw : 0 ≤ w) :
    (r.L (z.blk d w)).pull (r.F.map (d.fst + d.snd).op) = r.L z ⊓ r.L w := by
  have hb := Refs.blk_nonneg d hz hw
  have h := Refs.split d z w
  have hp := MapsTo.pull (r.F.map (d.fst + d.snd).op) (r.L (z.blk d w))
  refine le_antisymm (le_inf ?_ ?_) ?_
  · have := hp.comp (r.L_carry hz hb h.inl)
    rwa [← Functor.map_comp, ← op_comp, Preadditive.comp_add, d.inl_fst,
      d.inl_snd, add_zero, op_id, r.F.map_id, MapsTo.id_iff] at this
  · have := hp.comp (r.L_carry hw hb h.inr)
    rwa [← Functor.map_comp, ← op_comp, Preadditive.comp_add, d.inr_fst,
      d.inr_snd, zero_add, op_id, r.F.map_id, MapsTo.id_iff] at this
  · rw [op_add, Functor.map_add]
    exact (((r.L_carry hb hz h.fst).mono_left inf_le_left).add
      ((r.L_carry hb hw h.snd).mono_left inf_le_right)).le_pull

lemma diagonal_law (d : SumFrame X X Y) :
    ∃ x : S.gen.pt Y, ∀ {z w : Refs S X}, 0 ≤ z → 0 ≤ w →
      subdeg (r.L z ⊓ r.L w) =
        subdeg (r.L z) + subdeg (r.L w) + wt Y * (z.blk d w).charge x := by
  let d' := d.shear (-𝟙 X)
  have hd : d'.fst = d.fst + d.snd := by simp [d', SumFrame.shear]
  have h := (r.matches_zero X).blk (r.matches_one X) d'
  rw [hd, pushCut_bot, sup_bot_eq] at h
  refine ⟨S.gen.blk d' 0 (shift 1 0), ?_⟩
  intro z w hz hw
  have e := r.degree (Refs.blk_nonneg d hz hw) h
  let f := r.F.map (d.fst + d.snd).op
  have : Mono f := mono_of_mono_fac (show f ≫ r.F.map d.inl.op = 𝟙 _ by
    simp [f, ← Functor.map_comp, ← op_comp])
  rw [((clear_top _).push f).cutDeg_zero, zero_add, (clear_top _).sat_push, sat_top, push_top,
    ← push_pull, subdeg_push_mono, r.pull_diag d hz hw,
    mul_sub, Refs.volume_blk] at e
  rw [e, r.subdeg_L hz, r.subdeg_L hw, sub_eq_add_neg, neg_add, add_comm]

lemma disjoint_sup {z w : Refs S X} (hz : 0 ≤ z) (hw : 0 ≤ w)
    (h : ∀ u, z u = 0 ∨ w u = 0) :
    r.L z ⊔ r.L w = ⊤ := by
  classical
  obtain ⟨Y,⟨d⟩⟩ := (Gd.refl X).sum
  obtain ⟨x,e⟩ := r.diagonal_law d
  have q : (z.blk d w).charge x =
      (z.blk d 0).charge x + (Refs.blk d 0 w).charge x := by
    obtain ⟨_,h₁,h₂,h₃⟩ := ((z.blk d w).eventually_charge.and
      ((z.blk d 0).eventually_charge.and (Refs.blk d 0 w).eventually_charge)).exists
    rw [h₁,h₂,h₃,Jsum,Jsum,Jsum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rcases h u with hu | hu <;> simp [hu]
  have e₁ := e hz le_rfl
  have e₂ := e le_rfl hw
  simp only [r.L_zero, inf_top_eq, top_inf_eq, subdeg_top, deg_eq_zero] at e₁ e₂
  apply eq_of_subdeg_le le_top
  · rw [liftCut_sup, r.full hz, top_sup_eq, liftCut_top]
  · rw [subdeg_top, deg_eq_zero]
    have k := subdeg_modular (r.L z) (r.L w)
    rw [e hz hw, q, mul_add] at k
    linarith only [e₁,e₂,k]

lemma coprm {v w : P} (h : v ≠ w) : (r.place v).Coprm (r.place w) := by
  intro s t
  change (r.depth v s).sub ⊔ (r.depth w t).sub = ⊤
  simp only [depth]
  rw [← push_sup, r.disjoint_sup (Refs.const_nonneg v (le_max_right ..))
      (Refs.const_nonneg w (le_max_right ..)), push_top, image_eq_top_iff]
  · infer_instance
  · intro u
    rcases eq_or_ne u v with rfl | e
    · simp [Refs.const,h]
    · simp [Refs.const,e]

/-! ### Specialization

Test the degree law with a reference supported at a single place,
lying in the scalar window [0,t]. The resulting pairing with a
specialized cut identifies the needed lattice operations exactly by
comparing lengths.
-/

lemma dirDist_spec_push {B : A.C} (d : Depth A) (U : Cut B) {T : Subobject B}
    (h : d.down B ≤ T) :
    dirDist (d.spec U) (T.push (d.π B)) = cutDeg U - subdeg (sat U ⊓ T) := by
  have e : (T.push (d.π B)).pull (d.π B) = T := by
    rw [pull_push, ← pull_bot, Depth.π, pull_proj_bot, sup_eq_right.mpr h]
  rw [dirDist, Depth.spec, ← push_inf_pull, e, d.size_push_π, d.size_push_π,
      inf_assoc, inf_eq_right.mpr h, sub_sub_sub_cancel_right, subdeg_sat]

lemma test (ht : 0 ≤ t) {z : (S.loc v).pt X} (hz : z ∈ Set.Icc 0 (shift t 0)) :
    ∃ b : Subobject ((r.place v t).red (r.F.obj (op X))),
      size b = wt X * P.weight v * (t - vol z) ∧
      ∀ {x : S.gen.pt X} {U}, r.Matches x U →
        dirDist ((r.place v t).spec U) b =
        wt X * P.weight v * gap z (S.R v (scale t x)) := by
  let y := Refs.single v z
    (Bound.of_window (a := 0) (by simpa using hz.1) hz.2)
  have hy : 0 ≤ y := Refs.single_nonneg hz.1
  have h : (r.place v t).down _ ≤ r.L y := by
    rw [r.down_place v X ht]
    apply r.L_anti hy
    intro u
    rcases eq_or_ne u v with rfl | e
    · simpa [y, Refs.const] using hz.2
    · simp [y, Refs.const,e]
  refine ⟨(r.L y).push ((r.place v t).π _), ?_, ?_⟩
  · rw [Depth.size_push_π, inf_eq_right.mpr h, r.down_place v X ht,
        r.subdeg_L hy, r.subdeg_L (Refs.const_nonneg v ht)]
    simp [y, Refs.const]; ring
  · intro x U hx
    rw [dirDist_spec_push _ _ h, r.degree hy hx,
        Refs.charge_single, Refs.volume_single,
        Solar.J_ind _ hx.ind ht hz.1 hz.2, System.solar_apply, gap_inf, inf_comm]
    ring

variable {x y k : S.gen.pt X} {U V K : Cut (r.F.obj (op X))}

lemma range (ht : 0 ≤ t) (hx : IsInd x) :
    S.R v (scale t x) ∈ Set.Icc 0 (shift t 0) := by
  constructor
  · simpa using S.monotone_R v X (scale_nonneg t hx.nonneg)
  · simpa [scale_shift ht] using S.monotone_R v X (scale_mono t hx.le)

lemma size_spec (ht : 0 ≤ t) (hx : r.Matches x U) :
    size ((r.place v t).spec U) = wt X * P.weight v * (t - vol (S.R v (scale t x))) := by
  rw [Depth.size_spec _ hx.rational, hx.size_cut, (r.place v).cost_apply ht,
      System.vol_R, vol_scale ht]
  change _ * (P.weight v * t) = _
  ring

lemma pair (ht : 0 ≤ t) (hx : r.Matches x U) (hy : r.Matches y V) :
    dirDist ((r.place v t).spec U) ((r.place v t).spec V) =
    wt X * P.weight v * gap (S.R v (scale t y)) (S.R v (scale t x)) := by
  obtain ⟨b,hb,test⟩ := r.test v ht (range v ht hy.ind)
  have e : (r.place v t).spec V = b := eq_of_le_of_size_le
    (dirDist_eq_zero.mp (by rw [test hy, gap_self, mul_zero]))
    (by rw [hb, r.size_spec v ht hy])
  rw [e, test hx]

lemma triple (ht : 0 ≤ t) (hx : r.Matches x U) (hy : r.Matches y V)
    (hk : r.Matches k K) :
    dirDist ((r.place v t).spec K) ((r.place v t).spec U ⊔ (r.place v t).spec V) =
    wt X * P.weight v * gap (S.R v (scale t x) ⊓ S.R v (scale t y)) (S.R v (scale t k)) := by
  obtain ⟨b,hb,test⟩ := r.test v ht
    ⟨le_inf (range v ht hx.ind).1 (range v ht hy.ind).1,
      inf_le_left.trans (range v ht hx.ind).2⟩
  have e : (r.place v t).spec U ⊔ (r.place v t).spec V = b := by
    apply eq_of_le_of_size_le
    · apply sup_le
      · rw [← dirDist_eq_zero, test hx, gap_of_le inf_le_left, mul_zero]
      · rw [← dirDist_eq_zero, test hy, gap_of_le inf_le_right, mul_zero]
    · have p := r.pair v ht hx hy
      rw [dirDist_eq_size_sup_sub, r.size_spec v ht hy, gap_inf, inf_comm] at p
      linarith only [p,hb]
  rw [e, test hk]

/-- Pass from reference lattice data to the realization interface. -/
public def realize : Realization S.toSystem S.h A where
  toHorizontal := r.toHorizontal
  place := r.place
  weight _ := rfl
  coprm := r.coprm
  dirDist_spec_sup hx hy hk v _ ht := r.triple v ht hx hy hk

public lemma realize_horizontal : r.realize.toHorizontal = r.toHorizontal := by rfl

end View

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles
