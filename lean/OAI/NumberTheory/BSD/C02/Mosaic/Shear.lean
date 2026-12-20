module

public import OAI.NumberTheory.BSD.C02.Mosaic.Matrix
public import OAI.NumberTheory.BSD.C02.Mosaic.PairTensor
public import OAI.NumberTheory.BSD.C02.Mosaic.Statistics

/-!
# Shears as products of changes of copy coordinates

In a fixed grade an elementary shear is a rational slot mix, once
one chooses a chart whose gate identifications absorb the move in
the elementary entry. This little calculation will give the mixed
positive primitive closure and cylinder compatibilities (and the
height-zero property of all wire graphs).

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Mosaic
open HeckeWeil.G

open Atom Shape
variable {F : Frame} {x y : Shape F}

namespace Chart

abbrev Mix (C : Chart x) := ∀ i, (C.J i).GLQ

def mix (C : Chart x) (g : C.Mix) : Hom x x :=
  diagonal C.e C.e fun i => mixer _ (g i)

@[simp] theorem mix_id (C : Chart x) :
    C.mix (fun _ => .refl ..) = identity x := by
  simp only [mix,mixer_id,C.cover.diagonal_id]

theorem mix_box (C : Chart x) (D : Chart y) (g : C.Mix) :
    cross (C.mix g) (identity y) =
      (C.box D).mix (fun i => Win.outer (C.J i.1) (D.J i.2) (g i.1)) := by
  rw [mix, ← D.cover.diagonal_id, C.cover.diagonal_cross D.cover]
  simp only [mixer_outer]
  rfl


theorem transvection (i j : x.I) (ne : i ≠ j) (u : Move (x i) (x j)) (r : ℚ) :
    ∃ (C : Chart x) (g : C.Mix), C.Maximal ∧
      C.mix g = identity x + r • elementary i j u := by
  classical
  obtain ⟨C,hc,k,s,t,nst,h⟩ := adapted i j ne u
  obtain ⟨d,hd⟩ := has_mixer_transvection (C.atom k) nst r
  let g : C.Mix := Function.update (fun _ => .refl ..) k d
  refine ⟨C,g,hc,?_⟩
  rw [h]
  apply C.cover.ext
  intro l
  rw [mix,C.cover.hom_diagonal,map_add,seq_id,map_smul,← seq_assoc,← seq_assoc]
  by_cases hl : l = k
  · subst l
    rw [show g k = d from Function.update_self .., hd,Inc.hom_pr,id_seq]
    simp
  · rw [show g l = .refl .. from Function.update_of_ne hl .., C.cover.disjoint _ _ hl]
    simp

end Chart

namespace Shape

open Inc

def shear (f : Hom x y) : Hom (x.sum y) (x.sum y) :=
  identity (x.sum y) + seq (seq (inl x y).pr f) (inr x y).hom

@[simp] theorem shear_zero : shear (0 : Hom x y) = identity _ := by simp [shear]

theorem shear_add (f g : Hom x y) :
    shear (f + g) = seq (shear f) (shear g) := by
  unfold shear
  rw [map_add seq,LinearMap.add_apply,id_seq,map_add _ (identity _),seq_id]
  have h : seq (inr x y).hom (seq (seq (inl x y).pr g) (inr x y).hom) = 0 := by
    rw [← seq_assoc, ← seq_assoc, Inc.disjoint _ _ (fun i j h => by cases h)]
    simp
  rw [seq_assoc _ (inr x y).hom, h]
  simp only [map_zero,add_zero,map_add,LinearMap.add_apply]
  abel

/-- Every shear is a product of mix operations in maximal charts. -/
theorem shear_induction (f : Hom x y)
    (P : Hom (x.sum y) (x.sum y) → Prop)
    (mix : ∀ C : Chart (x.sum y), C.Maximal → ∀ d, P (C.mix d))
    (compose : ∀ g h, P g → P h → P (seq g h)) :
    P (shear f) := by
  refine Finsupp.induction_linear f ?_ ?_ ?_
  · rw [shear_zero, ← (Chart.base _).mix_id]
    exact mix _ (Chart.base_maximal _) _
  · intro f g hf hg
    rw [shear_add]
    exact compose _ _ hf hg
  · rintro ⟨i,j,u⟩ r
    rw [show Finsupp.single (⟨i,j,u⟩ : Gen x y) r = r • elementary i j u by
      simp [elementary,Finsupp.smul_single]]
    rw [shear,map_smul,map_smul,LinearMap.smul_apply,
      Inc.pr,recv_elementary,Inc.elementary_hom]
    obtain ⟨C,d,h,p⟩ := Chart.transvection ((inl x y).idx i) ((inr x y).idx j)
      (fun h => by cases h) ((((inl x y).mv i).symm.trans u).trans ((inr x y).mv j)) r
    rw [← p]
    exact mix C h d

@[simp] theorem shear_neg (f : Hom x y) :
    seq (shear f) (shear (-f)) = identity _ := by rw [← shear_add]; simp

@[simp] theorem neg_shear (f : Hom x y) :
    seq (shear (-f)) (shear f) = identity _ := by rw [← shear_add]; simp

end Shape

namespace Assign
variable (A : Assign F)

open Shape.Inc

@[simp] theorem fst_run_shear (f : Hom x y) (w) :
    A.fst (A.run (Shape.shear f) w) = A.fst w := by
  rw [Shape.shear,fst,← A.run_seq,map_add,LinearMap.add_apply,id_seq,
    seq_assoc _ _ (inl x y).pr,
    disjoint (inr x y) (inl x y) (fun i j h => by cases h),map_zero,add_zero]

@[simp] theorem snd_run_shear (f : Hom x y) (w) :
    A.snd (A.run (Shape.shear f) w) = A.snd w + A.run f (A.fst w) := by
  rw [Shape.shear,snd,← A.run_seq,map_add,LinearMap.add_apply,id_seq,
    seq_assoc _ _ (inr x y).pr,hom_pr,seq_id,map_add,LinearMap.add_apply,A.run_seq]
  rfl

theorem run_shear_pair (f : Hom x y) (s t) :
    A.run (Shape.shear f) (A.pair s t) = A.pair s (t + A.run f s) := by
  apply A.pair_ext <;> simp

end Assign

namespace Tiles

class Mixing (T : Tiles F) where
  mix {a} {I : Slots} (g : I.GLQ) : T.row a I → T.row a I
  enc {a} {I : Slots} (g : I.GLQ) (p : T.row a I) :
    (T.code a).enc (mix g p) = ((T.code a).enc p).map (Win.act _ (Win.mat I g))

variable (T : Tiles F) [T.Mixing]
open Mixing (mix)

theorem enc_mix (C : Chart x) (g : C.Mix) (p : T.View C) :
    T.enc (T.join C (fun i => mix (g i) (p i))) =
      (T.enc (T.join C p)).map (T.A.run (C.mix g)) := by
  rw [enc_join,enc_join,space,space,Chart.mix,Assign.blocks_diagonal _ _ C.cover]
  congr 1
  funext i
  rw [Mixing.enc, show T.A.run (mixer _ (g i)) = _ from
    LinearMap.ext (T.A.run_mixer _ (g i))]

/-- Induction on the action, with an auxiliary property `R`. -/
theorem exists_shear_rel
    (f : Hom x y)
    (R : Hom (x.sum y) (x.sum y) → T.Pt (x.sum y) → T.Pt (x.sum y) → Prop)
    (comp : ∀ g h p q r, R g p q → R h q r → R (seq g h) p r)
    (step : ∀ (C : Chart (x.sum y)) (g : C.Mix) (p : T.View C),
      R (C.mix g) (T.join C p) (T.join C fun i => mix (g i) (p i))) :
    ∀ p, ∃ q, T.enc q = (T.enc p).map (T.A.run (Shape.shear f)) ∧ R (Shape.shear f) p q := by
  apply Shape.shear_induction f
    (fun g => ∀ p, ∃ q, T.enc q = (T.enc p).map (T.A.run g) ∧ R g p q)
  · intro C h g p
    obtain ⟨u,rfl⟩ := T.join_surjective h p
    exact ⟨_,T.enc_mix ..,step C g u⟩
  · intro g h h₁ h₂ p
    obtain ⟨q,e,t⟩ := h₁ p
    obtain ⟨r,e',t'⟩ := h₂ q
    refine ⟨r,?_,comp _ _ _ _ _ t t'⟩
    rw [e',e,← Submodule.map_comp, show T.A.run (seq g h) = (T.A.run h).comp (T.A.run g) from
      LinearMap.ext (T.A.run_seq g h)]

theorem exists_shear (f : Hom x y) (p : T.Pt (x.sum y)) :
    ∃ q, T.enc q = (T.enc p).map (T.A.run (Shape.shear f)) :=
  let ⟨q,h,_⟩ := T.exists_shear_rel f (fun _ _ _ => True)
    (fun _ _ _ _ _ _ _ => trivial) (fun _ _ _ => trivial) p
  ⟨q,h⟩

def shear (f : Hom x y) (p : T.Pt (x.sum y)) : T.Pt (x.sum y) :=
  (T.exists_shear f p).choose

theorem enc_shear (f : Hom x y) (p : T.Pt (x.sum y)) :
    T.enc (T.shear f p) = (T.enc p).map (T.A.run (Shape.shear f)) :=
  (T.exists_shear f p).choose_spec

theorem shear_induction (f : Hom x y) (p : T.Pt (x.sum y))
    (R : Hom (x.sum y) (x.sum y) → T.Pt (x.sum y) → T.Pt (x.sum y) → Prop)
    (comp : ∀ g h p q r, R g p q → R h q r → R (seq g h) p r)
    (step : ∀ (C : Chart (x.sum y)) (g : C.Mix) (u : T.View C),
      R (C.mix g) (T.join C u) (T.join C fun i => mix (g i) (u i))) :
    R (Shape.shear f) p (T.shear f p) := by
  obtain ⟨q,h,r⟩ := T.exists_shear_rel f R comp step p
  rw [T.enc_injective ((T.enc_shear f p).trans h.symm)]
  exact r

theorem mem_shear (f : Hom x y) (p : T.Pt (x.sum y)) (s t) :
    T.A.pair s t ∈ T.enc (T.shear f p) ↔
      T.A.pair s (t - T.A.run f s) ∈ T.enc p := by
  rw [T.enc_shear]
  constructor
  · rintro ⟨w,hw,h⟩
    have eq : T.A.pair s (t - T.A.run f s) = w := by
      have e := congrArg (T.A.run (Shape.shear (-f))) h.symm
      rw [← T.A.run_seq, T.A.run_shear_pair] at e
      simpa [sub_eq_add_neg] using e
    rwa [eq]
  · intro h
    exact ⟨_,h,by rw [T.A.run_shear_pair,sub_add_cancel]⟩

/-- Measurements respecting mix are invariant under shears. -/
theorem Measure.shear {T : Tiles F} [T.Mixing] {R : Type*}
    [AddCommMonoid R] [IsAddTorsionFree R] (m : T.Measure R)
    (hm : ∀ a (I : Slots) (g : I.GLQ) (p : T.row a I),
      (m.rowVal a).val _ (mix g p) = (m.rowVal a).val _ p)
    (f : Hom x y) (p : T.Pt (x.sum y)) :
    m.val (T.shear f p) = m.val p := by
  refine T.shear_induction f p (fun _ q r => m.val r = m.val q)
    (fun _ _ _ _ _ h k => k.trans h) ?_
  intro C g u
  simp only [m.join,hm]

class MixVol (T : Tiles F) [T.Mixing] [T.Volume] : Prop where
  rate {a} {I : Slots} (g : I.GLQ) (p : T.row a I) :
    T.rateRow (mix g p) = T.rateRow p

@[simp] theorem len_shear [T.Volume] [T.MixVol] (f : Hom x y) (p : T.Pt (x.sum y)) :
    HeckeWeil.AR.len (T.shear f p) = HeckeWeil.AR.len p :=
  Volume.vol.shear (fun _ _ => MixVol.rate) f p

class MixTensor (T : Tiles F) [T.Mixing] [T.Tensor] : Prop where
  mix_op {a b} {I J : Slots} (g : I.GLQ) (p : T.row a I) (q : T.row b J) :
    mix (Win.outer I J g) (Tensor.op p q) = Tensor.op (mix g p) q

theorem box_shear [T.Tensor] [T.MixTensor] {z : Shape F}
    (f : Hom x y) (p : T.Pt (x.sum y)) (q : T.Pt z) :
    T.enc (T.box (T.shear f p) q) =
      (T.enc (T.box p q)).map (T.A.run (cross (Shape.shear f) (identity z))) := by
  refine T.shear_induction f p (fun g p r =>
    T.enc (T.box r q) = (T.enc (T.box p q)).map (T.A.run (cross g (identity z)))) ?_ ?_
  · intro g h p r s h₁ h₂
    rw [h₂,h₁, ← Submodule.map_comp]
    congr 1
    ext
    simp only [LinearMap.comp_apply, ← Assign.run_seq, ← cross_seq, id_seq]
  · intro C g u
    obtain ⟨v,rfl⟩ := T.join_surjective (Chart.base_maximal z) q
    rw [T.box_join,T.box_join,C.mix_box (Chart.base z), ← T.enc_mix]
    simp [product,MixTensor.mix_op]
    rfl

end Tiles

namespace Shape
open Inc

theorem shear_cross (f : Hom x y) (z : Shape F) :
    seq (cross (shear f) (identity z)) (sumBox x y z).pr =
    seq (sumBox x y z).pr (shear (cross f (identity z))) := by
  let E := sumBox x y z
  have l : cross (inl x y).pr (identity z) =
      seq E.pr (inl _ _).pr := by
    rw [← pr_trans]
    unfold E
    rw [inl_sumBox,pr_box,pr_id]
  have r : cross (inr x y).hom (identity z) =
      seq (inr _ _).hom E.hom := by
    rw [← hom_trans]
    unfold E
    rw [inr_sumBox,hom_box,hom_id]
  have c {s t u : Shape F} (g : Hom s t) (h : Hom t u) :
      cross (seq g h) (identity z) = seq (cross g (identity z)) (cross h (identity z)) := by
    rw [← cross_seq, id_seq]
  change seq _ E.pr = seq E.pr _
  simp only [shear, map_add, LinearMap.add_apply, cross_identity, id_seq, seq_id,
    c, l, r, seq_assoc, E.hom_pr]

end Shape

namespace Tiles
variable (T : Tiles F) [T.Tensor] {z : Shape F}

/-- Tensor and move along distributivity. -/
def distribute (p : T.Pt (x.sum y)) (q : T.Pt z) : T.Pt ((x.box z).sum (y.box z)) :=
  T.move (Inc.Onto.sumBox x y z).inv (T.box p q)

@[simp] theorem distribute_pair (p : T.Pt x) (q : T.Pt y) (r : T.Pt z) :
    T.distribute (T.pair p q) r = T.pair (T.box p r) (T.box q r) := by
  rw [distribute, ← T.move_sumBox,T.move_inv]

theorem distribute_shear [T.Mixing] [T.MixTensor]
    (f : Hom x y) (p : T.Pt (x.sum y)) (q : T.Pt z) :
    T.distribute (T.shear f p) q =
      T.shear (cross f (identity z)) (T.distribute p q) := by
  apply T.enc_injective
  rw [distribute, distribute, T.enc_move, T.enc_shear, T.enc_move, T.box_shear,
    ← Submodule.map_comp, ← Submodule.map_comp, Inc.hom_inv]
  congr 1
  ext
  simp only [LinearMap.comp_apply, ← Assign.run_seq, shear_cross]

end Tiles
end OAI.NumberTheory.BSD.C02.Mosaic
