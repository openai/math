module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Edges.Opp.Boost.Normalize
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.ALimit.Existence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Neutral
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Exact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Filtration
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.SlopeTensor

/-!
# Realization in the arithmetic limit
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory Filter Topology

namespace BSD.P2.Edges.Opp.Boost

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H hiding Cut
open SharedCat
open BSD.H.Bundles ALimit

universe v

variable {A : Arith.{v}} {m : Scale} {U V W : Glass A}

namespace Pad

/-! ## Passing the duplication containment

Use the image integral structure on the primal side: this is saturation
inside the target on the dual side.
-/

private lemma propagate {d} {x y z : Cut U} (h : UpperPart d y z)
    {Y : A.C} (s : SlopesGE Y (-d)) (f : Y ⟶ U.obj) [Mono f]
    (e : liftCut (imageSubobject f) = pr x) (le : y ≤ x) : z ≤ x := by
  have lo : Subobject.mk f ≤ Subobject.mk (sat (pr y)).arrow := by
    rw [Subobject.mk_arrow, ← imageSubobject_mono, (saturated_sat _).le_iff,e,
      h.lo.primal.liftCut_sat]
    exact le
  let f' := Subobject.ofMkLEMk _ _ lo
  have zero : f' ≫ (sat (pr z)).gradeπ (sat (pr y)) = 0 :=
    s.hom_eq_zero h.slopes (f' ≫ (sat (pr z)).gradeπ (sat (pr y)))
  change pr x ≤ pr z
  rw [← e, ← h.hi.primal.liftCut_sat, ← (saturated_sat _).le_iff,
    ← Subobject.kernel_proj (sat (pr z)),Subobject.image_le_kernel_iff,← Subobject.ofMkLEMk_comp lo,
    Category.assoc,← Subobject.gradeπ_gradeι,← Category.assoc,zero,zero_comp]

variable (P : Pad A m) (S : Frame m W)

private lemma part [TensorSlope A] (n : ℕ) {x : Cut W} {d} (hx : Ceiling d x) :
    ∃ (Y : A.C) (f : Y ⟶ (P.piece S n).obj), Mono f ∧ SlopesGE Y (-d) ∧
      pushCut f ⊤ = pr (P.sample S n x) := by
  let g := (sat (pr x)).arrow ≫ proj S n
  have hy : SlopesGE (image g) (-d) :=
    ((ceiling_sat hx.rat).mp hx).of_epi (factorThruImage g)
  have hit : pushCut (image.ι g) ⊤ = pr (sift S n x) := by
    rw [pushCut,Subobject.push_top,← liftCut_image,imageSubobject_mono]
    change liftCut (imageSubobject ((sat (pr x)).arrow ≫ proj S n)) = _
    rw [Subobject.image_comp,imageSubobject_mono,Subobject.mk_arrow,liftCut_push,
      hx.rat.primal.liftCut_sat]
    rfl
  have := Bundle.of_mono (image.ι g) inferInstance
  have eq : pushCut (image.ι g ▷ (P.band n).obj) ⊤ =
      pr (sift S n x) ⊗ₖ (⊤ : H.Cut (P.band n).obj) := by
    rw [← tensorCut_top_top,pushCut_whiskerRight,hit]
  refine ⟨_,image.ι g ▷ (P.band n).obj,
    inferInstanceAs (Mono (image.ι g ▷ (P.band n).obj)), ?_, eq⟩
  simpa only [add_zero] using hy.tensor (semistable_zero (P.band n).obj).ge

lemma ceiling [FrameCompat A] (r : Stock A) (x : Series W) {d y z}
    (hx : ∀ n, Ceiling d (x n)) (h : UpperPart d y z)
    (le : y ≤ P.keep S r x) : z ≤ P.keep S r x := by
  have := FrameCompat.tensorSlope A
  choose Y f monoF slope hit using fun n => P.part S n (hx n)
  have hi (n) : SlopesLE (Y n) 0 := (semistable_zero _).le.of_mono (f n)
  let F : Batch A := {
    rep i := Y i.down
    bundle _ := Bundle.of_mono (f _) inferInstance
    bound := (P.batch S).bound.imp fun _ hb => hb.mono
      (fun i hi => (mass_le_of_mono (f i.down)).trans hi)
    h0 := .of_zero (-0) (tendsto_const_nhds.congr fun _ => (hi _).H0_zero.symm)
    h1 := .of_zero _ (tendsto_const_nhds.congr fun _ => (slope _).H1_zero.symm)
  }
  let w : F ⟶ P.batch S := ⟨fun i => f i.down⟩
  have s : SlopesGE (r.F.obj F) (-d) :=
    tendsto_nhds_unique (r.tendsto_H1 F _)
      (tendsto_const_nhds.congr fun _ => (slope _).H1_zero.symm)
  have := r.mono_map w (.of_forall fun _ => monoF _)
  have eq : pushCut (r.F.map w) ⊤ = pr (P.keep S r x) := by
    rw [← r.cut_top, ← r.cut_pushCut]
    exact r.cut_congr _ (.of_forall fun _ => hit _)
  exact propagate h s (r.F.map w) (by rwa [liftCut_image, ← Subobject.push_top]) le

/-! ## Realizing comparison with an amplified neutral -/

@[instance_reducible] private def passive (k : Series V) (n : ℕ) : A.C :=
  (sat (pr (k n)) : A.C) ⊗ (P.band n).obj

private lemma cold_part (k : Series V) (n : ℕ) (h : Ratl (k n)) :
    mass (P.passive k n) = cod (k n) / m n ∧
    H0 (P.passive k n) 0 = 0 ∧ H1 (P.passive k n) 0 = cost (k n) / m n := by
  have hi := (semistable_zero _).le.of_mono ((sat (pr (k n))).arrow ▷ (P.band n).obj)
  unfold SlopesLE at hi
  rw [neg_zero] at hi
  unfold passive
  refine ⟨?_,hi,?_⟩
  · rw [mass_tensor,mass_eq,h.primal.mass_sat,cod_pr,div_eq_mul_inv]
  · rw [H1,hi,chi,zero_mul,add_zero,deg_tensor,mass_eq,
      deg_eq_zero (P.band n).obj,mul_zero,zero_add,div_eq_mul_inv,
      zero_sub, ← neg_mul]
    rfl

private def attach (f : Drop W (U ⧓ V)) (k : Series V) (n : ℕ) :
    U.obj ⊗ P.passive k n ⟶ (P.piece S n).obj :=
  (α_ _ _ _).inv ≫
    ((U.obj ◁ (sat (pr (k n))).arrow) ≫ f.emb ≫ proj S n) ▷ (P.band n).obj

private lemma attach_hit (f : Drop W (U ⧓ V)) (k : Series V) (n : ℕ)
    (h : Ratl (k n)) (x : Cut U) :
    pushCut (P.attach S f k n) (pr x ⊗ₖ ⊤) = pr (P.sample S n (pre f (x ⊞ₑ k n))) := by
  have e : pushCut (sat (pr (k n))).arrow ⊤ = pr (k n) := by
    rw [pushCut,Subobject.push_top,← liftCut_image,imageSubobject_mono,Subobject.mk_arrow,
      h.primal.liftCut_sat]
  unfold attach passive piece pair
  rw [← tensorCut_top_top,pushCut_comp,pushCut_associator_inv,pushCut_whiskerRight,
    pushCut_comp,pushCut_whiskerLeft,e,pushCut_comp]
  rfl

private lemma full_rank {W V : Glass A} (q : V.obj ⟶ W.obj)
    (h : size (pushCut q ⊤) = dim V) : Mono q := by
  rw [size_pushCut,size_top,top_inf_eq,pullCut,Subobject.pull_bot,dim_mass] at h
  change mass _ - _ = _ at h
  rwa [sub_eq_self,size_eq_zero,Subobject.kernel_eq_bot_iff,mono_generic_iff] at h

lemma cover [FrameCompat A] (r : Stock A) (f : Drop W (U ⧓ V)) (k : Series V)
    (cheap : Cheap m k)
    (unit : m.Goes (fun n => cod (k n)) 1)
    (fill : cod (P.keep S r (fun n => pre f (⊥ ⊞ₑ k n))) = dim U) :
    ∃ B : Amp U r.arith, ∃ d : Drop (P.box S r) B.room,
      ∀ x, pre d (B.view x) = P.keep S r (fun n => pre f (x ⊞ₑ k n)) := by
  have c n := P.cold_part k n (cheap.rat n)
  let Y (i : Idx.{v}) := P.passive k i.down
  have hm : Tendsto (fun i => mass (Y i)) uf (𝓝 1) :=
    tendsto_uf.mpr (unit.lim.congr fun n => (c n).1.symm)
  have h0 : Tendsto (fun i => H0 (Y i) 0) uf (𝓝 0) :=
    tendsto_const_nhds.congr fun i => (c i.down).2.1.symm
  have h1 : Tendsto (fun i => H1 (Y i) 0) uf (𝓝 0) :=
    tendsto_uf.mpr (cheap.cheap.lim.congr fun n => (c n).2.2.symm)
  let K : Cooler r := {
    cold := ⟨Y,fun i => by unfold Y passive; infer_instance,
      ⟨2,hm.eventually (ge_mem_nhds one_lt_two)⟩, .of_zero _ h0, .of_zero _ h1⟩
    cool := r.neutral_of_tendsto _ h0 h1
    unit := tendsto_nhds_unique (r.tendsto_mass _) hm
  }
  let g : K.fam U.obj ⟶ P.batch S := ⟨fun i => P.attach S f k i.down⟩
  let B := K.amp U
  let q : B.room.obj ⟶ (P.box S r).obj := r.F.map g
  have eq (x) : pushCut q (pr (B.view x)) = pr (P.keep S r (fun n => pre f (x ⊞ₑ k n))) :=
    (r.cut_pushCut g (fun i => pr x ⊗ₖ ⊤)).symm.trans
      (r.cut_congr _ (.of_forall fun i => P.attach_hit S f k _ (cheap.rat _) x))
  have qm : Mono q := by
    apply full_rank q
    rw [show ⊤ = pr (B.view ⊥) by rw [B.full]; rfl,eq, ← cod_pr, fill]
    simpa [B.full] using (B.view.cod_eq ⊥).symm
  exact ⟨B,⟨q⟩,eq⟩

end Pad

structure Sizes (A : Arith) where
  glass (a : ℝ) (h : 0 < a) : Glass A
  size (a h) : mass (glass a h).obj = a

def Sizes.pad (w : Sizes A) : (m : Scale) → Pad A m
  | .atom f h => ⟨fun n => w.glass _ (inv_pos.mpr (h n)),fun _ => w.size ..⟩
  | .pair m k => ⟨fun n => (w.pad m).band n ⧓ (w.pad k).band n, fun n =>
      (mass_tensor ((w.pad m).band n).obj _).trans
        (by rw [Pad.mass_eq,Pad.mass_eq,← mul_inv];rfl)⟩

theorem gigs [FrameCompat A] (w : Sizes A) : Nonempty (Gigs A) := by
  obtain ⟨r⟩ : Nonempty (Stock A) := exists_receipt ..
  exact ⟨{
    limit := r.arith
    carrier S := (w.pad _).box S r
    res S := (w.pad _).keep S r
    res_bot S := (w.pad _).bot S r
    res_top S := (w.pad _).top S r
    res_inf S := (w.pad _).inf S r
    size_res S := (w.pad _).size_go S r
    cost_res S := (w.pad _).bill S r
    ceiling_res S x := (w.pad _).ceiling S r x
    realize_drop f := (w.pad _).drop _ r _ f
    cover S := (w.pad _).cover S r
  }⟩

end BSD.P2.Edges.Opp.Boost

end OAI.NumberTheory.BirchSwinnertonDyer
