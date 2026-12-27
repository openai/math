module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Up.UpSat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Towers
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Entropy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Negative.Exposure
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Spools
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Valance
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Formal.Target

/-!
# Flags on completed rows

k comes from intersecting (after embedding) the tails of finite
box completion. Laurent: take unions of regular images for b
and of these deep images for k. This supplies a second camera with
formal interiors.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Set _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Absolute

open P2 SharedCat Formal
open Raw (Curr Book)
open Mobile
open scoped Cut Classical FastTower FastRoll

variable {C : P4.Context} {J : Finset ℝ} {p : Nat.Primes} {I : Type}
variable {W : Coloring}

variable {P Q : Runs I p} {D E : T I p} {τ : Prop}
open Subobject

namespace Ledger
variable (B : Ledger I p (Stop p) (Curr C))

def fog (P : Runs I p) (D : T I p) (n : ℕ) : Subobject (B.finish.obj P D) :=
  ⨆ i ∈ P.active, B.finish.ideal P D (pin i (tide p n))

lemma fog_mono : Antitone (B.fog P D) :=
  fun _ _ h => iSup₂_mono fun _ _ => B.finish.anti (pin_mono (tide_mono h))

lemma fog_push (f : B.finish.obj P D ⟶ B.finish.obj Q E) (axes : P.active ⊆ Q.active)
    (h : ∀ e, Internal P.active e →
      (B.finish.ideal P D e).push f ≤ B.finish.ideal Q E e) (n) :
    (B.fog P D n).push f ≤ B.fog Q E n := by
  simp only [fog,push_iSup]
  exact iSup₂_le fun i hi => le_iSup₂_of_le i (axes hi) (h _ (.pin hi))

end Ledger

namespace Sound
variable {B : Ledger I p (Stop p) (Curr C)} [Fintype I]
variable {c} (H : Sound B c)
include H

lemma finish_portion (hd : Good P.active D) {i} (hi : i ∈ P.active) (f : Stop p) :
    B.finish.ideal P D (pin i f) =
      B.finish.ideal P D (pin i (portion f (P.d i).1)) := by
  conv_lhs => rw [← portion_compl (P.d i).2 f]
  rw [pin_add,← Ledger.push_inc, ← Ledger.image_inc, image_eq_top_iff.mpr ?_,push_top]
  · rfl
  · exact (show ∀ {X Y : Curr C} {g : X ⟶ Y}, IsIso g → Epi g from fun _ => inferInstance)
      (H.finish_pin_off (hd.lower (.pin hi)) hi portion_on)

lemma fog_π (hd : Good P.active D) (n : ℕ) :
    B.fog P D n = kernelSubobject (B.π P D n) := by
  let bits (m : ℕ) := ⨆ i ∈ P.active, B.ideal (P.stage m) D (pin i ((P.stage n).d i))
  have t : Thread (B.tower P D) (B.fog P D n) (fun m => bits m.unop) := by
    unfold Ledger.fog
    refine Thread.iSup₂ (H.ft hd) (fun i h => ?_)
    rw [H.finish_portion hd h]
    exact H.thread_ideal hd (.pin h)
  have be {m} (h : n ≤ m) :
      kernelSubobject (B.res (P.step h).le D) = bits m :=
    H.press_kernel (P.step h) hd
  apply le_antisymm
  · rw [← pull_bot,push_le_iff_le_pull.symm]
    refine (t.proj (.op n)).trans ?_
    change bits n ≤ ⊥
    rw [← be le_rfl, Ledger.res,Ledger.tr_id,le_bot_iff,kernel_eq_bot_iff]
    infer_instance
  · refine t.le_iff.mpr ?_
    rintro ⟨m⟩
    change (kernelSubobject (B.π P D n)).push (B.π P D m) ≤ bits m
    rcases le_total n m with h|h
    · rw [← be h,push_le_iff_le_pull,← kernel_comp,B.π_step _ _ h]
    · rw [← B.π_step _ _ h,push_comp, show (kernelSubobject (B.π P D n)).push _ = ⊥ by
        rw [push_eq_bot_iff], push_bot]
      exact bot_le

end Sound

/-! ## Deep and bounded rows -/

attribute [local instance] IsCofiltered.isConnected

lemma cap_exists {ι : Type} [Preorder ι] [IsCofiltered ι]
    {X : Curr C} {S : ι → Subobject X} (h : Monotone S) :
    ∃ U, Meet U (fun i => (S i).fmap (incl C)) :=
  exists_meet_mapped Ind.yoneda Pro.const h

lemma Meet.cast {ι : Type} [Preorder ι] [IsCofiltered ι]
    {X Y : Curr C} {S : ι → Subobject X} (h : Monotone S)
    {U} (m : Meet U (fun i => (S i).fmap (incl C))) (f : X ⟶ Y) :
    Meet (U.push ((incl C).map f)) (fun i => ((S i).push f).fmap (incl C)) :=
  m.push_mapped _ _ h f

namespace Ledger

variable (B : Ledger I p (Stop p) (Curr C))

def mist (P : Runs I p) (D : T I p) :=
  (cap_exists (B.fog_mono (P := P) (D := D)).dual_left).choose

lemma mist_meet :
    Meet (B.mist P D) (fun n => (B.fog P D n).fmap (incl C)) :=
  (cap_exists (B.fog_mono (P := P) (D := D)).dual_left).choose_spec

lemma mist_cast {Y} (f : B.finish.obj P D ⟶ Y) :
    Meet ((B.mist P D).push ((incl C).map f))
      (fun n => ((B.fog P D n).push f).fmap (incl C)) :=
  Meet.cast B.fog_mono.dual_left B.mist_meet f

lemma mist_maps (f : B.finish.obj P D ⟶ B.finish.obj Q E) (axes : P.active ⊆ Q.active)
    (h : ∀ e, Internal P.active e →
      (B.finish.ideal P D e).push f ≤ B.finish.ideal Q E e) :
    (B.mist P D).push ((incl C).map f) ≤ B.mist Q E :=
  (B.mist_cast f).rel B.mist_meet fun n => ⟨n,fmap_mono _ (B.fog_push f axes h _)⟩

lemma mist_tr (h : P ≤ Q) (e : D ≤ E) :
    (B.mist P D).push ((incl C).map (B.finish.tr h e)) ≤ B.mist Q E :=
  B.mist_maps _ h.1 (fun _ _ => B.finish.forward ..)

variable [Fintype I]

lemma choose_flag (τ P D) :
    ∃ r : FTag ((incl C).obj ((B.roll τ).obj P D)),
      Join r.ks (fun n => (B.mist P _).push ((incl C).map (B.ι τ P D n))) ∧
      Join r.bs (fun n => imageSubobject ((incl C).map (B.ι τ P D n))) := by
  let jk := mergeSub_join (fun n => (B.mist P _).push ((incl C).map (B.ι τ P D n)))
  let jb := mergeSub_join (fun n => imageSubobject ((incl C).map (B.ι τ P D n)))
  refine ⟨FTag.ofSubs (jk.rel jb fun n => ⟨n,push_le_image ..⟩), ?_, ?_⟩
  · rw [FTag.ofSubs_ks]; exact jk
  · rw [FTag.ofSubs_bs]; exact jb

def flag (τ P D) : FTag ((incl C).obj ((B.roll τ).obj P D)) :=
  (B.choose_flag τ P D).choose

lemma flag_k :
    Join (B.flag τ P D).ks (fun n => (B.mist P _).push ((incl C).map (B.ι τ P D n))) :=
  (B.choose_flag τ P D).choose_spec.1

lemma flag_b :
    Join (B.flag τ P D).bs (fun n => imageSubobject ((incl C).map (B.ι τ P D n))) :=
  (B.choose_flag τ P D).choose_spec.2

lemma ks_cast {Y} (f : (B.roll τ).obj P D ⟶ Y) :
    Join ((B.flag τ P D).ks.push ((incl C).map f))
      (fun n => (B.mist P _).push ((incl C).map (B.ι τ P D n ≫ f))) := by
  simp only [Functor.map_comp,push_comp]
  exact B.flag_k.push _

lemma bs_cast {Y} (f : (B.roll τ).obj P D ⟶ Y) :
    Join ((B.flag τ P D).bs.push ((incl C).map f))
      (fun n => imageSubobject ((incl C).map (B.ι τ P D n ≫ f))) := by
  simp only [Functor.map_comp,Subobject.image_comp]
  exact B.flag_b.push _

lemma flag_maps (f : (B.roll τ).obj P D ⟶ (B.roll τ).obj Q E)
    (g : ∀ n, B.finish.obj P (Day τ P D n) ⟶ B.finish.obj Q (Day τ Q E n))
    (e : ∀ n, B.ι τ P D n ≫ f = g n ≫ B.ι τ Q E n)
    (h : ∀ n, (B.mist P _).push ((incl C).map (g n)) ≤ B.mist Q _) :
    (B.flag τ P D).Maps (B.flag τ Q E) ((incl C).map f) := by
  rw [FTag.maps_iff]
  constructor
  · refine (B.ks_cast f).rel B.flag_k (fun n => ⟨n,?_⟩)
    rw [e,(incl C).map_comp,push_comp]
    exact push_mono _ (h n)
  · refine (B.bs_cast f).rel B.flag_b (fun n => ⟨n,?_⟩)
    rw [e,(incl C).map_comp]
    exact imageSubobject_comp_le ..

lemma flag_tr (h : P ≤ Q) (e : D ≤ E) :
    (B.flag τ P D).Maps (B.flag τ Q E) ((incl C).map ((B.roll τ).tr h e)) :=
  B.flag_maps _ (fun _ => B.finish.tr h (next_tr τ h e _)) (B.ι_tr h e) (fun _ => B.mist_tr ..)

lemma flag_op (f : B.Op) :
    (B.flag τ P D).Maps (B.flag τ P D) ((incl C).map ((f.roll τ).app P D)) :=
  B.flag_maps _ (fun _ => f.finish.app _ _) (f.ι_roll τ P D)
    (fun _ => B.mist_maps _ Subset.rfl (fun _ _ => f.finish.ideal ..))

lemma bs_iso (hc : ¬ τ ∨ P.active = ∅) :
    (B.flag τ P D).bs = ⊤ := by
  have := B.start_iso hc D
  rw [← top_le_iff,
    ← image_eq_top_iff.mpr (inferInstance : (Epi ((incl C).map (B.start τ P D)))),
    start,(incl C).map_comp]
  exact (imageSubobject_comp_le ..).trans (B.flag_b.le _)

end Ledger

namespace Negative

variable [Fintype I]
variable {Z : Curr C} (N : Negative J I p τ Z)
variable (r : FTag ((incl C).obj Z)) [IsIso r.bf]

abbrev coat : N.camera.Coat r where
  row P := N.B.flag τ P N.D
  entry P := by
    change r.Maps _ ((incl C).map (N.entry P))
    rw [entry,Functor.map_comp]
    refine FTag.Maps.comp ?_ (N.B.flag_tr _ _)
    have hr := r.isZero_k_iff.mp (r.isIso_bf_iff.mp inferInstance)
    rw [FTag.maps_iff,hr,N.B.bs_iso (Or.inr rfl)]
    exact ⟨by unfold Subobject.MapsTo; rw [push_bot]; exact bot_le,le_top⟩
  fire f h := by
    change (N.B.flag ..).Maps _ ((incl C).map (N.fire f h))
    rw [fire,Functor.map_comp]
    exact (N.B.flag_op f).comp (N.B.flag_tr _ _)
  shine α :=
    N.B.flag_maps _ (fun n => N.still.beam ((N.base.good _).day τ n) α)
      (fun n => (N.still_split α n).symm)
      (fun _ => N.B.mist_maps _ Subset.rfl (fun _ => N.still.beam_push _ _))

end Negative

end BSD.P3.Absolute

end OAI.NumberTheory.BirchSwinnertonDyer
