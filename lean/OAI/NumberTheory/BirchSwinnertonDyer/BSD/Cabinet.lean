module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Native
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.PF.Layer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Box.Slices
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.SpectatorPlain
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Title
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.StudioPrice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Box.Slim
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Filtered

/-!
# Slot tests for physical rectangle moves
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P5.PF
open P2 P4

variable {C : Context}

/-- Uniform coefficient in the comparison estimate (independent
of final root width). -/
def scale (C : Context) (D : C.R.Rect) (J : Type) [Fintype J] :=
  8 * Fintype.card J * D.capacity / C.R.b^2

lemma scale_nn (D : C.R.Rect) (J : Type) [Fintype J] : 0 ≤ scale C D J := by
  have := D.capacity_nonneg
  unfold scale
  positivity

end BSD.P5.PF


namespace BSD.P3.Raw.Cabin
open SharedCat P2 P4 P5 PF

variable {C : Context} (b : Cabin C) (M : ModuleCat.{0} ℤ)
variable {D E F : C.R.Rect} {i : ℝ} {K G : Cut Pole}

def slab (D : C.R.Rect) : Tw b.I :=
  Twist.rectangle fun j => D (b.k j)

structure Seated (D : C.R.Rect) : Prop where
  live : D.live ⊆ b.range
  width (j) : 0 ≤ (D j).width

def fee : ℝ := Real.log (Nat.card M) / C.R.b ^ Fintype.card b.I

lemma logNN [Finite M] : 0 ≤ Real.log (Nat.card M) :=
  Real.log_nonneg (by exact_mod_cast Nat.card_pos (α:=M))

lemma studioDesk [Finite M] : Desk (b.studio M) (b.fee M) :=
  ⟨C.R.studio_priced _ _,div_nonneg (logNN M) (pow_nonneg C.R.b_pos.le _),C.R.studio_isSheaf ..⟩


lemma slab_mono : Monotone b.slab :=
  fun _ _ h => (Twist.rectangle_le_rectangle ..).mpr (fun _ => h _)

lemma slab_null (D) : (b.slab D).Null := by simp [slab,Twist.Null]

lemma slab_width (D) (hi : i ∈ b.range) : (b.slab D).width (b.axis i) = (D i).width := by
  simp [slab,b.k_axis hi]

lemma slab_add (hi : i ∈ b.range) (r : Box.Rise i K D E) :
    b.slab E = b.slab D + Twist.unary (b.axis i) K.val := by
  refine Twist.ext (funext fun j => ?_) (by simp [slab])
  obtain rfl|n := eq_or_ne j (b.axis i)
  · simp [slab,b.k_axis hi,r.on_axis]
  · have : b.k j ≠ i := ne_of_apply_ne b.axis (by simpa)
    simp [slab,n,r.off _ this]

lemma slab_sub (hi : i ∈ b.range) (r : Box.Rise i K D E) :
    b.slab D = b.slab E - (unaryCut (b.axis i) K).val := by simp [b.slab_add hi r]

lemma engrave_slab (h : D.live ⊆ b.range) : b.engrave (b.slab D) = LegTwist.rectangle D := by
  rw [engrave_apply, LegTwist.inflate_eq_iff, LegTwist.live_rectangle]
  exact ⟨rfl,h⟩

variable {b}
namespace Seated

lemma plain (h : b.Seated D) : C.Plain D := ⟨h.live.trans b.block.subset,h.width⟩

lemma caption (h : b.Seated D) : b.Caption ⟨[],b.slab D⟩ (C.plain D) :=
  ⟨h.plain.valid,h.live,TCell.ext rfl rfl (b.engrave_slab h.live)⟩

lemma replace (h : b.Seated D) (hi : i ∈ b.range)
    (off : ∀ j, j ≠ i → E j = D j) (nn : 0 ≤ (E i).width) :
    b.Seated E := by
  refine ⟨fun j hj => ?_,fun j => ?_⟩
  · obtain rfl|n := eq_or_ne j i
    · exact hi
    · exact h.live (fun e => hj ((off _ n).trans e))
  · obtain rfl|n := eq_or_ne j i
    · exact nn
    · rw [off _ n]; exact h.width j

lemma rise (h : b.Seated D) (hi : i ∈ b.range) (r : Box.Rise i K D E) :
    b.Seated E :=
  h.replace hi r.off ((h.width i).trans (map_rel mass (r.le i)))

lemma split (h : b.Seated E) (hi : i ∈ b.range) (s : Box.Split i E D F) :
    b.Seated D :=
  h.replace hi s.left_off s.unary.nonneg_left

end Seated

variable (b)

structure Screen where
  read {D : C.R.Rect} (h : b.Seated D) :
    (C.R.eval.obj M).obj (C.specs.obj D) ⟶ Alcove (b.studio M) (b.slab D)
  [isIso {D : C.R.Rect} (h : b.Seated D) : IsIso (read h)]
  inc {D E : C.R.Rect} (h : b.Seated D) (k : b.Seated E) (j : D ≤ E) :
    (C.R.eval.obj M).map (Box.inc C.specs j) ≫ read k =
    read h ≫ up _ (b.slab_mono j)

attribute [instance] Screen.isIso
attribute [reassoc] Screen.inc

variable {b M}

namespace Screen
variable (S : b.Screen M)

lemma edge {i} (hi : i ∈ b.range) (s : Box.Split i E D F)
    (r : Box.Rise i K D E) (he : b.Seated E) :
    From (b.slab E - (unaryCut (b.axis i) K).val)
      ((C.R.eval.obj M).map (Box.inc C.specs s.left) ≫ S.read he) := by
  rw [← b.slab_sub hi r,S.inc (he.split hi s)]
  exact .of_up ..

lemma peer (hi : i ∈ b.range) (s : Box.Split i E D F)
    (r : Box.Rise i K F E) (he : b.Seated E) :
    From (b.slab E - (unaryCut (b.axis i) K).val)
      ((𝟙 _ - (C.R.eval.obj M).map (s.proj C.specs) ≫
        (C.R.eval.obj M).map (Box.inc C.specs s.left)) ≫ S.read he) := by
  rw [← Functor.map_comp, ← (C.R.eval.obj M).map_id, ← s.add_proj C.specs,
    Functor.map_add, add_sub_cancel_left, Functor.map_comp, Category.assoc]
  exact (S.edge hi s.symm r he).comp _

abbrev flash (h : b.Seated D) (i : ℝ) (K : Cut Pole) :=
  S.read h ≫ atCut (b.studio M) (unaryCut (b.axis i) K) _

lemma look_iso [Finite M] (hi : i ∈ b.range) (s : Box.Slice i K G D E)
    (hd : b.Seated D) :
    IsIso (spectator (b.axis i) K (S.read hd) (b.slab_mono s.toRise.le)) :=
  (b.studioDesk M).spectator_iso _ s.sep (b.slab_null _)
    ((b.slab_width _ hi).trans s.width) _ _ (b.slab_sub hi s.toRise)

lemma look (hi : i ∈ b.range) (s : Box.Slice i K G D E)
    (hd : b.Seated D) (he : b.Seated E) :
    (C.R.eval.obj M).map (s.split.proj C.specs) ≫
      spectator (b.axis i) K (S.read hd) (b.slab_mono s.toRise.le)
      = S.flash he i K :=
  project _ _ _ _ _ _ _ (S.inc hd he s.toRise.le) (S.peer hi s.split (.lower ..) he)

end Screen

section
open Box Finset
variable (M) [Finite M]

lemma factor_bound (hi : i ∈ b.range) (r : Rise i G D E) (hd : b.Seated D)
    (v : Pair b.I) (hv : v.i = b.axis i) (K : Cut Pole) :
    v.factor K (b.fee M) (b.slab E) ≤
    Real.log (Nat.card M) * (K.val.width * D.capacity / C.R.b^2) := by
  let s := (univ.erase v.i).erase v.j
  have bp := C.R.b_pos
  have card : #s + 2 = Fintype.card b.I := by
    rw [show 2=1+1 by rfl, ← add_assoc, card_erase_add_one (by simp [v.ne]),
      card_erase_add_one (mem_univ _), card_univ]
  have h : v.others (b.slab E).width / C.R.b^#s ≤ D.capacity := by
    rw [capacity_eq D (univ.map b.k) (by simpa using hd.live), prod_map, ← prod_const,
      Pair.others, ← prod_div_distrib]
    refine le_trans ?_ (prod_le_prod_of_subset_of_one_le₀ (subset_univ s) (by intros; exact ratio_nonneg ..)
      (by intros; exact ratio_sup_one _))
    apply prod_le_prod₀
    · intros; exact div_nonneg (le_max_right ..) bp.le
    intro x hx
    have n : x ≠ b.axis i := hv ▸ (mem_erase.mp (mem_erase.mp hx).2).1
    rw [b.slab_add hi r, ← C.R.mass_ref]
    simpa [n, slab, ratio] using
      ratio_mono (r:=C.R.ref) (show D (b.k x) ≤ D (b.k x) ⊔ C.R.ref from le_sup_left)

  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h
      (show 0 ≤ K.val.width from map_nonneg mass K.property)) (sq_nonneg _))
      (logNN M))
  rw [Pair.factor, fee, Pole.mass_eq_width, ← card, pow_add]
  exact le_of_eq (by ring)
end


open Box

variable {J : Type} {v : Panel ℝ J}

/-- All axes present. -/
structure Housed (b : Cabin C) (v : Panel ℝ J) : Prop where
  i : v.i ∈ b.range
  j : ∀ x, v.j x ∈ b.range

abbrev Housed.panel (h : b.Housed v) : Panel b.I J :=
  ⟨b.axis v.i, fun x => b.axis (v.j x), fun x e => v.ne x (b.axis_inj (h.j x) h.i e)⟩

namespace Screen
variable (S : b.Screen M)

/-- One raw move tests as prescribed. -/
def Plays (h : b.Housed v) (hf : b.Seated F)
    (K : Cut Pole) (x : J) (t : Plan) (q : End (C.specs.obj F)) : Prop :=
  Runs (h.panel.pair x) t (S.flash hf v.i K) ((C.R.eval.obj M).map q ≫ S.flash hf v.i K)

variable [Fintype J] [Finite M] {s : J → Plan} {g : J → Bill}

theorem shows (h : b.Housed v) (hd : b.Seated D)
    (f : ∀ x, Funded (s x) (g x) (D (v.j x)).width)
    (r : Rise v.i (total g) D E) :
    ∃ z : (C.R.eval.obj M).obj (C.specs.obj D) ⟶ (C.R.eval.obj M).obj (C.specs.obj E),
    ∀ {K G F} {t : J → Plan} {u} (slice : Slice v.i K G F E)
      (hf : b.Seated F) (q : J → End (C.specs.obj F)),
      (∀ x, (g x).Fresh K) →
      (∀ x, Plan.Near K (s x) (t x) u) →
      (∀ x, S.Plays h hf K x (t x) (q x)) →
      erk (z ≫ (C.R.eval.obj M).map (slice.split.proj C.specs) -
        (C.R.eval.obj M).map (Box.inc C.specs r.le ≫ slice.split.proj C.specs ≫ nprod Finset.univ q))
        ≤ ENNReal.ofReal (Real.log (Nat.card M) * (PF.scale C D J * (K.val.width * u))) := by
  have he := hd.rise h.i r
  have ff (x : J) : Funded (s x) (g x) ((b.slab D).width (h.panel.j x)) := by
    change Funded _ _ ((b.slab D).width (b.axis _))
    rw [b.slab_width D (h.j x)]; exact f x
  obtain ⟨z,p⟩ := (b.studioDesk M).launch h.panel (S.read he) _ (S.read hd) (b.slab_null _) ff
    (b.slab_mono r.le) (b.slab_add h.i r) (S.inc hd he r.le)

  refine ⟨z,?_⟩
  intro K G F t u slice hf q fresh near play
  let L := Real.log (Nat.card M) * (K.val.width * D.capacity / C.R.b^2) * (8*u)
  have cap (x : J) : (h.panel.pair x).factor K (b.fee M) (b.slab E) * (8*u) ≤ L :=
    mul_le_mul_of_nonneg_right (factor_bound M h.i r hd _ rfl _)
      (mul_nonneg (by norm_num) (near x).pad.nn)
  have := S.look_iso h.i slice hf
  have eq : (C.R.eval.obj M).map (nprod Finset.univ q) =
      nprod (M := End _) Finset.univ (fun x => (C.R.eval.obj M).map (q x)) :=
    map_nprod ((C.R.eval.obj M).mapEndRingHom _) _ q
  rw [Functor.map_comp,Functor.map_comp,eq]
  apply ((b.studioDesk M).observe p fresh near cap _ _ (by infer_instance)
    (S.look h.i slice hf he) _ (fun x => stage (play x) _)).trans
  apply ENNReal.ofReal_le_ofReal
  exact le_of_eq (by unfold L PF.scale; ring)

end Screen
end BSD.P3.Raw.Cabin

end OAI.NumberTheory.BirchSwinnertonDyer
