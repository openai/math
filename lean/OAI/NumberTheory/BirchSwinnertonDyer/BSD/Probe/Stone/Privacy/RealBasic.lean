module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.Real
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Digits
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.Privacy.Space
import Mathlib.Topology.Separation.DisjointCover

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

/-!
# Real label calculus

Ball representatives and integer tightness. Scalar action.
-/

namespace BSD.Probe.Stone.Privacy

open RAb

variable {P : Probe.{0}} {B : P.Stone} {U V : P.C}
variable {q S : B.Privacy} {x y : B.RL U}

lemma RRead.of_le (hx : q.RRead x) (h : q ≤ S) : S.RRead x :=
  fun _ _ k => hx _ _ (k.anti h)

lemma RRead.sub (hx : q.RRead x) (hy : q.RRead y) : q.RRead (x-y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

lemma RRead.smul (hx : q.RRead x) (r : ℝ) : q.RRead (r • x) :=
  fun _ _ h => congrArg (r * ·) (hx _ _ h)

lemma RRead_const (q : B.Privacy) (r : ℝ) :
    q.RRead (ContinuousMap.const (B.X U) r) := fun _ _ _ => rfl

@[simp] lemma Rcls_const (q : B.Privacy) (r : ℝ) :
    q.Rcls (ContinuousMap.const (B.X U) r) = 0 :=
  (q.RRead_const r).Rcls_eq_zero

lemma RRead.sub_Rcls (h : q.RRead (x-y)) : q.Rcls x = q.Rcls y := by
  simpa [sub_eq_zero] using h.Rcls_eq_zero

lemma loc_sub_RRead (h : q.Rcls x = q.Rcls y) :
    Loc (fun a => q.RRead (B.Rpull a x - B.Rpull a y)) :=
  q.of_Rcls_eq_zero (x := x-y) (by simpa [sub_eq_zero])

lemma RGroup_iff (h : q ≤ S) :
    (S.RGroup q).part (q.Rcls x) ↔ Loc (fun a => S.RRead (B.Rpull a x)) := by
  rw [RGroup_apply]
  simp only [res_Rcls]
  refine ⟨fun hx => hx.bind ?_, fun hx => hx.mono (fun a ha => ⟨_,ha,rfl⟩)⟩
  rintro V a ⟨y,hy,e⟩
  refine (loc_sub_RRead e.symm).mono fun b hb => ?_
  have r := (hb.of_le h).add (hy.pull b)
  rw [sub_add_cancel] at r
  rwa [show B.Rpull (b ≫ a) x = B.Rpull b (B.Rpull a x) from B.Rlabels.res_comp ..]

lemma Rball_Rcls (r : ℝ) (hx : ∀ u, x u ∈ Set.Icc 0 r) :
    q.Rball r (q.Rcls x) := by
  rw [Rball_apply]
  exact .pure fun a => ⟨B.Rpull a x,
    fun u => ⟨(hx _).1,(hx _).2.trans (le_max_left ..)⟩,(q.res_Rcls a _).symm⟩

lemma loc_bounded (h : q ≤ S) {w : q.WR U} (hw : (S.RGroup q).part w)
    {r : ℝ} (hr : 0 ≤ r) (hb : q.Rball r w) :
    Loc (fun a =>
      ∃ x, S.RRead x ∧ (∀ u, x u ∈ Set.Icc 0 r) ∧ q.Rcls x = q.WR.res a w) := by
  rw [Rball_apply, max_eq_left hr] at hb
  apply hb.bind
  rintro V a ⟨x,hx,e⟩
  refine ((RGroup_iff h).mp (e.symm ▸ (S.RGroup q).part.res a hw)).mono fun b k =>
    ⟨_,k,fun u => hx _,by rw [← res_Rcls,e,q.WR.res_comp]⟩

lemma Wι_RGroup (h : q ≤ S) :
    (S.RGroup q).part.preimage q.Wι = (S.group q ℤ).part := by
  refine le_antisymm ?_ (S.Wι_le q)
  intro U z hz
  apply (S.group q ℤ).part.of_loc
  apply (q.loc_cls z).mono
  rintro V a ⟨x,e⟩
  have k := ((S.RGroup q).part.preimage q.Wι).res a hz
  rw [← e, Part.preimage_apply, Wι_cls,RGroup_iff h] at k
  rw [← e]
  apply (S.group q ℤ).part.of_loc
  exact k.mono fun b hb => by
    rw [res_cls, cls_group_iff h, ← RRead_toRL]
    exact hb

lemma Rball_zero (q : B.Privacy) : q.Rball 0 = ⊥ := by
  apply bot_unique
  intro U z hz
  rw [Rball_apply,max_self] at hz
  apply (⊥ : q.WR.Part).of_loc
  apply hz.mono
  rintro V a ⟨x,hx,e⟩
  have : x = 0 := by ext u; exact le_antisymm (hx u).2 (hx u).1
  rw [← e,this,map_zero]
  exact Part.zero _

lemma Rball_nonpos (q : B.Privacy) {r : ℝ} (hr : r ≤ 0) : q.Rball r = ⊥ := by
  rw [← Rball_zero]
  ext U z
  simp [Rball_apply,max_eq_right hr]

open Topology

/-- Approximation from below. -/
lemma RRead.approx (hx : q.RRead x) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : B.L U ℝ, q.read g ∧ ∀ u, 0 ≤ x u - g u ∧ x u - g u ≤ ε := by
  have h : {z : ℝ × ℝ | |z.1-z.2| < ε/2} ∈ nhdsSet (Set.diagonal ℝ) :=
    (isOpen_lt (continuous_fst.sub continuous_snd).abs continuous_const).mem_nhdsSet.mpr (by
      rintro ⟨x,y⟩ (rfl : x = y); simp [hε])
  obtain ⟨n,f,v,hf,hv⟩ := (q.spaceDesc x hx).exists_finite_approximation_of_mem_nhds_diagonal h
  let g := (⟨_,(IsLocallyConstant.iff_continuous f).mpr hf⟩ :
    LocallyConstant _ (Fin n)).map (fun i => v i - ε/2)
  refine ⟨_, q.read_comap_proj g, fun u => ?_⟩
  have b : |(q.spaceDesc x hx) (q.proj U u) - v (f (q.proj U u))| < ε/2 := hv _
  rw [spaceDesc_proj, abs_lt] at b
  change 0 ≤ _ - (v (f (q.proj U u)) - ε/2) ∧
    _ - (v (f (q.proj U u)) - ε/2) ≤ _
  constructor <;> linarith

lemma RRead.round (hx : q.RRead x) {r : ℝ} (hr : 1 < r) :
    ∃ z : B.L U ℤ, q.read z ∧ ∀ u, (x - B.toRL z) u ∈ Set.Icc 0 r := by
  obtain ⟨g,hg,h⟩ := hx.approx (sub_pos.mpr hr)
  refine ⟨g.map Int.floor, hg.map _, fun u => ?_⟩
  change 0 ≤ x u - ⌊g u⌋ ∧ x u - ⌊g u⌋ ≤ r
  constructor
  · exact sub_nonneg.mpr ((Int.floor_le _).trans (sub_nonneg.mp (h u).1))
  · linarith [(h u).2, Int.lt_floor_add_one (g u)]

private lemma tighten {z : B.L U ℤ} {r : ℝ}
    (h : q.RRead (B.toRL z - x)) (hx : ∀ u, x u ∈ Set.Icc 0 r) :
    (⊤ : B.Privacy).ibox q ⌊r⌋₊ (q.cls z) := by
  have k := Nat.lt_floor_add_one r
  obtain ⟨g,hg,hb⟩ := h.approx (half_pos (sub_pos.mpr k))
  let a := g.map Int.ceil
  have ha : q.cls a = 0 := (q.cls_eq_zero a).mpr (hg.map _)
  rw [← sub_zero (q.cls z), ← ha, ← map_sub]
  refine q.cls_box (read_top _) fun u => ?_
  change 0 ≤ z u - ⌈g u⌉ ∧ z u - ⌈g u⌉ ≤ (⌊r⌋₊ : ℤ)
  have h₁ : 0 ≤ z u - x u - g u := (hb u).1
  have h₂ : z u - x u - g u ≤ (⌊r⌋₊ + 1 - r)/2 := (hb u).2
  constructor
  · exact sub_nonneg.mpr (Int.ceil_le.mpr (by linarith [(hx u).1]))
  · rw [← Int.lt_add_one_iff]
    have : z u - (⌈g u⌉ : ℝ) < (⌊r⌋₊ : ℝ) + 1 := by linarith [Int.le_ceil (g u), (hx u).2]
    exact_mod_cast this

lemma Wι_ball (q : B.Privacy) (r : ℝ) :
    (q.Rball r).preimage q.Wι = (⊤ : B.Privacy).ibox q ⌊r⌋₊ := by
  let t := max r 0
  have ht : 0 ≤ t := le_max_right ..
  rw [show ⌊r⌋₊ = ⌊t⌋₊ by
    rcases le_total r 0 with h | h
    · rw [Nat.floor_of_nonpos h, show t = 0 from max_eq_right h, Nat.floor_zero]
    · rw [show t = r from max_eq_left h]]
  refine le_antisymm ?_ (box_le (fun U z _ hz => ?_))
  · intro U w hw
    rw [Part.preimage_apply,Rball_apply] at hw
    apply Part.of_loc
    apply ((q.loc_cls w).and hw).mono
    rintro V a ⟨⟨z,hz⟩,x,hx,e⟩
    rw [q.Wι.natural, ← hz,Wι_cls] at e
    rw [← hz]
    apply Part.of_loc
    exact (loc_sub_RRead e.symm).mono fun b hb => by
      rw [res_cls]
      exact tighten (x := B.Rpull b x) hb (fun u => hx _)
  · rw [Part.preimage_apply,Wι_cls,Rball_apply]
    have b (u) : (z u : ℝ) ∈ Set.Icc 0 t :=
      ⟨by exact_mod_cast (hz u).1, (show (z u : ℝ) ≤ ⌊t⌋₊ by exact_mod_cast (hz u).2).trans
        (Nat.floor_le ht)⟩
    exact .pure fun a => ⟨_,fun u => b _,(q.res_Rcls a _).symm⟩

lemma Wι_ball_group (h : q ≤ S) (r : ℝ) :
    (q.Rball r).preimage q.Wι ⊓ (S.group q ℤ).part = S.ibox q ⌊r⌋₊ := by
  rw [Wι_ball,ibox,box_inf_group h,top_inf_eq]

instance (q : B.Privacy) : Mono q.Wι := by
  rw [mono_iff]
  intro U z w e
  rw [← sub_eq_zero]
  show (⊥ : (q.W ℤ).Part) (z-w)
  have h := q.Wι_ball 0
  rw [Nat.floor_zero,ibox_zero] at h
  dsimp only at e
  rw [← h,Part.preimage_apply, q.Wι.app_sub,e,sub_self]
  exact Part.zero _

instance (S q : B.Privacy) : Mono (S.incl q) :=
  mono_of_mono_fac (S.incl_arrow q)

variable (q)

lemma WR_ext {X : P.RAb} {f g : q.WR ⟶ X}
    (h : ∀ ⦃U⦄ (x : B.RL U), f (q.Rcls x) = g (q.Rcls x)) : f = g :=
  q.Rkernel.ext h

/-- Scalar action. -/
def rsmul (r : ℝ) : q.WR ⟶ q.WR :=
  q.Rkernel.desc
    { app := fun (x : B.RL _) => q.Rcls (r • x)
      natural := fun a (x : B.RL _) => q.res_Rcls a (r • x)
      app_add := fun (x y : B.RL _) => by rw [smul_add,map_add] }
    (fun _ _ hx => (RRead.smul hx r).Rcls_eq_zero)

@[simp] lemma rsmul_Rcls (r : ℝ) (x : B.RL U) :
    q.rsmul r (q.Rcls x) = q.Rcls (r • x) :=
  q.Rkernel.desc_π ..

lemma rsmul_add (r t : ℝ) : q.rsmul (r+t) = q.rsmul r + q.rsmul t := by
  apply q.WR_ext
  intros
  simp [add_smul]

lemma rsmul_mul (r t : ℝ) : q.rsmul (r*t) = q.rsmul t ≫ q.rsmul r := by
  apply q.WR_ext
  intros
  simp [mul_smul]

@[simp] lemma rsmul_one : q.rsmul 1 = 𝟙 _ := by
  apply q.WR_ext
  simp

lemma rsmul_stable (r : ℝ) (S : B.Privacy) :
    (S.RGroup q).part ≤ (S.RGroup q).part.preimage (q.rsmul r) := by
  intro U w hw
  apply Part.of_loc
  apply ((S.RGroup_apply ..).mp hw).mono
  rintro V a ⟨x,hx,e⟩
  rw [← e,Part.preimage_apply,rsmul_Rcls]
  exact q.Rcls_mem (hx.smul r)

lemma incl_box {q S : B.Privacy} (h : q ≤ S) (r : ℝ) :
    (((q.Rball r).preimage (S.RGroup q).arrow).preimage (S.incl q)).image
      (S.group q ℤ).arrow = S.ibox q ⌊r⌋₊ := by
  rw [← Part.preimage_comp,incl_arrow,Part.preimage_comp,Part.image_preimage,inf_comm]
  exact Wι_ball_group h r

lemma incl_approx_of_round (S : B.Privacy) {r : ℝ}
    (hr : ∀ ⦃U⦄ (x : B.RL U), S.RRead x → Loc (fun {V} (a : V ⟶ U) =>
      ∃ z : B.L V ℤ, S.read z ∧ ∀ u, (B.Rpull a x - B.toRL z) u ∈ Set.Icc 0 r)) :
    ⊤ ≤ Part.image ⊤ (S.incl q) + (q.Rball r).preimage (S.RGroup q).arrow := by
  rw [← Part.image_le_image_iff (S.RGroup q).arrow,Part.image_add,Part.image_preimage,
    ← Part.image_comp,incl_arrow,Part.image_comp]
  change (S.RGroup q).part ≤ (S.group q ℤ).part.image q.Wι + ((S.RGroup q).part ⊓ q.Rball r)
  intro U w hw
  apply Part.of_loc
  apply ((S.RGroup_apply ..).mp hw).bind
  rintro V a ⟨x,hx,e⟩
  apply (hr x hx).mono
  rintro X b ⟨z,hz,h⟩
  rw [q.WR.res_comp, ← e,res_Rcls,
    show B.Rpull b x = B.toRL z + (B.Rpull b x - B.toRL z) by abel]
  rw [map_add]
  refine Part.mem_add ?_ ⟨q.Rcls_mem ((hx.pull b).sub ((S.RRead_toRL _).mpr hz)), Rball_Rcls r h⟩
  rw [← Wι_cls]
  exact Part.mem_image _ (q.cls_group hz)

lemma incl_approx (S : B.Privacy) {r : ℝ} (hr : 1 < r) :
    ⊤ ≤ Part.image ⊤ (S.incl q) + (q.Rball r).preimage (S.RGroup q).arrow :=
  q.incl_approx_of_round S (fun _ _ hx => .pure fun a => (hx.pull a).round hr)

end BSD.Probe.Stone.Privacy

end OAI.NumberTheory.BirchSwinnertonDyer
