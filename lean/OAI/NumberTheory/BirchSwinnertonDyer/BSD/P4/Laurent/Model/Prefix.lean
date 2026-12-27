module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Edge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Laurent.Model.Principal

/-!
# High poles in the Laurent sequence

For a cutoff (`Edge`) high, specifying integral depths k on all
open places and exactly matching on closed places:

* `Model.frontSplit`: embed sections into Γ; complementary
  projection is to the LA heads (read principal parts).
* `Model.tailSplit`: sections expand into the tails of LA; quotient
  is Y itself. See `Edge` for the sequence maps
  `Model.tailIn`, `Model.tailOut`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound BSD.Depth BSD.Depth.DSeq
open BSD.P4.Wide

universe v w
variable {C : Type w} [Category.{v} C] [Preadditive C]
  [∀ a b : C, TopologicalSpace (a ⟶ b)] [BSD.IsTopCat C]
variable {V : Type}

namespace BSD.P4.Laurent.Model

theorem charter : Nonempty (Charter V C) := by
  exact principal_charter

section

variable {X : Wide V C} {c : X.Coords} {s : Finset V} {a b : Pole V}
variable (M : Model c s a) (F : X.Frame) {k : s → ℤ}
variable (e : M.Edge b k)

/-- High exact sequence in Γ. -/
def frontSplit :
    Splitting (M.embed e.high e.covers) (M.principal k) :=
  (Classical.choice charter).split M F e

/-- Clear principal parts by subtracting a meromorphic column. -/
def clearFront (e : M.Edge b k) : X.LA s ⟶ X.LA s :=
  𝟙 _ - (X.LA s).proj _ ≫ (M.frontSplit F e).s ≫ M.incl

@[reassoc] theorem incl_clearFront :
    M.incl ≫ M.clearFront F e =
    (M.frontSplit F e).r ≫ c.expandAll s e.high := by
  rw [clearFront,Preadditive.comp_sub,Category.comp_id, ← Category.assoc]
  apply sub_eq_of_eq_add
  rw [← M.embed_incl e.high e.covers]
  exact ((M.frontSplit F e).out M.incl).symm

@[reassoc] theorem clearFront_proj :
    M.clearFront F e ≫ M.proj = M.proj := by
  simp [clearFront,Preadditive.sub_comp]

@[reassoc] theorem here_clearFront :
    (X.LA s).incl (M.here k) ≫ M.clearFront F e = (X.LA s).incl (M.here k) := by
  simp [clearFront,Preadditive.comp_sub,M.here_before_assoc]

@[reassoc] theorem clearFront_before :
    M.clearFront F e ≫ (X.LA s).proj (M.before k) = 0 := by
  rw [clearFront,Preadditive.sub_comp,Category.id_comp,Category.assoc,Category.assoc,
    ← principal, (M.frontSplit F e).s_p, Category.comp_id, sub_self]

@[reassoc] theorem clearFront_here :
    M.clearFront F e ≫ (X.LA s).mask (M.here k) = M.clearFront F e := by
  have t := M.clearFront F e ≫= mask_add_of_compl (X.LA s) (M.here k) (M.before k)
    (fun _ => not_le.symm)
  rwa [Preadditive.comp_add,Category.comp_id,← proj_incl _ (M.before k),
    clearFront_before_assoc,Limits.zero_comp,add_zero] at t
/-- High exact sequence on Laurent tails. -/
def tailSplit : Splitting (M.tailIn e) (M.tailOut k) where
  r := (X.LA s).incl _ ≫ M.ret ≫ (M.frontSplit F e).r
  s := M.sec ≫ M.clearFront F e ≫ (X.LA s).proj _
  zero := by
    rw [tailOut,tailIn_incl_assoc]
    exact M.expand_proj e.high e.covers
  i_r := by
    rw [tailIn_incl_assoc, ← M.embed_incl e.high e.covers, Category.assoc,
      M.incl_ret_assoc,(M.frontSplit F e).i_r]
  s_p := by
    rw [tailOut,Category.assoc,Category.assoc,proj_incl_assoc,clearFront_here_assoc,
      clearFront_proj,M.sec_proj]
  total := by
    have u :
        M.ret ≫ M.incl ≫ M.clearFront F e +
        M.proj ≫ M.sec ≫ M.clearFront F e = M.clearFront F e :=
      M.splitting.out _
    rw [incl_clearFront] at u
    have v := (X.LA s).incl (M.here k) ≫= u =≫ (X.LA s).proj (M.here k)
    simp only [Preadditive.comp_add,Preadditive.add_comp,Category.assoc,
      here_clearFront_assoc,incl_proj] at v
    simpa only [tailOut,tailIn,Category.assoc] using v


lemma tailSplit_r :
    (M.tailSplit F e).r = (X.LA s).incl _ ≫ M.ret ≫ (M.frontSplit F e).r := rfl
lemma tailSplit_s :
    (M.tailSplit F e).s = M.sec ≫ M.clearFront F e ≫ (X.LA s).proj _ := rfl

@[reassoc] theorem tailSplit_r_tail (x : (X.LA s).ι) (h : M.H ≤ x.2) (i : M.here k x) :
    (M.tails k).ιCore ⟨x,i⟩ ≫ (M.tailSplit F e).r = 0 := by
  rw [tailSplit_r,ιCore_incl_assoc,M.ret_tail_assoc ⟨x,h⟩,Limits.zero_comp]

@[reassoc] theorem tailSplit_s_tail (x : (X.LA s).ι) (h : M.H ≤ x.2) (i : M.here k x) :
    (X.LA s).ιCore x ≫ M.proj ≫ (M.tailSplit F e).s = (M.tails k).ιCore ⟨x,i⟩ := by
  rw [← ιCore_incl (X.LA s) (M.here k) ⟨x,i⟩,Category.assoc, ← Category.assoc _ M.proj,
    ← tailOut]
  simpa only [M.tailSplit_r_tail_assoc F e x h i, Limits.zero_comp,zero_add] using
    (M.tailSplit F e).into ((M.tails k).ιCore ⟨x,i⟩)

@[reassoc] theorem tailSplit_s_some (x : M.tail.ι) (i : M.here k x.1) :
    M.Y.ιCore (some x) ≫ (M.tailSplit F e).s =
    coreMap (eqToHom (M.Y_some x)) ≫ (M.tails k).ιCore ⟨x.1,i⟩ := by
  rw [← M.tailSplit_s_tail F e x.1 x.2 i,M.proj_col_assoc x]
  simp

lemma tailSplit_r_drop : (M.tailSplit F e).r.Drop M.H := by
  have hz : (M.frontSplit F e).r.Drop 0 := fun _ x _ => by simpa using M.Γ_nonpos x
  simpa only [zero_add,add_zero,tailSplit_r] using
    (incl_drop (X.LA s) (M.here k)).comp (M.ret_drop.comp hz)

lemma tailIn_drop : (M.tailIn e).Drop (M.cost k) := by
  intro y _ _
  have h : -M.cost k ≤ (M.tails k).d y :=
    ((abs_le.mp (M.abs_le_cost (k := k) y.1.1)).1).trans y.2
  change ((0 : ℤ) : ℝ) - _ ≤ _
  exact_mod_cast (show 0 - (M.tails k).d y ≤ M.cost k by omega)

lemma tailOut_drop (k : s → ℤ) : (M.tailOut k).Drop M.H := by
  simpa only [zero_add,tailOut] using
    (incl_drop (X.LA s) (M.here k)).comp M.proj_drop

lemma tailSplit_s_some_apply (x : M.tail.ι) (i : M.here k x.1) (y) :
    (M.tailSplit F e).s y (some x) =
    eqToHom (M.Y_some x) ≫ Mat.id (M.tails k) y ⟨x.1,i⟩ := by
  simpa using ent_congr (M.tailSplit_s_some F e x i) y ()

lemma tailSplit_s_allows {d} (hd : 0 < d) (hk : ∀ v, k v ≤ d) :
    (M.tailSplit F e).s.Allows d d := by
  rintro y (_|x) h hx
  · exact (hd.not_ge hx).elim
  · have i : M.here k x.1 := (hk _).trans hx
    rw [tailSplit_s_some_apply M F e x i] at h
    have : y = ⟨x.1,i⟩ := by_contra fun hy => h (by simp [hy])
    subst y; exact hx

lemma tailSplit_s_drop :
    (M.tailSplit F e).s.Drop (2 * (M.cost k : ℝ)) := by
  intro y x h
  have hy : -M.cost k ≤ (M.tails k).d y :=
    ((abs_le.mp (M.abs_le_cost (k := k) y.1.1)).1).trans y.2
  norm_cast
  rcases le_total (M.Y.d x) (M.cost k) with hx|hx
  · omega
  · have pos : 0 < M.cost k := M.cost_pos
    have : M.Y.d x ≤ (M.tails k).d y :=
      M.tailSplit_s_allows F e (pos.trans_le hx)
        (fun v => (abs_le.mp (M.abs_le_cost v)).2.trans hx) h le_rfl
    omega

/-- If all bounds reach sufficiently far negative, the section on
tails is simply sec. -/
@[reassoc] theorem tailSplit_s_incl (hk : ∀ v, k v ≤ -M.H) :
    (M.tailSplit F e).s ≫ (X.LA s).incl _ = M.sec := by
  have through : M.sec ≫ (X.LA s).mask (M.here k) = M.sec := by
    refine (comp_mask_eq_self_iff ..).mpr (fun y x t => ?_)
    rcases M.sec_support t with h|⟨h,_⟩
    · exact (hk _).trans (((neg_nonpos.mpr M.pos.le).trans (M.Y_nonneg x)).trans_eq h)
    · exact (hk _).trans h
  have t : M.sec ≫ M.clearFront F e = M.sec := by
    nth_rw 1 [← through]
    rw [Category.assoc,mask,Category.assoc,here_clearFront,proj_incl,through]
  rw [tailSplit_s,Category.assoc,Category.assoc,proj_incl,clearFront_here,t]

end
namespace Tame

variable {I J : Type} {T : TameSys C} [T.Law] {h : V → ℝ} {u : I → ℝ}
  {X : I → Wide V C} {c : ∀ i, (X i).Coords}
  {s : I → Finset V} {a b : I → Pole V}
  {M : ∀ i, Model (c i) (s i) (a i)} {F : ∀ i, (X i).Frame}
  {k : ∀ i, s i → ℤ}
  (hM : Tame T h u M) (hF : Frame.Tame T h u F) (mb : SmallPole h u b)
  (e : ∀ i, (M i).Edge (b i) (k i))

include hM hF mb

theorem frontSplit :
    Splitting.LiteralTame T u (fun i => (M i).frontSplit (F i) (e i)) :=
  (Classical.choice charter).tame hM hF mb e

theorem clearFront :
    DSeq.Tame T u (fun i => (M i).clearFront (F i) (e i)) :=
  (DSeq.Tame.id hM.LA).sub ((DSeq.Tame.proj hM.LA _).comp
    ((hM.frontSplit hF mb e).s.comp hM.incl))


theorem tailSplit :
    Splitting.LiteralTame T u (fun i => (M i).tailSplit (F i) (e i)) where
  incl := hM.tailIn mb e
  proj := hM.tailOut k
  r := (DSeq.Tame.incl hM.LA _).comp (hM.ret.comp (hM.frontSplit hF mb e).r)
  s := hM.sec.comp ((hM.clearFront hF mb e).comp (.proj hM.LA _))

end Tame
end BSD.P4.Laurent.Model

end OAI.NumberTheory.BirchSwinnertonDyer
