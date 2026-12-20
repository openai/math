module
public import OAI.NumberTheory.EllipticRank.SAM.Port
public import OAI.NumberTheory.EllipticRank.XTR.Metric
public import OAI.NumberTheory.RankCircuits.Flags.Via

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}

open Flag
variable {X : C.Obj} {f : X ⟶ₕ V} {F H : X.Flag}

theorem feed_within (f : X ⟶ₕ V) (h : F.Within 0 1) : (F.feed f 0).Within 0 1 where
  low t := by simp [cut_zero,t]
  high t := by simp [h.high t,cut_zero,not_le.mpr (zero_lt_one.trans t)]

theorem feed_moment (mono : f.Injective) (h : F.Within 0 1) (U : X.Sub) :
    (F.feed f 0).moment (f.image U) = F.moment U := by
  unfold moment
  layer t
  simp only [cut_feed,cut_zero]
  split
  · simp [h.low ‹_›]
  · rw [sup_bot_eq,←f.image_inf_preimage,mono.preimage_image,mono.dim_image]; simp

theorem feed_pair (mono : f.Injective) (h : F.Within 0 1) (k : H.Within 0 1) :
    (F.feed f 0).pair (H.feed f 0) = F.pair H := by
  unfold pair
  layer t
  simp only [cut_feed,cut_zero]
  split
  · simp [h.low ‹_›]
  · simp [feed_moment mono k]

theorem feed_sq (mono : f.Injective) (h : F.Within 0 1) (k : H.Within 0 1) :
    (F.feed f 0).d (H.feed f 0)^2 = F.d H^2 := by
  rw [d_sq_pair,d_sq_pair,feed_pair mono h h,feed_pair mono k k,feed_pair mono h k]

def Embeds (X V : C.Obj) := ∃ f : X ⟶ₕ V, f.Injective

theorem Embeds.trans {Y : C.Obj} (a : Embeds X Y) (b : Embeds Y V) : Embeds X V :=
  let ⟨_,h⟩ := a; let ⟨_,k⟩ := b; ⟨_,k.comp h⟩

theorem Embeds.dim (a : Embeds X V) : X.dim ≤ V.dim :=
  let ⟨f,h⟩ := a; h.rank ▸ f.rank_le_right

variable {d : G.R} {I J : NSA.Obj.{0}}
variable [Testable I] [Testable J] [Nonempty I] [Nonempty J]

theorem Embeds.vol (a : Embeds X V) (m : V.dim ≼ₐ[d] 1) : X.dim ≼ₐ[d] 1 := by
  trop only [m,a.dim,X.dim_nonneg]

/-- Expansion restricts to an embedded object (extend flags by zero
outside, preserving distance). -/
theorem Expands.base {p : Net I J} (e : Expands d V p) (a : Embeds X V) : Expands d X p := by
  obtain ⟨f,h⟩ := a
  intro F l v
  simpa only [variance,edge,feed_sq h (v _) (v _)] using
    e (fun i => (F i).feed f 0) (by legal) (fun i => feed_within f (v i))

end OAI.NumberTheory.EllipticRank.SAM
