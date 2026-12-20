module

public import OAI.NumberTheory.BSD.C07.Payload.Insert
public import OAI.NumberTheory.BSD.C12.Test.Subst
public import OAI.NumberTheory.BSD.C07.Pair.Plus.VoiceBuild
public import OAI.NumberTheory.BSD.C06.LexCut.Change

/-!
# Comparing mixed entries via a lens

Identify one section system, restricted (`change`) to a pair of axes,
with another tensored with a spectator. It suffices to give isomorphisms
on a tail of diagonal pairs respecting steps. Gives mixed-entry
comparison, also for corresponding cuts.
-/

public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj
open OAI.NumberTheory.RankCircuits.EC (Geo)

set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C07

local notation "v" => vAxis Color.E
local notation "z" => hAxis Color.E

namespace Portrait

theorem wt_sub_left (d d' r : ℚ) : wt d r - wt d' r = (v).w (d - d') := by
  rw [wt, wt, add_sub_add_right_eq_sub]
  exact (sub_smul ..).symm

theorem wt_sub_right (d r r' : ℚ) : wt d r - wt d r' = (z).w (r - r') := by
  rw [wt, wt, add_sub_add_left_eq_sub]
  exact (sub_smul ..).symm

theorem grid_wt (d₀ r₀ : ℚ) :
    IsGrid J {Θ | ∃ d r, d₀ ≤ d ∧ r₀ ≤ r ∧ wt d r = Θ} where
  nonempty := ⟨_, d₀, r₀, le_rfl, le_rfl, rfl⟩
  valid := by rintro _ ⟨_, _, _, _, rfl⟩; exact wt_good ..
  step := by
    rintro _ i ⟨d, r, hd, hr, rfl⟩ hi
    simp only [J, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl|rfl
    · refine ⟨d+2, r, hd.trans (le_add_of_nonneg_right zero_le_two), hr, ?_⟩
      rw [← sub_eq_iff_eq_add', wt_sub_left, add_sub_cancel_left]
      rw [Axis.w, two_smul, two_smul]
    · refine ⟨d, r+2, hd, hr.trans (le_add_of_nonneg_right zero_le_two), ?_⟩
      rw [← sub_eq_iff_eq_add', wt_sub_right, add_sub_cancel_left]
      rw [Axis.w, two_smul, two_smul]

end Portrait

namespace Lens

open Portrait (wt wt_good)

variable {C : Stage} [C.Tensor] {J : Scope} {E : Geo}

structure Comparison (L : Lens J)
    (F : LexMod (widthChart E J) C) (G : LexMod (widthChart E Portrait.J) C)
    (K : C.Obj) (d₀ r₀ : ℚ) where
  iso {d r} (hd : d₀ ≤ d) (hr : r₀ ≤ r) :
    F.eval (L.insert.wt (wt d r)) ≅ₒ G.eval (wt d r) ⊗ₒ K
  vert {d d' r} (hd : d₀ ≤ d) (hd' : d₀ ≤ d') (hr : r₀ ≤ r)
      {s} (hs : s ∈ marks E ((v).w (d' - d))) :
    (iso hd' hr).hom ∘ₒ F.act _ _ (pullM L.insert.A s) =
      G.act _ _ s ⊗ₕ K.id ∘ₒ (iso hd hr).hom
  horiz {d r r'} (hd : d₀ ≤ d) (hr : r₀ ≤ r) (hr' : r₀ ≤ r')
      {s} (hs : s ∈ marks E ((z).w (r' - r))) :
    (iso hd hr').hom ∘ₒ F.act _ _ (pullM L.insert.A s) =
      G.act _ _ s ⊗ₕ K.id ∘ₒ (iso hd hr).hom

variable [C.TensorFlat] [AG.stage.GradeAPI]
variable {L : Lens J} {F : LexMod (widthChart E J) C}
variable {G : LexMod (widthChart E Portrait.J) C} {K : C.Obj} {d₀ r₀ : ℚ}

theorem Comparison.compare [AG.EncodeAPI] [VoiceBuildAPI]
    (c : L.Comparison F G K d₀ r₀) :
    ∃ e : (F.change L.insert).Iso (G.push K.tensRight),
      ∀ {d r} (hd : d₀ ≤ d) (hr : r₀ ≤ r), e.hom.eval (wt d r) = (c.iso hd hr).hom := by
  have det : Duet.Detector v z (Set.Ici d₀) (Set.Ici r₀) :=
    Duet.detector rfl rfl vAxis_ne_hAxis
      (Set.nonempty_Ici ..) (isUpperSet_Ici _) (Set.nonempty_Ici ..) (isUpperSet_Ici _)
  let f (d r : ℚ) : (F.change L.insert).eval (wt d r) ⟶ₒ
      (G.push K.tensRight).eval (wt d r) :=
    if h : d₀ ≤ d ∧ r₀ ≤ r then (c.iso h.1 h.2).hom else 0
  have eqn {d r} (hd : d₀ ≤ d) (hr : r₀ ≤ r) : f d r = (c.iso hd hr).hom :=
    dite_eq_left ⟨hd,hr⟩
  have inter : ((F.change L.insert).duet v z).Intertwines
      ((G.push K.tensRight).duet v z) E v z (Set.Ici d₀) (Set.Ici r₀) f := by
    constructor
    · intro r hr d hd d' hd' s hs
      change f d' r ∘ₒ (F.change L.insert).act (wt d r) (wt d' r) s =
        (G.push K.tensRight).act (wt d r) (wt d' r) s ∘ₒ f d r
      rw [eqn hd hr, eqn hd' hr,
        F.change_act _ (wt_good ..) (wt_good ..) (by rwa [Portrait.wt_sub_left])]
      exact c.vert hd hd' hr hs
    · intro d hd r hr r' hr' s hs
      change f d r' ∘ₒ (F.change L.insert).act (wt d r) (wt d r') s =
        (G.push K.tensRight).act (wt d r) (wt d r') s ∘ₒ f d r
      rw [eqn hd hr, eqn hd hr',
        F.change_act _ (wt_good ..) (wt_good ..) (by rwa [Portrait.wt_sub_right])]
      exact c.horiz hd hr hr' hs
  obtain ⟨e, he⟩ := det.iso inter (fun d hd r hr => by
    change Function.Bijective (f d r)
    rw [eqn hd hr]
    exact Iso.bijective _)
  exact ⟨e, fun hd hr => (he _ hd _ hr).trans (eqn hd hr)⟩

variable {X : F.Cut} {Y : G.Cut}

@[expose] def Comparison.Matches (c : L.Comparison F G K d₀ r₀)
    (X : F.Cut) (Y : G.Cut) : Prop :=
  ∀ {d r} (hd : d₀ ≤ d) (hr : r₀ ≤ r),
    (c.iso hd hr).cut (X.eval (L.insert.wt (wt d r))) =
      K.tensRight.cut (Y.eval (wt d r))

theorem Comparison.Matches.compare [AG.EncodeAPI] [AG.stage.SetupAPI] [VoiceBuildAPI]
    {c : L.Comparison F G K d₀ r₀} (h : c.Matches X Y) :
    Nonempty ((X.sub.change L.insert).Iso (Y.sub.push K.tensRight)) := by
  obtain ⟨e, he⟩ := c.compare
  have hc : e.cut (X.change L.insert) = Y.push K.tensRight := by
    apply LexMod.Cut.eq_of_grid (Portrait.grid_wt d₀ r₀)
    rintro _ ⟨d, r, hd, hr, rfl⟩
    have hi : e.eval (wt d r) = c.iso hd hr :=
      Iso.ext (fun x => DFunLike.congr_fun (he hd hr) x)
    rw [e.cut_eval, hi]
    exact h hd hr
  exact ⟨(e.sub _ _ hc).trans (Y.pushSubIso K.tensRight).symm⟩

theorem entry_of_iso [C.TensorVol] [Probes.API] [Probes.SubstAPI]
    {P : Probes E C} {k : C.KLin Kalg} (L : Lens J) (hp : P.Good k)
    {Θ : Width} (hw : GoodWidthIn Portrait.J Θ)
    (lin : F.IsLinear k.toScalars) (hf : F.Good (L.insert.wt Θ))
    (hg : G.Regular k)
    (he : Nonempty ((F.change L.insert).Iso (G.push K.tensRight))) :
    (P.H F (L.insert.wt Θ)).entry L.y L.z = K.vol • (P.H G Θ).entry v z := by
  have hc := hf.changeGood_diag L.insert hw (fun _ => L.pull_diag)
  have hr : (F.change L.insert).Regular k :=
    ⟨lin.pre (L.insert.isLinear_pre E), hc.change_good.hasGood⟩
  have h := hp.H_change lin hc hw Portrait.v_mem Portrait.h_mem rfl rfl
  obtain ⟨e⟩ := he
  rw [← Axis.row_vecMul, ← Axis.row_vecMul, L.pull_row_v, L.pull_row_h,
    Axis.toQ_row, Axis.toQ_row, hp.api.H_iso e hr, hp.api.H_tensRight hg] at h
  rw [QPair.entry, QPair.smul_apply] at h
  exact h.symm

end Lens
end OAI.NumberTheory.BSD.C07
