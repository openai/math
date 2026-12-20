module

public import OAI.NumberTheory.BSD.C06.Match.MatchAPI
public import OAI.NumberTheory.BSD.C06.Match.CompactAPI
import OAI.NumberTheory.BSD.C06.Match.DescentTools
import OAI.NumberTheory.BSD.C06.Split.CellAction
import OAI.NumberTheory.BSD.C03.Sat

/-!
# Quantitative descent

We minimize cost and length over all neutral tickets, using extension
compactness. A minimizing cut self-matches over two copies of the spectator.
Apply matching with trivial conditioning to obtain a spectator-free solution.
Finally do all instances simultaneously.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.C06.Match.Pair
open ShaFiniteness Stage Obj HeckeWeil.AR AC

variable {A A' : AC} [A.Tensor] [A'.Tensor]

/-- Match after duplicating one spectator; no conditioning. -/
@[implicit_reducible] def echo (b : A.Bundle) (n : b.Neutral) (r : b.rank = 1) : Pair A where
  b := b
  c := b
  neutral_b := n
  neutral_c := n
  rank_b := r
  rank_c := r
  pool := {⊤}
  integral := by
    rintro _ rfl
    change (b ⊗ᵦ b).deg ⊤ + (b ⊗ᵦ b).deg ⊥ = _
    rw [Bundle.deg_bot, add_zero]
  e _ := ⊤
  mem_pool _ := rfl
  pos _ := by
    change 0 < len (⊤ : (b ⊗ᵦ b).Cut)
    rw [Obj.len_top]
    change 0 < (b ⊗ᵦ b).rank
    rw [Bundle.rank_tens, r, one_mul]
    exact zero_lt_one

variable (b : A.Bundle) (n : b.Neutral) (r : b.rank = 1)

theorem echo_scales : (echo b n r).Scales := by
  let p := echo b n r
  have hb : p.b.fiber.vol = 1 := r
  have hc : p.c.fiber.vol = 1 := r
  have mask (X k) : p.mask X k = ⊤ := by
    change (⊤ : p.d.Cut) ⊗ₛ ⊤ = _
    rw [Cut.top_tens_top]
  have s (k) : p.zoom.scale k = 1 := by
    change len (⊤ : (p.b.fiber ⊗ₒ p.c.fiber).Cut) = _
    rw [Obj.len_top, TensorVol.vol_tens, hb, hc, one_mul]
  change p.Scales
  constructor
  · intro X U _ _ k
    rw [compress, mask, inf_top_eq, s, one_mul, Cut.edge13, Hom.len_map_of_injective,
      Cut.edge23, Hom.len_map_of_injective, Cut.len_top_tens, hc, one_mul]
    all_goals exact Iso.injective _
  · intro X V _ _ k
    rw [compress, mask, inf_top_eq, s, one_mul, Cut.edge23, Hom.len_map_of_injective,
      Cut.len_top_tens, hb, one_mul]
    exact Iso.injective _
  · intro X Y U V _ _ _ _ k
    rw [rectMask, mask, Hom.map_top, Hom.range_eq_top.mpr (Iso.surjective _),
      inf_top_eq, Cut.len_tens, s, one_mul]

private theorem echo_inv (X U) : (echo b n r).Inv X U := by
  rintro _ rfl
  have t : (⊤ : Cell (b ⊗ᵦ b).Cut).left X.fiber = ⊤ := by
    apply Cell.ext <;> simp
  rw [t]
  exact Cell.top_preserves U

theorem echo_matched (X : A.Bundle) (V : (b ⊗ᵦ X).Cut)
    (h : V.edge13 b.fiber = V.edge23 b.fiber) :
    (echo b n r).Matched X V :=
  ⟨V, echo_inv b n r X _, echo_inv b n r X _,
    .of_eq fun k => congrArg ((echo b n r).compress X · k) h⟩

theorem Reflection.lift_cost {p : Pair A} {F : A.Map A'} [F.Monoidal]
    (d : p.Reflection F)
    (X Y : A.Bundle) (W : (X ⊗ᵦ Y).Cut) (V : (p.b ⊗ᵦ X).Cut)
    (m : p.Matched X V) :
    ∃ U, (F.bundle X).deg U = (p.b ⊗ᵦ X).deg V ∧
      dist (U ⊗ₛ ⊤) (((F.G.root X.fiber).tens (F.G.root Y.fiber)).cut W) = cost W V := by
  obtain ⟨U,rfl⟩ := (d.mem_range X V).mpr m
  refine ⟨U,(d.deg_see X U).symm,?_⟩
  rw [cost, ← d.left_pair X Y U, ← d.old_pair X Y W]
  simp only [dist_eq_d1, d1_eq,
    ((d.pair X Y).rel_cut _).gap ((d.pair X Y).rel_cut _)]

end OAI.NumberTheory.BSD.C06.Match.Pair

namespace OAI.NumberTheory.BSD.AC.Site
open C06.Match ShaFiniteness Stage Obj HeckeWeil.AR Filter

variable {S : Site} {B X Y : S.A.N.Obj}

private abbrev image (f : S.Ext) (W : (X ⊗ₒ Y).Cut) :=
  ((f.F.N.root X).tens (f.F.N.root Y)).cut W

/-- Use matching on one ticket satisfying the mirror condition.
We cross between neutral and generic cuts here. Concrete cuts (`clearCut`)
keep tensoring, the edge operations, costs and pushforward by definition. -/
private theorem descend_mirror [Api] (r : B.vol = 1)
    (W : (X ⊗ₒ Y).Cut) (V : (B ⊗ₒ X).Cut)
    (mirror : V.edge13 B = V.edge23 B)
    (h : Y.vol * cost W V ≤ W.scatter) :
    ∃ f : S.Ext, f.F.N.DescendsAt W := by
  obtain ⟨f,⟨d⟩⟩ := Api.reflects S _ (Pair.echo_scales _ (S.A.nb_neutral B) r)
  have m := Pair.echo_matched _ (S.A.nb_neutral B) r (S.A.nb X) (S.A.clearCut V)
    (congrArg S.A.clearCut mirror)
  obtain ⟨U,deg,hd⟩ := d.lift_cost (S.A.nb X) (S.A.nb Y) (S.A.clearCut W) _ m
  have clear : (f.T.A.nb (f.F.N.obj X)).Clear U :=
    ⟨f.T.A.nb_neutral _, deg.trans (S.A.clear_clearCut V).deg_zero⟩
  let U' := f.T.A.ofClearCut (f.F.N.obj X) U clear
  have cost_eq : dist (U' ⊗ₛ ⊤) (image f W) = cost W V := hd
  refine ⟨f,U',?_⟩
  rw [cost_eq, f.F.N.vol_obj, (((f.F.N.root X).tens (f.F.N.root Y)).rel_cut W).scatter]
  exact h

private theorem descendsAt_trans (f : S.Ext) (g : f.T.Ext) (W : (X ⊗ₒ Y).Cut) :
    (f.trans g).F.N.DescendsAt W ↔ g.F.N.DescendsAt (image f W) := by
  refine (AddFun.descendsAt_congr _ (g.F.monoidal_nComp f.F.toMap) W).trans ?_
  exact AddFun.descendsAt_comp (f.F.N.root X) (f.F.N.root Y) W

variable [CompactAPI]

private def Race (W : (X ⊗ₒ Y).Cut) (s t : ℝ) : Prop :=
  ∃ f : S.Ext, Entry f.F.N W s t

private theorem optimum (W : (X ⊗ₒ Y).Cut) (hne : ∃ s t, Race W s t) :
    ∃ s t, Race W s t ∧ (∀ a b, Race W a b → s ≤ a) ∧ (∀ b, Race W s b → t ≤ b) := by
  let u : Ultrafilter ℕ := Ultrafilter.of atTop
  have le : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have : UFree u := ⟨⟨id,tendsto_id.mono_left le⟩⟩
  refine minimize_pair le (Race W) hne ?_ ?_
  · rintro _ _ ⟨_,h⟩; exact h.nonneg
  · intro a b h
    choose f hf using h
    obtain ⟨g,_,_,⟨l⟩⟩ := CompactAPI.limit u f
    obtain ⟨s,t,e,l₁,l₂⟩ := limit_entry l.limit l.mono
      (fun _ hv => l.adm ⟨1, .of_forall fun i => (hv i).le⟩) hf
    exact ⟨s,t,⟨g,e⟩,l₁,l₂⟩

variable [Api]

private theorem descend_one (W : (X ⊗ₒ Y).Cut) :
    ∃ f : S.Ext, f.F.N.DescendsAt W := by
  let j := Ext.refl S
  rcases le_or_gt Y.vol 0 with hY|hY
  · refine ⟨j,⊥,?_⟩
    rw [j.F.N.vol_obj]
    exact (mul_nonpos_of_nonpos_of_nonneg hY dist_nonneg).trans dist_nonneg
  let a := S.A.scaler Y.vol hY
  obtain ⟨s,t,e,hs⟩ := seed_entry j.F.N W hY (a.V.nobj a.neutral_V) a.rank_V
  obtain ⟨_,_,⟨f,B,r,V,rfl,rfl⟩,best,small⟩ := optimum W ⟨s,t,j,e⟩
  have rr : (B ⊗ₒ B).vol = 1 := by rw [TensorVol.vol_tens, r, one_mul]
  have m : V.edge13 B = V.edge23 B :=
    mirror (image f W) V r
      (fun V' => best _ _ ⟨f,_,rr,V',rfl,rfl⟩)
      (fun V' he => small _ ⟨f,_,rr,V',he,rfl⟩)
  have h : (f.F.N.obj Y).vol * cost (image f W) V ≤ (image f W).scatter := by
    unfold image
    rw [f.F.N.vol_obj, (((f.F.N.root X).tens (f.F.N.root Y)).rel_cut W).scatter, ← hs]
    exact mul_le_mul_of_nonneg_left (best s t ⟨j,e⟩) hY.le
  obtain ⟨g,hg⟩ := descend_mirror r (image f W) V m h
  exact ⟨f.trans g,(descendsAt_trans f g W).mpr hg⟩

public theorem descent (S : Site) :
    ∃ f : S.Ext, f.T.A.TorsionComplete ∧ f.F.N.Descends := by
  obtain ⟨ι,_,_,W,test⟩ := AddFun.descent_tests S.A.N
  let R := fun i (f : S.Ext) => f.F.N.DescendsAt (W i)
  suffices ∃ f, f.T.A.TorsionComplete ∧ ∀ i, R i f by
    obtain ⟨f,c,h⟩ := this
    exact ⟨f,c,test f.F.N h⟩
  refine simultaneous R ?_ ?_ ?_
  · intro i f g h
    exact (descendsAt_trans f g (W i)).mpr
      ((((g.F.N.root _).tens (g.F.N.root _)).rel_cut _).hasDescent h)
  · intro i f
    obtain ⟨g,h⟩ := descend_one (image f (W i))
    exact ⟨g,(descendsAt_trans f g (W i)).mpr h⟩
  · intro _ _ _ _ _ l _ h
    exact l.mono.descendsAt l.limit h

end OAI.NumberTheory.BSD.AC.Site
