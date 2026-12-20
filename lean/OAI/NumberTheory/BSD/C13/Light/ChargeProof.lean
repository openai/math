module

public import OAI.NumberTheory.BSD.C13.Light.Walk
public import OAI.NumberTheory.BSD.AG.Marks.Bridge
public import OAI.NumberTheory.BSD.AG.Marks.API
public import OAI.NumberTheory.BSD.AG.Grade.API
import OAI.NumberTheory.BSD.C13.Light.Call
import OAI.NumberTheory.BSD.C13.Light.Balance
import OAI.NumberTheory.BSD.C13.Frame.Positive
import OAI.NumberTheory.BSD.C06.Lex.SquareChain
import OAI.NumberTheory.BSD.AG.Widths.Add
import OAI.NumberTheory.BSD.AG.FMat.Order
import OAI.NumberTheory.BSD.Prob.Degree.Call

noncomputable section

namespace OAI.NumberTheory.BSD

open RankCircuits.EC (Geo)
open ShaFiniteness Stage HeckeWeil.AR AG C13 Filter
open scoped Topology ComplexOrder

/-! ### Spanning by squares -/

private lemma span_step {I : Scope}
    (u : Uniform I .E) (R : Width → Width → Prop)
    (h : ∀ ⦃b p⦄, GoodWidthIn I b → EStep I p → R b p)
    (add : ∀ ⦃b p q⦄, R b p → R (b+p) q → R b (p+q))
    (neg : ∀ ⦃b p⦄, R (b + -p) p → R b (-p))
    {p : Width} (hp : GoodWidthIn I p) :
    ∀ ⦃b⦄, GoodWidthIn I b → R b p :=
  (Split.allU I u).induction (p := fun q => ∀ ⦃b⦄, GoodWidthIn I b → R b q) hp
    (fun _ hb => h hb .zero)
    (fun _ hq _ hb => h hb hq)
    (fun _ _ gp _ hp hq _ hb => add (hp hb) (hq (hb.add gp)))
    (fun _ gp hp _ hb => neg (hp (hb.add gp.neg)))

variable {E : Geo} {J : Scope} {A : AC} {S : Split J} {x y p : Width}
variable {F : BLex (widthChart E J) A}
variable {X : ∀ y, (F.eval y).Cut}

/-! ### Walk along unrestricted twists -/

namespace Split.Walks

section
variable [LexLength] [MarkAPI]
variable (hx : GoodWidthIn J x) (hX : S.Walks F x X)
include hx hX

private lemma portion (M : Mesh F) (i : Fin M.n) (hp : GoodWidthIn S.u p) :
    M.portionAt i (x+p) (X (x+p)) = M.portionAt i x (X x) := by
  let f (j : Fin M.n) (u : Width) := M.portionAt j u (X u)
  suffices f i (x + (0+p)) = f i (x+0) by simpa using this
  refine span_step S.uniform_u (fun b q => f i (x + (b+q)) = f i (x+b)) ?_
    (fun b q r h₁ h₂ => by rw [← add_assoc b, h₂, h₁])
    (fun b q h => by simpa using h.symm) hp .zero
  intro b q hb hq
  rw [← add_assoc]
  have total : ∑ j, f j (x+b) = ∑ j, f j (x+b+q) := by
    simp only [f, Mesh.sum_portionAt]
    rw [add_assoc, hX.rank hb, hX.rank (hb.add hq.good)]
  obtain ⟨s,hs,t,ht,nb⟩ := hq.toSquareStep.pencil E
  have gx := hx.add (hb.mono S.u_sub)
  suffices ∀ j, f j (x+b) ≤ f j (x+b+q) from
    ((Finset.sum_eq_sum_iff_of_le (fun j _ => this j)).mp total i (Finset.mem_univ i)).symm
  intro j
  unfold f
  rw [M.portionAt_eq, M.portionAt_eq]
  refine (M.flag j.castSucc).gap_le_of_pencil gx (gx.add (hq.good.mono S.u_sub)) rfl
    hs ht nb ?_ ?_
  · exact Obj.Hom.map_le.mpr fun _ hy =>
      ⟨Obj.Hom.map_le.mp (hX.shift hb hq s hs) hy.1, (M.flag j.succ).act_mem _ _ _ hy.2⟩
  · exact Obj.Hom.map_le.mpr fun _ hy =>
      ⟨Obj.Hom.map_le.mp (hX.shift hb hq t ht) hy.1, (M.flag j.succ).act_mem _ _ _ hy.2⟩

private lemma convex [EncodeAPI] [stage.GradeAPI] :
    WideConvex S.u (fun b => (F.eval (x+b)).price (X (x+b))) := by
  intro b p hb hp
  obtain ⟨s,hs,t,ht,nb⟩ := hp.toSquareStep.pencil E
  refine F.price_pencil (hp.good.mono S.u_sub)
    (add_assoc x b p).symm (add_assoc ..).symm hs ht nb ?_ ?_ ?_
    (hX.good hb) (hX.good (hb.add hp.good)) (hX.good ((hb.add hp.good).add hp.good)) ?_
  · rw [← add_assoc]
    have gx := hx.add (hb.mono S.u_sub)
    have h := F.gen.eq_of_pencil gx (gx.add (hp.good.mono S.u_sub)) rfl hs ht nb
      (hX.shift hb hp s hs) (hX.shift hb hp t ht)
      (by rw [add_assoc, hX.rank hb, hX.rank (hb.add hp.good)])
    exact fun _ hx hy => h.1.le ⟨hx,hy⟩
  · rw [← add_assoc x (b+p)]
    exact hX.shift (hb.add hp.good) hp s hs
  · rw [← add_assoc x (b+p)]
    exact hX.shift (hb.add hp.good) hp t ht
  · rw [hX.rank hb, hX.rank (hb.add hp.good), hX.rank ((hb.add hp.good).add hp.good), two_mul]

end

end Split.Walks

/-! ### Grade costs -/

namespace C13.Mesh

variable (M : Mesh F) (i : Fin M.n)

private def cost (x : Width) (Z : (F.eval x).Cut) :=
  (F.eval x).price (Z ⊓ (M.flag i.succ).eval x) -
    (F.eval x).price (Z ⊓ (M.flag i.castSucc).eval x)

private lemma sum_cost (Z : (F.eval x).Cut) :
    ∑ j, M.cost j x Z = (F.eval x).price Z := by
  refine (M.sum_flag_sub (fun Y => (F.eval x).price (Z ⊓ Y.eval x))).trans ?_
  change (F.eval x).price (Z ⊓ ⊤) - (F.eval x).price (Z ⊓ ⊥) = _
  rw [inf_top_eq, inf_bot_eq, AC.Bundle.price_bot, sub_zero]

private lemma bound_cost {Z : (F.eval x).Cut} (g : (F.eval x).Good Z) (s : ℝ) :
    M.cost i x Z - s * M.portionAt i x Z ≤ M.call i x s := by
  let R := (M.flag i.succ).eval x
  let Q := (M.flag i.castSucc).eval x
  let D := (F.eval x).D
  have q : D.reg Q := (M.flag i.castSucc).rational_eval x
  have r : D.reg (Z ⊓ R) := g.inf ((M.flag i.succ).rational_eval x)
  have e : Z ⊓ R ⊓ Q = Z ⊓ Q := by
    rw [inf_assoc, inf_eq_right.mpr (M.flag_eval_le i x)]
  calc
    _ ≤ D.callBetween (Z ⊓ R ⊓ Q) (Z ⊓ R) s := by
      have h := D.le_callBetween r (inf_le_left (b := Q)) le_rfl s
      rwa [e] at h ⊢
    _ ≤ D.callBetween Q (Z ⊓ R ⊔ Q) s := D.callBetween_diamond r q s
    _ ≤ _ := D.callBetween_mono q le_sup_right (sup_le inf_le_right (M.flag_eval_le i x)) s

section
variable [LexLength] [MarkAPI]

private lemma call_le (hx : GoodWidthIn J x) (hy : GoodWidthIn J y) (h : x ≤ y) (s : ℝ) :
    M.call i x s ≤ M.call i y s :=
  BLex.RCut.callBetween_mono (M.flag_le i) hx hy h s

private lemma call_sub_le (hb : F.gen.Blind S)
    (hx : GoodWidthIn J x) (hy : GoodWidthIn J y) (h : x ≤ y) (e : S.mm x = S.mm y) (s : ℝ) :
    M.call i y s - M.call i x s ≤ M.degree i y - M.degree i x := by
  have el : M.len i x = M.len i y := congrArg₂ (· - ·)
    ((M.flag i.succ).len_eq_of_blind hb hx hy e) ((M.flag i.castSucc).len_eq_of_blind hb hx hy e)
  have hh := BLex.RCut.putBetween_anti (M.flag_le i) hx hy h el s
  change M.call i y s - M.degree i y + s * M.len i y ≤
    M.call i x s - M.degree i x + s * M.len i x at hh
  rw [el] at hh
  linarith only [hh]

end
end C13.Mesh

private lemma Split.overhead (S : Split J) (hx : GoodWidthIn J x) :
    ∃ a T, S.Positive a ∧ GoodWidthIn S.u T ∧ 0 ≤ T ∧ x ≤ S.diag a + T := by
  obtain ⟨n, hn, hd⟩ := ((eventually_gt_atTop (0 : ℕ)).and (S.above_proj_m hx)).exists
  obtain ⟨k, hk⟩ := (hd.le_lift hx).exists
  refine ⟨fun _ => n, k • projW S.u, S.positive_const (by exact_mod_cast hn), ?_, ?_, ?_⟩
  · exact (Split.allU _ S.uniform_u).pos_proj.good.nsmul k
  · exact nsmul_nonneg FMat.PD.proj.nonneg k
  · simpa only [S.diag_const, Nat.cast_smul_eq_nsmul] using hk

namespace C13.Light

variable [LexLength] [MarkAPI]
variable (L : Light S F) (hb : F.gen.Blind S)
include hb

private lemma call_ray (n : ℕ) (i : Fin (L.mesh n).n) {a : Axis → ℚ}
    (ha : S.Positive a) {R P : Width}
    (hR : GoodWidthIn L.lamp.refs R) (hP : GoodWidthIn S.u P) (hp : 0 ≤ P)
    {c : ℝ} (hc : ∀ t, dist t ((L.mesh n).point i) ≤ L.diam n → L.lamp.g t P ≤ c) :
    (L.mesh n).call i (S.diag a + (R+P)) (L.lamp.g 0 R) ≤
      (L.mesh n).call i (S.diag a) 0 + c * (L.mesh n).len i (S.diag a) := by
  have gr : GoodWidthIn S.u R := hR.mono (L.lamp.refs_sub.trans (by rw [L.scope_eq]))
  have h := L.call_ref n i ha hR
  have k := L.slope n i ha gr hP hc
  rw [← sub_le_iff_le_add']
  refine (sub_le_sub_left h _).trans (le_trans ?_ k)
  refine (L.mesh n).call_sub_le i hb ((S.good_diag a).add (gr.mono S.u_sub))
    ((S.good_diag a).add ((gr.add hP).mono S.u_sub))
    (by rw [← add_assoc]; exact le_add_of_nonneg_right hp) ?_ _
  rw [← add_assoc, map_add _ _ P, S.mm_of_u hP.2, add_zero]

variable (hx : GoodWidthIn J x) (hX : S.Walks F x X)
include hx hX

private lemma paid
    {b T : Width} {a : Axis → ℚ} (gb : GoodWidthIn S.u b) (ha : S.Positive a)
    (dom : x+b ≤ S.diag a + T) (n : ℕ) (i : Fin (L.mesh n).n) :
    L.lamp.Paid T (L.diam n) ((L.mesh n).point i)
      ((L.mesh n).portionAt i x (X x)) ((L.mesh n).len i (S.diag a))
      (fun v => (L.mesh n).cost i (x+(b+v)) (X (x+(b+v)))) := by
  refine ⟨(L.mesh n).call i (S.diag a) 0, ?_⟩
  intro v R P gv gr gp hp h c hc
  rw [L.scope_eq] at gv gp
  have gr' : GoodWidthIn S.u R := gr.mono (L.lamp.refs_sub.trans (by rw [L.scope_eq]))
  have bound := (L.mesh n).bound_cost i (hX.good (gb.add gv)) (L.lamp.g 0 R)
  rw [hX.portion hx _ i (gb.add gv)] at bound
  rw [← sub_le_iff_le_add]
  refine bound.trans (le_trans ?_ (L.call_ray hb n i ha gr gp hp hc))
  refine (L.mesh n).call_le i (hx.add ((gb.add gv).mono S.u_sub))
    ((S.good_diag a).add ((gr'.add gp).mono S.u_sub)) ?_ _
  calc
    _ = x+b+v := (add_assoc ..).symm
    _ ≤ S.diag a + T + v := by gcongr
    _ ≤ _ := by rw [add_assoc]; gcongr

variable [EncodeAPI] [stage.GradeAPI]

private lemma balanced :
    L.lamp.Balanced (fun b => (F.eval (x+b)).price (X (x+b)))
      L.diam (fun n => (L.mesh n).point)
      (fun n i => (L.mesh n).portionAt i x (X x)) where
  uniform := by rw [L.scope_eq]; exact S.uniform_u
  convex := by rw [L.scope_eq]; exact hX.convex hx
  fine := L.tendsto_diam
  bounded := L.bounded
  nonneg := fun n i => (L.mesh n).portionAt_nonneg i x (X x)
  total := ⟨len (X x), fun n => (L.mesh n).sum_portionAt ..⟩
  grades {b} gb := by
    rw [L.scope_eq] at gb
    obtain ⟨a,T,ha,gt,nt,dom⟩ := S.overhead (hx.add (gb.mono S.u_sub))
    refine ⟨T, by rw [L.scope_eq]; exact gt, nt, HeckeWeil.AR.len (⊤ : (F.eval (S.diag a)).Cut), ?_⟩
    intro n
    refine ⟨_, _, ?_, (fun v _ => (L.mesh n).sum_cost _), L.paid hb hx hX gb ha dom n⟩
    simpa only [Mesh.portionAt_top] using (L.mesh n).sum_portionAt (S.diag a) ⊤

private lemma tendsto (hp : GoodWidthIn S.u p) :
    Tendsto (fun n => (L.mesh n).momentAt L.lamp x (X x) p)
      atTop (𝓝 ((F.eval (x+p)).price (X (x+p)) - (F.eval x).price (X x))) := by
  let d (y : Width) := (F.eval (x+y)).price (X (x+y))
  let m (n : ℕ) := (L.mesh n).momentAt L.lamp x (X x)
  suffices ∀ ⦃b⦄, GoodWidthIn S.u b →
      Tendsto (fun n => m n p) atTop (𝓝 (d (b+p) - d b)) by
    specialize this .zero
    unfold d at this
    rwa [zero_add, add_zero] at this
  refine span_step S.uniform_u
    (fun b q => Tendsto (fun n => m n q) atTop (𝓝 (d (b+q) - d b))) ?_ ?_ ?_ hp
  · intro b q gb hq
    exact (L.balanced hb hx hX).tendsto_step (by rwa [L.scope_eq]) (by rwa [L.scope_eq])
  · intro b q r hq hr
    have k := hr.add hq
    rw [sub_add_sub_cancel] at k
    rw [← add_assoc]
    exact k.congr (fun n => by rw [map_add, add_comm])
  · intro b q hq
    simpa using hq.neg

end C13.Light

public theorem C13.chargeAPI [LexLength] [MarkAPI] [EncodeAPI] [stage.GradeAPI] :
    ChargeAPI where
  tendsto_momentAt L hb _ _ _ hx hX hp := L.tendsto hb hx hX hp

end OAI.NumberTheory.BSD
