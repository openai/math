module
public import OAI.NumberTheory.BSD.C10.Pair.Letters
public import OAI.NumberTheory.BSD.C10.Pair.Cross
public import OAI.NumberTheory.BSD.C09.Vol.SilkAPI
import OAI.NumberTheory.BSD.C09.Vol.Pair
import OAI.NumberTheory.BSD.C08.Slot.Action
import OAI.NumberTheory.BSD.C10.Sec.Carrier
import OAI.NumberTheory.BSD.C09.Rect
import OAI.NumberTheory.BSD.Cat.Grid.RectStage
import OAI.NumberTheory.BSD.Cat.Grid.CutFlat
import OAI.NumberTheory.BSD.Cat.Grid.Complete

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.BSD.C10.Pair
open C09 ShaFiniteness Stage Obj Function HeckeWeil.AR Filter Topology

variable {G : PhaseGroup} {D : Deck G} {I : Type}

section Copy
variable (D) {S : D.A.G.Obj} {X Y : I → D.A.N.Obj}

-- Finite intersection net.
private theorem finite_inf {L J : Type*} [CompleteLattice L]
    [TopologicalSpace L] [InfConvergenceClass L] (u : J → L) :
    Tendsto (fun s : Finset J => s.inf u) atTop (𝓝 (⨅ j, u j)) := by
  have h : (⨅ j, u j) = (⨅ s : Finset J, s.inf u) :=
    le_antisymm (le_iInf fun _ => Finset.le_inf (fun _ _ => iInf_le _ _))
      (le_iInf fun j => iInf_le_of_le {j} (by simp))
  rw [h]
  exact tendsto_atTop_iInf (fun _ _ => Finset.inf_mono)

private theorem cut_isometry {Z : D.A.N.Obj} : Isometry (D.A.nG.cut (X := Z)) := by
  apply Isometry.of_dist_eq
  intro u v
  simp only [dist_eq_d1, d1, gap, ← D.A.nG.cut_inf, D.A.nG.len_cut]

variable {J : Type*} (a : J → S.Cut)

private theorem close_inf (ε : ℝ) (he : 0 < ε) :
    ∃ s : Finset J, dist (⨅ j, a j) (s.inf a) ≤ ε * S.vol := by
  rcases S.vol_nonneg.eq_or_lt with h | h
  · have hz : (⊤ : S.Cut) = ⊥ := len_eq_zero.mp ((len_top _).trans h.symm)
    refine ⟨∅,?_⟩
    rw [Finset.inf_empty,
      top_unique (show (⊤ : S.Cut) ≤ (⨅ j, a j) by rw [hz]; exact bot_le), dist_self, ← h, mul_zero]
  · obtain ⟨s,hs⟩ := (Metric.tendsto_nhds.mp (finite_inf a) _ (mul_pos he h)).exists
    exact ⟨s,(dist_comm ..).trans_le hs.le⟩

private theorem copy (g : ∀ i, Slot S (D.A.nG.obj (X i ⊗ₒ Y i)))
    (h : ∀ i j, ∃ (u : (X i).Cut) (v : (Y i).Cut),
      D.A.nG.cut (u.cross v) = (g i).cut (a j)) :
    ∃ z : ∀ i, (X i ⊗ₒ Y i).Cut,
      (∀ i, D.A.nG.cut (z i) = (g i).cut (⨅ j, a j)) ∧ UniformApprox z := by
  classical
  choose u v huv using h
  let b (i : I) (j : J) := (u i j).cross (v i j)
  have hf (i : I) (s : Finset J) :
      D.A.nG.cut (s.inf (b i)) = (g i).cut (s.inf a) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s _ ih =>
      rw [Finset.inf_insert, Finset.inf_insert, D.A.nG.cut_inf, Slot.cut_inf, ih, huv i j]
  have hi (i : I) : D.A.nG.cut (⨅ j, b i j) = (g i).cut (⨅ j, a j) :=
    tendsto_nhds_unique (((cut_isometry D).continuous.tendsto _).comp (finite_inf (b i)))
      ((((g i).continuous_cut.tendsto _).comp (finite_inf a)).congr fun s => (hf i s).symm)
  refine ⟨_, hi, ?_⟩
  intro ε hε
  obtain ⟨s,hs⟩ := close_inf D a ε hε
  refine ⟨Nat.card ↥s, fun i => MRP.Approximates.of_finite rfl
    (fun (j : s) _ => u i j) (fun j _ => v i j) ?_⟩
  intro _ _
  change dist (⨅ j, b i j) (⨅ k : s, b i k) ≤ ε * (D.A.nG.obj (X i ⊗ₒ Y i)).vol
  rw [iInf_subtype, ← Finset.inf_eq_iInf,
    ← (cut_isometry D).dist_eq, hi, hf, Slot.dist_cut, (g i).vol, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hs (Obj.vol_nonneg _)

end Copy

private theorem slot_after {C : Stage} [C.Tensor] [C.TensorFlat] [C.TensorVol] [C.Strict]
    {X Y Z : C.Obj} {g : X ⊗ₒ Y ⟶ₒ Z} (hg : Surjective g) (k : Y.Cut)
    (hk : g.ker = (⊤ : X.Cut) ⊗ₛ k) :
    ∃ s : Slot X Z, ∀ u, s.cut u = g.map (u ⊗ₛ ⊤) := by
  have he : (X.id ⊗ₕ k.proj).ker = g.ker := by
    rw [hk, Hom.ker_tens, Hom.ker_id, Cut.ker_proj, Cut.cross, Cut.bot_tens, bot_sup_eq]
  obtain ⟨e,rfl⟩ := Factor.epiIso (Hom.tens_surjective surjective_id k.proj_surjective) hg he
  refine ⟨Slot.of e, fun u => ?_⟩
  rw [Slot.of_cut, Hom.comp_map, Hom.map_tens, Hom.id_map, Hom.map_top,
    Hom.range_eq_top.mpr k.proj_surjective]

private def insertCL {C : Stage} [C.Tensor] [C.TensorFlat] [C.TensorVol] [C.Full]
    {X Y Z : C.Obj} (e : X ⊗ₒ Y ≅ₒ Z) :
    CompleteLatticeHom X.Cut Z.Cut :=
  let f : CompleteLatticeHom (X ⊗ₒ Y).Cut Z.Cut :=
    { toFun := e.cut
      map_sSup' := map_sSup e.cut
      map_sInf' := map_sInf e.cut }
  f.comp (X.rect Y).leftCL

namespace Curtain
variable {p : Player D} [p.Full] {κ : Type} [Fintype κ]

private theorem boost [ArenaAPI] (c : Curtain p κ) (E : WGraph κ) (s : Set κ)
    (a : Arena p.T s)
    (hw : a.w = c.w ∘ Subtype.val)
    (hf : ∀ i ∈ s, c.w i ≤ ((c.q i).len : ℝ)) :
    ∃ g : Slot a.X.fiber c.out,
      g.cut (a.sec ((E.sub Subtype.val).profile G)) = c.edge E s ∧
      ∀ (i : s) u, g.cut (a.K' p.silk i u) = c.π.map (c.arena.K' p.silk i u) := by
  classical
  let b := Arena.std p.T (fun i : ↥(sᶜ) => c.w i)
  let e := Equiv.Set.sumCompl s
  obtain ⟨j⟩ := (a.pair b).exists_iso (c.arena.pull e) (by
    funext i
    cases i with
    | inl i => exact congrFun hw i
    | inr i => rfl)
  let t : a.X.fiber ⊗ₒ b.X.fiber ≅ₒ c.base := j.e.fiber
  let k := ⨆ i : ↥(sᶜ), b.cyl i (p.M.mask _ (c.q i))
  have hker : (c.π ∘ₒ t.hom).ker = (⊤ : a.X.Cut) ⊗ₛ k := by
    rw [Hom.ker_comp, Iso.comap_eq_cut]
    apply t.cut.injective
    rw [Iso.cut_symm_cut, π, c.kernel, ← e.surjective.iSup_comp, iSup_sum]
    have hl : (⨆ i : s, c.cyl (e (Sum.inl i)) (p.M.mask _ (c.q (e (Sum.inl i))))) = ⊥ :=
      bot_unique (iSup_le fun i => (shade_zero p c.arena i _ (hf i i.2)).le)
    rw [hl, bot_sup_eq]
    unfold k
    rw [Cut.tens_iSup, _root_.map_iSup]
    exact iSup_congr fun i => (j.map_cyl (Sum.inr i) (fun w => p.M.mask w (c.q i))).symm
  obtain ⟨g,hg⟩ := slot_after (c.onto.comp t.surjective) k hker
  refine ⟨g, ?_, fun i u => ?_⟩
  · have h := on_range c.arena E a (E.sub Subtype.val) Subtype.val
      (show CompleteLatticeHom a.X.Cut c.arena.X.Cut from insertCL t)
        (fun _ _ => rfl) (fun i u => j.map_K (Sum.inl i) u)
    rw [Subtype.range_coe] at h
    rw [hg, Hom.comp_map, edge, h]
    rfl
  · rw [hg, Hom.comp_map]
    exact congrArg _ (j.map_cyl (Sum.inl i) (fun w => p.silk.K' w u))

variable [SilkAPI]

private def Needle (a : Arena p.T κ) (z : a.X.Cut) :=
  ∃ i j u v, z = a.K' p.silk i u ⊔ a.K' p.silk j v

private theorem needles [ArenaAPI] (a : Arena p.T κ) (B : WGraph κ) :
    (⨅ z : {z | Needle a z ∧ a.sec (B.profile G) ≤ z}, z.1) = a.sec (B.profile G) := by
  refine le_antisymm (le_iInf fun i => le_iInf fun j => ?_) (le_iInf fun z => z.2.2)
  change _ ≤ a.diag i j ((B i j).profile G)
  by_cases h : i = j
  · subst j; rw [B.diag, WaveSum.profile_zero, a.diag_zero]; exact le_top
  have hj : a.sec (B.profile G) ≤ a.diag i j ((B i j).profile G) := a.sec_le _ i j
  rw [a.diag_eq_silk p.silk h (p.regular _)] at hj ⊢
  refine le_iInf₂ fun u v => le_iInf fun hr => ?_
  exact iInf_le (fun z : {z | Needle a z ∧ a.sec (B.profile G) ≤ z} => z.1)
    ⟨_, ⟨i,j,u,v,rfl⟩, hj.trans (iInf₂_le_of_le u v (iInf_le _ hr))⟩

private theorem thread (c : Curtain p κ) (i : κ) (u : Profile G) :
    ∃ z : c.Y.Cut, D.A.nG.cut z = c.π.map (c.arena.K' p.silk i u) := by
  let v := D.A.ofClearCut c.X _ (c.arena.clear_slot' p.silk i u)
  refine ⟨c.take.map v, ?_⟩
  rw [AddFun.cut_map]
  rw [D.A.nG_cut]
  rfl

variable {τ : Type} [Fintype τ]

private theorem thread_pair (c : Curtain p κ) (d : Curtain p τ)
    (i : κ ⊕ τ) (u : Profile G) :
    ∃ (x : c.Y.Cut) (y : d.Y.Cut),
      D.A.nG.cut (x.cross y) = (c.pair d).π.map ((c.pair d).arena.K' p.silk i u) := by
  rw [pair_π]
  cases i with
  | inl i =>
    obtain ⟨x,hx⟩ := thread c i u
    refine ⟨x, ⊥, ?_⟩
    rw [Cut.cross, Cut.tens_bot, sup_bot_eq, cut_tens D, hx, AddFun.cut_top]
    change _ = (c.π ⊗ₕ d.π).map (c.arena.K' p.silk i u ⊗ₛ ⊤)
    rw [Hom.map_tens, Hom.map_top, Hom.range_eq_top.mpr d.onto]
  | inr i =>
    obtain ⟨y,hy⟩ := thread d i u
    refine ⟨⊥, y, ?_⟩
    rw [Cut.cross, Cut.bot_tens, bot_sup_eq, cut_tens D, hy, AddFun.cut_top]
    change _ = (c.π ⊗ₕ d.π).map (⊤ ⊗ₛ d.arena.K' p.silk i u)
    rw [Hom.map_tens, Hom.map_top, Hom.range_eq_top.mpr c.onto]

public theorem edge_approx [ArenaAPI]
    (c : I → Curtain p κ) (d : I → Curtain p τ)
    (E : WGraph (κ ⊕ τ)) (s : Set (κ ⊕ τ)) (w : s → ℝ)
    (hw : ∀ i, w = ((c i).pair (d i)).w ∘ Subtype.val)
    (hf : ∀ i j, j ∈ s → ((c i).pair (d i)).w j ≤ ((((c i).pair (d i)).q j).len : ℝ)) :
    ∃ z : ∀ i, ((c i).Y ⊗ₒ (d i).Y).Cut,
      (∀ i, D.A.nG.cut (z i) = ((c i).pair (d i)).edge E s) ∧ UniformApprox z := by
  classical
  let a := Arena.std p.T w
  let B := E.sub (Subtype.val : s → _)
  choose g hsec hK using fun i => boost ((c i).pair (d i)) E s a (hw i) (hf i)
  let J := {z | Needle a z ∧ a.sec (B.profile G) ≤ z}
  obtain ⟨z,hz,ha⟩ := copy D (J := ↥J) (X := fun i => (c i).Y) (Y := fun i => (d i).Y)
    (Subtype.val : J → a.X.Cut) g (by
      rintro i ⟨_, ⟨j,k,u,v,rfl⟩,_⟩
      obtain ⟨x,y,hxy⟩ := thread_pair (c i) (d i) j u
      obtain ⟨r,t,hrt⟩ := thread_pair (c i) (d i) k v
      refine ⟨x ⊔ r, y ⊔ t, ?_⟩
      have hx : (x ⊔ r).cross (y ⊔ t) = x.cross y ⊔ r.cross t := by
        simp only [Cut.cross, Cut.sup_tens, Cut.tens_sup]
        ac_rfl
      rw [hx, AddFun.cut_sup, hxy, hrt]
      exact ((g i).cut_sup _ _ |>.trans (congrArg₂ (· ⊔ ·) (hK i j u) (hK i k v))).symm)
  exact ⟨z, fun i => (hz i).trans ((congrArg (g i).cut (needles a B)).trans (hsec i)), ha⟩

end Curtain
end OAI.NumberTheory.BSD.C10.Pair
