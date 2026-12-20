module
public import OAI.NumberTheory.BSD.C10.Query.Finite
public import OAI.NumberTheory.BSD.C09.Vol.ArenaAPI
public import OAI.NumberTheory.BSD.C09.Vol.SectionAPI
public import OAI.NumberTheory.BSD.C10.Sec.Carrier
import OAI.NumberTheory.BSD.C09.Vol.Code
import OAI.NumberTheory.BSD.C09.Vol.Pair
import OAI.NumberTheory.BSD.C09.Wave.Moments
import OAI.NumberTheory.BSD.Cat.Grid.Cyl
import OAI.NumberTheory.BSD.Cat.Grid.CutFlat

/-!
Elementary imposition laws, including transport along blocks and exits.
-/
set_option autoImplicit false
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Stage Filter Topology

public section
noncomputable section
namespace OAI.NumberTheory.BSD.C10.Actual

open C09 Obj

variable {G : PhaseGroup} {D : Deck G} (A : Actual D)

section
variable [A.Full] [ArenaAPI] (c : Cfg) (i : Ind)

theorem knot_zero (j : c.NodeAll (spanN i)) :
    A.knot c i j 0 = ⊤ := by
  simp [knot, Arena.K_zero]

theorem qpart_zero (j : c.A) :
    A.qpart c i j 0 = ⊤ := by
  simp [qpart, knot_zero]

theorem impose_zero : A.impose c i 0 = ⊤ := by
  simp [impose, qpart_zero]

theorem mold_empty : A.mold c i 0 0 = .blank D _ :=
  Mold.ext (A.impose_zero c i) (by simp)


theorem impose_eq (u : c.A → WaveSum) :
    A.impose c i u =
      (D.A.nG.map (A.embed c i)).comap
        ((A.player.secArena c i).slots (fun z => (c.incoming _ u z).profile G)) := by
  rw [Arena.slots, Hom.comap_iInf]
  change A.impose c i u = ⨅ z, A.knot c i z (c.incoming _ u z)
  rw [← (c.viaPartition _).equiv.surjective.iInf_comp, iInf_sum]
  simp [A.knot_zero, iInf_prod, impose, qpart]

variable [SectionAPI]

theorem code_impose (u : c.A → WaveSum) :
    D.Code (D.A.nb (A.secFin c i)) (A.impose c i u) := by
  rw [A.impose_eq]
  exact D.code_comap (D.A.nbMap (A.embed c i))
    ((A.player.secArena c i).code_slots (fun _ => A.player.regular _))
    (D.A.nb_neutral _)

theorem good_mold (u : c.A → WaveSum) (M : ℝ) :
    (A.mold c i u M).Good :=
  A.code_impose c i u

theorem tr_impose (u : c.A → WaveSum) (z : Z G) :
    D.tr (D.A.nb (A.secFin c i)) (A.impose c i u) z =
      A.impose c i (fun j => (u j).tr z) := by
  let p := A.player.secArena c i
  let v (j) := (c.incoming (spanN i) u j).profile G
  have hv : (fun j => (c.incoming _ (fun k => (u k).tr z) j).profile G) =
      (fun j => (v j).tr z) := by
    funext j
    cases j using Config.viaRec <;> simp [v]
  have hr j : A.player.T.cost.Regular (v j) := A.player.regular _
  rw [A.impose_eq, A.impose_eq, hv, ← p.tr_slots hr]
  exact D.tr_comap (D.A.nbMap (A.embed c i)) (p.code_slots hr) (D.A.nb_neutral _) z

theorem tr_mold (u : c.A → WaveSum) (M : ℝ) (z : Z G) :
    (A.mold c i u M).tr z = A.mold c i (fun j => (u j).tr z) (z.freq * M) :=
  Mold.ext (A.tr_impose c i u z) (by simp [waveCost_tr, mul_add])

end

section

private theorem tendsto_meet_top {L α ι : Type*} [TopologicalSpace L] [CompleteLattice L]
    [ContinuousInf L] [Fintype ι]
    {f : ι → α → L} {l : Filter α} (h : ∀ i, Tendsto (f i) l (𝓝 ⊤)) :
    Tendsto (fun a => ⨅ i, f i a) l (𝓝 ⊤) := by
  simpa [Finset.inf_eq_iInf] using
    Tendsto.finset_inf_nhds_apply (s := Finset.univ) (fun i _ => h i)

variable [A.Full] [ArenaAPI] (c : Cfg) (i : Ind)

theorem knot_tendsto (j : c.NodeAll (spanN i))
    {α : Type*} {l : Filter α} {w : α → WaveSum}
    (h : Tendsto (fun x => (w x).mass) l (𝓝 0)) :
    Tendsto (fun x => A.knot c i j (w x)) l (𝓝 ⊤) := by
  rw [← A.knot_zero c i j]
  unfold knot Arena.K
  refine (Hom.continuous_comap _).continuousAt.tendsto.comp
    ((continuous_cyl _ j).continuousAt.tendsto.comp ?_)
  rw [WaveSum.profile_zero]
  refine tendsto_iff_dist_tendsto_zero.mpr ?_
  refine squeeze_zero (fun _ => dist_nonneg) (fun _ => ?_) h
  refine (A.player.T.dist_K_le ..).trans_eq ?_
  rw [Profile.dist_zero, WaveSum.mass_profile _ A.player.model.standard]

theorem impose_tendsto :
    Tendsto (A.impose c i) (massFilter c.A) (𝓝 ⊤) :=
  tendsto_meet_top fun j => tendsto_meet_top fun k =>
    A.knot_tendsto c i (c.viaAnc (j,k)) (tendsto_mass_massFilter j)

end

end OAI.NumberTheory.BSD.C10.Actual

namespace OAI.NumberTheory.BSD.C09.Player

open C10 Obj

variable {G : PhaseGroup} {D : Deck G} (p : Player D)
  {ι κ τ : Type} [Finite ι] [Finite κ] [Finite τ]
  {w : ι → ℝ} {u : κ → ℝ} {v : τ → ℝ}

theorem reorder_slots (e : κ ≃ ι) (h : ∀ j, w (e j) = u j) (r : ι → Profile G) :
    (D.A.nG.map (p.reorder e h).hom).map ((p.arena w).slots r) =
      (p.arena u).slots (r ∘ e) := by
  rw [← Arena.pull_slots _ e]
  exact (p.reorderArena e h).map_slots _

theorem splice_slots {f : κ ↪ ι} {g : τ ↪ ι} (b : Partition f g)
    (h : ∀ j, w (f j) = u j) (k : ∀ j, w (g j) = v j) (r : ι → Profile G) :
    (D.A.nG.map (p.splice b h k).hom).map ((p.arena w).slots r) =
      (p.arena u).slots (r ∘ f) ⊗ₛ (p.arena v).slots (r ∘ g) := by
  rw [← Arena.slots_elim, ← Arena.pull_slots _ b.equiv]
  refine ((p.spliceArena b h k).map_slots _).trans (congrArg _ ?_)
  funext x; cases x <;> rfl

end OAI.NumberTheory.BSD.C09.Player

namespace OAI.NumberTheory.BSD.C10.Actual

open C09 Obj Function
variable {G : PhaseGroup} {D : Deck G}

private theorem comap_sq {X X' Y Y' : D.A.N.Obj}
    (a : X ⟶ₒ Y) (b : X' ⟶ₒ Y') (f : X ⟶ₒ X') (e : Y ≅ₒ Y')
    (h : b ∘ₒ f = e.hom ∘ₒ a) (U : (D.A.nG.obj Y).Cut) :
    (D.A.nG.map a).comap U =
      (D.A.nG.map f).comap ((D.A.nG.map b).comap ((D.A.nG.map e.hom).map U)) := by
  rw [← Hom.comp_comap, ← AddFun.map_comp, h, AddFun.map_comp, Hom.comp_comap,
    Hom.comap_map_of_injective (D.A.nG.map_injective e.injective)]

variable (A : Actual D) [A.Full] [ArenaAPI]
variable {c d z : Cfg} {p : Pack palette}

theorem impose_rename (f : c.Iso d) (i : Ind) (u : d.A → WaveSum) :
    (D.A.nG.map ((A.engine.rename f).hom.fin i)).comap (A.impose d i u) =
      A.impose c i (u ∘ f.anc) := by
  let e := Equiv.ofBijective f.nodeAll ⟨f.nodeAll.injective, f.nodeAll_surj (spanN i)⟩
  let r := A.player.reorder e (f.widthAll_nodeAll A.player.N.a i)
  let v (j) := (d.incoming (spanN i) u j).profile G
  have hv : (fun j => (c.incoming _ (u ∘ f.anc) j).profile G) = v ∘ e :=
    funext fun j => congrArg (·.profile G) (f.incoming_nodeAll _ _ _).symm
  symm
  rw [A.impose_eq, comap_sq _ _ _ r.symm (A.embed_rename f i), A.impose_eq,
    hv, ← A.player.reorder_slots e (f.widthAll_nodeAll A.player.N.a i) v,
    ← Hom.comp_map, ← AddFun.map_comp]
  change (D.A.nG.map _).comap ((D.A.nG.map _).comap
    ((D.A.nG.map (r.symm.hom ∘ₒ r.hom)).map _)) = _
  simp [v, Player.secArena]

theorem impose_split (b : Block c d z) (i : Ind) (u : d.A → WaveSum) :
    (D.A.nG.map ((A.engine.split b).hom.fin i)).map (A.impose d i u) =
      A.impose c i (u ∘ b.anc) ⊗ₛ A.impose z i (u ∘ b.rest.anc) := by
  have hs : Surjective (D.A.nG.map ((A.engine.split b).hom.fin i)) :=
    D.A.nG.map_surjective (((A.engine.split b).fin i).surjective)
  rw [A.impose_eq, comap_sq _ _ _ _ (A.embed_split b i),
    Hom.map_comap_of_surjective hs, Player.block, Player.splice_slots,
    D.A.nG_map_tens, Hom.comap_tens_of_injective
      (D.A.nG.map_injective (A.embed_injective ..))
      (D.A.nG.map_injective (A.embed_injective ..)),
    A.impose_eq, A.impose_eq]
  simp [Function.comp_def, Config.Hom.incoming_nodeAll]

theorem impose_face (f : Face c d p) (i : Ind) (u : d.A → WaveSum) :
    A.impose d i u = (D.A.nG.map (A.partialExit f i)).comap
      (A.impose c i (u ∘ f.anc) ⊗ₛ ⊤) := by
  have hz : (fun j => (d.incoming (spanN i) u j).profile G) ∘ f.detached = 0 := by
    ext1
    simp [Face.detached_apply]
  rw [A.impose_eq, comap_sq _ _ _ _ (A.embed_partialExit f i),
    Player.face, Player.splice_slots, hz, Arena.slots_zero, D.A.nG_map_tens, AddFun.map_id,
    Hom.comap_tens_top_of_flat _ _ (TensorFlat.flat _), A.impose_eq]
  simp [Function.comp_def, Config.Hom.incoming_nodeAll]

theorem map_impose_le (f : Face c d p) (x : Exit p) (i : Ind) (u : d.A → WaveSum) :
    (D.A.nG.map ((A.engine.exit f x).fin i)).map (A.impose d i u) ≤
      A.impose c i (u ∘ f.anc) ⊗ₛ ⊤ := by
  rw [← A.take_partialExit, AddFun.map_comp, Hom.comp_map, D.A.nG_map_tens, AddFun.map_id]
  refine le_trans (Hom.map_mono _ (Hom.gc _ _ _ |>.mpr (A.impose_face f i u).le)) ?_
  rw [Hom.map_tens, Hom.id_map]
  exact Cut.tens_mono le_rfl le_top

theorem impose_one (i : Ind) (u : c.A → WaveSum) (j : c.A) (h : ∀ k ≠ j, u k = 0) :
    A.impose c i u = A.qpart c i j (u j) := by
  refine le_antisymm (iInf_le _ j) (le_iInf fun k => ?_)
  by_cases hk : k = j
  · exact hk ▸ le_rfl
  rw [h _ hk, qpart_zero]
  exact le_top

theorem split_qpart (b : Block c d z) (i : Ind) (j : c.A) (w : WaveSum) :
    (D.A.nG.map ((A.engine.split b).hom.fin i)).map (A.qpart d i (b.anc j) w) =
      A.qpart c i j w ⊗ₛ ⊤ := by
  classical
  let u (k) := if k = b.anc j then w else 0
  have hz : u ∘ b.rest.anc = 0 :=
    funext fun _ => ite_eq_right (b.ancPartition.disjoint _ _).symm
  have hw : u (b.anc j) = w := ite_eq_left rfl
  rw [← hw, ← A.impose_one _ u _ (fun _ h => ite_eq_right h), A.impose_split, hz, impose_zero,
    A.impose_one _ (u ∘ b.anc) j (fun _ h => ite_eq_right (b.anc.injective.ne h)), Function.comp_apply]

end OAI.NumberTheory.BSD.C10.Actual
