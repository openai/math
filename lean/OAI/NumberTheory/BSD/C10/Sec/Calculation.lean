module

public import OAI.NumberTheory.BSD.C10.Sec.ActualAPI
public import OAI.NumberTheory.BSD.C10.Sec.Carrier
public import OAI.NumberTheory.BSD.C09.Vol.SectionAPI
import OAI.NumberTheory.BSD.C10.Sec.Hidden
import OAI.NumberTheory.BSD.Cat.Grid.Cyl
import OAI.NumberTheory.BSD.Cat.Neutral.Nary
import OAI.NumberTheory.BSD.Cat.Ultra.LimitMore
import OAI.NumberTheory.BSD.C09.Vol.ModelOps
import OAI.NumberTheory.BSD.Cat.LinkCut
import OAI.NumberTheory.BSD.Cat.Grid.CutFlat

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage Obj Function OAI.NumberTheory.HeckeWeil.AR Filter Topology

@[expose] public section

namespace OAI.NumberTheory.BSD.C09.Player

open C10

variable {G : PhaseGroup} {D : Deck G} (p : Player D)
variable [p.Full] {P : Pack palette} (i : Ind)

theorem curtains_bound (x : Exit P) :
    (p.outCabin P i).vol -
      len (p.curtains (P.width p.N.a i) (x.portion p.N.a)) ≤ x.weight p.N.a := by
  rw [← x.prod_portion _ (spanN_pos i)]
  exact p.shadeJoin_codim_le _ _

theorem curtains_exact {x : Exit P} (h : x.Fits p.N.a) :
    (p.outCabin P i).vol -
      len (p.curtains (P.width p.N.a i) (x.portion p.N.a)) = x.weight p.N.a := by
  rw [← x.prod_portion _ (spanN_pos i)]
  exact p.shadeJoin_codim_of_le _ _ (h.portion_width i)

variable [ArenaAPI]

theorem secStamp_len (c : Cfg) :
    len (p.secStamp c i) = p.N.vol (c.graph p.N.a i) (c.eff p.N.a i) :=
  p.model.len_sec (p.secArena c i) _

theorem secStamp_tendsto (c : Cfg) :
    Tendsto (fun i => len (p.secStamp c i)) indFilter (𝓝 (p.N.mixedV c.bg c.mat)) :=
  (c.secVol_tendsto p.N).congr (fun i => (p.secStamp_len i c).symm)

end OAI.NumberTheory.BSD.C09.Player

namespace OAI.NumberTheory.BSD.C10.Actual

open C09

variable {G : PhaseGroup} {D : Deck G} (A : Actual D)
  {P : Pack palette} {c d : Cfg}

/-- Exit on the carrier. -/
def drain (f : Face c d P) (x : Exit P) (i : Ind) :
    A.player.secCabin d i ⟶ₒ A.player.secCabin c i ⊗ₒ (A.engine.out x).fin i :=
  (A.player.secCabin c i).id ⊗ₕ A.take x i ∘ₒ (A.player.face f i).hom

variable [A.Genuine]

theorem ker_drain (f : Face c d P) (x : Exit P) (i : Ind) :
    (D.A.nG.map (A.drain f x i)).ker =
      ⨆ z, (A.player.secArena d i).cyl (f.detached z)
        (A.player.M.mask _ (x.portion A.engine.a z)) := by
  apply (D.A.nG.mapIso (A.player.face f i)).cut.injective
  rw [drain, AddFun.map_comp, Hom.ker_comp, D.A.nG_map_tens, AddFun.map_id, Hom.ker_tens,
    Hom.ker_id, Cut.bot_cross, A.ker_take]
  rw [Iso.cut_eq_map, ← AddFun.mapIso_hom, Hom.map_comap, Iso.range_hom, top_inf_eq]
  exact (A.player.splice_curtains_inr (f.nodePartition _) _ _ _).symm

theorem sec_fin_vol_raw (c : Cfg) (i : Ind) :
    ((A.engine.sec c).fin i).vol = len (A.player.secStamp c i) := by
  rw [Player.secStamp, ← A.range_embed, ← AddFun.cut_range, AddFun.len_cut,
    ← Hom.map_top, Hom.len_map_of_injective (A.embed_injective ..)]
  rfl

theorem out_fin_vol_raw (x : Exit P) (i : Ind) :
    ((A.engine.out x).fin i).vol =
      (A.player.outCabin P i).vol -
        len (A.player.curtains (P.width A.engine.a i) (x.portion A.engine.a)) := by
  rw [← A.ker_take, ← AddFun.cut_ker, AddFun.len_cut, eq_sub_iff_add_eq]
  have h := (A.take x i).rank ⊤
  rw [Hom.map_top, Hom.range_eq_top.mpr (A.take_surjective x i), top_inf_eq] at h
  exact h

private theorem exit_len_ker (f : Face c d P) (x : Exit P) (i : Ind) :
    len ((A.engine.exit f x).fin i).ker = A.player.hidden f x i := by
  have h :
      (D.A.nG.map ((A.engine.exit f x).fin i)).ker =
      (D.A.nG.map (A.embed d i)).comap (D.A.nG.map (A.drain f x i)).ker := by
    rw [← Hom.ker_comp, ← AddFun.map_comp, drain, Hom.assoc, ← A.embed_exit,
      AddFun.map_comp, Hom.ker_comp,
      Hom.ker_eq_bot.mpr (D.A.nG.map_injective
        (Hom.tens_injective (A.embed_injective ..) injective_id)), Hom.comap_bot]
  rw [← D.A.nG.len_cut, AddFun.cut_ker, h,
    ← Hom.len_map_of_injective (D.A.nG.map_injective (A.embed_injective d i)),
    Hom.map_comap, A.range_embed, A.ker_drain]
  rfl

private theorem exit_ker_tendsto (f : Face c d P) (x : Exit P) :
    Tendsto (A.player.hidden f x) indFilter (𝓝 (len (A.engine.exit f x).lim.ker)) :=
  (A.ultra.tendsto_len_one (A.engine.exit f x).link.ker).congr (A.exit_len_ker f x)

variable [A.player.Full]

theorem out_fin_vol_le (x : Exit P) (i : Ind) :
    ((A.engine.out x).fin i).vol ≤ x.weight A.engine.a :=
  (A.out_fin_vol_raw x i).trans_le (A.player.curtains_bound i x)

theorem out_fin_vol {x : Exit P} (h : x.Fits A.engine.a) (i : Ind) :
    ((A.engine.out x).fin i).vol = x.weight A.engine.a :=
  (A.out_fin_vol_raw x i).trans (A.player.curtains_exact i h)

theorem out_lim_vol_le (x : Exit P) :
    (A.engine.out x).lim.vol ≤ x.weight A.engine.a :=
  le_of_tendsto' (A.ultra.tendsto_vol_one (A.engine.out x).link) (A.out_fin_vol_le x)

theorem out_lim_vol {x : Exit P} (h : x.Fits A.engine.a) :
    (A.engine.out x).lim.vol = x.weight A.engine.a :=
  tendsto_nhds_unique
    ((A.ultra.tendsto_vol_one (A.engine.out x).link).congr (A.out_fin_vol h))
    tendsto_const_nhds

variable [ArenaAPI]

theorem full_fin_inj (f : Face c d P) (i : Ind) :
    Injective ((A.engine.exit f (.full A.engine.a P)).fin i) := by
  rw [← Hom.ker_eq_bot, ← len_eq_zero, A.exit_len_ker]
  exact A.player.hidden_full f i

theorem full_lim_inj (f : Face c d P) :
    Injective (A.engine.exit f (.full A.engine.a P)).lim :=
  (A.engine.exit f _).link.injective (A.full_fin_inj f)

/-- Full exit kills nothing on a modified section if query edges are still present.
In particular, background edges may be omitted. -/
theorem stamp_inf_ker (f : Face c d P) (i : Ind)
    (B : WGraph (d.NodeAll (spanN i)))
    (hB : ∀ y x, B (d.viaAnc y) (d.viaNode x) =
      d.graph A.engine.a i (d.viaAnc y) (d.viaNode x)) :
    A.player.stamp (d.widthAll A.engine.a i) B ⊓
      (D.A.nG.map (A.drain f (.full A.engine.a P) i)).ker = ⊥ := by
  rw [ker_drain, ← len_eq_zero]
  exact A.player.shade_full_any d i hB f.rest.node _ (by intro z; simp)

theorem ranks : A.engine.Ranks where
  sec_vol c :=
    tendsto_nhds_unique
      ((A.ultra.tendsto_vol_one (A.engine.sec c).link).congr (A.sec_fin_vol_raw c))
      (A.player.secStamp_tendsto c)
  ker_ord {_ d _} f x v hv ha :=
    tendsto_nhds_unique
      ((A.exit_ker_tendsto f x).congr (fun i => A.player.hidden_ord f x i v hv ha))
      (d.shorten_ord_tendsto ..)
  ker_aux {_ d _} f x j hj hv :=
    d.le_exitBound _ _ (x.aux_pos j) (A.exit_ker_tendsto f x)
      (fun i => A.player.hidden_aux f x i j hj hv)

end OAI.NumberTheory.BSD.C10.Actual

/-! ## Constructing a genuine representation

Choose embeddings and outputs (clear cuts lift to neutral cuts;
volumes ensure admission). Then obtain the engine arrows at
representatives by the factorization and stamp lemmas; these lift to
External arrows.
-/

namespace OAI.NumberTheory.BSD.C09.Player

variable {G : PhaseGroup} {D : Deck G} (p : Player D)
  {ι : Type} [Finite ι]

theorem curtains_cross (w : ι → ℝ) (q : ι → Portion) :
    p.curtains w q = Cut.crossMany (fun j => p.M.mask (w j) (q j)) :=
  (Cut.crossMany_eq_iSup_cyl _).symm

theorem clear_curtains (w : ι → ℝ) (q : ι → Portion) :
    (D.A.nb (p.cabin w)).Clear (p.curtains w q) := by
  rw [p.curtains_cross]
  exact AC.Bundle.Clear.crossMany fun j => p.M.clear (w j) (q j)

theorem curtains_anti [ArenaAPI] (w : ι → ℝ) {q r : ι → Portion}
    (h : ∀ j, (q j).Inside (r j)) :
    p.curtains w r ≤ p.curtains w q :=
  iSup_mono fun j => (p.arena w).cyl_mono j (p.M.inside (w j) (h j))

end OAI.NumberTheory.BSD.C09.Player

end

namespace OAI.NumberTheory.BSD.C10.Setup

open C09 Transport

variable {G : PhaseGroup} {D : Deck G}

structure Canvas (s : Setup D) where
  sec (c : Cfg) : s.P.External
  embed (c : Cfg) (i : Ind) : (sec c).fin i ⟶ₒ s.player.secCabin c i
  inj (c i) : Injective (embed c i)
  range (c i) : (D.A.nG.map (embed c i)).range = s.player.secStamp c i
  out {P : Pack palette} (x : Exit P) : s.P.External
  take {P : Pack palette} (x : Exit P) (i : Ind) :
    s.player.outCabin P i ⟶ₒ (out x).fin i
  surj {P : Pack palette} (x : Exit P) (i) : Surjective (take x i)
  ker {P : Pack palette} (x : Exit P) (i) : (D.A.nG.map (take x i)).ker =
    s.player.curtains (P.width s.player.N.a i) (x.portion s.player.N.a)

section
variable (s : Setup D) [s.player.Full]

theorem hasEmbed [ArenaAPI] [SectionAPI] (c : Cfg) :
    ∃ (X : s.P.External) (f : ∀ i, X.fin i ⟶ₒ s.player.secCabin c i),
      (∀ i, Injective (f i)) ∧ ∀ i, (D.A.nG.map (f i)).range = s.player.secStamp c i := by
  have h (i) : s.player.secStamp c i ∈ Set.range (D.A.nG.cut (X := s.player.secCabin c i)) := by
    rw [D.A.range_nG_cut]
    exact (s.player.secArena c i).clear_sec _
  choose U hU using h
  have ha : s.P.adm (fun i => (U i).sub) := by
    apply s.ultra.adm
    obtain ⟨r,hr⟩ := exists_gt (s.player.N.mixedV c.bg c.mat)
    refine ⟨r, ?_⟩
    filter_upwards [(s.player.secStamp_tendsto c).eventually (gt_mem_nhds hr)] with i hi
    rw [Pi.one_apply, one_mul, Cut.vol_sub, ← D.A.nG.len_cut, hU]
    exact le_of_lt hi
  refine ⟨.ofAdm ha, fun i => (U i).incl, fun i => (U i).incl_injective, fun i => ?_⟩
  rw [← AddFun.cut_range, Cut.range_incl, hU]

theorem hasTake {P : Pack palette} (x : Exit P) :
    ∃ (X : s.P.External) (f : ∀ i, s.player.outCabin P i ⟶ₒ X.fin i),
      (∀ i, Surjective (f i)) ∧ ∀ i, (D.A.nG.map (f i)).ker =
        s.player.curtains (P.width s.player.N.a i) (x.portion s.player.N.a) := by
  have h (i) : s.player.curtains (P.width s.player.N.a i) (x.portion s.player.N.a)
      ∈ Set.range (D.A.nG.cut (X := s.player.outCabin P i)) := by
    rw [D.A.range_nG_cut]
    exact s.player.clear_curtains _ _
  choose U hU using h
  have ha : s.P.adm (fun i => (U i).quot) := by
    apply s.ultra.adm
    refine ⟨x.weight s.player.N.a, Eventually.of_forall fun i => ?_⟩
    rw [Pi.one_apply, one_mul, Cut.vol_quot, ← D.A.nG.len_cut, hU]
    exact s.player.curtains_bound i x
  refine ⟨.ofAdm ha, fun i => (U i).proj, fun i => (U i).proj_surjective, fun i => ?_⟩
  rw [← AddFun.cut_ker, Cut.ker_proj, hU]

theorem hasCanvas [ArenaAPI] [SectionAPI] : Nonempty (Canvas s) := by
  choose sec embed inj hr using s.hasEmbed
  choose out take surj hk using (fun (P : Pack palette) (x : Exit P) => s.hasTake x)
  exact ⟨⟨sec, embed, inj, hr, out _, take _, surj _, hk _⟩⟩
end

namespace Canvas

variable {s : Setup D} (W : Canvas s)
  {c d z : Cfg} {P : Pack palette}

theorem hasRename (f : c.Iso d) (i : Ind) :
    ∃ u : (W.sec c).fin i ≅ₒ (W.sec d).fin i,
      W.embed d i ∘ₒ u.hom = (s.player.relabel f i).hom ∘ₒ W.embed c i := by
  refine Factor.monoIso ?_ (W.inj ..) ?_
  · exact (s.player.relabel f i).injective.comp (W.inj c i)
  · apply D.A.nG.injective_cut
    rw [AddFun.cut_range, AddFun.cut_range, AddFun.map_comp, Hom.range_comp, W.range, W.range]
    exact s.player.relabel_stamp f i

theorem hasSplit [ArenaAPI] [s.player.T.Sound] (b : Block c d z) (i : Ind) :
    ∃ u : (W.sec d).fin i ≅ₒ (W.sec c).fin i ⊗ₒ (W.sec z).fin i,
      W.embed c i ⊗ₕ W.embed z i ∘ₒ u.hom = (s.player.block b i).hom ∘ₒ W.embed d i := by
  refine Factor.monoIso ?_ (Hom.tens_injective (W.inj ..) (W.inj ..)) ?_
  · exact (s.player.block b i).injective.comp (W.inj d i)
  · apply D.A.nG.injective_cut
    rw [AddFun.cut_range, AddFun.cut_range, AddFun.map_comp, Hom.range_comp,
      D.A.nG_map_tens, Hom.range_tens, W.range, W.range, W.range]
    exact s.player.block_stamp b i

theorem hasNil (i : Ind) :
    ∃ u : (W.sec (.blank palette .empty)).fin i ≅ₒ D.A.N.unit,
      u.hom = (s.player.blank i).hom ∘ₒ W.embed _ i := by
  have h : Surjective (W.embed (.blank palette .empty) i) := by
    apply Hom.range_eq_top.mp
    apply D.A.nG.injective_cut
    rw [AddFun.cut_range, W.range, Player.secStamp, Player.stamp, AddFun.cut_top]
    let := Player.empty_blank (spanN i)
    simp [Arena.sec]
  let e : (W.sec (.blank palette .empty)).fin i ≅ₒ s.player.secCabin _ i :=
    ⟨W.embed _ i, W.inj _ i, h⟩
  exact ⟨e.trans (s.player.blank i), rfl⟩

theorem hasExit (f : Face c d P) (x : Exit P) (i : Ind) :
    ∃ u : (W.sec d).fin i ⟶ₒ (W.sec c).fin i ⊗ₒ (W.out x).fin i,
      W.embed c i ⊗ₕ ((W.out x).fin i).id ∘ₒ u =
        (s.player.secCabin c i).id ⊗ₕ W.take x i ∘ₒ
          (s.player.face f i).hom ∘ₒ W.embed d i := by
  obtain ⟨j,h⟩ := s.player.exists_partialExit f i (W.inj c i) (W.range c i) (W.range d i)
  exact ⟨_, Factor.whisker h (W.take x i)⟩

theorem hasProjection [ArenaAPI] {x y : Exit P} (h : x ≤ y) (i : Ind) :
    ∃ u : (W.out y).fin i ⟶ₒ (W.out x).fin i,
      u ∘ₒ W.take y i = W.take x i := by
  apply Factor.epi (W.surj y i)
  rw [← D.A.nG.cut_le_cut, AddFun.cut_ker, AddFun.cut_ker, W.ker, W.ker]
  exact s.player.curtains_anti _ (Exit.portion_inside h _)

variable [ArenaAPI] [s.player.T.Sound]

def rep : Representation s where
  data := {
    sec := W.sec
    out := W.out
    rename f := .ofFin (fun i => (W.hasRename f i).choose)
    split b := .ofFin (fun i => (W.hasSplit b i).choose)
    nil := .ofFin (fun i => (W.hasNil i).choose)
    exit f x := .ofFin (fun i => (W.hasExit f x i).choose)
    π h := .ofFin (fun i => (W.hasProjection h i).choose)
  }
  embed := W.embed
  take := W.take

theorem genuine : (Actual.mk s W.rep).Genuine where
  embed_injective := W.inj
  range_embed := W.range
  take_surjective := W.surj
  ker_take := W.ker
  embed_rename f i := (W.hasRename f i).choose_spec
  embed_split b i := (W.hasSplit b i).choose_spec
  embed_nil i := (W.hasNil i).choose_spec
  embed_exit f x i := (W.hasExit f x i).choose_spec
  π_take h i := (W.hasProjection h i).choose_spec

end Canvas

public theorem exists_genuine (s : Setup D) [s.player.Full] [ArenaAPI] [SectionAPI] :
    ∃ r : Representation s, (Actual.mk s r).Genuine := by
  obtain ⟨W⟩ := s.hasCanvas
  exact ⟨_, W.genuine⟩

end OAI.NumberTheory.BSD.C10.Setup
