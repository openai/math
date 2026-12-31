module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Tile
public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Kit.Wing
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Triangle
import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Test.Mask

/-!
# Block compatibility between kit and wing; existence of clearing matrices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab


open BKF
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
variable {ι : Type} [Fintype ι] [DecidableEq ι] {t : Tile p R} {K : Kit p ι}
variable {N : ℕ} {F : Matrix ι ι R}

variable {W : K.Wing} {l u : ℤ}

lemma tri_up (h : W.Sound.{0}) (lu : l ≤ u) :
    Tri (Upq K l u) (Upq W.over l u) := by
  obtain ⟨_,e⟩ := h.up (WithBot.coe_le_coe.mpr lu)
  rw [Upq,Upq,e]
  exact Tri.block.map _

lemma tri_dn (h : W.Sound.{0}) (lu : l ≤ u) :
    Tri (Dnq K l u) (Dnq W.over l u) := by
  obtain ⟨_,e⟩ := h.dn (WithBot.coe_le_coe.mpr lu)
  rw [Dnq,Dnq,e]
  exact Tri.block.map _

lemma tri_D (h : W.Sound.{0}) (lu : l ≤ u) :
    Tri (Dq K l u) (Dq W.over l u) := by
  have loc : ∀ i ∈ Finset.Ico l u, Tri (K.decode i u) (W.over.decode i u) := by
    intro i hi
    obtain ⟨_,e⟩ := h.decode (leg_hi hi)
    rw [e]
    exact Tri.block
  have le : W.over.leg = K.leg := by funext i; rw [Kit.leg,Kit.leg,h.w]
  constructor
  · intro j k
    change glue _ W.over.leg _ = glue _ K.leg _
    rw [le]
    exact glue_congr _ fun i hi => (loc i hi).top j k
  · exact fun j k =>
      (glue_spec ((shards p lu).pow W.over.w) (fun i => W.over.decode i u (.inr j) (.inl k))).2
        (fun i hi => (loc i hi).zero ..)

lemma Tile.Good.tri {G : Matrix K.Wide K.Wide R}
    (h : t.Good) (hw : W.Sound.{0}) (hk : t.Marked K N F) (hg : t.Marked W.over N G) :
    Tri (t.C K F) (t.C W.over G) := by
  obtain ⟨L,hL,eL⟩ := hk.clears
  obtain ⟨M,hM,eM⟩ := hg.clears
  obtain ⟨_,tri⟩ := hw.triangular _ h.sound hL.moves hM.moves
  have loc : Tri (F.map t.T.loc) (G.map t.T.loc) := by
    rw [eL,eM,tri]
    exact Tri.block.smul _
  have gl : Tri F G :=
    ⟨fun i j => h.sound.loc_inj (loc.top i j),fun i j =>
      h.sound.loc_inj ((loc.zero i j).trans (map_zero _).symm)⟩
  refine Tri.mul ?_ (gl.map _)
  rw [Tile.P,Tile.P,hw.n]
  exact ((tri_up hw h.qb).map _).smul _

open Filter

lemma Tile.Good.exists_marked (h : t.Good) (hk : K.Sound.{0}) :
    ∀ᶠ N in atTop, ∃ F, t.Marked K N F := by
  obtain ⟨M,hM⟩ := hk.transport t.T h.sound
    (show t.T.Clean t.q from fun i hi => h.clean i (h.uq.trans hi))
  obtain ⟨x,hx⟩ := h.sound.ratio
  obtain ⟨n,d⟩ := hx.1
  obtain ⟨m,mask⟩ := t.T.exists_maskBound K.colors
  filter_upwards [eventually_ge_atTop (n+m)] with N hN
  have fee : K.Fee t.T (t.T.Z ^ N) := by
    refine .inr ⟨x,_,hx,mask,dvd_trans ?_ (pow_dvd_pow _ hN)⟩
    rw [pow_add]
    exact mul_dvd_mul d dvd_rfl
  obtain ⟨F,e⟩ := hM.clear fee
  exact ⟨F,fee,M,hM,e⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab
