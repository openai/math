module
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.Run
import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkCut
import OAI.NumberTheory.BSD.RADCOM.C09.Relax.Pressure
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Relax
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Neutral

/-!
# Run output

On clear board cuts we can read pressure by passage through the
flat system. And in the `Dive` situation we can lift prices if
cuts giving the lower bound agree in inner rank.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Exposure
open Sheet Diag Filter Topology

variable [UPTheory] {W V D : Coh} [W.Here] [V.Here] [D.Here]
    {U : Ultrafilter ℕ} {J : Joint U W V} {L : Joint NW.ul V D}
    {K : Joint (NW.total U) W D}
    {ν : Coh.Limit.Flatten Prod.mk (fun _ => W) (fun _ => J) L K}
    {δ : J.Const} {o : Outer δ.toStrong L}
variable {e e' : o.g.Link} {x x' : NW → W.N.Ob} {R R' : Pack δ.toStrong L}
    {g g' : NW × ℕ → W.G.Arr} {A A' : NW × ℕ → W.C.Ob} {B B' : D.C.Ob}


variable {u : NW → W.N.Cut}

theorem Along.cut (h : Along o e x R)
    (hu : ∀ᶠ i in (NW.ul : Filter _), u i ≤ (x i).full) :
    R.g.Cut (fun i => δ.g.cut (W.νη.cut (u i))) (e.cut (UP.cut NW.ul u)) := by
  rw [← h.link]
  exact o.cut_link R h.board hu

theorem Trace.cut (a : Trace ν o e x g A B)
    (hu : ∀ᶠ i in (NW.ul : Filter _), u i ≤ (x i).full) :
    a.c.g.Cut (fun ij => (g ij).comap (W.νη.cut (u ij.1))) (e.cut (UP.cut NW.ul u)) := by
  have hn := (ν.glue_cut a.glue (d := fun ij => W.νη.cut (u ij.1))
    (hu.mono fun i hi => δ.const_cut (W.νη.cut_le_fullT hi))).mpr (a.along.cut hu)
  have hc := a.arr.comap hn
  rwa [Ob.comap_id, inf_of_le_left (hn.le_full.trans_eq (congrArg _
    ((ν.glue_tgt a.glue).trans a.along.tgt)))] at hc

theorem Run.pressure (h : Run ν o e x g A B)
    {ι : Type} [Fintype ι] (w : ι → ℝ) {u : ι → NW → W.N.Cut}
    (hu : ∀ k, ∀ᶠ i in (NW.ul : Filter _), u k i ≤ (x i).full) (t : ℝ) :
    Tendsto (fun ij => (W.D (A ij)).P
      ⟨w, fun k => (g ij).comap (W.νη.cut (u k ij.1))⟩ t) (NW.total U)
      (𝓝 ((D.D B).P ⟨w, fun k => e.cut (UP.cut NW.ul (u k))⟩ t)) := by
  obtain ⟨a⟩ := h
  rw [← a.src, ← congrArg D.D a.tgt]
  exact a.c.relaxed.tendsto_P ⟨fun _ => tendsto_const_nhds, fun k => a.cut (hu k)⟩ tendsto_const_nhds

omit [UPTheory] in
private theorem bdd_lim {I : Type} {u : Ultrafilter I} {f : I → ℝ} {b d : ℝ}
    (hb : ∀ᶠ i in (u : Filter _), f i ≤ b)
    (hd : ∀ x < d, ∀ᶠ i in (u : Filter _), x < f i) :
    ∃ a, Tendsto f u (𝓝 a) ∧ d ≤ a := by
  obtain ⟨x,hx⟩ := exists_lt d
  have e : ∀ᶠ i in (u : Filter _), f i ∈ Set.Icc x b :=
    ((hd x hx).and hb).mono fun _ h => ⟨h.1.le,h.2⟩
  obtain ⟨a,-,h⟩ := isCompact_iff_ultrafilter_le_nhds.mp
    (isCompact_Icc (a := x) (b := b)) (u.map f) (le_principal_iff.mpr e)
  have t : Tendsto f u (𝓝 a) := h
  exact ⟨a, t, le_of_forall_lt_imp_le_of_dense fun y hy =>
    ge_of_tendsto t ((hd y hy).mono fun _ => le_of_lt)⟩

theorem Dive.price (h : Dive ν o e x g A R)
    (hu : ∀ᶠ i in (NW.ul : Filter _), u i ≤ (x i).full)
    {v : NW × ℕ → W.G.Cut}
    (close : ∀ᶠ i in (NW.ul : Filter _),
      Tendsto (fun j => dist (v (i,j)) ((g (i,j)).comap (W.νη.cut (u i)))) U (𝓝 0))
    (hv : ∀ᶠ ij in (NW.total U : Filter _), W.Reg (A ij) (v ij))
    {d : ℝ} (hd : ∀ a < d, ∀ᶠ ij in (NW.total U : Filter _), a < W.deg (A ij) (v ij)) :
    R.Price (e.cut (UP.cut NW.ul u)) d := by
  obtain ⟨ha,l,c,t,rfl,arr⟩ := h
  have inside : ∀ᶠ i in (NW.ul : Filter _),
      (l i).Cut (fun j => v (i,j)) (δ.g.cut (W.νη.cut (u i))) := by
    filter_upwards [ν.glue_src (ν.bm_glue t), fubiniOn.eventually.mp (hv.and c.eta_src),
      arr, hu, close] with i hi ri ai ui ci
    have k : (still δ (x i)).Cut _ _ := δ.const_cut (W.νη.cut_le_fullT ui)
    have r := ai.comap k
    rw [Ob.comap_id, inf_of_le_left k.le_full] at r
    have s := (l i).cut_self (A := fun j => v (i,j)) (by
      filter_upwards [hi, ri] with j hj rj
      rw [← hj, ← rj.2]; exact rj.1.le)
    exact dist_eq_zero.mp (tendsto_nhds_unique (s.dist r) ci) ▸ s
  obtain ⟨b,hb⟩ := c.relax.bdd
  obtain ⟨a,tl,dl⟩ := bdd_lim (b := b) ((hb.and hv).mono fun ij hij => hij.1 hij.2) hd
  obtain ⟨reg,r,lim,le⟩ := ν.bm_price t inside hv tl
  refine ⟨fun i => W.νη.cut (u i), r, ⟨?_, reg, ha.cut hu, lim⟩, dl.trans le⟩
  filter_upwards [ha.board, hu] with i hi ui
  rw [hi]
  exact W.clear_νη ui

end OAI.NumberTheory.BSD.RADCOM.C10.Exposure
