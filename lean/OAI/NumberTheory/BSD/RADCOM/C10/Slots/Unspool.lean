module
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.Run
import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkArr
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawUI
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.BundleLaw
import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkCut

/-!
# Making arithmetic runs

* UI and neutrality from slope-dev.
* Given a UI flat sequence and generic embeddings as in
  `Run`, if rank loss tends to zero already on the inner level,
  produce pack via BM flattening.
* For flat sequences constant on inner level with no such early rank
  requirement, produce a run realized also via outer limit.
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


omit [UPTheory] in
theorem adm_dev {r : ℝ} (h : Tendsto (fun ij => (W.η.ob (A ij)).rk) (NW.total U) (𝓝 r))
    (d : Tendsto (fun ij => (W.slope (A ij)).dev 0) (NW.total U) (𝓝 0))
    (b : ∀ ij, W.Bundle (A ij)) :
    Coh.Adm (NW.total U) (fun _ => W) A := by
  have hm : Tendsto (fun ij => (W.slope (A ij)).mass) (NW.total U) (𝓝 r) :=
    h.congr fun ij => (b ij).slope_mass.symm
  exact ⟨.of_forall b, .of_tendsto
    (SLaw.tendsto_dirac_scale (ge_of_tendsto' hm fun _ => SLaw.mass_nonneg _) hm d)⟩

theorem Run.neutral (h : Run ν o e x g A B)
    (d : Tendsto (fun ij => (W.slope (A ij)).dev 0) (NW.total U) (𝓝 0)) :
    D.Neutral B := by
  obtain ⟨a⟩ := h
  rw [← a.src] at d
  rw [← a.tgt, Coh.Neutral, a.c.bundle_tgt.semi_iff]
  exact ((D.slope a.c.tgt).dev_eq_zero 0).mp
    (tendsto_nhds_unique ((Coh.Ultra.BundleLaws.slope a.c).slDev 0) d) |>.symm

omit [W.Here] [V.Here] in
private theorem back {ι : Type} {F : Ultrafilter ι} {J : Joint F W V}
    (l : J.g.UPLink) {X : ι → W.G.Ob} {f : ι → W.G.Arr}
    (hr : Tendsto (fun i => (X i).rk) F (𝓝 l.tgt.rk))
    (hf : ∀ᶠ i in (F : Filter _), f i :ₒ X i ⟶ l.src i)
    (hm : ∀ i, (f i).Mono) :
    ∃ m : J.g.UPLink, m.src = X ∧ m.tgt = l.tgt ∧ m.Arr l f l.tgt.id := by
  have hx : UP.Fits F X := .of_tendsto hr
  apply l.exists_back hx hf _ (by wt) (Ob.iso_id _)
  apply (UP.arr_mono (.of_on hx l.fits hf) (.of_forall hm)).iso_of_le
  rw [(UP.arr_on hf).src, (UP.arr_on hf).tgt,
    tendsto_nhds_unique (UP.ob_rk l.fits) l.rk, tendsto_nhds_unique (UP.ob_rk hx) hr]

private theorem rk_delta (δ : J.Const) (X) : (δ.g.ob X).rk = X.rk :=
  tendsto_nhds_unique (δ.link X).rk tendsto_const_nhds

variable (ν)

theorem Along.horizontal (h : Along o e x R) (hn : R.NL)
    (ha : Coh.Adm (NW.total U) (fun _ => W) A)
    (hr : ∀ i, Tendsto (fun j => (W.η.ob (A (i,j))).rk) U (𝓝 (x i).rk))
    (hf : ∀ ij, g ij :ₒ W.η.ob (A ij) ⟶ W.νη.ob (x ij.1))
    (hm : ∀ ij, (g ij).Mono) :
    ∃ P, Dive ν o e x g A P := by
  have hrt (i) : (still δ (x i)).tgt.rk = (x i).rk := by
    change (δ.g.ob _).rk = _
    rw [rk_delta δ, W.νη.rk_ob (W.νη.dom_all _)]
  choose l ls lt la using fun i =>
    back (still δ (x i)) (X := fun j => W.η.ob (A (i,j))) (f := fun j => g (i,j))
      (by rw [hrt]; exact hr i) (.of_forall fun j => hf _) (fun j => hm _)
  obtain ⟨m,g1,s⟩ := ν.exists_flat_of l R.g
    ((h.mid hn).mono fun i => (lt i).trans)
    (A := fun ij => W.η.ob (A ij))
    (.of_forall fun i => .of_forall fun j => (congrFun (ls i) j).symm)
  let c := K.mkBLink ha m (.of_forall fun ij => (congrFun s ij).symm)
  obtain ⟨b,hb,bg⟩ := ν.exists_bm_of c g1
  have fit : Fit δ.toStrong NW.ul R.n b.src := by
    apply Fit.of_ae
    filter_upwards [h.board, b.eta_src, h.mid hn] with i hi ej mid
    rw [hi, ej, bg, ← mid]
    exact ⟨W.neutral_widen _, rfl⟩
  exact ⟨⟨b,R.n,fit⟩,
    ⟨((o.link_inj (P := ⟨b,R.n,fit⟩) (Q := R)).mpr ⟨.rfl, congrArg _ bg⟩).trans h.link, h.board⟩,
    l, c, hb, rfl, .of_forall la⟩

theorem Along.vertical {g : NW → W.G.Arr} {A : NW → W.C.Ob}
    (h : Along o e x R) (hn : R.NL)
    (ha : Coh.Adm (NW.total U) (fun _ => W) (fun ij => A ij.1)) (b : ∀ i, W.Bundle (A i))
    (hr : Tendsto (fun ij : NW × ℕ => (W.η.ob (A ij.1)).rk) (NW.total U) (𝓝 e.src.rk))
    (hf : ∀ i, g i :ₒ W.η.ob (A i) ⟶ W.νη.ob (x i))
    (hm : ∀ i, (g i).Mono) :
    ∃ p : L.BLink, Run ν o e x (fun ij => g ij.1) (fun ij => A ij.1) p.tgt ∧
      p.src = (fun i => δ.c.ob (A i)) ∧
      p.g.Arr R.g (fun i => δ.g.arr (g i)) R.base.id := by
  obtain ⟨n,t,s⟩ := ν.exists_flat_of (fun i => still δ (x i)) R.g (h.mid hn)
    (A := fun ij => W.νη.ob (x ij.1)) (.of_forall fun _ => .of_forall fun _ => rfl)
  have nt : n.tgt = e.tgt := (ν.glue_tgt t).trans h.tgt
  obtain ⟨m,ms,-,ma⟩ := back n (f := fun ij => g ij.1) (X := fun ij => W.η.ob (A ij.1))
    (by rwa [nt, e.rk_tgt]) (.of_forall fun ij => by rw [s]; exact hf _) (fun ij => hm _)
  let c := K.mkBLink ha m (.of_forall fun ij => (congrFun ms ij).symm)
  obtain ⟨o',t',-⟩ := ν.exists_outer_of (fun i => δ.link (W.η.ob (A i))) m
    (.of_forall fun i => .of_forall fun j => congrFun ms _) (.of_forall fun _ => rfl)
  refine ⟨⟨_,_,_,(ν.glue_pass t' (A := fun ij => A ij.1) (B := fun i => δ.c.ob (A i))
    (.of_forall fun i => (δ.blink (b i)).pass)).mp c.pass⟩,
    ⟨⟨R,h,n,t,c,rfl,rfl,nt ▸ ma⟩⟩, rfl, ?_⟩
  refine (ν.glue_arr t' t (d := fun ij => g ij.1) (e := fun i => δ.g.arr (g i))
    (.of_forall fun i => δ.const_arr (hf i))).mp ?_
  have : n.tgt = R.base := (ν.glue_tgt t).trans R.b.eta_tgt.symm
  exact this ▸ ma

end OAI.NumberTheory.BSD.RADCOM.C10.Exposure
