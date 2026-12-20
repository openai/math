module
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.AdmOps
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Segment
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Relax
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.BArr
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.BundleSplit
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Domain

/-!
# Proof of bundle laws
-/

namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet Filter Topology

variable {ι : Type*} {U : Ultrafilter ι} {W : ι → Coh}
variable [∀ i, (W i).Metric]

public theorem Adm.pieces_iff {A : ∀ i, (W i).C.Ob} {X : ∀ i, (W i).G.Cut} :
    Adm.Pieces U W A X ↔
      (∀ᶠ i in U, (W i).Reg (A i) (X i)) ∧
      SLaw.UI (fun i => ((W i).D (A i)).seg ⊥ (X i)) U ∧
      SLaw.UI (fun i => ((W i).D (A i)).seg (X i) ((W i).η.ob (A i)).full) U := by
  constructor
  · intro h
    exact ⟨h.reg,
      h.pre.ui.congr (h.reg.mono fun _ r => r.slope_pre),
      h.post.ui.congr (h.reg.mono fun _ r => r.slope_post)⟩
  · rintro ⟨e,l,r⟩
    exact ⟨e,
      ⟨e.mono (fun _ h => h.bundle_pre), l.congr (e.mono fun _ h => h.slope_pre.symm)⟩,
      ⟨e.mono (fun _ h => h.bundle_post), r.congr (e.mono fun _ h => h.slope_post.symm)⟩⟩

namespace Ultra

variable [Small.{1} ι] [UPTheory]
variable {V : Coh} [V.Metric] {L : Ultra U W V}

namespace BLink

variable (a b : L.BLink) {f : ∀ i, (W i).C.Arr}

theorem criterion {X Y} :
    a.Recover X Y ↔ a.g.Cut X Y ∧ Adm.Pieces U W a.src X := by
  rw [Adm.pieces_iff]
  exact a.recover_iff_ui

theorem tendsto_degree : Tendsto (fun i => (W i).d (a.src i)) U (𝓝 (V.d a.tgt)) := by
  simpa only [deg_full] using a.recover_full.lim

variable [∀ i, (W i).Strict] [V.Strict]

theorem integral_limit {g} (hf : ∀ᶠ i in U, f i :ₒ a.src i ⟶ b.src i)
    (h : a.g.Arr b.g (fun i => (W i).η.arr (f i)) g) :
    V.Integral a.tgt b.tgt g := by
  have k := (a.plus b).criterion.mpr ⟨h.graph, a.adm.pieces_graph b.adm hf⟩
  have r : V.Rational a.tgt b.tgt g :=
    ⟨a.bundle_tgt, b.bundle_tgt, by rw [a.eta_tgt,b.eta_tgt]; exact h.on, k.reg⟩
  refine r.pole_zero_iff.mp (sub_eq_zero.mpr (tendsto_nhds_unique a.tendsto_degree (k.lim.congr' ?_)))
  exact (hf.and b.bundle_src).mono fun i hi => (W i).deg_graph hi.1 hi.2

theorem arr_pass (hf : ∀ᶠ i in U, f i :ₒ a.src i ⟶ b.src i) :
    a.Arr b f (a.arr b f) where
  host := hf
  on := a.arr_on b _
  eta := by
    have h := a.g.arr_self b.g (f := fun i => (W i).η.arr (f i)) (by
      filter_upwards [hf,a.eta_src,b.eta_src] with i hi xa xb
      rw [← xa,← xb]
      exact (W i).η.arr_on hi)
    rw [arr,(a.integral_limit b hf h).eta_lift]
    exact h

theorem tgt_unique (s : a.g = b.g) (e : ∀ᶠ i in U, a.src i = b.src i) : a.tgt = b.tgt := by
  have i := a.integral_limit b (f := fun i => (a.src i).id)
    (e.mono fun _ hi => ⟨rfl,hi⟩)
    ((a.id_eta b s).congr (.of_forall fun i => ((W i).η.arr_idT _).symm))
  have below : V.Below a.tgt b.tgt := ⟨i⟩
  exact below.eq_of_d (tendsto_nhds_unique a.tendsto_degree (b.tendsto_degree.congr'
    (e.mono fun _ hi => congrArg _ hi.symm))).ge

variable {a b}

omit [∀ i, (W i).Strict] [V.Strict] in
theorem short_pass {c : L.BLink} {g f' g'}
    (hf : a.Arr b f f') (hg : b.Arr c g g')
    (ex : ∀ᶠ i in U, ShortExact (f i) (g i)) :
    ShortExact f' g' := by
  refine shortExact_of_deg hf.on hg.on a.bundle_tgt c.bundle_tgt
    (hf.eta.shortExact hg.eta (ex.mono fun i hi => (W i).η.shortExact_arrT hi)) ?_ ?_
  · refine tendsto_nhds_unique b.tendsto_degree
      ((a.tendsto_degree.add c.tendsto_degree).congr' ?_)
    filter_upwards [ex,hf.host,hg.host] with i hi h k
    simpa only [h.src,h.tgt,k.tgt] using ((W i).d_shortExact hi).symm
  · have k := b.criterion.mpr
      ⟨hf.eta.im, a.adm.pieces_shortExact c.adm hf.host hg.host ex⟩
    refine tendsto_nhds_unique (k.lim.congr' ?_) a.tendsto_degree
    filter_upwards [hf.host,hg.host,ex,c.bundle_src] using fun _ => deg_shortExact

end BLink

public theorem bundleLaws [∀ i, (W i).Strict] [V.Strict] (L : Ultra U W V) :
    L.BundleLaws where
  d a := a.tendsto_degree
  slope a := a.fullRelax.tendsto_slope
  recover_iff := by
    intros
    rw [BLink.criterion]
    exact ⟨fun ⟨c,p⟩ => ⟨c,p.reg,p.pre,p.post⟩,
      fun ⟨c,r,l,k⟩ => ⟨c,r,l,k⟩⟩
  arr a b := a.arr_pass b
  short := BLink.short_pass
  unique h k := BLink.tgt_unique ⟨_,_,_,h⟩ ⟨_,_,_,k⟩ rfl

end Ultra
end OAI.NumberTheory.BSD.RADCOM.Coh
