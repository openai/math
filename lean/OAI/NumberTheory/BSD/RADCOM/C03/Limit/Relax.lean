module
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Ultra
public import OAI.NumberTheory.BSD.RADCOM.C09.Relax.Slope
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.CohLaw
import OAI.NumberTheory.BSD.RADCOM.C04.Lift.LinkCone

/-!
# Relaxation for bundle links

Transform convergence, interval slope convergence, UI recovery,
optimizer limits; basic recovery on intervals.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Filter Topology

variable {ι : Type*}

open OAI.NumberTheory.HeckeWeil.AR in
theorem ValCone.congr_host
    {L : ι → Type*} {M : Type*}
    [∀ i, ValLat (L i)] [∀ i, OrderBot (L i)] [ValLat M] [OrderBot M] [Strict M]
    {l : Filter ι} [l.NeBot] {s s' : ∀ i, L i} {t : M}
    {R : (∀ i, L i) → M → Prop} {r : ι → ℝ}
    (h : ValCone l s t R r) (e : ∀ᶠ i in l, s i = s' i) :
    ValCone l s' t R r :=
  { h with
    top := h.congr h.top e
    src := fun hx => ((h.src hx).and e).mono fun _ hi => hi.1.trans_eq hi.2
    exists_rep := fun hx =>
      h.exists_rep ((hx.and e).mono fun _ hi => hi.1.trans_eq hi.2.symm) }

namespace Coh.Ultra.BLink
open Sheet

variable [Small.{1} ι] [UPTheory]
variable {U : Ultrafilter ι} {W : ι → Coh} {V : Coh} {L : Ultra U W V}
variable (a : L.BLink)
variable {xs ys zs : ∀ i, (W i).G.Cut} {x y z : V.G.Cut}
variable {ts : ι → ℝ} {t : ℝ}

theorem valCone : ValCone U (fun i => ((W i).η.ob (a.src i)).full)
    (V.η.ob a.tgt).full a.g.Cut := by
  rw [a.eta_tgt]
  exact a.g.valCone.congr_host (a.eta_src.mono fun _ hi => congrArg _ hi.symm)

theorem relaxed : Deg.Relaxed U (fun i => ((W i).η.ob (a.src i)).full)
    (V.η.ob a.tgt).full a.g.Cut (fun i => (W i).D (a.src i)) (V.D a.tgt) :=
  ⟨a.relax, a.valCone, .of_forall fun i X h => (show (W i).Reg _ X from h).le,
    ⊥, a.bundle_tgt.law.bot⟩

theorem ev_law : ∀ᶠ i in U, ((W i).D (a.src i)).Law :=
  a.bundle_src.mono fun _ hi => hi.law

variable {a} in
theorem Recover.recovers (h : a.Recover xs x) :
    Deg.Recover U a.g.Cut (fun i => (W i).D (a.src i)) (V.D a.tgt) xs x :=
  a.recover_iff.mp h

theorem lower_bound (hx : a.g.Cut xs x) (ev : ∀ᶠ i in U, (W i).Reg (a.src i) (xs i))
    (ht : Tendsto ts U (𝓝 t)) (le : ∀ᶠ i in U, ts i ≤ (W i).deg (a.src i) (xs i)) :
    V.Reg a.tgt x ∧ t ≤ V.deg a.tgt x :=
  a.relax.lower_bound hx ev ht le

theorem recover_of_ge (hx : a.g.Cut xs x) (ev : ∀ᶠ i in U, (W i).Reg (a.src i) (xs i))
    (ht : Tendsto ts U (𝓝 (V.deg a.tgt x)))
    (le : ∀ᶠ i in U, ts i ≤ (W i).deg (a.src i) (xs i)) :
    a.Recover xs x :=
  a.recover_iff.mpr (a.relax.recover_of_ge hx ev ht le)

theorem recover_bot : a.Recover ⊥ ⊥ := by
  apply a.recover_iff.mpr
  refine ⟨a.valCone.bot, a.bundle_tgt.law.bot, a.ev_law.mono (fun _ hi => hi.bot), ?_⟩
  rw [a.bundle_tgt.law.deg_bot]
  exact tendsto_const_nhds.congr' (a.ev_law.mono fun _ hi => hi.deg_bot.symm)

theorem tendsto_H (ht : Tendsto ts U (𝓝 t)) :
    Tendsto (fun i => ((W i).D (a.src i)).H (ts i)) U (𝓝 ((V.D a.tgt).H t)) :=
  a.relaxed.tendsto_H ht

theorem opt (hx : a.g.Cut xs x) (ht : Tendsto ts U (𝓝 t))
    (hopt : ∀ᶠ i in U, ((W i).D (a.src i)).Opt (ts i) (xs i)) :
    a.Recover xs x ∧ (V.D a.tgt).Opt t x :=
  (a.relaxed.opt hx ht hopt).imp_left a.recover_iff.mpr

namespace Recover

variable {a}

theorem lattice (hx : a.Recover xs x) (hy : a.Recover ys y)
    (le : V.deg a.tgt (x ⊓ y) + V.deg a.tgt (x ⊔ y) ≤ V.deg a.tgt x + V.deg a.tgt y) :
    a.Recover (xs ⊓ ys) (x ⊓ y) ∧ a.Recover (xs ⊔ ys) (x ⊔ y) :=
  ((a.relax.supermod a.valCone.repLat a.ev_law hx.recovers hy.recovers).2.2.2 le).imp
    a.recover_iff.mpr a.recover_iff.mpr

theorem inf_sup (hx : a.Recover xs x) (hy : a.Recover ys y) (le : x ≤ y) :
    a.Recover (xs ⊓ ys) x ∧ a.Recover (xs ⊔ ys) y :=
  (a.relax.recover_inf_sup a.valCone.repLat a.ev_law hx.recovers hy.recovers le).imp
    a.recover_iff.mpr a.recover_iff.mpr

theorem between (hx : a.Recover xs x) (hy : a.Recover ys y)
    (hz : V.Reg a.tgt z) (xz : x ≤ z) (zy : z ≤ y) :
    ∃ zs, a.Recover zs z ∧ ∀ i, xs i ≤ ys i → xs i ≤ zs i ∧ zs i ≤ ys i := by
  obtain ⟨zs,hzs,l⟩ := a.relax.recover_between a.valCone.repLat a.ev_law
    hx.recovers hy.recovers hz xz zy
  exact ⟨zs,a.recover_iff.mpr hzs,l⟩

theorem onSeg (hx : a.Recover xs x) (hy : a.Recover ys y)
    (le : ∀ᶠ i in U, xs i ≤ ys i) :
    Deg.Relaxed U (fun i => ((W i).η.ob (a.src i)).full) (V.η.ob a.tgt).full a.g.Cut
      (fun i => ((W i).D (a.src i)).onSeg (xs i) (ys i))
      ((V.D a.tgt).onSeg x y) :=
  a.relaxed.restrict_Icc a.ev_law hx.recovers hy.recovers le

theorem opt_onSeg (hx : a.Recover xs x) (hy : a.Recover ys y)
    (hz : a.g.Cut zs z) (ht : Tendsto ts U (𝓝 t))
    (hopt : ∀ᶠ i in U, (((W i).D (a.src i)).onSeg (xs i) (ys i)).Opt (ts i) (zs i)) :
    a.Recover zs z ∧ ((V.D a.tgt).onSeg x y).Opt t z := by
  have le : ∀ᶠ i in U, xs i ≤ ys i := hopt.mono fun _ h => h.1.2.1.trans h.1.2.2
  obtain ⟨hz, opt⟩ := (hx.onSeg hy le).opt hz ht hopt
  exact ⟨a.recover_iff.mpr hz.of_restrict, opt⟩

end Recover

variable [∀ i, (W i).Metric] [V.Metric]

theorem fullRelax : Deg.FullRelax U (fun i => ((W i).η.ob (a.src i)).full)
    (V.η.ob a.tgt).full a.g.Cut (fun i => (W i).D (a.src i)) (V.D a.tgt) :=
  a.relax.fullRelax a.valCone (a.bundle_src.mono fun _ hi => hi.fullOn)
    a.adm.ui a.bundle_tgt.fullOn

theorem recover_full :
    a.Recover (fun i => ((W i).η.ob (a.src i)).full) (V.η.ob a.tgt).full :=
  a.recover_iff.mpr a.fullRelax.recover_top

variable {a}

theorem Recover.tendsto_seg (hx : a.Recover xs x) (hy : a.Recover ys y)
    (le : ∀ᶠ i in U, xs i ≤ ys i) :
    Tendsto (fun i => ((W i).D (a.src i)).seg (xs i) (ys i))
      U (𝓝 ((V.D a.tgt).seg x y)) :=
  a.fullRelax.tendsto_seg hx.recovers hy.recovers le

variable (a) in
theorem recover_iff_ui :
    a.Recover xs x ↔ a.g.Cut xs x ∧ (∀ᶠ i in U, (W i).Reg (a.src i) (xs i)) ∧
      SLaw.UI (fun i => ((W i).D (a.src i)).seg ⊥ (xs i)) U ∧
      SLaw.UI (fun i => ((W i).D (a.src i)).seg (xs i) ((W i).η.ob (a.src i)).full) U :=
  a.recover_iff.trans a.fullRelax.recover_iff

end Coh.Ultra.BLink
end OAI.NumberTheory.BSD.RADCOM
