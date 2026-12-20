module
public import OAI.NumberTheory.BSD.RADCOM.C06.Paired.Clear.Defs
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Defs
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.LinearDefs
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Core

import OAI.NumberTheory.BSD.RADCOM.C06.Paired.Clear.Needle
import OAI.NumberTheory.BSD.RADCOM.C03.Clear.Basic
import OAI.NumberTheory.BSD.RADCOM.Pencil.BLimit.Canonical
import OAI.NumberTheory.BSD.RADCOM.Pencil.BLimit.Exact
import OAI.NumberTheory.BSD.RADCOM.Pencil.BLimit.Linear
import OAI.NumberTheory.BSD.RADCOM.Pencil.BLimit.Cut

/-! Producing the pen on an unrestricted limit. Cheap limits
and hence almost cheap limits are clear. -/

namespace OAI.NumberTheory.BSD.RADCOM.Paired

open Coh Ultra OAI.NumberTheory.HeckeWeil.AR Sheet Filter Topology

variable {U : Ultrafilter ℕ} [UPTheory]
variable {W V : Coh}
variable {L : Ultra U (fun _ => W) V}

section
variable {a : L.BLink} {X : ℕ → W.G.Cut}

private lemma Cheap.clear (h : Cheap U 1 a.src X)
    (n : V.Neutral a.tgt) :
    V.Clear a.tgt (a.g.cut X) := by
  have c : a.g.Cut X (a.g.cut X) := by
    apply a.g.cut_self
    filter_upwards [h.reg, a.eta_src] with i r e
    rw [← e]
    exact r.le
  have t : Tendsto (fun i => W.deg (a.src i) (X i)) U (𝓝 0) := by
    simpa using h.tends
  obtain ⟨r,d⟩ := a.relax.lower c h.reg t
  exact ⟨r, n, le_antisymm (n.le r) d⟩

private lemma AlmostCheap.clear [V.Metric]
    (h : AlmostCheap U 1 a.src X) {x} (c : a.g.Cut X x)
    (n : V.Neutral a.tgt) :
    V.Clear a.tgt x := by
  change x ∈ {z | V.Clear a.tgt z}
  rw [← (V.isClosed_clear _).closure_eq, _root_.Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨Y,y,d⟩ := h (ε/2) (by positivity)
  refine ⟨_, y.clear n, lt_of_le_of_lt ?_ (half_lt_self hε)⟩
  have k : a.g.Cut Y (a.g.cut Y) := by
    apply a.g.cut_self
    filter_upwards [y.reg, a.eta_src] with i r e
    rw [← e]
    exact r.le
  exact le_of_tendsto (c.dist k) (by simpa using d)

end

variable [W.Core] [V.Core] [W.Linear KB] [V.Linear KB]
variable {T : OAI.NumberTheory.BSD.RADCOM.Tower} [T.Laws] [Pen.Steps]

open Pen in
public lemma Clearing.limit
    (L : Ultra U (fun _ => W) V) [L.BundleLaws] [L.Linear KB]
    {S : Finset ℕ} {D : Set (HMat ℕ)} {F : ℕ → Pen T W.C}
    {X : ℕ → HMat ℕ → W.G.Cut} (h : Clearing U 1 S D F X) :
    ∃ G : Pen T V.N, G.Fine ∧ G.supp = S ∧ G.dom = D ∧
      ∀ u ∈ D, Tendsto (fun i => W.r ((F i).obj u) - len (X i u)) U (𝓝 (G.obj u).rk) := by
  let H := blimit L F S D
  let a := links L F
  let Y := bgCut a X
  obtain ⟨w, hw, cheap⟩ := h.cheap
  have hd : Domain S D := by
    obtain ⟨i, hf⟩ := h.stage.exists
    rw [← hf.supp, ← hf.dom]
    exact hf.sound.domain

  have mem : ∀ u ∈ D, ∀ᶠ i in U, u ∈ (F i).dom := fun u hu =>
    h.stage.mono fun _ hf => hf.dom.symm ▸ hu
  have neu : ∀ u ∈ D, ∀ᶠ i in U, W.Neutral ((F i).obj u) := by
    intro u hu
    filter_upwards [h.stage, mem _ hu] with i hf m
    exact hf.sound.all m
  have le : ∀ u ∈ D, ∀ᶠ i in U, X i u ≤ ((F i).gen.obj u).full := by
    intro u hu
    filter_upwards [h.stage, mem _ hu] with i hf m
    exact hf.flat.le m

  have adm : Admissible U (W := fun _ => W) F D := by
    intro u hu
    apply Adm.of_neutral (neu _ hu)
    obtain ⟨c,hc⟩ := h.bound hu
    change ∀ᶠ i in U, W.r ((F i).obj u) / 1 ≤ c at hc
    exact ⟨c, by simpa using hc⟩
  have p : BPass L F H H.dom a := adm.bPass L S

  have sound : H.Sound V.Neutral := by
    have ex := h.stage.mono fun _ hf => hf.sound.ex
    have lin := h.stage.mono fun _ hf => hf.sound.linear
    have supp : ∀ᶠ i in U, S ⊆ (F i).supp := h.stage.mono fun _ hf => hf.supp.ge
    exact { toEx := p.ex (.of_eventually ex hd supp mem)
            toLinear := p.linear (.of_eventually lin mem)
            nonempty := ⟨w,hw⟩
            all := fun _ hu => p.neutral hu (neu _ hu) }
  have ready : ForClear S D H Y :=
    ⟨sound, rfl, rfl, p.flatCut mem (h.stage.mono fun _ hf => hf.flat)⟩

  have clear : V.Clear (H.obj w) (Y w) := by
    have c : AlmostCheap U 1 (a w).src (fun i => X i w) := by
      unfold a
      rwa [adm.src L hw]
    exact c.clear (p.bgCut_link hw (le _ hw)) (sound.all hw)
  obtain ⟨G,g,s,d,r⟩ := ready.lift hw clear
  refine ⟨G,g,s,d,?_⟩
  intro u hu
  rw [r _ hu]
  exact p.codim hu (le _ hu)

end OAI.NumberTheory.BSD.RADCOM.Paired
