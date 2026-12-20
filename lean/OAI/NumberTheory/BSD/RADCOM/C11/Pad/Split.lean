module
public import OAI.NumberTheory.BSD.RADCOM.C11.Pad.SplitService
public import OAI.NumberTheory.BSD.RADCOM.C08.Extension.Pad
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.BareTheory
import OAI.NumberTheory.BSD.RADCOM.C12.Diag.PackStack
import OAI.NumberTheory.BSD.RADCOM.C11.Pad.Alien

/-!
# Pad from split-readiness

Equalize the shifts across grade cells by tensoring with a
neutral padding asset of appropriate shift in each cell.
This constructs post V, ready as required.

By design post bundles in all modes now have cellwise spectator
decompositions (`Coh.ShadowStack`), with neutral (not necessarily
fixed) spectator bundles. Thus shadowing on columns of words
holds on split cuts.
-/

namespace OAI.NumberTheory.BSD.RADCOM.Realize
open Sheet Coh Diag
universe u

section
variable [BareTheory.{u}]
variable [UPTheory] {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι} [FreeUl U]
  {W T D : Coh} [W.Here] [T.Here] [D.Here]
  {F : W.Strong T} [F.Here] {L : Joint U T D} [Shifted L]
  {G : QGroup} {Φ : CoreAction W G} [Φ.Optimal] {M : Rig F L Φ}
  {P γ : Type} [Finite γ] {s : D.G.Stack γ} {R : Distinguish s.total}
  {r : Realize G F L P}

theorem splitV {S : Pack F L} (hs : Pads Φ S)
    (hn : r.blank.NL) (h : r.SplitReady M s R) (x : P) :
    ∃ B, (∃ c, M.Ready c (S * r.blank) B) ∧
      ∀ z, D.ShadowStack s S.base (r.V x z) (B z) := by
  obtain ⟨Q,A,c,d,hQ,ha,hr⟩ := h.v x
  obtain ⟨b,hb⟩ := (Set.finite_range d).bddAbove
  let e i (_ : ι) := b - d i
  choose J t ht hj using fun i => hs.at_shift (e i)
    (fun _ => sub_nonneg.mpr (hb (Set.mem_range_self i)))
  have hready i := M.ready (ht i)
  have alien i z : D.Alien S.base (J i z) :=
    ⟨⟨(hready i).bundle z, (hready i).eta z⟩, hj i z, hs.rank⟩
  have cells (i) : M.Ready (fun t => c t + b) (S * Q i) (J i * A i) := by
    rw [show (fun t => c t + b) = e i + fun t => c t + d i by
      funext t; simp only [e, Pi.add_apply]; ring]
    exact (hready i).mul (hr i)
  have stable z := D.stable_total (s.tensorLeft S.base)
    (fun i => (alien i z).form.mul ((ha z).part i))
  exact ⟨_, ⟨_, Rig.Ready.stable cells (hs.nl.mul hn) (hQ.tensorLeft rfl) stable⟩,
    fun z => ⟨_, _, ha z, fun i => alien i z, stable z⟩⟩

end

public theorem splitService [PadTheory.{u}] [BareTheory.{u}] : SplitService.{u} where
  padded _ {_} _ {_} _ {_ _ D} _ _ _ {F} _ {L} _ {G Φ} _ {_ P _} _ {s _ r} hs hv hr h := by
    obtain ⟨S,hs⟩ := PadTheory.exists_pads F L Φ hs
    choose B hb hcell using splitV hs hv.blank h
    let p : Pad G F L P := ⟨S,B⟩
    have alien : D.Alien S.base S.tgt :=
      ⟨⟨S.bundle,rfl⟩, hs.nl.neutral, hs.rank⟩
    have letter m : D.ShadowStack s S.base (r.obj m) ((p.post r).obj m) := by
      by_cases hm : WaveCfg.IsH m
      · obtain ⟨_,ha⟩ := h.h m hm
        rw [p.post_obj r hm]
        exact .tensor alien ha
      · cases m with
        | blank | H => exact (hm trivial).elim
        | V x z => exact hcell x z
    refine ⟨p,hs.nl,hs.rank,hb,fun m => (letter m).slope, ?_⟩
    intro I _ _ _ m A
    have word : D.ShadowStack (s.word I) (p.base.word I)
        (r.wordObj m) (p.word r s.total m) :=
      ShadowStack.tensors (fun i => letter (m i))
    exact (word.amp A rfl).shadow (fun hx => hr I m A hx) (h.split I A)

end OAI.NumberTheory.BSD.RADCOM.Realize
