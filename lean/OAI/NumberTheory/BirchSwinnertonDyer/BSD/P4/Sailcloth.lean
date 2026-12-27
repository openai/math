module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Roc.Boardwalk
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing.Tremolo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Maritime
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Harbor.Wail
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing.Cloth.Clasp

/-!
# Going from realization of readings to integral landing
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Category Limits Subobject
open BSD.SharedCat

namespace BSD.P4.Landing.Tremolo

open P2 Sound Shore Depth Log Rec P3.Paired Soundings Keel

variable {R : Realization} {p : Nat.Primes} {s : Soundings} {S Ω : Finset Nat.Primes}
variable {Y : Pair (Restrict R Ω) ℤ} {x : Raft (unfurl Y) p} (d : s.Drift S Y x)
  {k : Radii} {L : Loom k (unfurl Y).R} {M : Motif L (unfurl Y).blocks}

variable {ι : Type} [Fintype ι] {W : Current R}
    {st : Rec.Stable (unfurl Y).blocks (s.pin S)}
    (z : Graph.Roc ι W (M.loft st))
    {w : Wharf (basin (unfurl Y) p p).complex x.slot.term
      ((M.reactor.raiseStrong M.potent).image (keel R p).rev) k.a k.ell}
    {c t : ℝ} {n : ℕ} (b : Afloat w c t n)

def bollard (m : Tremolo x M k.ell)
    (e : ∀ i, w.read k.ell k.ell i = (m.tune i).app k.ell) :
    z.Bollard b d.locCx d.archCx where
  obeys := obeys ..
  patch := d.pair
  hook := (pages p _ _ _).hook
  arch := (soundboard p _).hook
  tied _ := reefSlots_tie ..
  arch_tied _ := reefSlots_tie ..
  inc i := (lash_emblem p _ _ _ i).congr rfl (d.pair_arch i k.ell).symm
  d i := lash_dB p _ i
  reading i := (m.lash d.ok k.ell i).congr rfl (by erw [d.pair_loc, e]; rfl)
  reach := z.early

end BSD.P4.Landing.Tremolo

namespace BSD.P4.Basin.Harbor

open Landing Soundings Rec Filling Local Graph Depth Log P3.Raw Reflex

variable {B : Basin} {Y : Primary} {p : Nat.Primes}
  {s : Soundings} {S Ω : Finset Nat.Primes} {r : Radius p} {d : ℤ → ℝ}
  (h : B.Harbor Y s S Ω r d) (g : B.Gravel)

variable (p) in
lemma lash_bleu {m : Marking Y} (t : B.Inkling m) :
    (B.flareKnot p).frac.Lash ((soundboard p (B.pair Y)).term 1).frac
      (crumb t) (B.bleu p t) :=
  (B.lash_dye p t).comp (((soundboard p (B.pair Y)).spread 1).inr.post _)

theorem takes
    {wharf : Wharf (basin (B.pair Y) p p).complex (g.raft Y p d).slot.term
      ((B.driftwood Y).image (keel B.R p).rev) r₀.a r₀.ell}
    (b : Afloat wharf r.cut (r.high (jump p)) r.q)
    (m : Tremolo (g.raft Y p d) (B.song Y).motif r₀.ell)
    (e : ∀ i, wharf.read r₀.ell r₀.ell i = (m.tune i).app r₀.ell)
    {I : Type} [Fintype I] (x : Roc I B.filament h.loft) :
    h.Takes g b x :=
  ⟨(h.drift g).coverage,
    ((flotilla B.R p).bed_pull (ballastR B.R) x.low.term _).mp (b.bed le_rfl),
    Roc.Bollard.takes (ballastR B.R) (flotilla B.R p) (x:=x) (h:=b)
      (Tremolo.bollard (h.drift g) x b m e)
      (B.win_tie p) (fun _ t => crumb t) (fun _ t => B.bleu p t) (fun _ t => lash_bleu p t)⟩

theorem sails : Nonempty (Maritime h g) := by
  have c := (B.refrain Y).good_envelope (B.song Y).motif.weather h.stable.tidy
  let w := Cloth.wharf (h.drift g) (B.song Y).motif c (h.wail g)
    (fun _ => h.wail_stage g)
    (fun t ht i => by
      erw [h.wail_read g t t ht]
      exact (g.chant Y p d t ht).lash ..)
  have a : Afloat w r.cut (r.high (jump p)) r.q := {
    weighs := Gravel.weighs B Y p
    close _ := Cloth.close p c _
    cost := h.wail_cost g
    lc := le_trans (by radii₀) h.broad.reach
    ct := r.high_mono (Nat.zero_le _)
    rat _ := (keel B.R p).invert _
    shifts _ := (h.chart g).move (by simpa using h.broad.shift B Y 0) _ _
    decay := h.wail_decay g
  }
  exact ⟨{
    wharf := w
    bench := a
    run := h.takes g a (g.chant Y p d r₀.ell w.al) (h.wail_read g _ _ w.al)
    coat := rfl
    rain := h.rain g
  }⟩

end BSD.P4.Basin.Harbor

end OAI.NumberTheory.BirchSwinnertonDyer
