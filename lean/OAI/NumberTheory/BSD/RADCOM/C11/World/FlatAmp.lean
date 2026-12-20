module
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Flat
public import OAI.NumberTheory.BSD.RADCOM.C11.Graded.Ultra
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.Theory
import OAI.NumberTheory.BSD.RADCOM.C03.Stack.Slope
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawUI
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.BArr

/-!
# Amplification along a column-compatible ultralimit link
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet Coh Diag Filter

variable [UPTheory]
variable {ι : Type*} {κ : ι → Type*} {Ω : Type*}
  [Small.{1} ι] [∀ i, Small.{1} (κ i)] [Small.{1} Ω]
  {U : Ultrafilter ι} {S : ∀ i, Ultrafilter (κ i)} {z : ∀ i, κ i → Ω}
  {W T : Coh} [W.Here] [T.Here] {X : ι → Coh} {D : Coh}
  {F : W.Strong T}
  {K : ∀ i, Joint (S i) T (X i)}
  {L : Limit U X D}
  {N : Joint (fubiniOn U S z) T D}
  {ν : Limit.Flatten z (fun _ => T) K L N}

variable [∀ i, (X i).Here] [D.Here]
variable {x : ∀ i, (X i).G.Ob} {y : D.G.Ob} {a : ∀ i, (x i).Col} {b : y.Col}

namespace Coh

omit [UPTheory] [Small.{1} ι] in
theorem Adm.amp {A : ∀ i, (X i).C.Ob} (h : Adm U X A)
    (he : ∀ᶠ i in U, (X i).η.ob (A i) = x i)
    (n : ℕ) (hn : ∀ i, Nat.card (a i).I = n) :
    Adm U X (fun i => (X i).amp (a i) (A i)) := by
  have hf : ∀ᶠ i in U, (X i).Form (A i) (x i) :=
    (h.bundle.and he).mono fun _ hi => ⟨hi.1, hi.2⟩
  refine ⟨hf.mono fun _ hi => (hi.amp _).bundle, ?_⟩
  have hc : Continuous (fun s : SLaw => n • s) := by fun_prop
  exact (h.ui.continuous hc).congr (hf.mono fun i hi => by
    dsimp; rw [hi.slope_amp, hn])

theorem Ultra.Pass.amp {L : Ultra U X D} [L.BundleLaws]
    {l m : L.g.UPLink} {A : ∀ i, (X i).C.Ob} {B : D.C.Ob}
    (h : L.Pass A l B) (hc : l.Col m a b) :
    L.Pass (fun i => (X i).amp (a i) (A i)) m (D.amp b B) := by
  obtain ⟨e, hc⟩ := hc
  let p : L.BLink := ⟨_, _, _, h⟩
  have hf : ∀ᶠ i in U, (X i).Form (A i) (x i) :=
    (p.bundle_src.and (p.eta_src.and hc.baseSrc)).mono fun _ hi =>
      ⟨hi.1, hi.2.1.trans hi.2.2⟩
  have had := p.adm.amp (a := a) (hf.mono fun _ hi => hi.eta)
    _ (fun i => Nat.card_congr (e i).symm)
  obtain ⟨C, hC⟩ := L.passLaw.exists_pass had m
    ((hf.and hc.src).mono fun _ hi => (hi.1.amp _).eta.trans hi.2.symm)
  let q : L.BLink := ⟨_, _, _, hC⟩
  have hs : D.Stable b.stack (fun _ => B) C := {
    bundle := q.bundle_tgt
    eta := q.eta_tgt.trans hc.tgt
    part j := ⟨p.bundle_tgt, (p.eta_tgt.trans hc.baseTgt).trans (b.part j).symm⟩
    inc j := p.integral q (hc.inc j) (hf.mono fun _ hi => (hi.stable_amp _).inc _)
    pr j := q.integral p (hc.pr j) (hf.mono fun _ hi => (hi.stable_amp _).pr _) }
  rw [show D.amp b B = C from hs.total_eq]
  exact hC

end Coh

variable [∀ i, Pack.Family F (K i)] [Pack.Family F N] [FlatFamily F K L N]

theorem Diag.Pack.Flat.amp {A : ∀ i, Pack F (K i)} {B : Pack F N}
    {l m : L.g.UPLink} (h : Pack.Flat ν A l B) (hc : l.Col m a b) :
    Pack.Flat ν (fun i => (A i).amp (a i)) m (B.amp b) := by
  have hp := h.pass.amp hc
  obtain ⟨e, hc⟩ := hc
  have ha : ∀ᶠ i in U, (A i).base = x i :=
    (h.mid.and hc.baseSrc).mono fun _ hi => hi.1.trans hi.2
  have hb : B.base = y := h.base.trans hc.baseTgt
  let p (i) := (A i).amp (a i)
  let q := Pack.flatten ν p m
  have hf : Pack.Flat ν p m q :=
    (Pack.flatten_pass ν (hp.congr (ha.mono fun i hi => ((A i).tgt_amp _ hi).symm))).1
  have hs : Pack.Stable b.stack (fun _ => B) q := {
    total := hf.base.trans hc.tgt
    part j := hb.trans (b.part j).symm
    inc j := h.graph hf (hc.inc j) (ha.mono fun i hi => ((A i).stable_amp _ hi).inc _)
    pr j := hf.graph h (hc.pr j) (ha.mono fun i hi => ((A i).stable_amp _ hi).pr _) }
  exact hf.congr (.of_forall fun _ => .refl _) (hs.unique (B.stable_amp b hb))

end OAI.NumberTheory.BSD.RADCOM
