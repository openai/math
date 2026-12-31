module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.HighPass
public import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.Tender
public import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.Rim

/-!
# Wharf comparison
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier

open NumberTheory.Langlands

open ArithmeticIntersections Arith Filter
open scoped Ac _root_.Topology

variable {B : Base} [B.Valid] [B.R.NeutralTensor]

variable {u : UFrame ℕ} {L : WireSys B.R.N}

/-- Arithmetic cross-readings and scalar embedding. -/
structure Wharf (u : UFrame ℕ) (j : B.D.sub.sys.Emb L) (p : CrossRead B.R.wires L) where
  t : Tender u B.R.wires L
  d : Ledger u
  short : d.Short (1/50)
  cheap {X} (y : L.pred X) : ∃ a, t.Rep y a ∧ Cheap (V := B.R.ofN X) u.f a
  read {X} (x : (B.R.ofN X).Cut) {y : L.pred X} {a} (h : t.Rep y a) (n : ℕ) :
    d.Reads (fun i => (d.w i).rim B.P n x (a (roundOf i))) (2 ^ n * p.spot x y)
  common {X} (z : B.D.sub.sys.pred X) :
    p.spot (B.D.sub.incl z) (j z) = rk z

namespace Wharf

variable {j : B.D.sub.sys.Emb L} {p : CrossRead B.R.wires L}
  (e : Wharf u j p)
include e

omit [B.Valid] in
lemma read0 {X} (x : (B.R.ofN X).Cut) {y : L.pred X} {a} (h : e.t.Rep y a) :
    e.d.Reads (fun i => (e.d.w i).read B.P x (a (roundOf i))) (p.spot x y) := by
  simpa using e.read x h 0

variable (r : Rig B)
include r

lemma blue {X} (z : B.D.sub.sys.pred X) {a} (h : e.t.Rep (j z) a) (n : ℕ) :
    e.d.Blue (V := B.R.ofN X) B.P (2 ^ n + 2 ^ n : ℕ) (fun _ => B.D.sub.incl z) a := by
  apply Ledger.Blue.of_rim r.valid
  · simpa using! h.rank
  · simpa [e.common] using! e.read (X := X) (B.D.sub.incl z) h (n+1)

variable [B.R.wires.Complete]

lemma admits [TierKit] [B.D.sub.sys.Attained] :
    Admits B.D.sub.incl p := by
  intro X k f hf y
  obtain ⟨a,ha,hc⟩ := e.cheap y
  apply (Ledger.offer_iff (V := B.R.ofN X) (f := fun _ => f)
    ha.rank (fun n => e.read0 (f.rung n) ha)).mp
  exact Ledger.high_offer e.short (r.fair hf) hc

variable [B.R.wires.Independent] {m : Stamp B.R} (hm : m.Sound B.P)
include hm

lemma stacks_high [TierKit] [B.D.sub.sys.Attained] : Stacks B.D.sub.incl := by
  intro X Y n f g hf hg z
  obtain ⟨a,ha,hc⟩ := e.cheap (j z)
  rw [pair_eq]
  exact Ledger.high e.short r.valid hm (by positivity)
    (B.R.neutral_ofN X) (B.R.neutral_ofN Y) (r.fair hf) (r.fair hg)
    hc (e.blue r z ha n)

variable [L.Complete] (h : Admits j p.swap)
include h

omit hm r [B.R.wires.Independent] in
lemma safe {X k} {f : Stair (L.pred X) k} (hf : Ticket j f) {g} (hg : e.t.Row f g) :
    Safe (V := B.R.ofN X) e.d.base.f e.d.w B.P (fun i => g (roundOf i)) := by
  intro x
  refine (Ledger.offer_iff (p := fun n => p.spot x (f.rung n))
    tendsto_const_nhds (fun n => ?_)).mpr (h f hf x)
  simpa only [Window.read_comm _ _ x] using! e.read0 x (hg n)

lemma stacks_low [L.Independent] : Stacks j := by
  intro X Y n f g hf hg z
  obtain ⟨a,ha,_⟩ := e.cheap (j z)
  obtain ⟨f',hf'⟩ := e.t.row f
  obtain ⟨g',hg'⟩ := e.t.row g
  have hr := (hf'.tensor hg').test ha
  rw [pair_eq] at hr
  exact Ledger.low r.valid hm (by positivity) (e.safe h hf hf') (e.safe h hg hg')
    hr (e.blue r z ha n).symm

end Wharf
end OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier
