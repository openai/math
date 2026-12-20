module

public import OAI.NumberTheory.BSD.RADCOM.C08.Renew.InduceDefs
public import OAI.NumberTheory.BSD.RADCOM.C03.Slice.Defs
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Ultra
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Here
public import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.TensorDefs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Endpt.Defs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Renew
open Sheet Coh Filter Topology

variable {W D : Coh} {G : QGroup} {ι : Type*}

section

structure Coded (Φ : CoreAction W G) (s : W.C.Slice) : Prop where
  sat : W.Sat s
  lo : Φ.Code s.host (W.η.slice s).lo
  hi : Φ.Code s.host (W.η.slice s).hi

structure Plain (s : W.C.Slice) : Prop where
  sat : W.Sat s
  lo : W.Clear s.host (W.η.slice s).lo
  hi : W.Clear s.host (W.η.slice s).hi

/-- Induced interval. -/
structure Hatted (S : W.C.Ob) (hat : Hat W) (s t : W.C.Slice) : Prop where
  sat : W.Sat t
  host : t.host = S * s.host
  lo : (W.η.slice t).lo = hat s.host (W.η.slice s).lo
  hi : (W.η.slice t).hi = hat s.host (W.η.slice s).hi

/-- All shifted puts of lower endpoint tend to zero.
Doesn't require bounded rank! -/
def Boosted (U : Ultrafilter ι) (c : ι → ℝ) (s : ι → W.C.Slice) : Prop :=
  ∀ t : ℝ, Tendsto (fun i =>
    (W.slope (W.pre (s i).host (W.η.slice (s i)).lo)).put (t - c i)) U (𝓝 0)

end

variable [Small.{1} ι] [UPTheory] {U : Ultrafilter ι} [W.Here]
variable {L : Ultra U (fun _ => W) D}

/-- Spool on `S` (`S` in the validity statement, not data). -/
structure Spool (L : Ultra U (fun _ => W) D) where
  src : ι → W.C.Ob
  hat : ι → Hat W
  g : L.g.UPLink

namespace Spool
variable (p : Spool L)

structure Valid (Φ : CoreAction W G) (c : ι → ℝ)
    (S : D.C.Ob) (ρ : ℝ) (P : Profile G) : Prop where
  bundle : D.Bundle S
  rank : D.r S = ρ * P.mass
  eta_src : ∀ᶠ i in U, W.η.ob (p.src i) = p.g.src i
  eta_tgt : D.η.ob S = p.g.tgt
  d (i) : W.d (p.src i) = D.d S + c i * (ρ * P.comass)
  indu (i) : Induces Φ (p.src i) ρ P (p.hat i)
  negative {s t : ι → W.C.Slice} (boost : Boosted U c s)
      (code : ∀ᶠ i in U, Coded Φ (s i))
      (adm : Adm U (fun _ => W) (fun i => (W.place none).shift (c i) (s i).obj))
      (hat : ∀ᶠ i in U, Hatted (p.src i) (p.hat i) (s i) (t i)) :
    ∀ ε : ℝ, 0 < ε → ∃ a, ∀ᶠ i in U, (W.slope (t i).obj).put a ≤ ε

/-- Data `s` (code intervals), `n` (nearby plain intervals), `j`
(link on plain), `t` (induced intervals), `x` (bundle link on induced).
Endpoint alignment identifies the induced interval with the slot × plain. -/
structure Thread (s n : ι → W.C.Slice) (j : L.g.UPLink)
    (t : ι → W.C.Slice) (x : L.BLink) : Prop where
  hat : ∀ᶠ i in U, Hatted (p.src i) (p.hat i) (s i) (t i)
  src : ∀ᶠ i in U, x.src i = (t i).obj
  align : Endpt.Align x.g (fun i => W.η.slice (t i))
    (p.g * j) (fun i => (W.η.ob (p.src i)).whole * W.η.slice (n i))

end Spool

/-- Input for renewing with a single interval. -/
structure LineInput (Φ : CoreAction W G) (c : ι → ℝ)
    (s n : ι → W.C.Slice) (j : L.BLink) (t : ℝ) : Prop where
  code : ∀ᶠ i in U, Coded Φ (s i)
  plain : ∀ᶠ i in U, Plain (n i)
  host : ∀ᶠ i in U, (s i).host = (n i).host
  src : ∀ᶠ i in U, j.src i = (n i).obj
  near : Endpt.Near U (fun i => W.η.slice (s i)) (fun i => W.η.slice (n i))
  boost : Boosted U c s
  semi : ∃ a : L.BLink,
    (∀ᶠ i in U, a.src i = (W.place none).shift (c i) (s i).obj) ∧
    D.Semi a.tgt t ∧ D.r a.tgt = 1

end OAI.NumberTheory.BSD.RADCOM.Renew
