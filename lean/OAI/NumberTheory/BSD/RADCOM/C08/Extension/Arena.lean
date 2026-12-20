module
public import OAI.NumberTheory.BSD.RADCOM.C08.Extension.Lift
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Relax
import OAI.NumberTheory.BSD.RADCOM.C03.Slice.Basic
import OAI.NumberTheory.BSD.RADCOM.C08.Core.Action

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Renew
open Sheet Coh Diag OAI.NumberTheory.HeckeWeil.AR Filter Topology
universe u

variable [UPTheory] {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι}
variable {W D : Coh} [W.Here]
variable {G : QGroup} {L : Joint U W D}

/-- Interval presentations with bundle links for both vertical
translates and slot. Does not address endpoint alignment. -/
@[ext] structure Arena (L : Joint U W D) (G : QGroup) where
  white : ι → W.C.Ob
  host : ι → W.C.Ob
  s : ZSeq G ι → ι → W.C.Slice
  t : ι → W.C.Slice
  j : ZSeq G ι → L.BLink
  k : L.BLink
  vertical : ZSeq G ι → D.C.Ob
  slot : D.C.Ob

namespace Arena
variable (a : Arena L G)

section
variable (p : Spool L.toUltra) (Φ : CoreAction W G) (c : ι → ℝ)

abbrev g (z : ZSeq G ι) (i : ι) : W.G.Slice := W.η.slice (a.s z i)
abbrev h (i : ι) : W.G.Slice := W.η.slice (a.t i)
abbrev shifted (z : ZSeq G ι) (i : ι) : W.C.Ob :=
  (W.place none).shift ((z i).R * c i) (a.s z i).obj

structure Valid (a : Arena L G) (p : Spool L.toUltra) (c : ι → ℝ) : Prop where
  neutral : ∀ᶠ i in U, W.Neutral (a.white i)
  eta : ∀ᶠ i in U, W.η.ob (a.host i) = W.η.ob (a.white i)
  host (z) : ∀ᶠ i in U, (a.s z i).host = a.host i
  site : ∀ᶠ i in U, (a.t i).host = p.src i * a.host i
  sat (z) : ∀ᶠ i in U, W.Sat (a.s z i)
  sat_t : ∀ᶠ i in U, W.Sat (a.t i)
  src (z) : ∀ᶠ i in U, (a.j z).src i = a.shifted c z i
  src_t : ∀ᶠ i in U, a.k.src i = (a.t i).obj
  tgt (z) : (a.j z).tgt = a.vertical z
  tgt_t : a.k.tgt = a.slot

/-- White host literally, and endpoints tracked by codes. -/
structure Pure (a : Arena L G) (p : Spool L.toUltra) (Φ : CoreAction W G)
    (c : ι → ℝ) : Prop extends a.Valid p c where
  same : a.white = a.host
  lo : Dancing Φ U a.host (fun z i => (a.g z i).lo)
  hi : Dancing Φ U a.host (fun z i => (a.g z i).hi)
  hat : ∀ᶠ i in U, Hatted (p.src i) (p.hat i) (a.s 1 i) (a.t i)

structure Hot (a : Arena L G) (p : Spool L.toUltra) (Φ : CoreAction W G)
    (c : ι → ℝ) : Prop extends a.Pure p Φ c where
  boosted : Boosted U c (a.s 1)

/-- Vertical and slot interval cuts pulling back from the same code. -/
structure Scan (a : Arena L G) (p : Spool L.toUltra) (Φ : CoreAction W G)
    (Y : ι → W.G.Cut) (v : ZSeq G ι → ι → W.G.Cut) (w : ι → W.G.Cut) : Prop where
  code : ∀ᶠ i in U, Φ.Code (a.white i) (Y i)
  tr (z : ZSeq G ι) : ∀ᶠ i in U, Φ.tr (a.white i) (Y i) (z i) = (a.g z i).pull (v z i)
  hat : ∀ᶠ i in U, p.hat i (a.white i) (Y i) = (a.h i).pull (w i)

/-- Scan with recoveries. -/
def Sync (x y : D.G.Cut) : Prop :=
  ∃ Y v w, a.Scan p Φ Y v w ∧ (∀ z, (a.j z).Recover (v z) x) ∧ a.k.Recover w y

end
end Arena

/-- Arena behind a lift. -/
def baseArena (s : Slide (Strong.id W) L G) (t : ι → W.C.Slice) (j : L.BLink)
    (B : ZSeq G ι → D.C.Ob) (X : D.C.Ob) : Arena L G where
  white := s.host
  host := s.host
  s := s.slice
  t := t
  j := s.link
  k := j
  vertical := B
  slot := X

variable {p : Spool L.toUltra} {Φ : CoreAction W G} {c : ι → ℝ}
variable {S : D.C.Ob} {ρ : ℝ} {P : Profile G}

namespace Spool.Runs
variable {A : Part L} {B : ZSeq G ι → D.C.Ob} {X : D.C.Ob}
variable {s : Slide (Strong.id W) L G} {t : ι → W.C.Slice} {j : L.BLink}

theorem hot [Φ.Basic] (hr : p.Runs s Φ c A B t j X) :
    (baseArena s t j B X).Hot p Φ c where
  neutral := (hr.lo.code 1).mono fun _ h => h.neutral
  eta := .of_forall fun _ => rfl
  host := hr.host
  site := by
    filter_upwards [hr.thread.hat, hr.host 1] with i h e
    exact h.host.trans (congrArg (_ * ·) e)
  sat := hr.sat
  sat_t := hr.thread.hat.mono fun _ h => h.sat
  src := hr.src
  src_t := hr.thread.src
  tgt := hr.tgt
  tgt_t := hr.target
  same := rfl
  lo := hr.lo
  hi := hr.hi
  hat := hr.thread.hat
  boosted := hr.boosted

end Spool.Runs

namespace Arena
variable {a : Arena L G}
variable {Y : ι → W.G.Cut} {v : ZSeq G ι → ι → W.G.Cut} {w : ι → W.G.Cut} {x y : D.G.Cut}

theorem Valid.bundle (ha : a.Valid p c) : ∀ᶠ i in U, W.Bundle (a.host i) := by
  filter_upwards [ha.sat 1, ha.host 1] with i s e
  exact e ▸ s.host

theorem Valid.src_one (ha : a.Valid p c) :
    ∀ᶠ i in U, (a.j 1).src i = (W.place none).shift (c i) (a.s 1 i).obj := by
  simpa only [shifted, ZSeq.one_apply, Z.R_one, one_mul] using ha.src 1

theorem Pure.coded (ha : a.Pure p Φ c) (z) : ∀ᶠ i in U, Coded Φ (a.s z i) := by
  filter_upwards [ha.sat z, ha.host z, ha.lo.code z, ha.hi.code z] with i s e l h
  exact ⟨s, by rw [e]; exact l, by rw [e]; exact h⟩

omit [W.Here] in
theorem Scan.origin (h : a.Scan p Φ Y v w) :
    ∀ᶠ i in U, Y i = (a.g 1 i).pull (v 1 i) := by
  filter_upwards [h.code, h.tr 1] with i c t
  exact c.core.tr_one.symm.trans t

variable {Y' : ι → W.G.Cut} {v' : ZSeq G ι → ι → W.G.Cut}
variable {w' : ι → W.G.Cut} {x' y' : D.G.Cut}
variable [Φ.Basic] (hp : p.Valid Φ c S ρ P)
include hp

theorem Scan.inf (ha : a.Valid p c)
    (h : a.Scan p Φ Y v w) (k : a.Scan p Φ Y' v' w') :
    a.Scan p Φ (Y ⊓ Y') (v ⊓ v') (w ⊓ w') where
  code := (h.code.and k.code).mono fun _ u =>
    ⟨u.1.core.inf u.2.core, u.1.reg.inf u.2.reg⟩
  tr z := by
    filter_upwards [ha.sat z, h.code, k.code, h.tr z, k.tr z]
      with i s c d e f
    rw [Pi.inf_apply, c.core.tr_inf d.core, e, f]
    exact (s.eta.pull_inf ..).symm
  hat := by
    filter_upwards [ha.sat_t, h.code, k.code, h.hat, k.hat]
      with i s c d e f
    rw [Pi.inf_apply, (hp.indu i).inf c d, e, f]
    exact (s.eta.pull_inf ..).symm

theorem Sync.inf (ha : a.Valid p c)
    (h : a.Sync p Φ x y) (k : a.Sync p Φ x' y')
    (e : ∀ z, Loom.Equality (a.vertical z) x x') (f : Loom.Equality a.slot y y') :
    a.Sync p Φ (x ⊓ x') (y ⊓ y') := by
  obtain ⟨_, _, _, s, v, w⟩ := h
  obtain ⟨_, _, _, s', v', w'⟩ := k
  refine ⟨_, _, _, s.inf hp ha s', ?_, ?_⟩
  · exact fun z => ((v z).lattice (v' z) (by rw [ha.tgt]; exact (e z).le)).1
  · exact (w.lattice w' (by rw [ha.tgt_t]; exact f.le)).1

end Arena
end OAI.NumberTheory.BSD.RADCOM.Renew
