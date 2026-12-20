module

public import OAI.NumberTheory.BSD.RADCOM.C07.D.Phase
public import OAI.NumberTheory.BSD.RADCOM.C07.D.Masks
public import OAI.NumberTheory.BSD.RADCOM.C07.D.Ops
public import OAI.NumberTheory.BSD.RADCOM.C07.E.Rotation

/-!
# Phase projector laws under specialization, pushforward and right tensor

`(hF.local hp hd).masks B w` for a valid phase.

`LocalTheory` and `MoveTheory` are upstream of the kernel connector.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.PhaseRF

open Sheet OAI.NumberTheory.HeckeWeil.AR

variable {W V : Coh} [W.Here] [V.Here] {P : GoodSet} {G : QGroup}

attribute [wt] src_loc tgt_loc

/-- Laws of local masks. -/
structure Local (F : PhaseRF W P G) (p : Nat.Primes) (d : ℝ) : Prop where
  masks (B w) :
    Masks ((W.place p).red d (F.fam.S B w)) (F.loc p d B w)
  im_spec (B w) {m} (hm : MeasurableSet m) :
    (F.loc p d B w m).im = (W.place p).spec d (F.fam.S B w) (F.proj B w m).im
  ker_spec (B w) {m} (hm : MeasurableSet m) :
    (F.loc p d B w m).ker = (W.place p).spec d (F.fam.S B w) (F.proj B w m).ker
  strip (B w) : F.loc p d B w B.strip = ((W.place p).red d (F.fam.S B w)).id
  len_eval [EvalTheory] (ω : (W.place p).Ev) (B w) {m} (hm : MeasurableSet m) :
    ω.len.arr (F.loc p d B w m) = d * len (F.proj B w m)
  res (B A w) {m} (hm : MeasurableSet m) :
    F.loc p d A w m ⊚ (W.place p).redArr d (F.fam.res B A w) =
      (W.place p).redArr d (F.fam.res B A w) ⊚ F.loc p d B w m
  rad (B q u v) {m} (hm : MeasurableSet m) :
    F.loc p d B v m ⊚ (W.place p).redArr d ((F.fam.slot B).rad q u v) =
      (W.place p).redArr d ((F.fam.slot B).rad q u v) ⊚ F.loc p d B u m
  down {k} (hk : 0 ≤ k) (hkd : k ≤ d) (B w) {m} (hm : MeasurableSet m) :
    F.loc p k B w m ⊚ (W.place p).down d k (F.fam.S B w) =
      (W.place p).down d k (F.fam.S B w) ⊚ F.loc p d B w m
  hom {F' : PhaseRF W P G} (hF' : F'.Valid)
      {f} (hf : F.IsHom F' f) (B w) {m} (hm : MeasurableSet m) :
    F'.loc p d B w m ⊚ (W.place p).redArr d (f (.slot B w)) =
      (W.place p).redArr d (f (.slot B w)) ⊚ F.loc p d B w m

class LocalTheory : Prop where
  law {W : Coh} [W.Here] {P : GoodSet} {G : QGroup} {F : PhaseRF W P G}
    (hF : F.Valid) {p : Nat.Primes} {d : ℝ} (hp : p ∈ P) (hd : 0 ≤ d) :
    F.Local p d

variable {F : PhaseRF W P G}

theorem Valid.local [LocalTheory] (hF : F.Valid)
    {p : Nat.Primes} {d : ℝ} (hp : p ∈ P) (hd : 0 ≤ d) : F.Local p d :=
  LocalTheory.law hF hp hd

/-- Mobility. -/
structure Mobile (F : PhaseRF W P G) : Prop where
  right {Y} (h : W.Neutral Y) (hy : 0 < W.r Y) :
    (F.right Y).Valid
  loc_right {p d} (hp : p ∈ P) (hd : 0 ≤ d) {Y} (h : W.Bundle Y)
      (B w) {m} (hm : MeasurableSet m) :
    (F.right Y).loc p d B w m = F.loc p d B w m * Y.id
  right_transport [EvalTheory] {R} (hr : F.Transport R)
      {Y} (h : W.Neutral Y) :
    (F.right Y).Transport R
  push {V : Coh} [V.Here] (f : W.Strong V) [f.Here] :
    (F.push f).Valid
  loc_push {p d} (hp : p ∈ P) (hd : 0 ≤ d)
      {V : Coh} [V.Here] (f : W.Strong V) [f.Here] (B w) {m} (hm : MeasurableSet m) :
    (F.push f).loc p d B w m = f.c.arr (F.loc p d B w m)
  push_transport [EvalTheory] {R} (hr : F.Transport R)
      {V : Coh} [V.Here] (f : W.Strong V) [f.Here] :
    (F.push f).Transport (R.push f)

class MoveTheory : Prop where
  mobile {W : Coh} [W.Here] {P : GoodSet} {G : QGroup} {F : PhaseRF W P G}
    (hF : F.Valid) : F.Mobile

theorem Valid.mobile [MoveTheory] (hF : F.Valid) : F.Mobile :=
  MoveTheory.mobile hF

namespace Valid

variable [MoveTheory]

theorem right (hF : F.Valid) {Y} (h : W.Neutral Y) (hy : 0 < W.r Y) :
    (F.right Y).Valid :=
  hF.mobile.right h hy

theorem push (hF : F.Valid) (f : W.Strong V) [f.Here] : (F.push f).Valid :=
  hF.mobile.push f

end Valid
end OAI.NumberTheory.BSD.RADCOM.PhaseRF
