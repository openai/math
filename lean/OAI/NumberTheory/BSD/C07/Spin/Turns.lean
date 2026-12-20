module

public import OAI.NumberTheory.BSD.C07.Spin.Mix
public import OAI.NumberTheory.BSD.C07.Spin.Load

/-!
# Single-angle and sector calibration

Here we model turning by a function: a Load and Motion with
a calibration property (`Turns`). In turns we use the canonical
push for probes. We show composition, and that a constant-angle
change on Duets gives turns for sectors (one gate).
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Function
open scoped Quaternion
open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.Spin
open C07

variable {S T U : ArithSys} {E : Geo}

namespace Mosaic

/-- The branch mixed coefficients. -/
def tone (P : Probes E S.A.G) (X : Mosaic S.A.G) (A : Gate) : ℍ :=
  mix P S.k.G X.p X.r (X.act A).toDuet

variable [VoiceBuildAPI] [Probes.API] {X : Mosaic S.A.G}

theorem tone_add [Probes.ShortAPI] {P : Probes E S.A.G} (hP : P.Good S.k.G)
    (h : X.Valid E S.k.G.toScalars) (A B) :
    X.tone P A = X.tone P (A.cap B) + X.tone P (A.minus B) :=
  let ⟨_,_,hf,hg,split⟩ := h.split A B
  mix_add hP (h.act _).duet (h.act _).duet (h.act _).duet hf.duet hg.duet split

/-- Replacing the ambient functor along a natural iso is harmless. -/
theorem tone_rebase [MarkAPI]
    {Q : Probes E T.A.G} (hQ : Q.Good T.k.G)
    {g g' : AddFun S.A.G T.A.G} (η : g.NatIso g')
    {m : Motion g} (h : (m.mosaic X).Valid E T.k.G.toScalars) :
    ((m.rebase η).mosaic X).tone Q = (m.mosaic X).tone Q := by
  funext A
  exact (Hear.mix_eq ⟨_, m.inter_first_rebase η (X.act A),
    fun _ _ _ _ => (η.app _).bijective⟩ hQ (h.act A).duet).symm

end Mosaic

namespace Load

variable (V : Load S T)

@[implicit_reducible] def push (P : Probes E S.A.G) : Probes E T.A.G :=
  P.push V.ext.F.G

/-- Turn by `f` of the gate index. -/
structure Turns (m : Motion V.g) (P : Probes E S.A.G) (f : UQuat → UQuat) : Prop where
  standard : V.Standard E m
  charges {X Y : Mosaic S.A.G}
    (hX : X.Valid E S.k.G.toScalars) (hY : Y.Valid E S.k.G.toScalars) :
    Charges f (X.tone P - Y.tone P)
      ((m.mosaic X).tone (V.push P) - (m.mosaic Y).tone (V.push P))

/-- Stronger property, on all duets with constant rotation. -/
structure Spins (m : Motion V.g) (P : Probes E S.A.G) (q : UQuat) : Prop where
  standard : V.Standard E m
  mix_first {p r} {X : ℚ → ℚ → S.A.G.Obj} {u : GDuet X}
    (hu : u.Valid E S.k.G.toScalars x z p r) :
    mix (V.push P) T.k.G p r (m.first p u).toDuet =
      (q : ℍ) * mix P S.k.G p r u.toDuet

variable [Probes.API] {P : Probes E S.A.G}

theorem good_push (hP : P.Good S.k.G) : (V.push P).Good T.k.G :=
  hP.api.good_of_link (P.pushLink V.ext.F.G) V.ext.linear.G (fun X => AddFun.Vol.vol_obj X)

variable [VoiceBuildAPI]

theorem tone_still (rank : V.J.vol = 1) (hP : P.Good S.k.G)
    {X : Mosaic S.A.G} (hX : X.Valid E S.k.G.toScalars) (A) :
    ((Motion.still V.g).mosaic X).tone (V.push P) A = X.tone P A :=
  mix_push hP (V.good_push hP) (hX.act A).duet V.pair V.linear
    (fun _ => by rw [V.vol, rank, one_mul]) (P.pushLink V.ext.F.G)

theorem turns_still (rank : V.J.vol = 1) (hP : P.Good S.k.G) :
    V.Turns (.still V.g) P 1 where
  standard := V.standard_still
  charges hX hY := Charges.one fun A =>
    congrArg₂ (· - ·) (V.tone_still rank hP hX A) (V.tone_still rank hP hY A)

variable [MarkAPI] {V} {W : Load T U} {m : Motion V.g}

theorem Turns.compose (hP : P.Good S.k.G) {n : Motion W.g} {f g}
    (hn : W.Turns n (V.push P) g)
    (hm : V.Turns m P f) (hf : Measurable f) :
    (W.comp V).Turns (compose n m) P (g * f) where
  standard := hn.standard.compose hm.standard
  charges {X Y} hX hY := by
    have hQ := (W.comp V).good_push hP
    have step {Z} := hm.standard.valid.mosaic (M := Z) V.linear
    have twice {Z} (h : Mosaic.Valid Z E S.k.G.toScalars) :
        ((n.comp m).mosaic Z).Valid E U.k.G.toScalars :=
      hn.standard.valid.mosaic W.linear (step h)
    unfold Load.compose
    rw [Mosaic.tone_rebase hQ _ (twice hX), Mosaic.tone_rebase hQ _ (twice hY)]
    change Charges (g * f) (X.tone P - Y.tone P)
      ((n.mosaic (m.mosaic X)).tone (W.push (V.push P)) -
        (n.mosaic (m.mosaic Y)).tone (W.push (V.push P)))
    exact Charges.trans (hm.charges hX hY) hf (hn.charges (step hX) (step hY))

/-- Given spin, patch it over gate `B`. -/
theorem Turns.sector [Probes.ShortAPI] (hP : P.Good S.k.G)
    (rank : V.J.vol = 1) {q} (hm : V.Spins m P q) (B) :
    V.Turns (m.patch B (.still V.g)) P (sector B q) where
  standard := hm.standard.patch V.standard_still B
  charges {X Y} hX hY := by
    let n := m.patch B (.still V.g)
    have vn := (hm.standard.patch V.standard_still B).valid
    have hQ := V.good_push hP
    apply Charges.sector
    · intro A
      simp only [Pi.sub_apply]
      rw [Mosaic.tone_add hQ (vn.mosaic V.linear hX) A B,
        Mosaic.tone_add hQ (vn.mosaic V.linear hY) A B, add_sub_add_comm]
    · intro A h
      have one {X : Mosaic S.A.G} (hX : X.Valid E S.k.G.toScalars) :
          (n.mosaic X).tone (V.push P) A = (q : ℍ) * X.tone P A :=
        Eq.trans (Hear.mix_eq ⟨_, Motion.inter_first_patch_one (fun _ hd _ he =>
            hX.one A B h hd he), fun _ _ _ _ => Function.bijective_id⟩
          hQ (vn.first V.linear (hX.act A)).duet) (hm.mix_first (hX.act A))
      exact (congrArg₂ (· - ·) (one hX) (one hY)).trans (mul_sub _ _ _).symm
    · intro A h
      have zero {X : Mosaic S.A.G} (hX : X.Valid E S.k.G.toScalars) :
          (n.mosaic X).tone (V.push P) A = X.tone P A :=
        Eq.trans (Hear.mix_eq ⟨_, Motion.inter_first_patch_zero (fun _ hd _ he =>
            hX.zero A B h hd he), fun _ _ _ _ => Function.bijective_id⟩
          hQ (vn.first V.linear (hX.act A)).duet) (V.tone_still rank hP hX A)
      exact congrArg₂ (· - ·) (zero hX) (zero hY)

end Load
end OAI.NumberTheory.BSD.Spin
