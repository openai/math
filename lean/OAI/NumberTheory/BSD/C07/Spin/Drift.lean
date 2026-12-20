module

public import OAI.NumberTheory.BSD.C07.Spin.Dance
public import OAI.NumberTheory.BSD.C07.Spin.MotionLim
public import OAI.NumberTheory.BSD.C07.Spin.Echo
public import OAI.NumberTheory.BSD.Central.Arith.Transport
public import OAI.NumberTheory.BSD.C03.Strong.Accompanies
public import OAI.NumberTheory.BSD.Cat.Neutral.Transport

/-!
# Drifting loads

Ultralimit compatibility of loads, expressed with links and
accompaniment of strong extensions. Limits of motions and of
dances.
-/

@[expose] public section
noncomputable section

open Filter Topology
open OAI.NumberTheory.ShaFiniteness Stage
open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.Spin
open C07

section
variable {ι : Type} {u : Ultrafilter ι} {S : ArithSys} {E : Geo}
variable {T : ι → ArithSys} {U : ArithSys}

/-- A family of loads and a limit fitting over a transport. -/
structure Drift (P : ArithSys.Transport u T U)
    (V : ∀ i, Load S (T i)) (W : Load S U) where
  ac : P.F.Accompanies W.ext.F (fun i => (V i).ext.F)
  link : P.F.Link (fun i => (T i).A.nb (V i).J) (U.A.nb W.J)

variable {P : ArithSys.Transport u T U} {V : ∀ i, Load S (T i)} {W : Load S U}

namespace Drift

variable (D : Drift P V W)

@[implicit_reducible]
def ax : P.F.G.Accompanies W.g (fun i => (V i).g) :=
  liftAc D.ac.G D.link.fiber

theorem pair : KeepsPair D.ax D.ac.G W.pair (fun i => (V i).pair) :=
  keepsPair_lift D.ac.G D.link.fiber D.ac.monoidalG

private theorem covered_of_link (Y : ∀ i, (T i).A.N.Obj) (y : U.A.N.Obj)
    (l : P.F.Link (fun i => (T i).A.nb (Y i)) (U.A.nb y)) :
    Covered P.F.nSqG Y y l.fiber := by
  have h := P.F.compat_nbLink_fiber (l.N Y y)
  rw [AC.Transport.nbLink_N] at h
  exact ⟨_,h⟩

theorem covered (X : S.A.N.Obj) :
    Covered P.F.nSqG (fun i => (V i).n.obj X) (W.n.obj X) (D.ax.app (S.A.nG.obj X)) :=
  covered_of_link (P:=P) (fun i => (V i).n.obj X) (W.n.obj X)
    (D.link.tens (D.ac.app (S.A.nb X)))

include D

theorem rank {r} (h : Tendsto (fun i => (V i).J.vol) u (𝓝 r)) :
    W.J.vol = r :=
  tendsto_nhds_unique D.link.tendsto_rank h

variable {Q : Probes E S.A.G}

theorem echo [Probes.API] (hQ : Q.Good S.k.G) :
    Echo P.F.G u (fun i => (T i).k.G) U.k.G
      (fun i => (V i).push Q) (W.push Q) where
  finite i := (V i).good_push hQ
  good := W.good_push hQ
  lim := P.F.limit
  lin := P.linear.G
  links t := ⟨D.ac.G.llink (Q.one t)⟩

variable [MarkAPI] {m : ∀ i, Motion (V i).g}

theorem standard (h : ∀ i, (V i).Standard E (m i)) :
    W.Standard E (Motion.limit D.ax m) where
  valid := Motion.valid_limit D.ax P.F.limit P.linear.G (fun i => (h i).valid)
  passenger := Motion.passenger_limit D.ax D.pair (fun i => (h i).passenger)
  integral {_ X v} hv hi d d' _ hd hd' hk :=
    (D.covered (X d)).written (D.covered (X d'))
      ((Motion.ties_limit D.ax m v).op hd hd' hk)
      (fun i => (h i).integral hv hi hd hd' hk)

variable [VoiceBuildAPI] [Probes.API] [Probes.LimitAPI]
  [AG.stage.GradeAPI] [AG.stage.SetupAPI]

theorem tone (hQ : Q.Good S.k.G) (h : ∀ i, (V i).Standard E (m i))
    {X : Mosaic S.A.G} (hX : X.Valid E S.k.G.toScalars) (A) :
    Tendsto (fun i => ((m i).mosaic X).tone ((V i).push Q) A) u
      (𝓝 (((Motion.limit D.ax m).mosaic X).tone (W.push Q) A)) :=
  (D.echo hQ).tendsto ((D.standard h).valid.first W.linear (hX.act A)).duet
    (fun i => ((h i).valid.first (V i).linear (hX.act A)).duet)
    (Motion.ties_first_limit D.ax m (X.act A) z)

end Drift
end

variable [MarkAPI] [VoiceBuildAPI] [Probes.API] [Probes.LimitAPI]
  [AG.stage.GradeAPI] [AG.stage.SetupAPI]

theorem Drift.dance {E : Geo} {S : ArithSys} {T : ℕ → ArithSys} {U : ArithSys}
    {P : ArithSys.Transport (hyperfilter ℕ) T U} {V : ∀ i, Load S (T i)} {W : Load S U}
    (D : Drift P V W)
    {Q : Probes E S.A.G} (hQ : Q.Good S.k.G)
    {m : ∀ i, ℕ → Motion (V i).g} {fn : ℕ → ℕ → UQuat → UQuat} {f : ℕ → UQuat → UQuat}
    (h : ∀ i, (V i).Dance (m i) Q (fn i))
    (meas : ∀ i j, Measurable (fn i j))
    (conv : ∀ j q, Tendsto (fun i => fn i j q) atTop (𝓝 (f j q))) :
    W.Dance (fun j => Motion.limit D.ax (fun i => m i j)) Q f where
  rank := D.rank (tendsto_const_nhds.congr (fun i => (h i).rank.symm))
  turns j :=
    have s := fun i => ((h i).turns j).standard
    { standard := D.standard s
      charges := fun hX hY =>
        Charges.limit (fun i => ((h i).turns j).charges hX hY)
          (fun i => meas i j) (conv j) (fun A => (D.tone hQ s hX A).sub (D.tone hQ s hY A)) }
  concurrent {j k} hjk := Motion.concurrent_limit D.ax P.F.limit P.linear.G
    (fun i => ((h i).turns j).standard.valid)
    (fun i => ((h i).turns k).standard.valid) (fun i => (h i).concurrent hjk)

end OAI.NumberTheory.BSD.Spin
