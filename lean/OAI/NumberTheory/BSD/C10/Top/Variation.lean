module

public import OAI.NumberTheory.BSD.C10.Top.Spec
public import OAI.NumberTheory.BSD.C10.Top.Room
public import OAI.NumberTheory.BSD.C10.Query.Finite
public import OAI.NumberTheory.BSD.C10.Pair.API
public import OAI.NumberTheory.BSD.C10.Studio.Spec
public import OAI.NumberTheory.BSD.C10.Seat.Spec
public import OAI.NumberTheory.BSD.C10.Reactor.CubeAPI
public import OAI.NumberTheory.BSD.C10.Query.API
public import OAI.NumberTheory.BSD.C10.DSL.Covariance
public import OAI.NumberTheory.BSD.C10.Variation.API
public import OAI.NumberTheory.BSD.C10.Spot.Spec
import OAI.NumberTheory.BSD.C10.Stability.Atlas
import OAI.NumberTheory.BSD.C10.Match.Assembly
import OAI.NumberTheory.BSD.C10.Match.SpliceMass
import OAI.NumberTheory.BSD.C10.Top.Playing
import OAI.NumberTheory.BSD.C10.Top.Scores
import OAI.NumberTheory.BSD.C10.Top.Prepare

set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10
open ShaFiniteness Stage

variable {G : PhaseGroup} {A D : Deck G}
variable {pos row : Type} [Fintype pos] [DecidableEq pos] [Nonempty pos] [Fintype row]

variable [DSL] [CubeAPI]

section
variable {e : Engine} [e.Good] [e.N.Master] {d : PairSeed e}
variable {X : XSystem e d.noise.sample}
variable {M : Stage} [M.Full] [M.Tensor] [M.TensorFlat] [M.TensorVol]
variable {c : Carrier e.L M} {O : Outer X c} [O.Good] {π : c.Profile}

open PairSeed

private theorem lens {s : Sites e.L} (std : Studio d s) (n : s.noise = d.noise)
    {δ : ℝ} (h : d.OK δ) (f : O.Film π) (j : d.root.Emb (X.stage ⊥))
    (L : Letter e.L pos row) :
    Nonempty ((Costume.standard L d.S.lim).Lensing (d.stagePair O j) s π 1) := by
  let I : Idx := .of (pos × Bool)
  let E := d.pigment I (e.L.pi L.coeff)
  refine lensing O j std d.samplesContinuous n L _ rfl rfl h.toCore
    (scores h.toCore f j) ?_ ?_
  · exact scoreWitness h.toCore (h.sharp (R := row) (P := pos) f j I E
      (Costume.standard L d.S.lim).layout _ (.inl rfl))
  · exact scoreWitness h.toCore (h.sharp (R := row) (P := pos) f j I E
      (Costume.standard L d.S.lim).layout _ (.inr rfl))

end

variable [QueryAPI] [SeatAPI] [Recovery] [XSystem.Existence] [RoomAPI] [SpotTheorem]
variable [Variation]
variable [FiniteQuery]

private theorem run [DecidableEq row]
    (u : A.Plot D) (a : Actual A) [a.Full] (k : a.L.KLin Kalg)
    (hl : a.P.Linear (fun _ => u.story.kM.toScalars) k.toScalars)
    {ε : ℝ} (hε : 0 < ε) {d : PairSeed a.engine} (h : d.OK (a.engine.tolerance ε))
    {s : Sites a.engine.L} (hs : s.Good) (n : s.noise = d.noise)
    (avg : s.avg = d.tiny) (std : Studio d s)
    {L : Letter a.engine.L pos row} (hL : L.Good) (g : a.engine.L.Obj) (hg : g.vol = 1) :
    Nonempty (Run u.story k s L g h.patch a.engine.a ε) := by
  let := a.queryable
  let : a.engine.N.Master := a.player.master

  -- Extension and room, once letter and spectator are known.
  obtain ⟨p,hp,fit,X,allow,⟨j⟩⟩ := PairSeed.prepare h.toCore hs hL g
  rw [avg] at fit
  obtain ⟨K,E,c,O,π,cg,flash,lin,og,v,f,⟨display⟩⟩ := RoomAPI.room u a k hl X

  -- Local analysis and whole-sheet estimates on the same Profile.
  obtain ⟨l⟩ := lens std n h f j L
  have l' := l.pad v.toVertical p
  rw [hp, one_mul] at l'
  obtain ⟨play,good,hon,m,hor,w⟩ := (h.audit hε f v j).playing v l' fit hg

  -- Pressure identities and horizontal realizations follow on this Play.
  obtain ⟨nice,spect⟩ := (f.stable v.toVertical).atlas v.toVertical m allow hor w
  obtain ⟨T,t,claims,check⟩ := SpotTheorem.twins display m
  exact ⟨{
    I := K
    E := E
    flashback := flash
    F := c.F
    linear := lin
    b := _
    p := play
    good := good
    honors := hon
    warps := w
    nice := nice
    spect := spect
    T := T
    twin := t
    claims := claims
    check := check
  }⟩

variable [PairAPI] [StudioAPI] [ActualAPI]

public theorem variationTheorem : VariationTheorem where
  thm {G} A D u p hp := by
    intro N full bounded tensor flat vol k U ex mon hU hl ε hε
    let setup : Setup A := { player := p, L := N, P := U, ultra := hU }
    have : setup.player.Full := hp
    obtain ⟨rep,hrep⟩ := setup.realize
    let a : Actual A := ⟨setup, rep⟩
    have : a.Full := hrep
    have : a.engine.Good := a.engineGood
    let := a.queryable
    let : a.engine.N.Master := a.player.master

    -- Fix the pair, patch, sites.
    obtain ⟨d,h⟩ := a.pairSeed (a.engine.tolerance_pos hε)
    obtain ⟨s,hs,n,avg,⟨std⟩⟩ := PairSeed.studio h.toCore
    have tiny : s.avg = d.tiny := by
      rw [avg, PairSeed.tiny, d.mass_eq_mean]
      exact (d.noise.mean_pow_eq_E (d.continuous_massAt d.pair (XStage.legal_zero _))).symm
    refine ⟨s,h.patch,hs,h.ready hε,?_⟩

    -- Now any letter and spectator.
    intro pos row _ _ _ _ _ L hL g hg
    exact run u a k hl hε h hs n tiny std hL g hg

end OAI.NumberTheory.BSD.C10
