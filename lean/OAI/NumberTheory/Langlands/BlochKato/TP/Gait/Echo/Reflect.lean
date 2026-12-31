module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.Move
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.Error

/-!
# Tracing hits gives a raw error realizing shifted discrepancy
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo

open Studio Scale MUL

variable [Burst]

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

variable {J : Type} [Fintype J] {r : Radar K J} {I : ℕ → Type} {T : Track K I}
  {A : Aura K} (h : A.Shines r.R) (q : QBatch I)
  (ok : T.OK r A) (hear : Heard r T.toDial)
  {i : J}

local notation "F" => A.ink.F I
local notation "L" => A.dust I

include hear

lemma fade_error
    {l : LieQuotient K} {M : Fleet (L).X} (rate : Rated r l)
    (lease : YLease h.toStageLights q l r.S M)
    {d : HZ} (hd : Den d)
    {a : (F).W T.a} {b : J → (F).W T.b} {c : J → (F).W T.v}
    {s : (L).X.W T.a} {t : J → (L).X.W T.b}
    (ha : (h.lit q ok.aTab.high).lightWin.Rep d a s)
    (hb : ∀ j, (h.lit q ok.bTab.high).lightWin.Rep d (b j) (t j))
    (hits : ∀ j, Hits r T i j (h.readEtch q ok.bTab (b j)) (h.readEtch q ok.vTab (c j))) :
    (((h.dust_ok q).fade (Factor T.p * d).intReal {T.cut}).diag T.v).f
      ((F).castZ {T.cut} T.v (error (h.lit q ok.aTab.high) ok.aPay (Factor T.p) a c)).val =
    (((h.dust_ok q).shift_goes (ok.juiced.den.mul hd)).map {T.cut} T.v).f
      (discrepancy (fun j => M.move (fun z => r.X z i j) T.x T.y T.E (T.fee r.S))
        ok.aPay ok.bPay s t) :=
  error_fade _ (h.lit q ok.vTab.high) (good h q ok hear) _ hd ok.juiced.den ha fun j =>
    hit_rep h q ok hear rate lease (hits j) hd (hb j) (good h q ok hear)

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo
