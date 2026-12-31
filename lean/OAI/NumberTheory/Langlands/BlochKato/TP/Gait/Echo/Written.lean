module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.Reflect
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.SeamTrack
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.LiftTrack

/-!
# Deflection ⇔ row evidence
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo

open Studio Scale _root_.Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

section

variable {R : Rates K} {A : Aura K} (h : A.Shines R)
  {I : ℕ → Type} (q : QBatch I)
  {d d' : HD I K} {f f' : ∀ n, I n → Paint K} (t : A.Tableau d f)

lemma smudge_iff (x : (A.ink.F I).W d) {ρ : HR} (hr : 1 ≤ ρ) :
    A.T.Smudge (A.etching f) ρ (h.readEtch q t x) ↔ x.val ∈ ((A.dust I).b ρ).space :=
  ((h.gauge_etch (h.sheet q t)).mem_b hr).symm.trans <|
    ((h.etch_change q t).mem ρ x).symm.trans (h.lit q t.high).light_mem

/-- A row representative of a raw section. -/
def Shadow (x : (A.ink.F I).W d) (a : ∀ ω : A.T.Ω, I (A.T.idx ω) → A.face (A.T.idx ω)) : Prop :=
  ∀ᶠ ω in A.T.env, ∀ k, showing (h.readEtch q t x) ω k = a ω k

lemma shadow (x : (A.ink.F I).W d) : Shadow h q t x (showing (h.readEtch q t x)) :=
  Eventually.of_forall fun _ _ => rfl

lemma shadow_zero : Shadow h q t 0 0 := by
  unfold Shadow showing
  rw [map_zero]
  filter_upwards [A.T.rep_zero (X := A.etch f)] with ω e k
  rw [e]; rfl

namespace Shadow
variable {h q t}
variable {x y : (A.ink.F I).W d} {a b : ∀ ω : A.T.Ω, I (A.T.idx ω) → A.face (A.T.idx ω)}

lemma up (hx : Shadow h q t x a) (t' : A.Tableau d' f') (le : d ≤ d') :
    Shadow h q t' ((A.ink.F I).Wup le x) a := by
  filter_upwards [hx, (h.readEtch_eq q t x t' ((A.ink.F I).Wup le x)).mp
    ((A.ink.F I).Wup_val le x).symm] with ω e v k
  exact (v k).symm.trans (e k)

lemma add (hx : Shadow h q t x a) (hy : Shadow h q t y b) :
    Shadow h q t (x + y) (fun ω k => a ω k + b ω k) := by
  unfold Shadow showing
  rw [map_add]
  filter_upwards [hx, hy, A.T.rep_add (h.readEtch q t x) (h.readEtch q t y)] with ω e v eq k
  rw [eq, ← e k, ← v k]
  rfl

lemma sub (hx : Shadow h q t x a) (hy : Shadow h q t y b) :
    Shadow h q t (x - y) (fun ω k => a ω k - b ω k) := by
  unfold Shadow showing
  rw [map_sub]
  filter_upwards [hx, hy, A.T.rep_sub (h.readEtch q t x) (h.readEtch q t y)] with ω e v eq k
  rw [eq, ← e k, ← v k]
  rfl

lemma factor [Burst] (hx : Shadow h q t x a) (p : ℕ → ℕ) :
    Shadow h q t ((h.lit q t.high).light.hz (Factor p) x)
      (fun ω k => factor (p (A.T.idx ω)) • a ω k) := by
  unfold Shadow showing
  rw [(h.etch_change q t).hz]
  filter_upwards [hx, A.T.rep_hz (a := Factor p) rfl (h.readEtch q t x)] with ω e v k
  erw [v, ← e k, natCast_zsmul]
  rfl

lemma sum {J : Type} {x : J → (A.ink.F I).W d}
    {a : J → ∀ ω : A.T.Ω, I (A.T.idx ω) → A.face (A.T.idx ω)} (s : Finset J)
    (hx : ∀ j, Shadow h q t (x j) (a j)) :
    Shadow h q t (∑ j ∈ s, x j) (fun ω k => ∑ j ∈ s, a j ω k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact shadow_zero h q t
  | @insert j s e ih => simp only [Finset.sum_insert e]; exact (hx j).add ih

end Shadow

end

variable [Burst]

variable {J : Type} [Fintype J] {r : Radar K J} {I : ℕ → Type} {i : J} {T : Track K I}
  {A : Aura K} (h : A.Shines r.R) (q : QBatch I)
  (ok : T.OK r A) (hear : Heard r T.toDial)

local notation "F" => A.ink.F I

local notation "A'" => h.readEtch q ok.aTab
local notation "V" => h.readEtch q ok.vTab
local notation "err" => error (h.lit q ok.aTab.high) ok.aPay (Factor T.p)

omit [Burst] in
lemma overlay_val {R D : Type} [Ring R] [PartialOrder D] [AddCommGroup D]
    [IsOrderedAddMonoid D] {G : Fabric R D} {v g w} (hg : g ≤ v) (hw : w ≤ v)
    (x : G.W v) (a : G.W g) (b : G.W w) (e : G.W v) :
    (x - G.Wup hg a - G.Wup hw b - e).val = x.val - a.val - b.val - e.val := rfl

include hear

lemma written_iff [r.R.Valid] (a : (F).W T.a) (b : J → Slip A T.br) (c : J → (F).W T.v)
    (hits : ∀ j, Hits r T i j (b j) (V (c j)))
    (u : (F).W T.g) (w : (F).W T.w) (ε : (F).W T.v) :
    (err a c).val - u.val - w.val - ε.val ∈ (F).W (T.v - T.cut) ↔
    Evidence r T i (A' a) b (V ε) (fun j => V (c j))
      (h.readEtch q ok.gTab u) (h.readEtch q ok.wTab w) := by
  let z := err a c - (F).Wup ok.gPay u - (F).Wup ok.wPay w - ε
  have S := ((shadow h q ok.aTab a).factor T.p).up ok.vTab ok.aPay
    |>.sub (Shadow.sum Finset.univ fun j => shadow h q ok.vTab (c j))
    |>.sub ((shadow h q ok.gTab u).up ok.vTab ok.gPay)
    |>.sub ((shadow h q ok.wTab w).up ok.vTab ok.wPay)
    |>.sub (shadow h q ok.vTab ε)
  change Shadow h q ok.vTab z _ at S
  have zi : z.val = (err a c).val - u.val - w.val - ε.val :=
    overlay_val ok.gPay ok.wPay (err a c) u w ε
  refine (iff_of_eq (congrArg (· ∈ (F).W (T.v - T.cut)) zi.symm)).trans
    ((seam_track h q ok hear z).trans ?_)
  constructor
  · intro e
    refine ⟨hits, ?_⟩
    filter_upwards [e, S] with ω v s
    dsimp only at v ⊢
    intro k
    rw [← s k]
    exact v k
  · intro e
    filter_upwards [e.seam, S] with ω v s
    dsimp only at v ⊢
    intro k
    rw [s k]
    exact v k

/-- `fade_track` for raw discrepancy; RHS in terms of sample hits and smudge allowance. -/
public lemma raw_test [r.R.Valid] (a : (F).W T.a) (b : J → Slip A T.br) (c : J → (F).W T.v)
    (hits : ∀ j, Hits r T i j (b j) (V (c j)))
    {ρ : HR} (hr : 1 ≤ ρ) :
    Deflected ok.gPay ok.wPay ((((h.dust_ok q).fade ρ {T.cut}).diag T.v).f
      ((F).castZ {T.cut} T.v (err a c)).val) ↔
    ∃ u w ε, A.T.Smudge (A.etching T.vr) ρ ε ∧
      Evidence r T i (A' a) b ε (fun j => V (c j)) u w := by
  rw [fade_track h q ok hear]
  refine ((h.readEtch q ok.gTab).toEquiv.exists_congr ?_)
  intro u
  apply (h.readEtch q ok.wTab).toEquiv.exists_congr
  intro w
  apply (V).toEquiv.exists_congr
  intro ε
  exact and_congr (smudge_iff h q ok.vTab ε hr).symm (written_iff h q ok hear a b c hits u w ε)

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo
