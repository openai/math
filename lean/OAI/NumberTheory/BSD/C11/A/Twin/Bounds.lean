module

public import OAI.NumberTheory.BSD.C04.RLim.Basic
public import OAI.NumberTheory.BSD.Prob.Degree.Basic

/-!
# Comparing calls on visible cuts

`Bounds` expresses that on regular intervals for d, calls bound also
the values on visible (not necessarily regular) cuts, evaluated by h.

`Seen` is the intended "visibility" in a limit: has some visible
representative. We intend to use regularity as the stage visibility.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C11

open HeckeWeil.AR Filter

def Bounds {L M : Type*} [RankLat L] [RankLat M]
    (vis : L → Prop) (i : L → M) (d : Degree L) (h : Degree M) : Prop :=
  ∀ a b, d.reg a → d.reg b → ∀ s x, a ≤ x → x ≤ b → vis x → h.reg (i x) →
    h.d (i x) - h.d (i a) - s * (len (i x) - len (i a)) ≤ d.callBetween a b s

variable {I : Type*} {U : Ultrafilter I}
variable {L : I → Type*} {L' : Type*}
variable [∀ i, RankLat (L i)] [RankLat L']
variable (r : RLim U 1 L L')

def Seen (vis : ∀ i, L i → Prop) (x : L') : Prop :=
  ∃ y, r.lim y = x ∧ ∀ᶠ i in U, vis i (y i)

theorem isClosed_seen [UFree U] (vis : ∀ i, L i → Prop) :
    IsClosed {x | Seen r vis x} :=
  r.isClosed_limSet (fun i => {x | vis i x})

variable {r} {vis : ∀ i, L i → Prop}

theorem Seen.inf (hin : ∀ i x y, vis i x → vis i y → vis i (x ⊓ y))
    {a b} (ha : Seen r vis a) (hb : Seen r vis b) : Seen r vis (a ⊓ b) := by
  obtain ⟨x,rfl,hx⟩ := ha
  obtain ⟨y,rfl,hy⟩ := hb
  exact ⟨_, r.lim_inf x y, (hx.and hy).mono fun _ h => hin _ _ _ h.1 h.2⟩

theorem Seen.sup (hsu : ∀ i x y, vis i x → vis i y → vis i (x ⊔ y))
    {a b} (ha : Seen r vis a) (hb : Seen r vis b) : Seen r vis (a ⊔ b) := by
  obtain ⟨x,rfl,hx⟩ := ha
  obtain ⟨y,rfl,hy⟩ := hb
  exact ⟨_, r.lim_sup x y, (hx.and hy).mono fun _ h => hsu _ _ _ h.1 h.2⟩

theorem Seen.all (hn : ∀ i, ∃ x, vis i x) {x} (hx : Seen r vis x) :
    ∃ y, r.lim y = x ∧ ∀ i, vis i (y i) := by
  classical
  obtain ⟨y,rfl,hy⟩ := hx
  refine ⟨fun i => if vis i (y i) then y i else (hn i).choose,
    r.lim_congr (hy.mono fun _ h => ite_eq_left h), fun i => ?_⟩
  dsimp only
  split
  · assumption
  · exact (hn i).choose_spec

end OAI.NumberTheory.BSD.C11
