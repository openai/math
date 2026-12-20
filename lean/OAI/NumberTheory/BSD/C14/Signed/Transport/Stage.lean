module

public import OAI.NumberTheory.BSD.C14.Signed.Transport.FLim
public import OAI.NumberTheory.BSD.Cat.Ultra.Limit

/-!
# Flag limit predicates under transport

For `l` a link in an exact transport with limit volumes `h`:
`l.relF h`, `l.relF2 h` are abbreviations for weak and strong
flag limits (`RMap.FLim`, `RMap.FLim2`).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Stage.Transport.Link
open BSD

variable {ι : Type*} {C : ι → Stage} {D : Stage} [∀ i, (C i).Full] [D.Full]
variable {P : Transport C D} [P.Exact] {X : ∀ i, (C i).Obj} {x : D.Obj}
variable (l : P.Link X x) {u : Ultrafilter ι} {s : ι → ℝ}

/-- Limit on cut lattices (see `rLim` under `Ultra`). -/
def rMap (h : P.Limit u s) : RMap u s (fun i => (X i).Cut) x.Cut where
  lim := l.cut
  lim_bot := l.cut_bot
  lim_top := l.cut_top
  lim_inf := l.cut_inf
  lim_sup := l.cut_sup
  tendsto_len U := h.tendsto_len (l.rel_cut U)
  nonneg := .of_forall fun i => (h.scale_pos i).le

abbrev relF (h : P.Limit u s) := (l.rMap h).FLim

abbrev relF2 (h : P.Limit u s) := (l.rMap h).FLim2

lemma rMap_lim (h : P.Limit u s) (U) : (l.rMap h).lim U = l.cut U := rfl

lemma rLim_toRMap (h : P.Ultra u s) : (l.rLim h).toRMap = l.rMap h.toLimit := rfl

lemma relF_ultra (h : P.Ultra u s) {a b} :
    l.relF h.toLimit a b ↔ (l.rLim h).FLim a b :=
  (l.rLim h).toRMap_FLim

lemma relF2_ultra (h : P.Ultra u s) {a b} :
    l.relF2 h.toLimit a b ↔ (l.rLim h).FLim2 a b :=
  (l.rLim h).toRMap_FLim2

end OAI.NumberTheory.ShaFiniteness.Stage.Transport.Link
