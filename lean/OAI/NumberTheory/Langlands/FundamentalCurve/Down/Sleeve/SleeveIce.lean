module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Sleeve.SleeveRead
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.TestShell
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Dye
public import OAI.NumberTheory.Langlands.ED.Code.Coordinates.CoordinateReflect

/-!
# Ice shells: reading integral markers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open ED ED.Torsion ED.Code Mirror Spindle Var Hull.Cross
open scoped Ac Space

variable [Division] [TorsionData] [Phases]

namespace Sleeve

omit [Division] [TorsionData] [Phases] in
lemma tint (G : Ac.{0}) [Space G] : Tints (ink G) where
  add _ _ _ := map_add _ _ _
  mul a b X := by rw [ink,mul_comm,map_mul]; rfl
  one _ := map_one _
  natural := Space.nat

@[instance_reducible] def pigmentSpace {G : Ac.{0}} {k : Pigment G} (h : Tints k) : Space G where
  scalar X := {
    toFun a := k a X
    map_one' := h.one X
    map_add' a b := h.add a b X
    map_zero' := by
      have e := h.add 0 0 X
      simpa using e
    map_mul' a b := by rw [mul_comm,h.mul]; rfl
  }
  nat := h.natural

variable {C D N : Ac.{0}} [Tensor C] [Abel C] [Space C] [Abel N] [Space N]
  [Tensor D] [Abel D] [Measured D] [LengthComplete D] [Space D]
  {I Λ : Type} [Fintype Λ] {x : I → C} {Z : D} {M : ModeAlg}
variable {s : Studio M Z} {e : Exhibition Λ x Z} {t : Stamp N e} {w : Spindle.Tree}
  {G : Ac.{0}} [Abel G] [Measured G] {S : Atelier G (Ticket M w)}
  {U : G} {r : S.M U} {g : AF G D} {i : Lens g U (w.eval Z)}
  (ht : t.Valid) (ha : Tailored s e) (hi : S.Illustration r s i)

omit [Division] [TorsionData] [Phases] in
lemma transverse_zero (j : Ticket M w) : j.Transverse 0 := by
  simp [Ticket.Transverse]

omit [Division] [TorsionData] [Phases] [Space C] [Space D] [Fintype Λ] in
include ha hi in
lemma goodSend {f} (h : e.bid w (.plus .one .one) 0 f.graph) :
    ∃ b, i.send i b = f ∧ S.Sound r r b := by
  have hk := ha.works _ _ _ _ h
  obtain ⟨b,rfl⟩ := (hi.shell.graph_iff f).mp hk.1
  refine ⟨b,rfl,(S.good_iff ..).mpr ?_⟩
  rw [hi.total]
  change 0 ≤ S.d _ (S.col (.plus .one .one) r) _
  rw [hi.charge]
  rw [Lens.col,Lens.col]
  rw [i.cut_graph i hi.shell.exact,hk.2 _ (transverse_zero _)]

include ht ha hi in
lemma colors : ∃ _ : Space G, Linear g ∧ S.Tints (ink G) := by
  choose b hb good using fun a => goodSend ha hi (ht.scalar_bid w a)
  obtain ⟨k,hk,e⟩ := (tint D).lift hi.shell.exact hi.shell.faithful hi.shell.dense i
    (fun a => ⟨_,hb a⟩)
  let := pigmentSpace hk
  refine ⟨inferInstance,e,hk,fun a X y => ?_⟩
  have c : k a U = b a := by
    apply i.send_injective i hi.shell.faithful
    rw [hb,Lens.send,e]
    change _ ≫ₐ Space.scalar _ _ ≫ₐ _ = _
    rw [Space.nat]
    simp
  exact Dye.sound (show Dye (k a) from hk.natural a) hi.generate (c.symm ▸ good a) y

include ht ha hi in
lemma gauge (l a) :
    ∃ b, (e.cell w l).incl ≫ₐ i.send i b = (t.post w l).V a ≫ₐ (e.cell w l).incl ∧
      S.Sound r r b := by
  obtain ⟨f,e,-,h⟩ := ht.v_bid w l a
  obtain ⟨b,rfl,g⟩ := goodSend ha hi h
  exact ⟨b,e,g⟩

omit [Division] [TorsionData] [Phases] [Measured G] in
lemma calm (hr : S.Stock r) (j) :
    Calm (fun c U => (S.d j (S.col c r) U : EReal)) where
  finite _ _ := EReal.coe_ne_top _
  bot _ := by rw [S.d_bot]; rfl
  top _ := EReal.coe_ne_bot _
  super c U V := by rw [← EReal.coe_add,← EReal.coe_add]; exact_mod_cast S.d_super _ _ U V
  prod c d U V := by rw [Atelier.col,S.d_plus,EReal.coe_add]
  swap _ _ _ := congrArg _ (S.d_swap ..)
  assoc _ _ _ _ := congrArg _ (S.d_assoc ..)
  diag _ := EReal.coe_le_coe_iff.mpr (S.d_diag ..)
  nonpos _ _ := EReal.coe_le_coe_iff.mpr (hr.nonpos ..)
  free c := by
    suffices S.d j (S.col c r) ⊤ = 0 from congrArg _ this
    induction c with
    | zero =>
      have e : (⊤ : Sb (0 : G)) = ⊥ := by
        ext x; simp
        simpa using Mor.congr ((IsZeroA.zero G).eq_from (aid _)) x
      change S.d j S.nil _ = 0
      rw [e,S.d_bot]
    | one => exact hr.total _
    | plus c d ih jh =>
      rw [Atelier.col, ← Sb.prod_top_top,S.d_plus,ih,jh,add_zero]

variable [TorsionLaws]

include ht ha hi

lemma lifted (p z) : ∃ f, i.send i f = t.F w p z := by
  by_cases hp : p = 0
  · subst p; rw [ht.coil.zero]; exact ⟨0,by simp⟩
  apply read ht ha hi.shell.exact hi.shell.faithful i hp
  intro c q _ V h
  exact (hi.shell.iff_range c V).mp (ha.works _ _ _ _ h).1

lemma liftedCoordinates [Space G] (lin : Linear g) :
    ∃ F, Coordinates F ∧ ∀ p z, i.send i (F p z) = t.F w p z := by
  choose F he using lifted ht ha hi
  have hs : i.Scalar := by
    intro c
    rw [Lens.send,lin,Space.nat]
    simp
  exact ⟨F, Coordinates.reflect (i.algebraHom hs) (i.send_injective i hi.shell.faithful)
    (ht.coil.coordinates w) (fun p _ => he p),he⟩

/-- Integral whenever the ticket is transverse to this probe. Use
a zero-fee criterion applied to all cuts including the samples
and the cell decomposition. -/
lemma integral [ShellAPI.{0}] {p z f} (hp : p ≠ 0) (he : i.send i f = t.F w p z)
    {j : Ticket M w} (hj : j.Transverse p) :
    S.Good j r r f := by
  obtain ⟨H,_,_,a,Y,k,hk⟩ := (calm hi.toStock j).has
  have through : ∃ b, (k.seq i).send (k.seq i) b = t.F w p z := by
    have tight := hk.toTightAF.seq hi.shell.toTightAF
    apply read ht ha tight.exact tight.faithful (k.seq i) hp
    intro c q hq V h
    have hq' : j.Transverse q := by
      rcases hq with e|e
      · rw [e]; exact transverse_zero j
      · rw [e]; exact hj
    obtain ⟨reg,zero⟩ := ha.works _ _ _ _ h
    obtain ⟨U,rfl⟩ := (hi.shell.iff_range c V).mp reg
    obtain ⟨P,rfl⟩ := (hk.iff_range c U).mp (by rw [hi.charge,zero _ hq']; rfl)
    exact ⟨P,by rw [Lens.seq_col,Lens.cut_seq _ _ hi.shell.exact]⟩
  obtain ⟨b,hb⟩ := through
  have eb : k.send k b = f := by
    apply i.send_injective i hi.shell.faithful
    rw [he, ← hb,Lens.seq_send]
  have e := (hk.graph_iff f).mpr ⟨b,eb⟩
  rw [S.good_iff,hi.total]
  exact EReal.coe_le_coe_iff.mp (ge_of_eq e)

end Sleeve

end OAI.NumberTheory.Langlands.FundamentalCurve.Down
