module

public import OAI.NumberTheory.BSD.C10.Top.Costume
public import OAI.NumberTheory.BSD.C10.Studio.Spec
public import OAI.NumberTheory.BSD.C10.Top.Diagonal
public import OAI.NumberTheory.BSD.C10.Outer.Laws
import OAI.NumberTheory.BSD.C10.Outer.Start

/-!
# From the local studio to a lens

Compare realizing the same root formula in two ways:

* paint on sites, pointwise;
* start as a template, in an outer realization.

Rank integrates over the site noises. Diagonal differentiation thus
controls diagonal degree on the second realization. Here we set up
the lens and reduce to:

* score ≤ vertical degree on formulas
* equality on some witness formulas realizing the two endpoints.

The witness formulas need not agree in their painting with our
letter endpoints: contact after realization suffices.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10.PairSeed

open ShaFiniteness ShaFiniteness.Stage HeckeWeil.AR

variable {e : Engine} {M : Stage} [M.Tensor] [M.Full]
variable (d : PairSeed e)
variable {X : XSystem e d.noise.sample} {c : Carrier e.L M}
variable (O : Outer X c) {sel : X.Sel} (j : d.root.Emb (X.stage sel))
variable {I : Idx} [Nonempty I]

/-- A root witness with exact scores. -/
def ScoreWitness (π : c.Profile) (E : e.External) (u : (c.base I E).Cut) : Prop :=
  ∃ t : Formula e (d.root.pow I).cfg E, O.start j t = u ∧
    ∀ i, d.score t i = ((π.D I E.lim).d u).diag i

structure Scores (π : c.Profile) : Prop where
  reg {I : Idx} [Nonempty I] {E} (t : Formula e (d.root.pow I).cfg E) :
    (π.D I E.lim).reg (O.start j t)
  bound {I : Idx} [Nonempty I] {E} (t : Formula e (d.root.pow I).cfg E) (i : I) :
    d.score t i ≤ ((π.D I E.lim).d (O.start j t)).diag i

variable {d} [O.Good]

section
variable {O j} {π : c.Profile}
variable {E : e.External} {t : Formula e (d.root.pow I).cfg E}
variable (h : d.Core) (hc : d.SamplesContinuous)

include h hc

lemma ScoreWitness.eq {u : (c.base I E).Cut} (hw : d.ScoreWitness O j π E u)
    (ht : O.start j t = u) (i : I) :
    d.score t i = ((π.D I E.lim).d u).diag i := by
  obtain ⟨r,hr,hr'⟩ := hw
  symm
  have hlen := congrArg len (O.start_inf j t r)
  rw [ht, hr, inf_idem] at hlen
  rw [← hr', ← score_eq_of_le h hc (f := t ⊓ r) (g := r) inf_le_right]
  · exact score_eq_of_le h hc inf_le_left (by
      rw [← O.len_start j, ← O.len_start j t, hlen, ht]) i
  · rw [← O.len_start j, ← O.len_start j r, hlen, hr]

end

variable {s : Sites e.L} (std : Studio d s) (hc : d.SamplesContinuous)
variable (hn : s.noise = d.noise)

omit [Nonempty I] in
private theorem painted_len {E} (t : d.dye I E) :
    (fun θ => len (std.paint t θ)) = d.integrand t 0 := by
  funext θ
  rw [std.len_paint, integrand, XStage.varX_zero]

private def studioMirror :
    Mirror s I ((c.functor I).comp (d.cloth I).tensLeft) 1 where
  R {E} U u := ∃ t : d.dye I E, std.paint t = U ∧ O.start j t = u
  bot := ⟨⊥, std.paint_bot .., O.start_bot ..⟩
  top := ⟨⊤, std.paint_top .., O.start_top ..⟩
  inf := by
    rintro _ _ _ _ _ ⟨t,rfl,rfl⟩ ⟨r,rfl,rfl⟩
    exact ⟨t ⊓ r, std.paint_inf .., O.start_inf ..⟩
  sup := by
    rintro _ _ _ _ _ ⟨t,rfl,rfl⟩ ⟨r,rfl,rfl⟩
    exact ⟨t ⊔ r, std.paint_sup .., O.start_sup ..⟩
  comap := by
    rintro E F _ _ ⟨t,rfl,rfl⟩ f
    exact ⟨_, std.paint_comapLim f t, O.start_comapLim j (E := d.pigment I F) _ t⟩
  continuous_len := by
    rintro _ _ _ ⟨t,rfl,rfl⟩
    rw [painted_len]
    exact hc _ (d.root.pow I).legal_zero
  len_eq := by
    rintro _ _ _ ⟨t,rfl,rfl⟩
    rw [mul_one, painted_len, hn, O.len_start]
    exact hc.rho_eq _ (d.root.pow I).legal_zero
  total h := by
    obtain ⟨t,rfl⟩ := std.total _ h
    exact ⟨_, t, rfl, rfl⟩

open scoped ShaFiniteness.Stage.Transport.External in
private theorem mirror_dyePair (E : e.L.Obj) (i : Bool ↪ I)
    (p : Slot (d.S.lim ⊗ₒ d.S.lim) (d.material I E))
    (pl : p.comp (Slot.left _ _) = d.materialSlot I E (i false))
    (pr : p.comp (Slot.right _ _) = d.materialSlot I E (i true))
    (b : Bool) :
    (studioMirror O j (I := I) std hc hn).R
      (s.pair b E (i false) (i true))
      ((c.slot (.of Bool) I i p).cut (O.start j (d.rim b))) :=
  ⟨d.dyePair b I E i p, std.paint_dyePair b I E i p pl pr,
    O.start_pushLim j (I := .of Bool) (J := I) i (E := d.S ⊗ₓ d.S)
      (F := d.pigment I E) p (d.rim b)⟩

open Costume

variable {pos row : Type} [Fintype pos] [DecidableEq pos] [Nonempty pos] [Fintype row]
variable (L : Letter e.L pos row)
variable (pair : Span (c.cube (.of Bool) (d.S.lim ⊗ₒ d.S.lim)))
variable (hl : O.start j (d.bot d.pair) = pair.lo)
variable (hu : O.start j (d.top d.pair) = pair.hi)
variable {π : c.Profile}
local notation "ax" => Idx.of (pos × Bool)
local notation "D" => standard L d.S.lim

include std hc hn hl hu

theorem lensing (h : d.Core) (sc : d.Scores O j π)
    (lo : d.ScoreWitness O j π (d.pigment ax (e.L.pi L.coeff)) ((D).interval pair).lo)
    (hi : d.ScoreWitness O j π (d.pigment ax (e.L.pi L.coeff)) ((D).interval pair).hi) :
    Nonempty ((D).Lensing pair s π 1) := by
  let m := studioMirror O j (I := ax) std hc hn
  have pm : PairMatch (L := L) pair m := by
    intro E i p pl pr
    rw [← hl, ← hu]
    exact ⟨mirror_dyePair O j (I := ax) std hc hn E i p pl pr false,
      mirror_dyePair O j (I := ax) std hc hn E i p pl pr true⟩
  have eq_end {U u}
      (r : m.R (E := e.L.pi L.coeff) U u)
      (hw : d.ScoreWitness O j π (d.pigment ax (e.L.pi L.coeff)) u) (i : pos × Bool) :
      s.noise.D i (fun θ => len (U θ)) * 1 =
        ((π.D ax (D).coeff).d u).diag i := by
    obtain ⟨t,rfl,rfl⟩ := r
    rw [painted_len std t, hn, mul_one]
    exact hw.eq h hc (t := t) rfl i
  exact ⟨{
    m := m
    k r := (pm.parts r).1
    t r := (pm.parts r).2
    reg := by rintro _ _ _ ⟨t,rfl,rfl⟩; exact sc.reg t
    lower := by
      rintro _ _ _ ⟨t,rfl,rfl⟩ i
      rw [painted_len std t, hn, mul_one]
      exact sc.bound t i
    lo := eq_end pm.lo lo
    hi := eq_end pm.hi hi
  }⟩

end OAI.NumberTheory.BSD.C10.PairSeed
