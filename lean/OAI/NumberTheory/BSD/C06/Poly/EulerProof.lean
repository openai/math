module

public import OAI.NumberTheory.BSD.C06.Poly.EulerAPI
public import OAI.NumberTheory.BSD.AG.Marks.API
public import OAI.NumberTheory.BSD.AG.Marks.Bridge
public import OAI.NumberTheory.BSD.AG.Pos.Diag
public import OAI.NumberTheory.BSD.C06.Lex.Site
import OAI.NumberTheory.BSD.C06.Lex.SquareChain
import OAI.NumberTheory.BSD.C06.Lex.WidthAct
import OAI.NumberTheory.BSD.C06.Lex.WidthGrid
import OAI.NumberTheory.BSD.C06.Poly.Interpolation
import OAI.NumberTheory.BSD.C06.Poly.Tail
import OAI.NumberTheory.BSD.C06.Poly.Lattice

/-!
# Proof of the Euler formulas
-/

set_option autoImplicit false

namespace OAI.NumberTheory.BSD.EP
open ShaFiniteness Filter AG
open RankCircuits.EC (Geo)
open scoped ComplexOrder

variable {E : Geo} {s : Scope} {C : Stage} {F : LexMod (widthChart E s) C}
variable [stage.GradeAPI]

lemma tail_good [stage.PDDAPI] [LexSiteAPI] (h : F.HasGood) :
    ∀ᶠ W in tail s, F.Good W := by
  obtain ⟨V, hv⟩ := h
  filter_upwards [eventually_goodWidthIn s,
    eventually_sub_pd hv.valid.2 hv.valid.1.herm] with W hw hp
  exact hv.of_pd hw hp

lemma additive_sqAffine [MarkAPI] [EncodeAPI] {v : C.Obj → ℝ} {W : Width}
    (hv : AdditiveInvariant v) (h : F.Good W) :
    SqAffine s (fun V => v (F.eval V)) W := by
  intro p hp
  obtain ⟨_, ha, _, hb, hab⟩ := hp.pencil E
  rw [two_mul, ← hv.prod]
  exact hv.short (h.short_pencil hp.good hp.good ha hb hab)

public theorem eulerAPI [stage.PDDAPI] [MarkAPI] [EncodeAPI] [LexSiteAPI] : EulerAPI where
  tail := tail_good
  eval hv h := interpolate_apply_of_sqAffine
    ((tail_good h.hasGood).mono fun _ => additive_sqAffine hv) h.valid
    (fun _ hd _ hi => additive_sqAffine hv (h.add_diag hd) (.axis hi))
  nonneg h h' hp hn := hp.nonneg_of_pdd <| fun _ hv hd =>
    hn _ (le_add_of_nonneg_right hd.nonneg) (h.add_pdd hv hd) (h'.add_pdd hv hd)

end OAI.NumberTheory.BSD.EP
