module
public import OAI.NumberTheory.BSD.C02.Entropy.FullPages
import OAI.NumberTheory.BSD.C02.Entropy.BookOps
public import OAI.NumberTheory.HeckeWeil.EN.SystemAPI
public import OAI.NumberTheory.HeckeWeil.EN.ImageAPI
public import OAI.NumberTheory.BSD.AR
public import OAI.NumberTheory.BSD.C04.Canon.Map

/-!
# Pages of an entropy geometry

Interface between entropy and frame categories.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02

open HeckeWeil.AR HeckeWeil.Ent

variable {s : HeckeWeil.Ent.Scale} {K : NF}

/-- An incarnation presents the pages of an entropy system: generic cuts
are indicator emitters, locals are emitters in a cap. The local labels act
through emitter pullback, and specialization is that of the system.

(We won't need to remember the generic label action formula here.) -/
structure Incarnation [EmAPI] (M : Sys s K.wt) extends Pages s K.wt where
  e (A) : ShaFiniteness.RIso (G.Cut A) (Obj (Em M.G A))
  cost_eq {A} (X : G.Cut A) : cost X = M.emH (ind (e A X))
  loc {A v d} : (L v d).Cut A → Em (M.L v) A
  len_loc {A v d} (X : (L v d).Cut A) : len (loc X) = len X
  loc_le_loc {A v d} {X X' : (L v d).Cut A} : loc X ≤ loc X' ↔ X ≤ X'
  loc_inf {A v d} (X X' : (L v d).Cut A) : loc (X ⊓ X') = loc X ⊓ loc X'
  loc_sup {A v d} (X X' : (L v d).Cut A) : loc (X ⊔ X') = loc X ⊔ loc X'
  cap_loc {A v d} (X : (L v d).Cut A) : InCap 0 (max d 0) (loc X)
  exists_loc {A v} (d : ℝ) (x : Em (M.L v) A) (hx : InCap 0 (max d 0) x) :
    ∃ X : (L v d).Cut A, loc X = x
  loc_map {A B v d} {f : Value A B} (hf : Quasi f) (X : (L v d).Cut B) :
    loc (((L v d).map f).map X) = pull 0 f (loc X)
  loc_spec {A} (v d) (X : G.Cut A) :
    loc (spec v d X) = specialize (M.emR v) (e A X) d

namespace Incarnation

variable {M : Sys s K.wt}

variable [ImageAPI] [M.FullEA]

theorem suffix_eq (P : Incarnation M) {A B v d e}
    (f : Value A B)
    (X : (P.L v d).Cut B) (X' : (P.L v e).Cut B)
    (t : ℝ) (ht : 0 ≤ t)
    (he : P.loc X ⊔ anchor t = shift (P.loc X') t) :
    P.loc (((P.L v d).map f).map X) ⊔ anchor t =
      shift (P.loc (((P.L v e).map f).map X')) t := by
  have : ∃ g : Value A B, Quasi g ∧ ∀ d, (P.L v d).map f = (P.L v d).map g := by
    by_cases h : Quasi f
    · exact ⟨f,h,fun _ ↦ rfl⟩
    · exact ⟨0,.zero, fun d ↦ by rw [Book.map_junk _ h, Book.map_zero]⟩
  obtain ⟨g,hg,hm⟩ := this
  rw [hm d, hm e, P.loc_map hg, P.loc_map hg, hg.pull_raise ht,
    hg.shift_pull, zero_add, ← he, hg.pull_sup, hg.pull_anchor,
    sup_eq_left.mpr (hg.pull_lower ..)]

variable [SysAPI]

/-- Extend the incarnation into canonical coordinates. -/
abbrev full (P : Incarnation M) : FullPages s K where
  toPages := P.toPages
  Y A v := Em (M.L v) A
  R {A} := ((M.arith A).canon (P.e A)).R
  h {A} := ((M.arith A).canon (P.e A)).h
  arith A := ((M.arith A).canon (P.e A)).arith
  loc := P.loc
  len_loc := P.len_loc
  loc_le_loc := P.loc_le_loc
  loc_inf := P.loc_inf
  loc_sup := P.loc_sup
  cap_loc := P.cap_loc
  exists_loc := P.exists_loc
  map_suffix := P.suffix_eq
  h_ind {A} X := ((M.arith A).canon_ht _ X).trans (P.cost_eq _).symm
  loc_spec_data {A} v d X := (P.loc_spec ..).trans ((M.arith A).canon_spec _ v X d).symm

end Incarnation
end OAI.NumberTheory.BSD.C02
