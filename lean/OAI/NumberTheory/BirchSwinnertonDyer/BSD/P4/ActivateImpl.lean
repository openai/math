module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Melody
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Layout.HdrTest
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.BeadPass

/-!
# Pool activation

The three transfers for a pair of beads on disjoint supports
— invariant columns (integer at unrestricted thickness,
complex at simple/double) and rows (complex at simple/double) —
continue to hold after packing one side.

In particular, for a 1-motive, the Betti period row thus transfers.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Log Tiles

namespace Pack.Streams
variable {R : Type*} [Ring R] {w : Window R}
variable {X Y : Raw R} {s t : ℕ → Raw R} {S T : Raw R}
  {p : Patch w s S} {q : Patch w t T} {L M N : Subring R}
  {a : ∀ i, Matrix (X.shape * (t i).shape : Log.Shape) (Y.shape * (s i).shape : Log.Shape) R}
  {K : Knot X T Y}

open Knot

/-- Column version of `Streams.read`. -/
theorem write (h : Streams p q a K) (ht : K.Tight)
    (sep : w.Separates)
    (hc : Cross L M N) (hw : w.Away L) (hu : Knot.Simple S)
    (hx : X.over L) (hp : p.over M) (hq : q.over M)
    {f : X ⟶ Y} (hf : f.over L)
    {g : ∀ i, s i ⟶ t i} {G : S ⟶ T}
    (hg : p.Has q g G) (hG : G.over M)
    (e : ∀ i, a i * tile f (𝟙 (s i)) = tile (𝟙 X) (g i)) :
    (waist _ _).map K (𝟙 _) G = f := by
  have d := (((Patch.Has.id p).stitch hc hw hx hf hp (hu.over M).id).comp h).eq_mul
    (hg.stitch hc hw hx hx.id hq hG) sep e (mkron X.proj S.proj)
    (fun i => mkron X.proj (p.dec i).matrix) (fun i => by
      rw [hc.mul _ _ _ _ hx (hp.1 i), X.proj_idem,
        (hw.e_slide hx p.tint i).scale, (hw.e_slide hx p.tint i).scale, p.enc_dec])
  have d' : grid (𝟙 X) (𝟙 S) ≫ (grid f (𝟙 S) ≫ ((waist Y S).hom ≫ K.inv)) =
      grid (𝟙 X) (𝟙 S) ≫ grid (𝟙 X) G :=
    Proj.Hom.ext_matrix d
  have d'' := congrArg (fun z => (waist X S).inv ≫ z ≫ K.hom) d'
  simp only [Category.assoc, ht.inv_hom, Category.comp_id, (hu.tight X).inv_grid_assoc,
    ← hu.hom_naturality, (hu.tight X).inv_hom_assoc] at d''
  exact d''.symm

end Pack.Streams

variable {C : Context}

namespace Pool

open Pack
variable (P : Pool C) (x : Bell C)

abbrev knock (V : Primary) : Native C V x.S.rational (x.D V).rational :=
  fun p u => (x.jet p V).row u

abbrev door (V : Primary) := (P.hdr (knock x V)).push C.R.W.archAQ

variable (hd : Disjoint x.b.support P.supp)

abbrev ringWith (n : ℕ) : Twin C :=
  ⟨x,⟨P.trial n,1⟩,hd.mono_right (P.root_subset n)⟩

variable (V : Primary)

/-- Movement packs into activation at the door. -/
theorem door_motion :
    (P.door x V).Tight ∧ Streams P.patchS.real (P.patchD V).real
      (fun n => (P.ringWith x hd n).hop V) (P.door x V) := by
  obtain ⟨e,h⟩ := x.b.pass P V hd x.n
  refine ⟨(h.plot.law ()).tight.push _, ?_⟩
  have k : Streams P.patchS.rational (P.patchD V).rational
      (fun n => (P.ringWith x hd n).move V) (P.hdr (knock x V)) := by
    have m (n) : (P.ringWith x hd n).move V = (e.hom.raw ((),n)).matrix :=
      ((P.ringWith x hd n).fits V).unique
        ⟨(e.hom.raw ((),n)).left_matrix,(e.hom.raw ((),n)).right_matrix,h.square () n⟩
    simp only [m]
    exact h.streams ()
  exact k.push _

private lemma hu (C : Context) : Knot.Simple (Raw.unit C.R.A).real :=
  (Knot.simple_unit.push _).push _

include hd

/-- Invariant complex row passes. -/
theorem door_rr (hx : x.thin) {r} (hr : V.EvenRow r) :
    (P.door x V).map (Knot.waist _ _) (𝟙 _) (P.cRow V r) = x.rr V r :=
  (P.door_motion x hd V).2.read ((armedReal C).sep P)
    (C.R.paletteReal.live.crossUnion hd) ((armedReal C).away _ _ hd) (hu C)
    x.aS (x.aD V) ((alignS C).real.over P)
    (x.rr_over V hx r) (P.has_cRow V r) (P.cRow_over V r)
    (fun n => (P.ringWith x hd n).rr_hop hx (.inl rfl) V hr)

private lemma door_col (z : V.obj.ι → ℂ) (a : x.S.real ⟶ (x.D V).real)
    (ha : a.over x.arng)
    (h : ∀ n, (P.ringWith x hd n).hop V * tile a (P.ringWith x hd n).y.sa =
        tile x.sa ((P.ringWith x hd n).y.cc V z)) :
    (Knot.waist _ _).map (P.door x V) (𝟙 _) (P.cCol V z) = a :=
  (P.door_motion x hd V).2.write (P.door_motion x hd V).1 ((armedReal C).sep P)
    (C.R.paletteReal.live.crossUnion hd) ((armedReal C).away _ _ hd) (hu C)
    x.aS ((alignS C).real.over P) ((alignD C V).real.over P)
    ha (P.has_cCol V z) (P.cCol_over V z) h

/-- Invariant complex column passes. -/
theorem door_cc (hx : x.thin) {z} (hz : V.EvenCol z) :
    (Knot.waist _ _).map (P.door x V) (𝟙 _) (P.cCol V z) = x.cc V z :=
  P.door_col x hd V z _ (x.cc_over V hx z)
    (fun n => (P.ringWith x hd n).hop_cc hx (.inl rfl) V hz)

omit hd in
private lemma cc_int (hx : x.thin) (z : V.obj.ι → ℤ) :
    x.cc V (fun i => (z i : ℂ)) = x.chord V z :=
  x.b.psi_ext V fun i => (x.cc_row ..).trans
    ((x.b.cMass_int hx (z i)).trans (x.chord_row ..).symm)

open scoped _root_.Matrix in
/-- Invariant integer column passes. No thinness hypothesis. -/
theorem door_chord (z : V.obj.ι → ℤ) (hz : V.obj.conj *ᵥ z = z) :
    (Knot.waist _ _).map (P.door x V) (𝟙 _) (P.cCol V (fun i => z i)) = x.chord V z := by
  refine P.door_col x hd V _ _ (x.chord_over V z) fun n => ?_
  rw [cc_int _ V (.inl rfl) z]
  exact (P.ringWith x hd n).hop_chord V z hz

end Pool

namespace Pool.ActivateImpl
open Common Module
open scoped _root_.Matrix ComplexConjugate

variable (P : Pool C) (B : Bead C) {Y : GS ℚ} [Y.IsSplitSemiAV] {a : Shape}
  (M : OneMotive Y a)

lemma period_invariant (l : Dual ℚ Y.Lie) :
    M.primary.EvenRow (fun i => Y.lieDualOver ℂ l (M.perCol i)) := by
  funext i
  calc
    _ = Y.lieDualOver ℂ l (M.perZ (M.cof.conj.col i)) := by
      rw [M.perZ_eq,M.per_apply,map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul,smul_eq_mul,mul_comm]
      rfl
    _ = conj (Y.lieDualOver ℂ l (M.perCol i)) := by
      rw [M.perZ_conj_col]
      exact Y.lieDualOver_lieMapOver l (Complex.conjAe.restrictScalars ℚ).toAlgHom _

lemma activate_period (hd : Disjoint B.support P.supp) (l : Dual ℚ Y.Lie)
    {τ} (ht : τ = 1 ∨ τ = 2) :
    (P.door ⟨B,τ⟩ M.primary).map (Knot.waist _ _) (𝟙 _) (P.period M l) =
      B.period M l τ :=
  P.door_rr ⟨B,τ⟩ hd M.primary ht (period_invariant M l)

lemma activate_cCol (hd : Disjoint B.support P.supp)
    (V : Primary) (x : V.obj.ι → ℂ)
    (hx : V.obj.conj.castInt ℂ *ᵥ x = fun i => conj (x i))
    {τ} (ht : τ = 1 ∨ τ = 2) :
    (Knot.waist _ _).map (P.door ⟨B,τ⟩ V) (𝟙 _) (P.cCol V x) = B.cCol V x τ :=
  P.door_cc ⟨B,τ⟩ hd V ht hx

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.ActivateImpl
