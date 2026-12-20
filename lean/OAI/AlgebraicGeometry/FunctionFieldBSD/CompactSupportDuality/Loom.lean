module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportDuality.Weave
import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportDuality.Grid

/-! # Local input for compact pairing calculation

The 3-by-3 grid, used twice, with inputs specified in local coordinates.
-/

@[expose] public noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Function OAI.NumberTheory.Transcendence AGp OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Flat

open La Sel Depot

variable {p : ℕ} [Fact p.Prime] {X Y X' Y' : AGp (Sp (G p))}

open Column

variable {n : ℕ}

structure Loom (B : Biext X Y) (x : X.ratPt) (C : Biext X' Y') (x' : X'.ratPt)
    (g : Law (plain Y) (plain Y')) (l : Law (plain Y') (column p n))
    (z : Fin n → G p) where
  shuttle : Shuttle B x C x' g
  read : Unwind C x' (scalar p)
  ends {R : Type} [CommRing R] [IsLocalRing R] {s : G p →+* R}
    (h : Seed s) (y : Y.atPt s) (a : Ink R) :
    read.val h (g.act h y) (shuttle.val h y a) = 0
  edge {R : Type} [CommRing R] [IsLocalRing R] {s : G p →+* R}
    (h : Seed s) (a : Ink R) :
    read.val h 0 a = h.dlog₁ a
  defect {R : Type} [CommRing R] [IsLocalRing R] {s : G p →+* R}
    (h : Seed s) (y : Y'.atPt s) (a : Ink R) :
    h.C₁ (read.val h y a) = dotProduct (s ∘ z) (l.act h y)

lemma cap_rev (tr : Trace p) (B : Biext X Y) (x : X.ratPt)
    (D : Skein B x) (y : HC Y 2) :
    cap tr B.flip y x = tr (D.seq.pocket.C.δ (j := 3) rfl y) := by
  have h := cap_eq tr B.flip x
  rw [Biext.flip_flip] at h
  exact h D y

variable {B : Biext X Y} {x : X.ratPt} {C : Biext X' Y'} {x' : X'.ratPt}
  {g : Law (plain Y) (plain Y')} {l : Law (plain Y') (column p n)}
  {z : Fin n → G p}

lemma Loom.defect_map (L : Loom B x C x' g l z) (W : Skein C x') :
    (wild p).pocket.comp (L.read.law W).pocket =
      ((dot z).pocket.comp l.pocket).comp W.p.pocket :=
  Law.joint ((wild p).comp (L.read.law W)) (((dot z).comp l).comp (.raw W.p))
    (fun h w => L.defect h (W.p.pt _ w) (W.ink w))

lemma dual_hc [Syn.Cartier] (tr : Trace p)
    {I : Coeff p} (a : I.Hom (bundle p n).pocket) (w : I.C.H 1) :
    dual tr (hc a 1 w) z = signal tr (hc ((dot z).pocket.comp a) 1 w) := by
  rw [hc_comp]; rfl

lemma Loom.formula [Syn.Cartier] (L : Loom B x C x' g l z) (tr : Trace p)
    {I : Coeff p} {b : Y'.pocket.Hom I} (bot : Pocket.ShortExact g.pocket b)
    (a : I.Hom (bundle p n).pocket) (eq : a.comp b = l.pocket)
    (w : I.C.H 1) :
    cap tr B.flip (bot.C.δ (j := 2) rfl w) x =
      -dual tr (hc a 1 w) z := by
  obtain ⟨D⟩ := skein_exists B x
  obtain ⟨W⟩ := skein_exists C x'
  let e := Law.Four.pocket (wild_four p)
  let f := (dot z).pocket.comp a
  rw [cap_rev tr B x D, dual_hc, signal]
  simp only [AddMonoidHom.comp_apply]
  rw [← map_neg]

  refine congrArg tr (e.fst.C.double_δ bot.C D.seq.pocket.C W.seq.pocket.C e.snd.C
    (L.shuttle.pocket D W).C (L.read.law W).pocket.C f.C ?_ ?_ ?_ ?_ ?_
    (j := 2) (k := 3) rfl rfl w)
  · rw [← Pocket.Hom.comp_C,← Pocket.Hom.comp_C,L.shuttle.edge]
  · rw [← Pocket.Hom.comp_C,← Pocket.Hom.comp_C,L.read.edge W (dlog p) L.edge,e.ι_lift]
  · rw [← Pocket.Hom.comp_C,← Pocket.Hom.comp_C,L.shuttle.proj]
  · rw [← Pocket.Hom.comp_C,← Pocket.Hom.comp_C,← Pocket.Hom.comp_C,L.defect_map]
    unfold f
    rw [Pocket.Hom.comp_assoc _ a b, eq]
  · rw [← Pocket.Hom.comp_C,L.shuttle.ends D W L.read L.ends,Pocket.Hom.zero_C]

end OAI.AlgebraicGeometry.FunctionFieldBSD.Flat
