module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LiftTransfer
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AddMap.Mover.MoverRotate
public import OAI.NumberTheory.Langlands.RelChange
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleMap
import OAI.NumberTheory.Langlands.AF
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree

/-!
# Integral spans

Helper for the frame specialization argument.
Integral relations observed through ultralimits are often rational spans
before taking the limit; this lets us play naturality off against coherence.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac Topology
open RelA Filter

namespace Post

variable {I : Type} {U : UFrame I} {R S : I → Arith}
variable {m : ∀ i, AddMap (R i) (S i)}
variable {A B : ∀ i, (R i).Bundle} {r : RelSeq A B}

/-- A liftable relation after a rationality-reflecting observation is eventually rational. -/
theorem Liftable.eventually_rat (h : Liftable m U r)
    (hm : ∀ i, (m i).ReflectsRat) :
    ∀ᶠ i in U.f, ((A i).bip (B i)).Rational (r i).sb := by
  filter_upwards [h.degree.eventually_ne EReal.zero_ne_bot] with i hi
  apply hm
  rw [← Bundle.d_ne_bot, ← AddMap.d_relMap]
  intro hbot
  apply hi
  change ((m i).bundle (A i) |>.bip ((m i).bundle (B i))).d _ - _ = _
  simp [rel, hbot]

end Post

variable {R S : Arith}

namespace Bundle

open CategoryTheory.Langlands

/-- The generic relation given by a span. -/
def spanRel (A B Z : R.Bundle) (f : Mor Z.obj A.obj) (g : Mor Z.obj B.obj) :
    RelA A.gen B.gen :=
  (Z.map A f).asRel.flip ≫ᵣ (Z.map B g).asRel

variable {A B Z : R.Bundle}

theorem Rational.asSpan {r : RelA A.gen B.gen} (hr : (A.bip B).Rational r.sb) :
    ∃ Z f g, r = A.spanRel B Z f g := by
  let i := ((A.bip B).sat r.sb).incl
  refine ⟨hr.subbundle, i ≫ₐ bip.fst, i ≫ₐ bip.snd, ?_⟩
  rw [spanRel, map_seq _ (A.bip B), map_seq _ (A.bip B),
    hr.subbundle_map, map_fst, map_snd]
  ext x y
  simp only [RelA.seq_rel, flip_rel, asRel_rel, Mor.seq_apply]
  rw [← pair_mem_sb]
  conv_lhs => rw [← Sb.range_incl r.sb, Mor.mem_range]
  simp only [← bip.pair_inj, bip.pair_eta]
  rfl

theorem spanRel_epi {Z' : R.Bundle} (f : Mor Z.obj A.obj) (g : Mor Z.obj B.obj)
    (i : Mor Z'.obj Z.obj) (hi : (Z'.map Z i).Epic) :
    A.spanRel B Z' (i ≫ₐ f) (i ≫ₐ g) = A.spanRel B Z f g := by
  rw [spanRel, spanRel, map_seq _ Z, map_seq _ Z]
  ext x y
  simp only [RelA.seq_rel, flip_rel, asRel_rel, Mor.seq_apply]
  symm; exact hi.exists

theorem byEnds_spanRel {C D : R.Bundle}
    (f : Mor Z.obj A.obj) (g : Mor Z.obj B.obj)
    (a : Mor A.obj C.obj) (b : Mor B.obj D.obj) :
    (A.spanRel B Z f g).byEnds (A.map C a) (B.map D b) =
      C.spanRel D Z (f ≫ₐ a) (g ≫ₐ b) := by
  simp [byEnds, spanRel, map_seq _ A, map_seq _ B, seq_asRel]

theorem tRight_spanRel (P : R.Bundle)
    (f : Mor Z.obj A.obj) (g : Mor Z.obj B.obj) :
    (tRight P.gen).relMap (A.spanRel B Z f g) =
      (A.tensor P).spanRel (B.tensor P) (Z.tensor P)
        (f ⊗ₐ aid _) (g ⊗ₐ aid _) := by
  rw [spanRel, (tRight_exact _).relMap_seq, AF.relMap_flip,
    AF.relMap_asRel, AF.relMap_asRel, spanRel, map_tensor, map_tensor, map_aid]
  rfl

theorem post_spanRel (m : AddMap R S)
    (f : Mor Z.obj A.obj) (g : Mor Z.obj B.obj) :
    m.g.relMap (A.spanRel B Z f g) =
      (m.bundle A).spanRel (m.bundle B) (m.bundle Z) (m.c.map f) (m.c.map g) := by
  rw [spanRel, m.exactG.relMap_seq, AF.relMap_flip,
    AF.relMap_asRel, AF.relMap_asRel, spanRel, AddMap.bundle_map, AddMap.bundle_map]

end Bundle

namespace AddMap.Mover

variable {W : Ac} [Tensor W] {F : TFun W R.B} {G : TFun W S.B}
  {m : AddMap R S} {M : m.Mover F G}
variable (A B : R.Bundle) (P Q : W)

open Bundle

local notation "src " A:arg P:arg => Bundle.tensor A (F.bundle P)
local notation "dst " A:arg P:arg => Bundle.tensor (m.bundle A) (G.bundle P)

theorem rotate_spanRel (M : m.Mover F G) (Z : R.Bundle)
    (f : Mor Z.obj (src A P).obj) (g : Mor Z.obj (src B Q).obj) :
    M.rotate A B P Q ((src A P).spanRel (src B Q) Z f g) =
      (dst A P).spanRel (dst B Q) (m.bundle Z)
        (m.c.map f ≫ₐ M.app _ P) (m.c.map g ≫ₐ M.app _ Q) :=
  M.rotate_span ..

theorem Valid.rotate_tRight (h : M.Valid)
    {r : RelA A.gen B.gen} (hr : (A.bip B).Rational r.sb) :
    M.rotate A B P P ((tRight (F.bundle P).gen).relMap r) =
      (tRight (G.bundle P).gen).relMap (m.g.relMap r) := by
  obtain ⟨Z, f, g, rfl⟩ := hr.asSpan
  rw [tRight_spanRel, rotate_spanRel, post_spanRel, tRight_spanRel]
  have hi := map_isIso (m.bundle (src Z P)) (dst Z P) (h.iso _ _)
  refine Eq.trans ?_ (spanRel_epi _ _ _ hi.epic)
  congr 1
  · simpa using! h.natural f (aid P)
  · simpa using! h.natural g (aid P)

end AddMap.Mover

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
