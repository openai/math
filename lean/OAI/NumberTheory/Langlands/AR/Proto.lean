module

public import OAI.NumberTheory.Langlands.AR.Sat
public import OAI.NumberTheory.Langlands.ProtoAdd.Integral

/-!
# Additive proto-system on generic symbols

Forget local windows and use the direct-sum degree calculus of the additive envelope.
This gives closure properties of integral maps.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AR

open scoped Ac
open bip

variable {I : Type} {n : I → ℝ} (R : AR n) {A B C : R.G}

/-- Symbol over a generic object. -/
structure Mark (A : R.G) where
  row : R.C
  e : IsoA (R.gen row) A

namespace Mark

variable {R} (x : R.Mark A) (y : R.Mark B) (z : R.Mark C)

@[instance_reducible]
def plus : R.Mark (bip A B) where
  row := bip x.row y.row
  e := (R.gen.bipIso x.row y.row).trans (bip.iso x.e y.e)

def d (U : Sb A) : EReal := R.d x.row (x.e.hom.pull U)

theorem d_top : x.d ⊤ = R.d x.row ⊤ := by rw [d, Mor.pull_top]

theorem d_plus (U : Sb A) (V : Sb B) :
    (x.plus y).d (U.prod V) = x.d U + y.d V := by
  change R.d (bip x.row y.row)
    (((R.gen.bipIso x.row y.row).hom ≫ₐ map x.e.hom y.e.hom).pull _) = _
  rw [Mor.seq_pull, Sb.pull_map_prod, IsoA.pull_eq_push, R.d_bip]
  rfl

theorem d_graph (f : Mor A B) (g : Mor (R.gen x.row) (R.gen y.row))
    (h : x.e.hom ≫ₐ f = g ≫ₐ y.e.hom) :
    (x.plus y).d f.graph = R.d _ (R.gen.graphSb g) := by
  have : (map x.e.hom y.e.hom).pull f.graph = g.graph := by
    ext p
    simp only [Mor.mem_pull, Mor.mem_graph, map_apply, fst_pair, snd_pair]
    rw [← Mor.seq_apply, h, Mor.seq_apply]
    exact ⟨fun h => y.e.hom_monic h, congrArg _⟩
  change R.d (bip x.row y.row)
    (((R.gen.bipIso x.row y.row).hom ≫ₐ map x.e.hom y.e.hom).pull _) = _
  rw [Mor.seq_pull, this, AF.graphSb_eq, IsoA.pull_eq_push]

theorem d_diag : (x.plus x).d (aid A).graph = x.d ⊤ := by
  rw [x.d_graph x _ (R.gen.map (aid x.row)) (by simp), d_graphSb, x.d_top]

theorem d_iso (e : IsoA A B) (i : IsoA x.row y.row)
    (h : x.e.hom ≫ₐ e.hom = R.gen.map i.hom ≫ₐ y.e.hom) (U : Sb A) :
    y.d (e.hom.push U) = x.d U := by
  have he : y.e.hom.pull (e.hom.push U) = (R.gen.map i.hom).push (x.e.hom.pull U) := by
    apply y.e.hom_monic.push_injective
    rw [y.e.hom_epic.push_pull, ← Mor.seq_push, ← h, Mor.seq_push, x.e.hom_epic.push_pull]
  rw [d, he, R.d_iso]
  rfl

theorem plus_apply (p : El (R.gen (bip x.row y.row))) :
    (x.plus y).e.hom p =
      pair (x.e.hom (R.gen.map fst p)) (y.e.hom (R.gen.map snd p)) := by
  simp [plus, IsoA.trans, bip.iso, AF.bipIso]

theorem d_swap (U : Sb (bip A B)) :
    (y.plus x).d ((swap A B).hom.push U) = (x.plus y).d U := by
  refine d_iso _ _ _ (swap x.row y.row) (Mor.ext ?_) U
  intro p
  simp [plus_apply, swap, AF.map_lift_apply]

theorem d_assoc (U : Sb (bip (bip A B) C)) :
    (x.plus (y.plus z)).d ((assoc A B C).hom.push U) = ((x.plus y).plus z).d U := by
  refine d_iso _ _ _ (assoc x.row y.row z.row) (Mor.ext ?_) U
  intro p
  simp [plus_apply, assoc, AF.map_lift_apply]

end Mark

/-- Generic degree proto-system. -/
@[instance_reducible]
def proto : ProtoAdd R.G where
  Sym := R.Mark
  nil := ⟨0, R.gen.zeroIso⟩
  plus := Mark.plus
  d := Mark.d
  d_ne_top _ _ := R.d_ne_top _ _
  d_bot x := by rw [Mark.d, Mor.pull_bot, x.e.hom_monic.ker, R.d_bot]
  d_top_ne_bot x := x.d_top.trans_ne (R.d_top_ne_bot _)
  d_super x U V := by
    unfold Mark.d
    rw [x.e.hom_epic.pull_sup, Mor.pull_inf]
    exact R.d_super ..
  d_plus := Mark.d_plus
  d_swap := Mark.d_swap
  d_assoc := Mark.d_assoc
  d_diag x := x.d_diag.ge

variable {X Y Z : R.C}

/-- Row as symbol. -/
@[instance_reducible]
def mark (X : R.C) : R.proto.Sym (R.gen X) := ⟨X, .refl _⟩

theorem d_mark (U : Sb (R.gen X)) : R.proto.d (R.mark X) U = R.d X U := by
  change R.d X ((aid _).pull U) = _
  rw [Mor.aid_pull]

theorem integral_iff (f : Mor (R.gen X) (R.gen Y)) :
    R.Integral f ↔ R.proto.Intg (R.mark X) (R.mark Y) f := by
  have h :
      R.proto.d (R.proto.plus (R.mark X) (R.mark Y)) f.graph =
        R.d (bip X Y) (R.gen.graphSb f) :=
    Mark.d_graph (R.mark X) (R.mark Y) f f (by simp [mark])
  rw [Integral, ProtoAdd.Intg, d_mark, h]

theorem intg_arrow (f : Mor X Y) :
    R.proto.Intg (R.mark X) (R.mark Y) (R.gen.map f) :=
  (R.integral_iff _).mp (R.integral_map f)

theorem respects_bipIso (X Y : R.C) :
    R.proto.Respects (R.mark (bip X Y)) (R.proto.plus (R.mark X) (R.mark Y))
      (R.gen.bipIso X Y) :=
  ⟨(R.intg_arrow fst).lift (R.intg_arrow snd), (R.intg_arrow inl).desc (R.intg_arrow inr)⟩

variable {R} {f f' : Mor (R.gen X) (R.gen Y)}

theorem Integral.intg (h : R.Integral f) : R.proto.Intg (R.mark X) (R.mark Y) f :=
  (R.integral_iff f).mp h

theorem Integral.add (h : R.Integral f) (k : R.Integral f') : R.Integral (f+f') :=
  (R.integral_iff _).mpr (h.intg.add k.intg)

theorem Integral.neg (h : R.Integral f) : R.Integral (-f) :=
  (R.integral_iff _).mpr h.intg.neg

theorem Integral.seq {g : Mor (R.gen Y) (R.gen Z)}
    (h : R.Integral f) (k : R.Integral g) :
    R.Integral (f ≫ₐ g) :=
  (R.integral_iff _).mpr (h.intg.seq k.intg)

theorem Integral.pair {g : Mor (R.gen X) (R.gen Z)}
    (h : R.Integral f) (k : R.Integral g) :
    ∃ p : Mor (R.gen X) (R.gen (bip Y Z)), R.Integral p ∧
      p ≫ₐ R.gen.map fst = f ∧ p ≫ₐ R.gen.map snd = g :=
  ⟨_, (R.integral_iff _).mpr ((h.intg.lift k.intg).seq (R.respects_bipIso Y Z).2),
    by simp, by simp⟩

theorem Integral.d_iso (e : IsoA (R.gen X) (R.gen Y))
    (h : R.Integral e.hom) (k : R.Integral e.inv)
    (U : Sb (R.gen X)) : R.d Y (e.hom.push U) = R.d X U := by
  have he : R.proto.Respects _ _ e := ⟨h.intg, k.intg⟩
  rw [← R.d_mark, he.d, R.d_mark]

end OAI.NumberTheory.Langlands.AR
