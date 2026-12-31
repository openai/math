module

public import OAI.NumberTheory.Langlands.ED.Mix.Circuit
public import OAI.NumberTheory.Langlands.ED.Mix.Detect
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleCat

/-! # The circuit on biproducts -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Mix

open ArithmeticIntersections Arith Mor
open scoped Ac

variable {R : Arith}

abbrev hard {X Y : R.B} (f : Mor X Y) := (R.obj.map f).SatMono
abbrev short {X Y Z : R.B} (f : Mor X Y) (g : Mor Y Z) :=
  ShortExactA (R.obj.map f) (R.obj.map g)

abbrev repeatObj (I : Type) [Finite I] (X : R.B) := bipro (fun _ : I => X)
abbrev diag (I : Type) [Finite I] {X Y : R.B} (f : Mor X Y) :=
  bipro.map (fun _ : I => f)
abbrev column {X Y : R.B} (f : Bool → Mor X Y) : Mor X (repeatObj Bool Y) :=
  bipro.lift f
abbrev line {X Y : R.B} (f : Bool → Mor X Y) : Mor (repeatObj Bool X) Y :=
  bipro.desc f

structure Grid (I : Type) (O X Y Z : R.B) where
  H : R.B
  inK : Bool → Mor O X
  src : Bool → Mor X H
  tgt : Bool → Mor H Z
  f : I → Bool → Mor X Y
  g : Bool → I → Mor Y Z
  e : Mor O O
  p : Mor X X
  q : Mor X X
  next : Mor Y Y
  t : Mor Z Z

namespace Grid

variable {O X Y Z : R.B} {I : Type} [Fintype I] (G : Grid I O X Y Z)

structure Laws : Prop where
  start : short (column G.inK) (line G.src)
  finish : hard (column G.tgt)
  factor (i j) : (∑ k, G.f k j ≫ₐ G.g i k) = G.src j ≫ₐ G.tgt i
  thick : ∃ d : Bool → Mor X Y, hard (column d) ∧
    ∀ j b, ∃ k, ∀ i, G.f k i = if j = i then d b else 0
  left : G.p.Idem
  right : G.q.Idem
  last : G.t.Idem
  comm : G.p ≫ₐ G.q = G.q ≫ₐ G.p
  test (k j) : G.f k j ≫ₐ G.next = G.q ≫ₐ G.f k j
  event (j) : G.inK j ≫ₐ G.p ≫ₐ G.q = G.e ≫ₐ G.inK j
  through (i j) : (G.src j ≫ₐ G.tgt i) ≫ₐ G.t = (G.p ≫ₐ G.q) ≫ₐ G.src j ≫ₐ G.tgt i

abbrev first : Mor (repeatObj Bool X) (repeatObj I Y) := bipro.matrix G.f
abbrev second : Mor (repeatObj I Y) (repeatObj Bool Z) := bipro.matrix G.g

def circuit : Circuit O (repeatObj Bool X) (repeatObj I Y) (repeatObj Bool Z) where
  k := R.obj.map (column G.inK)
  f := R.obj.map G.first
  g := R.obj.map G.second
  p := R.obj.map (diag Bool G.p)
  q := R.obj.map (diag Bool G.q)
  c := R.obj.map (aid _ - diag I G.next)
  t := R.obj.map (diag Bool G.t)
  e := R.obj.map G.e

end Grid

variable {I : Type} [Fintype I] {O X Y Z : R.B}

theorem diag_seq (I : Type) [Finite I] (f : Mor X Y) (g : Mor Y Z) :
    diag I f ≫ₐ diag I g = diag I (f ≫ₐ g) := bipro.map_seq_map _ _

theorem diag_idem (I : Type) [Finite I] {f : Mor X X} (h : f.Idem) :
    (R.obj.map (diag I f)).Idem := by rw [Idem, ← AF.map_seq, diag_seq, h.eq]

theorem line_column (f : Bool → Mor X Y) (g : Bool → Mor Y Z) (i j) :
    bipro.entry (line f ≫ₐ column g) i j = f j ≫ₐ g i := by
  simp [bipro.entry, line, column]

namespace Grid.Laws

-- Enable instance inference
local instance image_bundle (X : R.B) : IsBundle (R.obj X) := Bundle.isBundle _

variable {G : Grid I O X Y Z} (h : G.Laws)
include h

theorem first_second : G.first ≫ₐ G.second = line G.src ≫ₐ column G.tgt := by
  apply bipro.ext
  intro i j
  simp only [Grid.first, Grid.second, bipro.entry_seq, bipro.entry_matrix, h.factor]
  -- RHS not bipro intermediary
  rw [line_column]

theorem detect_first : hard G.first := by
  obtain ⟨d,hd,hr⟩ := h.thick
  refine detect (R.obj.mapBipro (biproData (fun _ : Bool => X))) fun i => ?_
  choose k hk using hr i
  let pick := column (fun b => bipro.proj (fun _ => Y) (k b))
  refine ⟨_,_,R.obj.map pick,hd,?_⟩
  change R.obj.map G.first ≫ₐ R.obj.map pick = R.obj.map (bipro.proj (fun _ => X) i) ≫ₐ _
  rw [← AF.map_seq, ← AF.map_seq]
  refine congrArg R.obj.map (bipro.ext fun b j => ?_)
  unfold bipro.entry
  rw [seq_assoc, seq_assoc]
  simp only [pick, column, bipro.lift_proj]
  change bipro.entry (bipro.matrix G.f) (k b) j = _
  rw [bipro.entry_matrix, hk]
  split
  · subst j; simp
  · rw [bipro.incl_proj_ne_seq _ (Ne.symm ‹_›)]

theorem test_first : G.first ≫ₐ diag I G.next = diag Bool G.q ≫ₐ G.first := by
  apply bipro.ext
  intro k j
  simp [Grid.first, diag, h.test]

theorem circuit : G.circuit.Laws := by
  refine ⟨h.start.satMono, ?_, h.detect_first, ?_,
    diag_idem _ h.left, diag_idem _ h.right, diag_idem _ h.last, ?_, ?_, ?_, ?_⟩
  all_goals simp only [Grid.circuit, ← AF.map_seq]
  · rw [h.first_second, AF.map_seq, h.finish.monic.ker_seq, h.start.exact.range]
  · rw [h.first_second, AF.map_seq, h.start.epic.range_seq]
    exact h.finish.bundle
  · rw [diag_seq, diag_seq, h.comm]
  · rw [sub_seq, aid_seq, ← AF.map_seq, seq_sub, seq_aid, h.test_first, AF.map_sub]
  · apply congrArg
    rw [diag_seq]
    apply bipro.ext_in
    intro i
    simp [column, diag, h.event]
  · apply congrArg
    rw [diag_seq, h.first_second]
    apply bipro.ext
    intro i j
    rw [bipro.entry_seq_map, bipro.entry_map_seq, line_column, h.through]

end Grid.Laws
end OAI.NumberTheory.Langlands.ED.Mix
