module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Virtuoso.Rung
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Virtuoso.Line
import OAI.CategoryTheory.Langlands.FBWin
import OAI.NumberTheory.Langlands.AF.AFGraph

/-!
# A table on the bow gives a projector
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Virtuoso

open CategoryTheory.Langlands

open scoped Ac

private theorem proj {C D : Ac} [Abel D] (E : AF C D) {X Y : C}
    (x : Sb (E X)) (p : Mor X Y) (u : Mor (E Y) (E X))
    (lt : (E.map (bip.lift p (aid X))).push x ≤ E.graphSb u)
    (rt : (E.map bip.snd).push (E.graphSb u) ≤ x) :
    let m := E.map p ≫ₐ u
    m ≫ₐ m = m ∧ m.range = x := by
  intro m
  have fix (a) (ha : a ∈ x) : m a = a := by
    have t := E.mem_graphSb.mp (lt (Mor.mem_push.mpr ⟨a,ha,rfl⟩))
    rw [← Mor.seq_apply (E.map _) (E.map _), ← Mor.seq_apply (E.map _) (E.map _),
      ← E.map_seq, ← E.map_seq, bip.lift_fst, bip.lift_snd, E.map_aid, Mor.aid_apply] at t
    exact (Mor.seq_apply _ _ _).trans t
  have mem (a) : m a ∈ x := by
    rw [show m = _ from rfl, Mor.seq_apply]
    exact rt (Mor.mem_push.mpr ⟨_, E.pair_mem_graphSb.mpr rfl, E.snd_pair _ _⟩)
  refine ⟨Mor.ext fun a => (Mor.seq_apply _ _ _).trans (fix _ (mem a)), le_antisymm ?_ ?_⟩
  · intro a ha
    obtain ⟨b,rfl⟩ := Mor.mem_range.mp ha
    exact mem b
  · exact fun a ha => Mor.mem_range.mpr ⟨a,fix a ha⟩

open FundamentalCurve Cyc

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [Evaluators T.K]
  {d : Donor T.K} {n : ℕ} {X Y : B.R.N}

local notation "S" => T.atLevel d.joined
local notation "H" => T.atLevel (d.rung n)
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [GenericKit.{0}] [TensorMeasured (FG C)]
variable {A : Cloud} {G : TFun B.R.N A.N} {F : TFun A.N (FB C)}
  {f : Cantata d (G.seq F)} {k : Cantata.Fingered f}

local notation "P" => Pod.Gens.pod (Cantata.guitar f k)
variable [Subsingleton (Eval C)] [A.Central] [Wires.ExtensionKit.{0,0}]
  (L : Low.Dock A F)

omit [LengthComplete C] [GenericKit] [TensorMeasured (FG C)] in
private theorem passive_idem {X} {m : Mor X X}
    (h : ∀ t : ℝ, 0 < t → let g := (win t).map (F.map m); g ≫ₐ g = g)
    (L : Low.Dock A F) : m ≫ₐ m = m := by
  apply L.faithful
  apply FB.ext
  intro t
  rcases le_or_gt t 0 with ht|ht
  · exact Mor.ext fun _ => (el_win_of_nonpos _ ht _).trans (el_win_of_nonpos _ ht _).symm
  · rw [F.map_seq, (win t).map_seq]
    exact h t ht

theorem bow_proj (x : (H).sys.pred X) (p : Mor X Y) (hx : Chord (bow p x)) :
    ∃ m : Pt d.p → A.W.Mat (G X) (G X),
      (P).At n m ∧
      ∀ z, m z ≫ₐ m z = m z ∧ ∀ t (ht : 0 < t),
        (A.W.coeff (m z) t).range = L.cut ht (f.cut z.val t (climb x)) := by
  obtain ⟨u,hu,hp⟩ := primitive L (k := k) hx
  rw [bow_emb] at hu
  refine ⟨_, (P).at_seq ((P).at_const n (A.W.wire.map (G.map p))) hp, fun z => ?_⟩
  let m := G.map p ≫ₐ u z
  rw [← A.W.wire.map_seq]
  have proj' (t : ℝ) (ht : 0 < t) :
      let g := (win t).map (F.map m)
      g ≫ₐ g = g ∧ g.range = f.cut z.val t (climb x) := by
    dsimp only [m]
    rw [F.map_seq, (win t).map_seq]
    apply proj ((G.toAF.seq F.toAF).seq (win t)) _ p
    · rw [hu z t]
      exact (tone f z.val ht).inc _ le_rfl
    · rw [hu z t]
      exact (tone f z.val ht).inc _ (bow_snd _ _).le
  constructor
  · rw [← A.W.wire.map_seq, passive_idem (fun t ht => (proj' t ht).1) L]
  intro t ht
  rw [coeff_range L ht, (proj' t ht).2]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Virtuoso
