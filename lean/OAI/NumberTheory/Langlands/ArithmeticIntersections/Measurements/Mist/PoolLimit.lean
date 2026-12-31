module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mist.Pool
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.HubLimit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.WatchLimit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mist.Condense
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mist.Bead
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.CutOps

/-! Compactness: finite tests suffice. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mist

open Arith Elim Filter
open scoped Ac NNRat

variable {I : Type} {c : Clock I}
  {O : Arith} {F : Frame c O.B} (h : F.Ground)

section

variable {ι : Type} {U : UFrame ι} {d : ι → Hub O} {k : Hub O}
  (l : HubLimit U d k)
  (H : ∀ i, (d i).R.Spectator) (zs : ∀ i, Pool F (d i) (H i))

variable (F) in
private abbrev wire (t : ℚ≥0) :
    Bridge l.core.pass (fun i => bottle F (d i) t) (bottle F k t) :=
  l.diag.bridge _

include h in
private theorem token (k : Hub O) (t : ℚ≥0) : Token (bottle F k t) where
  neutral := k.mild (h.smooth _)
  mass := ((h.stage k).valid.len_obj _).trans (c.mass_binary _)

private theorem spout_map (q : Nozzle c) :
    ((wire F l q.a).tensor (wire F l q.b)).GenMor (wire F l (q.a+q.b))
      (fun i => (spout h (d i) q).hom) (spout h k q).hom := by
  simp only [spout, IsoA.trans_hom, Frame.field_mul]
  exact ((l.genMor_mul _ _).seq (l.genMor_F (F.mul _ _).hom)).seq
    (l.genMor_F (q.iso h.toLaw).hom)

include l in
private theorem limit (p : ∀ q, ∀ᶠ i in U.f, Passes h (zs i) q) :
    ∃ K, Nonempty (Bath F (Screen.mk k K)) := by
  obtain ⟨K,⟨b⟩⟩ := l.spectator H
  let z : Pool F k K := fun t => condense (b.tensor (wire F l t)) (fun i => zs i t)
  have m (t : ℚ≥0) := fun i => token h (d i) t
  have v i : Token (H i).obj := ⟨(H i).neutral,(H i).rank⟩
  refine ⟨K, pooled (h := h) (z := z) fun q => ?_⟩
  exact bead tendsto_const_nhds
    (wire F l q.a) (wire F l q.b) (wire F l _) b
    (m q.a) (m q.b) (m _) v (spout_map h l q)
    ((p q).mono fun _ e => Bead.drop e)

end

public theorem compact [LimitsAPI] [DiagonalFamilyAPI] [Full O] [Trimmed O]
    {Z : Zone O} (stable : Z.Stable)
    (finite : ∀ S : Finset (Nozzle c), ∃ d, Z d ∧ ∃ H, ∃ z : Pool F d H, ∀ q ∈ S, Passes h z q) :
    ∃ s : Screen O, Z s.toHub ∧ Nonempty (Bath F s) := by
  classical
  let J := Finset (Nozzle c) × ℕ
  let U : UFrame J := ⟨Ultrafilter.of (atTop ×ˢ atTop)⟩
  have le : U.f ≤ atTop ×ˢ atTop := Ultrafilter.of_le _
  have : U.CI := ⟨Prod.snd,tendsto_snd.mono_left le⟩
  choose d hd r using fun i : J => finite i.1
  choose H zs hp using r
  obtain ⟨k,hk,⟨l⟩⟩ := stable.limit U hd
  have pass (q) : ∀ᶠ i in U.f, Passes h (zs i) q := by
    filter_upwards [(tendsto_fst.mono_left le).eventually (eventually_ge_atTop {q})]
      with i hi using hp i q (Finset.singleton_subset_iff.mp hi)
  obtain ⟨K,w⟩ := limit h l H zs pass
  exact ⟨⟨k,K⟩,hk,w⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mist
