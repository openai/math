module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Exact
public import OAI.NumberTheory.Transcendence.Geo.ModSh.PushTop
public import OAI.NumberTheory.Transcendence.Geo.QC.DirectImage
public import OAI.AlgebraicGeometry.FunctionFieldBSD.RankTests.CodeHom
public import OAI.AlgebraicGeometry.FunctionFieldBSD.JetCompression.CornerCodes.Exact
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.IterExt
public import OAI.NumberTheory.Transcendence.Geo.Proj.Twist

/-!
# Iterated geometric codes
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Carrier.Node

open Coding Function

variable {k : Type} [Field k] {d : ℕ} {q : Setup d}
  {X Y : Scheme.{0}} {N : Node k d X} {O : Node k d Y} {M M' : X.Mod}

lemma iso_map (N : Node k d X) (q : Setup d) (e : M.Equiv M') :
    (N.map q e.toHom).Iso :=
  ⟨(e.over _).bijective, fun i => N.map_corner_bijective q _ i (e _).bijective⟩

theorem Suitable.equiv (h : N.Suitable M) (e : M.Equiv M') : N.Suitable M' := by
  refine ⟨?_, fun i => IsSMulRegular.of_injective (e _).symm (e _).symm.injective (h.regular i)⟩
  · intro q hq
    have := h.acyclic q hq
    exact (e.symm.toHom.bijective_H (fun _ => (e _).symm.bijective) q).1.subsingleton

/-- Iterate in the domain of codes where suitable sheaves have exact images. -/
theorem iter (hx : N.x ^ q.m = 0) (hs : N.Suitable M)
    {C : Code k d} (f : C.Hom (N.code q M)) (hf : f.Iso)
    {a : ℕ} (h : ModSh.IterExt M a M') :
    N.Suitable M' ∧ C.Iter q a (N.code q M') := by
  induction h with
  | one e =>
    exact ⟨hs.equiv e, .one _ ((N.iso_map q e).comp hf)⟩
  | add h _ _ ih jh =>
    exact ⟨ih.1.mid jh.1 h, .add ih.2 jh.2 (ext_suitable q ih.1 jh.1 h) (N.laws q _ hx)⟩

theorem iter_code (hx : N.x ^ q.m = 0) (hs : N.Suitable M)
    {a : ℕ} (h : ModSh.IterExt M a M') :
    N.Suitable M' ∧ (N.code q M).Iter q a (N.code q M') :=
  iter hx hs _ (Code.Hom.iso_id _) h

theorem iterExt_twist {a : ℕ} (h : ModSh.IterExt M a M') (L : X.Line) :
    ModSh.IterExt (M.twist L) a (M'.twist L) := by
  induction h with
  | one e => exact .one (e.twist L)
  | add h _ _ ih jh => exact .add (h.twist L) ih jh

variable {f : Y ⟶ X} {T : Y.Mod}

/-- Invariance under forward image by a closed immersion or topological embedding. -/
theorem Change.push (h : N.Change O f) (hf : Topology.IsClosedEmbedding f)
    {u : ModSh.Map f.map𝒪 M T} (hu : u.IsPush) (hs : O.Suitable T) (q : Setup d) :
    N.Suitable M ∧ ∃ g : (O.code q T).Hom (N.code q M), g.Iso := by
  have hb := ((ModSh.Map.isPush_iff_isClosedEmbedding hf).mp hu).1
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro q hq
    have := hs.acyclic q hq
    exact (hu.bijective_H_closed hf q).1.subsingleton
  · intro i
    change IsSMulRegular (M (N.point i)) (N.t i (N.point i))
    rw [← h.point i]
    intro a b e
    dsimp only at e
    apply (hb _).1
    apply hs.regular i
    dsimp only
    rw [← (h.spot i).t, ← LinearMap.map_smulₛₗ, ← LinearMap.map_smulₛₗ]
    exact congrArg _ e
  · obtain ⟨j,hj,e⟩ := h.hom q u (fun _ => hb _)
    have hj : j.Iso := ⟨by rw [e]; exact hu.bijective_sections, hj⟩
    exact ⟨_,hj.symm⟩

theorem Change.iter_twist (h : N.Change O f) (hf : Topology.IsClosedEmbedding f)
    (hx : N.x ^ q.m = 0) {L : X.Line} {K : Y.Line}
    (he : f.lineMap L = K) (hs : O.Suitable (T.twist K))
    {a : ℕ} (hit : ModSh.IterExt (T.fwd f) a M) :
    N.Suitable (M.twist L) ∧
      (O.code q (T.twist K)).Iter q a (N.code q (M.twist L)) := by
  subst K
  have hc := (ModSh.Map.isPush_iff_isClosedEmbedding hf).mp (T.isPush_counit f)
  have hu : ((T.counit f).twist L).IsPush :=
    (ModSh.Map.isPush_iff_isClosedEmbedding hf).mpr hc
  obtain ⟨hs,g,hg⟩ := h.push hf hu hs q
  exact iter hx hs g hg (iterExt_twist hit L)

end OAI.AlgebraicGeometry.FunctionFieldBSD.Carrier.Node
