module
public import OAI.NumberTheory.BSD.RADCOM.C11.Build.Vertical
public import OAI.NumberTheory.BSD.RADCOM.C11.Graded.ColOver
public import OAI.NumberTheory.BSD.RADCOM.C11.Graded.EndpointV
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.UltraPD
import OAI.NumberTheory.BSD.RADCOM.C11.World.PSDTest

/-!
# Vertical limit linkage to EI

* Vertical column links induce EILimit at moving phases.
* In particular, whole-degree convergence, hence total zero.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.C11.Plane
open Filter Topology Sheet

variable [UPTheory] {u : Ultrafilter ℕ} {β : Beta}
  {C D : Sheet} [C.Tensor] [C.Length] [C.Rectangle] [C.Ab] [C.ProductLength]
  [D.Tensor] {f : (UP u (fun _ => C)).Map D} [f.Sym] [f.PP]
  {l : f.UPLink} {X : ℕ → C.Ob} {w : ∀ i, Plane β (X i)} {v : Plane β l.tgt}

theorem Link.endpoints (h : Link l w v) : l.Endpoints X l.tgt :=
  ⟨.of_forall (congrFun h.src), rfl⟩

theorem Link.word_endpoints (h : Link l w v) (I : Type) [Fintype I] :
    (l.word I).Endpoints (fun i => (X i).word I) (l.tgt.word I) :=
  ⟨.of_forall (by rw [Map.UPLink.src_word, h.src]; intro; rfl), l.tgt_word I⟩

theorem Link.exists_col {I : Type} [Fintype I] (h : Link l w v) (A : (l.tgt.word I).Col) :
    ∃ m, ∃ a : ∀ i, ((X i).word I).Col, (l.word I).Col m a A :=
  ((h.word_endpoints I).exists_col A).imp fun _ c => ⟨_, c⟩

variable [D.Linear KB] [D.Linear ℂ]
  [C.Linear KB] [C.Complete]
  [D.Length] [D.Complete] [f.LengthPreserving]
  {e : ℕ → β.Euler (Fin 2)} {E : β.Euler (Fin 2)}
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

namespace Vertical
variable (h : Vertical l w v) (hn : Net u w e E)
include h hn

theorem eiLimit {m} {a : ∀ i, ((X i).word I).Col} {A : (l.tgt.word I).Col}
    (c : (l.word I).Col m a A) {q : ℕ → I → UQuat} {s} (hq : Tendsto q u (𝓝 s)) :
    Deg.EILimit c.ends.rankCone (fun i => ((w i).phase (q i)).lat (a i)) ((v.phase s).lat A)
      (fun i => (e i).amp I (a i)) (E.amp I A) :=
  ⟨hn.net q c.card, c.ends.vRelax_rankCone ((h.moving hq).relax c)⟩

theorem phase_total
    (s : I → UQuat) (A) : (v.phase s).d A = 0 := by
  obtain ⟨m,a,c⟩ := h.exists_col A
  have lim : Tendsto (fun i => ((w i).phase s).d (a i)) u (𝓝 ((v.phase s).d A)) :=
    (h.eiLimit hn c tendsto_const_nhds).top.lim
  exact tendsto_nhds_unique lim
    (tendsto_const_nhds.congr fun i => ((hn.stage i).toLaw.phase_zero_total _ _).symm)


theorem total : v.words.ZeroTotal := by
  intro J _ _ _ p A
  change ((v.phase (PProbe.qs p)).d A).quad (PProbe.xs p) = 0
  rw [h.phase_total hn, ← β.sq_dot, map_zero]

omit [D.Complete] in
theorem rk : l.tgt.rk = 1 := by
  have lim := l.rk
  rw [h.src] at lim
  exact tendsto_nhds_unique lim (tendsto_const_nhds.congr fun i => (hn.stage i).rk.symm)

end Vertical
end OAI.NumberTheory.BSD.RADCOM.C11.Plane
