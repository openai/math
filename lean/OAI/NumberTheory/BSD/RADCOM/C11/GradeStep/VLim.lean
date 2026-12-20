module

public import OAI.NumberTheory.BSD.RADCOM.C06.Label.LimSub
public import OAI.NumberTheory.BSD.RADCOM.C06.Label.Restrict
public import OAI.NumberTheory.BSD.RADCOM.C11.Graded.VShift
public import OAI.NumberTheory.BSD.RADCOM.C11.Score.Defs
public import OAI.NumberTheory.BSD.RADCOM.WeakLimit.Square

/-!
# Central degree shift passes to relaxed ultralimits

Use scalar shifts on any separating probe family. Require uniform
integrability (here via uniform L² bound), continuity and label convergence.
The ranked cut law below a stable cut is itself a genuine label limit.
Thus the integrated shifts converge for any linked sequence of regular cuts,
without needing a priori convergence of degrees. This allows invoking
`VRelax.shift`.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map.UPLink.Lim
open Filter MeasureTheory Topology

variable {ι : Type*} [Small.{1} ι] [UPTheory] {u : Ultrafilter ι} {C : ι → Sheet} {D : Sheet}
  [∀ i, (C i).Length] [∀ i, (C i).Ranked] [∀ i, (C i).Reg]
  [D.Length] [D.Ranked] [D.Reg]
  {F : (UP u C).Map D} [F.PP] [F.Total] [F.LengthPreserving]

variable {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
  [TopologicalSpace.PseudoMetrizableSpace α] [BorelSpace α] [Nonempty α]
variable {l : F.UPLink} {X : ∀ i, (C i).Ob} {Y : D.Ob}
  {L : ∀ i, Label (X i).End α} {M : Label Y.End α}

variable {V : Type*} [TopologicalSpace V] [AddCommGroup V] [IsTopologicalAddGroup V]
  [PartialOrder V] [IsOrderedAddMonoid V]
  {d e : ∀ i, Deg (C i).Cut V} {d' e' : Deg D.Cut V}

lemma shifted {P : Type*} {g : P → α → ℝ}
    (h : l.Lim L M) (π : P → V →+ ℝ)
    (hπ : IsClosedEmbedding (fun v p => π p v))
    (hd : Deg.VRelax u l.Cut d d') (he : Deg.VRelax u l.Cut e e')
    (bound : ∀ p, WeakLimit.SqBound u (fun i => (L i).law) (g p))
    (stage : ∀ p i, (L i).Shifted ((d i).map (π p)) ((e i).map (π p)) (g p)) (p : P) :
    M.Shifted (d'.map (π p)) (e'.map (π p)) (g p) := by
  let score (x : D.Cut) q := ∫ y, g q y ∂(M.sub x).law
  have aux (x) :
      (d'.Reg x ↔ e'.Reg x) ∧
      (d'.Reg x → M.Stable x ∧ π p (e'.deg x - d'.deg x) = score x p) := by
    -- choose arbitrary δ if score vector not in range
    let pr (v) (q) := π q v
    let δ := Function.invFun pr (score x)
    have step (xs) (rep : l.Cut xs x) (reg : ∀ᶠ i in u, (d i).Reg (xs i)) :
        M.Stable x ∧ pr δ = score x ∧
        Tendsto (fun i => (e i).deg (xs i) - (d i).deg (xs i)) u (𝓝 δ) := by
      have st := reg.mono fun i hi => (stage p i).stable hi
      have t : Tendsto (pr ∘ fun i => (e i).deg (xs i) - (d i).deg (xs i)) u (𝓝 (score x)) := by
        refine tendsto_pi_nhds.mpr fun q => ?_
        refine (((bound q).mono_measure
          (st.mono fun i hi => Label.law_sub_le hi)).tendsto
            (h.sub rep st).weakLimit).congr' ?_
        filter_upwards [reg] with i hi
        simp only [Function.comp_apply, pr, map_sub]
        exact (sub_eq_iff_eq_add'.mpr ((stage q i).eq hi)).symm
      have eq : pr δ = score x :=
        Function.invFun_eq (hπ.isClosed_range.mem_of_tendsto t
          (.of_forall fun _ => Set.mem_range_self _))
      rw [← eq] at t
      exact ⟨h.stable rep st, eq, hπ.tendsto_nhds_iff.mpr t⟩
    obtain ⟨r,f⟩ := hd.shift he (.of_forall fun i => (stage p i).iff)
      (fun xs hx hr => (step xs hx hr).2.2)
    refine ⟨r, fun hx => ?_⟩
    obtain ⟨xs,hxs⟩ := hd.upper hx
    rw [f hx]
    obtain ⟨s,eq,_⟩ := step xs hxs.rep hxs.ev
    exact ⟨s,congrFun eq p⟩
  refine ⟨(bound p).cont.measurable, ((bound p).limit_memLp h.weakLimit).integrable (by norm_num),
    fun x => (aux x).1, fun hx => ((aux _).2 hx).1, fun hx => ?_⟩
  exact sub_eq_iff_eq_add'.mp ((map_sub (π p) _ _).symm.trans ((aux _).2 hx).2)

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map.UPLink.Lim
