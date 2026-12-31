module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Arena.Field
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Response
public import OAI.NumberTheory.Langlands.Law.PortExtension
import OAI.NumberTheory.Langlands.LawObservations
import OAI.NumberTheory.Langlands.BiproDefs
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.ActionA.InternalBasic
import OAI.NumberTheory.Langlands.AcBasic

/-!
# Probe criterion for realization

If words detect, to realize a law it suffices to test probes (square
shape, normalized). We use general port extension over the word
category.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Arena

open CategoryTheory.Langlands

open Law Filter Topology
open scoped Ac

private theorem close {ι β : Type} (f : ι → ℝ × ℝ × (β → ℝ))
    (v : ℝ × ℝ × (β → ℝ))
    (h : ∀ ε : ℝ, 0 < ε → ∀ s : Finset β, ∃ p,
      |(f p).1 - v.1| < ε ∧ |(f p).2.1 - v.2.1| < ε ∧
      ∀ x ∈ s, |(f p).2.2 x - v.2.2 x| < ε) :
    v ∈ closure (Set.range f) := by
  classical
  obtain ⟨e,_,he,hte⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose p ha hb hc using fun i : ℕ × Finset β => h _ (he i.1) i.2
  let l : Filter (ℕ × Finset β) := atTop ×ˢ atTop
  have k {g : ℕ × Finset β → ℝ} {a}
      (hk : ∀ᶠ i in l, |g i - a| < e i.1) : Tendsto g l (𝓝 a) := by
    refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
    filter_upwards [hk, tendsto_fst.eventually (hte.eventually (gt_mem_nhds hδ))] with i hi hi'
    rw [Real.dist_eq]
    exact hi.trans hi'
  have ht : Tendsto (f ∘ p) l (𝓝 v) := by
    rw [nhds_prod_eq,Filter.tendsto_prod_iff',nhds_prod_eq,Filter.tendsto_prod_iff',tendsto_pi_nhds]
    refine ⟨k (.of_forall ha),k (.of_forall hb),fun x => k ?_⟩
    filter_upwards [tendsto_snd.eventually (eventually_ge_atTop ({x} : Finset β))] with i hi
    exact hc i x (hi (by simp))
  exact isClosed_closure.mem_of_tendsto ht (.of_forall fun i => subset_closure ⟨p i,rfl⟩)

-- pad rectangular coefficients by pre/post split maps field.
variable {C H K : Ac.{0}} {ι κ : Type} [Fintype ι]

private theorem pair_pad {D : Ac.{0}} [Abel D] [Measured D]
    (S : BiAF H C D) (p : Fmt H ι) (q : Fmt C ι) :
    (len _).rk (Fmt.pair S p
      ⟨bip q.src q.tgt,bip q.src q.tgt, fun j => bip.fst ≫ₐ q.arr j ≫ₐ bip.inr⟩) =
    (len _).rk (Fmt.pair S p q) := by
  let L := S.left p.src
  let R := S.left p.tgt
  let fst := bip.fst (X := q.src) (Y := q.tgt)
  let inr := bip.inr (X := q.src) (Y := q.tgt)
  have h : L.map fst ≫ₐ Fmt.pair S p q ≫ₐ R.map inr =
      Fmt.pair S p ⟨_,_,fun j => fst ≫ₐ q.arr j ≫ₐ inr⟩ := by
    rw [Fmt.pair,Fmt.pair,Mor.sum_seq,Mor.seq_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change S.map (aid _) _ ≫ₐ S.map _ _ ≫ₐ S.map _ _ = _
    rw [← S.map_seq,← S.map_seq,Mor.seq_aid,Mor.aid_seq]
  have l : L.map bip.inl ≫ₐ L.map fst = aid _ := by simp [← L.map_seq,fst]
  have r : R.map inr ≫ₐ R.map bip.snd = aid _ := by simp [← R.map_seq,inr]
  have s := (len D).respectsSplit
  rw [← h,s.pre l,s.post r]

variable {N I L : Ac.{0}} [Tensor N] [Tensor I] [Tensor L]
  [Tensor K] [Abel K] [Measured K] [Abel H] [Measured H]
  {i : TFun N I} {l : TFun N L}
  (k : Arena i l K)

omit [Abel K] [Measured K] in
private theorem probe (q : Fmt k.Field ι) :
    ∃ w : Probe i l ι, ∀ {D : Ac.{0}} [Abel D] [Measured D]
      (S : BiAF D K D) (p : Fmt D ι),
      (len _).rk (Fmt.pair S p (w.fmt k)) =
        (len _).rk (Fmt.pair S p (q.map k.field)) := by
  let y := bip q.src q.tgt
  let q' : Fmt k.Field ι := ⟨y,y,fun j => bip.fst ≫ₐ q.arr j ≫ₐ bip.inr⟩
  choose w hw using fun j => k.field_word (X := y) (Y := y) (q'.arr j)
  let r : Probe i l ι := ⟨y,w⟩
  have e : r.fmt k = q'.map k.field := congrArg (Fmt.mk _ _) (funext hw)
  exact ⟨r, fun S p => by rw [e]; exact pair_pad (S.pre (.id _) k.field) p q⟩

theorem over (S : BiAF H K H) (p : Fmt H ι)
    (h : ∀ {κ : Type} [Fintype κ] (q : κ → Probe i l ι),
      k.Feasible q (k.response q S p)) :
    PortOver k.field (len _ p.src) (len _ p.tgt)
      (fun q => (len _).rk (Fmt.pair S p (q.map k.field))) := by
  apply close
  intro ε hε s
  choose w hw using fun q : s => probe k q.val
  obtain ⟨p',a,b,c⟩ := h w ε hε
  refine ⟨p',a,b,fun q hq => ?_⟩
  change |(len _).rk (Fmt.pair (tensorBi K) p' (q.map k.field)) -
      (len _).rk (Fmt.pair S p (q.map k.field))| < ε
  let t : s := ⟨q,hq⟩
  rw [← hw t, ← hw t]
  exact c t

theorem criterion [TensorMeasured K] [AllLengths K] [PortExtension] [Calc]
    (d : k.field.Detects)
    (S : ActionA H K) (hs : S.IsMeasured)
    (v : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (q : κ → Probe i l ι)
      (X : H), len _ X = 1 → ∀ x,
        k.Feasible q (k.response q S.toBiAF ⟨X,X,x⟩)) :
    S.IsRealizable := by
  let u := k.inside (tUnit N)
  let e : IsoA (k.field u) (tUnit K) := k.wire.unit.symm
  let T := S.pre (.id _) k.field
  obtain ⟨L,hL,h⟩ := PortExtension.extend k.field u e T (len _).rk (len _).respectsSplit (by
    intro X n f
    have hlen : len _ (T X u) = len _ X := (len _).iso (((S.left X).iso e).trans (S.unit X))
    rw [Length.rk_aid,hlen]
    exact over k _ ⟨X,X,f⟩ fun q => denormalize hs (v q) X f)
  have he : S.law = L := d.eq_realizable hs (f := AF.id _) hL (funext fun t => (h t).symm)
  unfold ActionA.IsRealizable
  exact he ▸ hL

private theorem near {α β : Type} [Finite κ]
    {f : α → ℝ × ℝ × (β → ℝ)} {v} (h : v ∈ closure (Set.range f))
    (q : κ → β) {ε : ℝ} (hε : 0 < ε) :
    ∃ p, |(f p).1 - v.1| < ε ∧ |(f p).2.1 - v.2.1| < ε ∧
      ∀ t, |(f p).2.2 (q t) - v.2.2 (q t)| < ε := by
  have k {g : ℝ × ℝ × (β → ℝ) → ℝ} (hg : Continuous g) :
      ∀ᶠ x in 𝓝 v, |g x - g v| < ε := by
    simpa [Real.dist_eq] using Metric.tendsto_nhds.mp (hg.tendsto v) ε hε
  have hh : ∀ᶠ x in 𝓝 v, ∀ t, |x.2.2 (q t) - v.2.2 (q t)| < ε :=
    eventually_all.mpr fun _ => k ((continuous_apply _).comp continuous_snd.snd)
  obtain ⟨_,ha,⟨p,rfl⟩⟩ := (mem_closure_iff_nhds.mp h) _
    ((k continuous_fst).and ((k continuous_snd.fst).and hh))
  exact ⟨p,ha⟩

theorem feasible_real [Fintype κ] (q : κ → Probe i l ι)
    (S : ActionA H K) (h : S.IsRealizable) (p : Fmt H ι) :
    k.Feasible q (k.response q S.toBiAF p) := by
  intro ε hε
  let e := Fintype.equivFin ι
  have hp := Realizable.port_over h (p.reindex e.symm) (AF.id K)
  rw [S.law_mass,S.law_mass] at hp
  obtain ⟨p',a,b,c⟩ := near hp (fun t => ((q t).fmt k).reindex e.symm) hε
  refine ⟨p'.reindex e,a,b,fun t => ?_⟩
  have he : (p'.reindex e).reindex e.symm = p' :=
    congrArg (Fmt.mk _ _) (funext fun u => congrArg p'.arr (e.apply_symm_apply u))
  change |(len K).rk (Fmt.pair _ _ _) - (len _).rk (Fmt.pair _ _ _)| < ε
  rw [← Fmt.pair_reindex S.toBiAF _ _ e.symm, ← Fmt.pair_reindex (tensorBi K) _ _ e.symm]
  rw [← he] at c
  exact c t

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Arena
