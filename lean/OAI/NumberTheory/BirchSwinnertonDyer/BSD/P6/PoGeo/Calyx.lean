module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Program
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.PlumeOps

/-!
# Exact line flag program

To realize the line through a nonzero de Rham vector, extend it to a basis
and choose moving hyperplanes whose intersection is the prescribed line.
For a ripe realization, `Ripe.calyx` gives a program on a twist whose near
filtration eventually has this line at step one and the full space at step zero.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo
open Plate Module Filter
open scoped TensorProduct Topology

open Ad.Door Common.TruncPath

variable {V : Type} [AddCommGroup V] [Module ℚ V]
variable {X : Rzn V} {n : ℕ} {L : Latch} {t : Tip L.U} {a : Arc t.base L.one}

namespace Calyx

variable {ι : Type} [Fintype ι]

lemma extend {z} (hz : z ∈ X.D) (h0 : z ≠ 0) :
    ∃ (ι : Type) (_ : Fintype ι) (e : Basis ι ℂ (ℂ ⊗[ℚ] V)) (o : ι),
      e o = z ∧ ∀ i, e i ∈ X.D := by
  have := X.finite
  have h : LinearIndepOn ℂ id {z} := (linearIndepOn_singleton_iff _).mpr h0
  have k : {z} ⊆ (X.D : Set _) := Set.singleton_subset_iff.mpr hz
  have := X.form.span.ge
  let e := Basis.extendLe h k this
  have hf := Module.Finite.finite_basis e
  obtain ⟨o,ho⟩ := Basis.subset_extendLe h k this (Set.mem_singleton z)
  exact ⟨_, Fintype.ofFinite _, e, o, ho, fun i ↦ Basis.extendLe_subset h k this ⟨i,rfl⟩⟩

lemma coord {e : Basis ι ℂ (ℂ ⊗[ℚ] V)} (he : ∀ i, e i ∈ X.D)
    (i : ι) (x) (hx : x ∈ X.D) : e.coord i x ∈ alg := by
  classical
  apply alg_fixed.mpr
  intro σ
  obtain ⟨f,h⟩ := X.form.descends σ
  have hb (j) : f (e j) = e j := h _ (he j)
  have h1 := congrArg (e.coord i) (congrArg f (e.sum_repr x))
  simp only [map_sum, f.map_smulₛₗ, hb, map_smul, Basis.coord_apply,
    Basis.repr_self_apply, h _ hx] at h1
  simpa using h1

section
variable {M : Type} [AddCommGroup M] [Module ℂ M]

/-- Subspace of limits of sections (weak definition). -/
def tip (P : ℂ → Submodule ℂ M) : Submodule ℂ M where
  carrier := {x | ∃ u : ℂ → M, (∀ᶠ τ in high, u τ ∈ P τ) ∧
    ∀ e : M →ₗ[ℂ] ℂ, Tendsto (e ∘ u) high (𝓝 (e x))}
  zero_mem' := ⟨fun _ ↦ 0, .of_forall (fun _ ↦ Submodule.zero_mem _), fun _ ↦ tendsto_const_nhds⟩
  add_mem' := by
    rintro x y ⟨u,h,h'⟩ ⟨v,k,k'⟩
    refine ⟨fun τ ↦ u τ + v τ, (h.and k).mono fun _ a ↦ Submodule.add_mem _ a.1 a.2, ?_⟩
    intro e
    simp only [Function.comp_def, map_add]
    exact (h' e).add (k' e)
  smul_mem' := by
    rintro c x ⟨u,h,h'⟩
    refine ⟨fun τ ↦ c • u τ, h.mono fun _ a ↦ Submodule.smul_mem _ _ a, ?_⟩
    intro e
    simp only [Function.comp_def, map_smul]
    exact (h' e).const_smul c

lemma top_of_tip (e : Basis ι ℂ M) (P : ℂ → Submodule ℂ M) (h : ∀ i, e i ∈ tip P) :
    ∀ᶠ τ in high, P τ = ⊤ := by
  classical
  change ∀ i, ∃ _, _ at h
  choose x hx ht using h
  have hm : Tendsto (fun τ ↦ e.toMatrix (x · τ)) high (𝓝 (e.toMatrix e)) := by
    apply tendsto_pi_nhds.mpr
    exact fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ht j (e.coord i)
  have hd : Tendsto (fun τ ↦ e.det (x · τ)) high (𝓝 (e.det e)) := by
    simp only [Basis.det_apply]
    exact (continuous_id.matrix_det.tendsto _).comp hm
  filter_upwards [eventually_all.mpr hx, hd.eventually_ne (e.isUnit_det e).ne_zero] with τ hu hd
  have := (e.is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr hd)).2
  apply top_unique
  rw [← this, Submodule.span_le]
  rintro _ ⟨j,rfl⟩
  exact hu j

lemma supplement {H : Submodule ℂ M} {u : M} {f : M →ₗ[ℂ] ℂ}
    (h : H ≤ f.ker) (k : H ⊔ ℂ ∙ u = ⊤) {z} (hz : f z ≠ 0) :
    H = f.ker := by
  have hu : f u ≠ 0 := by
    intro he
    have : ⊤ ≤ f.ker := k ▸ sup_le h ((Submodule.span_singleton_le_iff_mem _ _).mpr he)
    exact hz (this (show z ∈ (⊤ : Submodule ℂ M) from trivial))
  apply h.antisymm
  intro x hx
  have : x ∈ H ⊔ ℂ ∙ u := by rw [k]; trivial
  obtain ⟨y,hy,w,hw,rfl⟩ := Submodule.mem_sup.mp this
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
  rw [LinearMap.mem_ker, map_add, LinearMap.mem_ker.mp (h hy), zero_add, map_smul,
    smul_eq_mul, mul_eq_zero] at hx
  simpa [hx.resolve_right hu]

variable [DecidableEq ι] (e : Basis ι ℂ M) (o : ι)

/-- Common slope row. -/
def slopeRow : M →ₗ[ℂ] ℂ := ∑ k ∈ Finset.univ.erase o, e.coord k

lemma slope_basis (k : ι) : slopeRow e o (e k) = if k = o then 0 else 1 := by
  simp only [slopeRow, LinearMap.sum_apply, Basis.coord_apply, Basis.repr_self_apply]
  simp

/-- Moving hyperplane row. -/
def row (i : ι) (z : ℂ) : M →ₗ[ℂ] ℂ :=
  e.coord i - z • slopeRow e o

lemma row_ne (i : ι) :
    ∀ᶠ τ in high, row e o i (qexp τ) (e i) ≠ 0 := by
  have : Tendsto (fun τ ↦ row e o i (qexp τ) (e i)) high (𝓝 (row e o i 0 (e i))) :=
    tendsto_const_nhds.sub (qexp_tendsto_zero.smul tendsto_const_nhds)
  exact this.eventually_ne (by simp [row])

/-- The moving hyperplanes cut out our constant line. -/
lemma row_inter :
    ∀ᶠ τ in high, (⨅ i : {i // i ≠ o}, (row e o i (qexp τ)).ker) = ℂ ∙ e o := by
  let s := Finset.univ.erase o
  have : Tendsto (fun τ ↦ (s.card:ℂ) * qexp τ) high (𝓝 0) := by
    simpa using qexp_tendsto_zero.const_mul (s.card:ℂ)
  filter_upwards [this.eventually_ne zero_ne_one] with τ h
  apply le_antisymm
  · intro x hx
    have eq (i : ι) (hi : i ≠ o) : e.coord i x = qexp τ * slopeRow e o x :=
      sub_eq_zero.mp ((Submodule.mem_iInf _).mp hx ⟨i,hi⟩)
    have hx0 : slopeRow e o x = 0 := by
      have calc1 : slopeRow e o x = (s.card:ℂ) * qexp τ * slopeRow e o x := calc
        _ = ∑ i ∈ s, e.coord i x := LinearMap.sum_apply ..
        _ = ∑ _i ∈ s, qexp τ * slopeRow e o x :=
          Finset.sum_congr rfl fun i hi ↦ eq i (Finset.mem_erase.mp hi).1
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      by_contra hh
      exact h (mul_right_cancel₀ hh (by rwa [one_mul, eq_comm]))
    rw [← e.sum_repr x, Finset.sum_eq_single_of_mem o (Finset.mem_univ _)]
    · exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · intro i _ hi
      rw [← Basis.coord_apply, eq i hi, hx0, mul_zero, zero_smul]
  · refine le_iInf fun i ↦ (Submodule.span_singleton_le_iff_mem ..).mpr ?_
    simp [row, slope_basis, Ne.symm i.property]

end

lemma bend {f g : ℂ → ℂ} (hf : Plume f) (hg : Plume g)
    (hf0 : f 0 = 0) (hg0 : g 0 = 1) (hd : deriv f 0 = 1) :
    ∃ q : Quill, ∀ᶠ z in 𝓝 0, f (q.f z) - z * g (q.f z) = 0 := by
  let u (b : Bool) := if b then f else g
  let v (b : Bool) : ℂ → ℂ := if b then (fun _ ↦ 1) else Neg.neg
  have hu : ∀ b, Plume (u b) := by rintro (_|_); exact hg; exact hf
  have hv : ∀ b, Plume (v b) := by rintro (_|_); exact Plume.id.neg; exact Plume.one
  obtain ⟨q,hq⟩ := Quill.implicit hu hv (by simp [u,v,hf0]) (by simp [u,v,hd])
    (by simp [u,v,hf0,hg0,hd])
  exact ⟨q, by simpa [u,v,mul_comm,sub_eq_add_neg] using hq⟩

end Calyx
open Calyx

namespace Column

variable {x y} (C : Column X n L t a x y)

/-- Weak limit for columns along arcs. -/
lemma tendsto (q : Quill) (e : ℂ ⊗[ℚ] V →ₗ[ℂ] ℂ) :
    Tendsto (fun τ ↦ e (C.c (qexp (q.loc τ)))) high (𝓝 (e x)) := by
  conv_rhs => rw [← C.zero]
  exact (C.deriv e).self_of_nhds.continuousAt.tendsto.comp
    (qexp_tendsto_zero.comp q.loc_high)

lemma tendsto_dc (q : Quill) (e : ℂ ⊗[ℚ] V →ₗ[ℂ] ℂ) :
    Tendsto (fun τ ↦ e (C.dc (qexp (q.loc τ)))) high (𝓝 (e y)) := by
  have h1 : AnalyticAt ℂ (fun z ↦ e (C.c z)) 0 :=
    DifferentiableOn.analyticAt (fun _ h ↦ h.differentiableAt.differentiableWithinAt) (C.deriv e)
  have h2 : ContinuousAt (fun z ↦ e (C.dc z)) 0 :=
    h1.deriv.continuousAt.congr ((C.deriv e).mono fun _ h ↦ h.deriv)
  conv_rhs => rw [← C.dzero]
  exact h2.tendsto.comp (qexp_tendsto_zero.comp q.loc_high)

/-- Bend the column so as to stay in a prescribed moving hyperplane. -/
lemma bend {f g : ℂ ⊗[ℚ] V →ₗ[ℂ] ℂ}
    (hf : ∀ x ∈ X.D, f x ∈ alg) (hg : ∀ x ∈ X.D, g x ∈ alg)
    (hx : f x = 0) (hx' : g x = 1) (hy : f y = 1) :
    ∃ q : Quill, ∀ᶠ τ in high, C.c (qexp (q.loc τ)) ∈ (f - qexp τ • g).ker := by
  obtain ⟨q,hq⟩ := Calyx.bend (C.plume f hf) (C.plume g hg)
    (by rw [C.zero,hx]) (by rw [C.zero,hx'])
    (by rw [(C.deriv f).self_of_nhds.deriv, C.dzero, hy])
  refine ⟨q, ?_⟩
  filter_upwards [q.qexp_loc, qexp_tendsto_zero.eventually hq] with τ h1 h2
  rw [h1]
  exact h2

end Column

lemma Program.near_antitone {Y : Leaf V} (r : Program L t a Y) (τ : ℂ) :
    Antitone (r.near τ) := by
  intro _ _ h
  apply r.p.hits_mono
  simp only [Batch.near]
  intro x hx
  rw [Leaf.mem_pack] at hx ⊢
  exact fun j ↦ (r.d.seed j).near_antitone _ h (hx j)

/-- Request a program twisted and along a chosen arc. -/
lemma Prompt.shifted {ι : Type} [Fintype ι] [DecidableEq ι]
    {S : Seed L t a ι} (P : Prompt S n) {Y : Leaf V}
    (u : Pipe S.leaf Y) (q : Quill) {b : ℤ} (hb : |b| ≤ n) :
    ∃ r : Program L t a (Y.twist b),
      (∀ i, r.far i = u.hits (S.far (i+b))) ∧
      (∀ᶠ τ in high, ∀ i, r.near τ i = u.hits (S.near (q.loc τ) (i+b))) := by
  by_cases hz : b = 0
  · subst b
    rw [Leaf.twist_zero]
    refine ⟨(Program.single S P.gen q).thenPipe u, fun i ↦ ?_, ?_⟩
    · rw [Program.far_thenPipe, Program.far_single, add_zero]
    · filter_upwards with τ i
      rw [Program.near_thenPipe, Program.near_single, add_zero]
  obtain ⟨κ,_,_,T,p,h,k,g⟩ := P.badges b hz hb
  refine ⟨(((Program.single (S.tensor T) g q).thenPipe
    (p.tag S)).thenPipe (u.twist b)), fun i ↦ ?_, ?_⟩
  · rw [Program.far_thenPipe, Program.far_thenPipe, Program.far_single,
      Pipe.hits_tag_far _ p h, sub_neg_eq_add, Pipe.hits_twist]
  · filter_upwards [q.loc_high.eventually k] with τ hk i
    rw [Program.near_thenPipe, Program.near_thenPipe, Program.near_single,
      Pipe.hits_tag_near _ p hk, sub_neg_eq_add, Pipe.hits_twist]

namespace Packet

variable {J : Type} {v w : J → ℂ ⊗[ℚ] V} (P : Packet X n v w)

lemma head (j : J) (hn : 1 ≤ n) (q : Quill) :
    ∃ r : Program P.L P.t P.a (X.leaf.twist ((n:ℤ)-1)), ∀ᶠ τ in high,
      r.near τ 1 = ℂ ∙ (P.cols j).c (qexp (q.loc τ)) ∧
      (P.cols j).dc (qexp (q.loc τ)) ∈ r.near τ 0 := by
  obtain ⟨r,_,h⟩ := (P.one j).shifted (P.cols j).sp q (b := (n:ℤ)-1) (by rw [abs_le]; omega)
  refine ⟨r, ?_⟩
  filter_upwards [h, q.loc_high.eventually (P.cols j).reads] with τ h1 h2
  rw [h1, h1, zero_add, show 1+((n:ℤ)-1)=n by omega]
  exact h2

/-- One moving hyperplane from a suitably arranged packet. -/
lemma plane {ι : Type} [Fintype ι] [DecidableEq ι]
    (hn : 1 ≤ n)
    (e : Basis ι ℂ (ℂ ⊗[ℚ] V)) (he : ∀ i, e i ∈ X.D)
    (o i : ι)
    {K : Type} [Fintype K] (j : K → J) (k : K)
    (hf : ∀ t, e.coord i (v (j t)) = 0) (hg : ∀ t, slopeRow e o (v (j t)) = 1)
    (hd : ∀ t, e.coord i (w (j t)) = 1)
    (hspan : ∀ D : Submodule ℂ (ℂ ⊗[ℚ] V),
      (∀ t, v (j t) ∈ D) → w (j k) ∈ D → ∀ u, e u ∈ D) :
    ∃ r : Program P.L P.t P.a (X.leaf.twist ((n:ℤ)-1)), ∀ᶠ τ in high,
      r.near τ 0 = ⊤ ∧ r.near τ 1 = (row e o i (qexp τ)).ker := by
  classical
  have hg' (x) (hx : x ∈ X.D) : slopeRow e o x ∈ alg := by
    rw [slopeRow, LinearMap.sum_apply]
    exact sum_mem (fun t _ ↦ coord he t x hx)
  let C := fun t ↦ P.cols (j t)
  choose q hq using fun t ↦ (C t).bend (coord he i) hg' (hf t) (hg t) (hd t)
  choose r hr using fun t ↦ P.head (j t) hn (q t)
  let s := Program.join r
  have le (τ : ℂ) (t : K) (m : ℤ) : (r t).near τ m ≤ s.near τ m := by
    unfold s; rw [Program.near_join]
    exact le_iSup (fun j ↦ (r j).near τ m) t
  let d τ := (C k).dc (qexp ((q k).loc τ))
  have htop : ∀ᶠ τ in high, s.near τ 1 ⊔ ℂ ∙ d τ = ⊤ := by
    apply top_of_tip e
    apply hspan
    · intro t
      refine ⟨_, ?_, (C t).tendsto (q t)⟩
      filter_upwards [hr t] with τ h
      apply Submodule.mem_sup_left
      apply le τ t
      rw [h.1]
      exact Submodule.mem_span_singleton_self _
    · exact ⟨d, .of_forall (fun _ ↦ Submodule.mem_sup_right
        (Submodule.mem_span_singleton_self _)), (C k).tendsto_dc (q k)⟩
  refine ⟨s, ?_⟩
  filter_upwards [eventually_all.mpr hq, eventually_all.mpr hr, htop, row_ne e o i]
    with τ hq hr htop hnz
  constructor
  · apply top_unique
    rw [← htop]
    apply sup_le (s.near_antitone τ (by decide))
    exact (Submodule.span_singleton_le_iff_mem ..).mpr (le τ k _ (hr k).2)
  · refine supplement ?_ htop hnz
    unfold s; rw [Program.near_join]
    apply iSup_le
    intro t
    rw [(hr t).1]
    exact (Submodule.span_singleton_le_iff_mem ..).mpr (hq t)

end Packet

/-- Calyx theorem. Any nonzero de Rham vector can be hit exactly
as the line of step one, with step zero full. -/
theorem Ripe.calyx (h : Ripe X) {z} (hz : z ∈ X.D) (h0 : z ≠ 0) :
    ∃ b L t a, ∃ r : Program L t a (X.leaf.twist b),
      ∀ᶠ τ in high, r.near τ 0 = ⊤ ∧ r.near τ 1 = ℂ ∙ z := by
  classical
  obtain ⟨h3,n,hn,h⟩ := h
  obtain ⟨ι,_,e,o,rfl,he⟩ := extend hz h0
  have hcard : 3 ≤ Fintype.card ι := by
    rw [← finrank_eq_card_basis e, finrank_baseChange]
    exact h3
  -- Plan all columns together. Hyperplane index i ≠ o;
  -- columns indexed by k ≠ i. Fix j ≠ i,o to offset column o.
  let I := {i // i ≠ o}
  have : Nonempty I := by
    obtain ⟨i,hi⟩ := Fintype.exists_ne_of_one_lt_card (by omega) o
    exact ⟨i,hi⟩
  have (i : I) : ∃ j, j ≠ i.val ∧ j ≠ o := by
    have : ({i.val,o} : Finset ι).card < (Finset.univ (α := ι)).card := by
      rw [Finset.card_pair i.property, Finset.card_univ]
      exact hcard
    simpa using Finset.exists_mem_notMem_of_card_lt_card this
  choose j ji jo using this
  let K (i : I) := {k // k ≠ i.val}
  let v : (Σ i, K i) → ℂ ⊗[ℚ] V :=
    fun ⟨i,k⟩ ↦ e k.val + if k.val = o then e (j i) else 0
  have hslope (p) : slopeRow e o (v p) = 1 := by
    rcases p with ⟨i,k⟩
    by_cases hk : k.val = o <;> simp [v,hk,slope_basis,jo]
  have hv (p) : v p ∈ X.D := by
    rcases p with ⟨i,k⟩
    apply X.D.add_mem (he _)
    split
    · exact he _
    · exact X.D.zero_mem
  obtain ⟨P⟩ := h _ v (fun p ↦ e p.1.val) hv (fun _ ↦ he _)
    (fun p heq ↦ one_ne_zero (by rw [← hslope p, heq, map_zero]))
  let b := (n:ℤ)-1
  have (i : I) : ∃ r : Program P.L P.t P.a (X.leaf.twist b), ∀ᶠ τ in high,
      r.near τ 0 = ⊤ ∧ r.near τ 1 = (row e o i.val (qexp τ)).ker := by
    refine P.plane hn e he o i.val (Sigma.mk i) ⟨j i, ji i⟩ ?_
      (fun k ↦ hslope ⟨i,k⟩) (by simp) ?_
    · intro k
      simp only [v, map_add, Basis.coord_apply, Basis.repr_self_apply, _root_.ite_eq_right k.property,
        zero_add]
      split <;> simp [ji]
    intro D hv' hi u
    have aux (k) (h1 : k ≠ i.val) (h2 : k ≠ o) : e k ∈ D := by
      simpa [v,h2] using hv' ⟨k,h1⟩
    by_cases hi' : u = i.val
    · exact hi'.symm ▸ hi
    by_cases ho : u = o
    · simpa [v,ho] using D.sub_mem (hv' ⟨u,hi'⟩) (aux _ (ji i) (jo i))
    exact aux _ hi' ho
  choose r hr using this
  -- Intersect the programs.
  refine ⟨b,P.L,P.t,P.a,Program.meet r, ?_⟩
  filter_upwards [eventually_all.mpr hr, row_inter e o] with τ hr hi
  simpa [Program.near_meet, fun i ↦ (hr i).1, fun i ↦ (hr i).2] using hi

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo
