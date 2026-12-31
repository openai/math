module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Split
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Chord
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Product

/-!
# Sharp bounds for K files

Induction assembles one negative-control stack. Selective readiness:
the sensor lid supplies all the control, independent of all movable
records. Thus the same badge will work for any choice of ports.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

namespace Literal

variable {lens : Unit} [Observer lens]

open Thin Desk Filter NumberField
open scoped Topology
open Real (log exp)

set_option autoImplicit false

variable [VerticalSystem] {V : Venue} {L C : Type} [Finite L]

def shell (q : Quiver V C L) (ρ : C → ℕ) (U : Stack V L) : Stack V L :=
  fun σ d => q.half .sled (σ ∘ ρ) ⊔ U σ d

structure Cover (q : Quiver V C L) (ρ : C → ℕ) (U : Stack V L) : Prop where
  stable : Stable U
  slots {σ τ} : σ ∘ ρ = τ ∘ ρ → U σ = U τ
  zero (σ) : U σ 0 = q.half .lid (σ ∘ ρ)

variable {q : Quiver V C L} {ρ : C → ℕ} {U : Stack V L}

lemma Cover.shell_slots (h : Cover q ρ U) {σ τ} (e : σ ∘ ρ = τ ∘ ρ) :
    shell q ρ U σ = shell q ρ U τ := by
  funext
  simp only [shell,e,h.slots e]

lemma Cover.home (h : Cover q ρ U) (σ) :
    shell q ρ U σ 0 = q.board (σ ∘ ρ) := by
  rw [shell,h.zero,q.split]

variable [Finite C]

lemma Fair.stable {a : (C → ℝ) → Pad V L} {c} (h : Fair a c) (ρ : C → ℕ) :
    Stable (fun σ _ => a (σ ∘ ρ)) := by
  refine (h.shape.pre _ (fun _ _ => rfl) (fun _ _ => rfl)).stable ?_
  obtain ⟨n,hn⟩ := Finite.exists_le ρ
  filter_upwards [eventually_gt_atTop n] with _ hm σ τ e

  exact congrArg a (funext fun i => e _ ((hn i).trans_lt hm))

variable [SaveAPI]

lemma Cover.sound [Nonempty L] (h : Cover q ρ U) (sep : q.Separates) :
    Sound (shell q ρ U) :=
  ⟨(q.fair_sled.stable ρ).sup h.stable, fun _ _ hd =>
    (sep.nice_sled _).sup (h.stable.ok _ _ hd)⟩

/-- A warrant includes a lid and a badge for the sharp cap. -/
structure Warrant (F : File V) (ρ : F.A.C → ℕ) where
  U : Stack V F.L
  r : ℝ
  sep : F.q.Separates
  cover : Cover F.q ρ U
  badge : Badge (shell F.q ρ U) r F.cap F.cap

abbrev Warrant.stack {F : File V} {ρ} (w : Warrant F ρ) := shell F.q ρ w.U

def Funded (F : File V) : Prop :=
  ∀ ρ, F.A.Realizes ρ → Nonempty (Warrant F ρ)

lemma funded_ordinary (F : File V) (sep : F.q.Separates) (cost : F.cap = F.q.cost) :
    Funded F := by
  intro ρ _
  have c : Cover F.q ρ (fun σ _ => F.q.half .lid (σ ∘ ρ)) :=
    ⟨F.q.fair_lid.stable ρ, fun e => by simp only [e], fun _ => rfl⟩
  refine ⟨_,0,sep,c,Compared.badge (Compared.plain fun E σ => ?_) (c.sound sep) ?_⟩
  · simpa [F.q.split,cost,shell] using F.q.fair.compare (σ ∘ ρ) E
  · intro D _
    simp only [shell,sub_self,mul_zero]
    exact Reaches.const


namespace Step

variable {I : Type} [Fintype I] {u : I → Bundle V} (s : Step u)
variable (ρ : s.frame.C → ℕ) (w : ∀ i, Warrant (u i).file (ρ ∘ s.slot i))

section
omit [SaveAPI]

private def product (X : ∀ i, Stack V (u i).file.L) : Stack V s.L :=
  ⨆ i, fun σ d => (liftBy (Dial.clock ρ (s.offset i)) (X i) σ d).pull (s.pr i)

private def line := s.product ρ (fun i => (w i).stack)

private def bins := s.product ρ (fun i => (w i).U)

private def field : Stack V s.L :=
  fun σ _ => s.outputs.board (σ ∘ ρ)

private def tent : Stack V s.L :=
  s.bins ρ w ⊔ fun σ _ => s.outputs.half .lid (σ ∘ ρ)

private lemma half_in (k) (τ) :
    s.incoming.half k τ = ⨆ i,
      (((u i).file.q.half k (τ ∘ s.slot i)).vert (s.offset i τ)).pull (s.pr i) := by
  simp [incoming,Quiver.half_finsum,Quiver.half_send,Pad.vert_pull]

private lemma line_eq (σ d) :
    s.line ρ w σ d = s.incoming.half .sled (σ ∘ ρ) ⊔ s.bins ρ w σ d := by
  simp [line,bins,product,Warrant.stack,liftBy,shell,s.half_in,iSup_sup_eq]

  rfl

private lemma shell_eq :
    shell s.file.q ρ (s.tent ρ w) = s.line ρ w ⊔ s.field ρ := by
  funext σ d
  simp only [Pi.sup_apply,shell,Quiver.half_add,tent,s.line_eq,field,s.outputs.split]
  ac_rfl

private lemma idle [Kit V] {σ} (e : (σ ∘ ρ) ∘ s.extra = 0) (d) :
    (s.line ρ w ⊔ s.field ρ) σ d = s.line ρ w σ d := by
  refine sup_eq_left.mpr ?_
  rw [field,s.board_outputs,e,s.line_eq]
  refine (Kit.idle s.reads).trans ?_
  rw [axis_iSup]
  refine le_sup_of_le_left (iSup_le fun i => ?_)
  have k := (Quiver.half_le (σ := σ ∘ ρ) .sled _).mp le_rfl _
    (s.pass_incoming i (u i).mem)
  refine le_trans ?_ k
  rw [Rod.half,Rod.axial _ (s.x_port i),s.y_port,Dial.wire_apply,e,map_zero]
  exact le_rfl

end

private lemma cover : Cover s.file.q ρ (s.tent ρ w) where
  stable := by
    refine Stable.sup ?_ (s.outputs.fair_lid.stable ρ)
    unfold bins product
    apply combine (X := Stack V s.L) Desk.Stable stable_bot Desk.Stable.sup
    exact fun i => ((w i).cover.stable.lift _).pull _
  zero σ := by
    rw [s.file_q]
    simp [tent,bins,product,liftBy,fun i => (w i).cover.zero,s.half_in,Function.comp_assoc]
  slots := by
    intro σ τ e
    have k (i) := (w i).cover.slots (show σ ∘ ρ ∘ _ = τ ∘ ρ ∘ _ from
      congrArg (· ∘ s.slot i) e)
    funext
    simp [tent,bins,product,liftBy,k,e]


private lemma compared :
    Compared (s.line ρ w ⊔ s.field ρ) (s.file.cap + ∑ i, (w i).r) := by
  rw [show s.file.cap = ∑ i, (u i).file.cap + s.outputs.cost by
    rw [s.outputs_eq,Quiver.cost_send,← finsum_eq_sum_of_fintype], add_right_comm, ← Finset.sum_add_distrib]
  refine Compared.sup ?_ (Compared.plain fun E σ => s.outputs.fair.compare _ _)
  apply Compared.many
  intro i
  exact (Compared.lift (w i).badge.comparison _).pull _

omit [SaveAPI] in
private lemma rate_line (σ d) (hd : d ≤ 0) :
    (s.line ρ w σ d).rate = ∑ i, ((w i).stack σ d).rate := by
  let g i := liftBy (Dial.clock ρ (s.offset i)) (w i).stack σ d
  have hn i : (g i).Nice := ((w i).badge.nice σ d hd).vert _
  rw [show s.line ρ w σ d = stacked s.proj g by simp only [line,product,iSup_apply]; rfl,
    stacked_rate _ _ hn]
  simp [g,liftBy,finsum_eq_sum_of_fintype]


omit [SaveAPI] in
lemma seam (hr : s.frame.Realizes ρ) :
    ∃ n, (∀ i c, ρ (s.slot i c) < n) ∧ ∀ c, n ≤ ρ (s.extra c) := by
  let f (x : (base u).C) := ρ (s.slot x.1 x.2) + 1
  cases nonempty_fintype (base u).C
  exact ⟨Finset.univ.sup f,
    fun i c => Finset.le_sup (f := f) (Finset.mem_univ (⟨i,c⟩ : (base u).C)),
    fun c => Finset.sup_le fun _ _ => s.slot_lt_extra hr _ _ c⟩

private lemma warranted (hr : s.frame.Realizes ρ) :
    (∀ i, Warrant (u i).file (ρ ∘ s.slot i)) → Nonempty (Warrant s.file ρ) := by
  intro w
  let : Kit V := kit
  have sep := s.separates (fun i => (w i).sep)
  have cover := s.cover ρ w
  refine ⟨_,∑ i, (w i).r,sep,cover,?_⟩
  have a := cover.sound sep
  rw [s.shell_eq] at a ⊢
  refine (s.compared ρ w).badge a ?_
  obtain ⟨n,p,l⟩ := s.seam ρ hr
  have u0 i : Scale.Uses n (w i).stack :=
    fun _ _ e => (w i).cover.shell_slots (funext fun _ => e _ (p i _))
  have τ : Taut n (s.line ρ w ⊔ s.field ρ) := by
    apply Taut.sup
    · apply combine (Taut n) Taut.bot Taut.sup
      exact fun i => ((Taut.fixed (w i).badge.toStable (u0 i)).lift _).pull _
    · exact Taut.of_shape (s.outputs.fair.stable ρ).shape

  apply Drops.release _ a τ
  have tail : ∀ᶠ σ in (Scale.level n : Filter Scale), ∀ c, σ (ρ (s.extra c)) = 0 :=
    eventually_all.mpr fun c => Scale.level_zero_after (l c)
  intro D hD
  rw [Finset.mul_sum]
  refine (Reaches.sum _ (fun i _ => Drops.to_level (w i).badge.drop (u0 i) D hD)).mono ?_
  filter_upwards [tail] with σ hs
  rw [s.idle ρ w (funext hs),s.idle ρ w (funext hs),Finset.sum_sub_distrib,
    s.rate_line _ _ _ _ le_rfl, s.rate_line _ _ _ _ (neg_nonpos.mpr hD.le)]


lemma funded (h : ∀ i, Funded (u i).file) : Funded s.file :=
  fun _ hr => s.warranted _ hr (fun i => Classical.choice (h i _ (s.realizes_slot hr i)))

end Step

/-- Generated files have warrants at every realization. -/
theorem Generated.funded {spec : File V → Prop}
    (start : ∀ F, spec F → Funded F)
    {F} (h : Generated spec F) : Funded F := by
  induction h with
  | ordinary F _ s c => exact funded_ordinary F s c
  | special F h => exact start F h
  | @step I _ _ s _ ih =>
    cases nonempty_fintype I
    exact s.funded ih

end Literal

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
