module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Mask.Pricing

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Mask

open Flat MeasureTheory Filter
open scoped RealInnerProductSpace Topology Classical

variable {P Q K R S Λ Γ I J E : Type} [Field K]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-!
Recover a read from several earlier masks, each a separate divisor of
the symbol background. Repetitions are free because the mask itself
is a read.
-/

open Bose

variable {f : E → P} {s : Bose P R K Λ} {z : Λ → K}

/-- The constant signal is readable at the given profile -/
def Readable (s : Bose P R K Λ) (f : E → P) (z : Λ → K) (v : E → ℝ) :=
  ∀ q, Signal.C z ∈ span s f q (v q)

lemma rename_read {q h} (hr : Signal.C z ∈ span s f q h) (i : R → S)
    {u} (hu : rename i s ⊆ u) : Signal.C z ∈ span u f q h := by
  rw [← Signal.rename_C i]
  change Signal.C z ∈ (span u f q h).comap (Signal.rename i).toAddMonoidHom
  refine ((AddSubgroup.closure_le _).mpr ?_) hr
  rintro x ⟨a,ha,hq⟩
  exact show Signal.rename i x ∈ span u f q h from AddSubgroup.subset_closure
    ⟨a,hu (List.mem_map.mpr ⟨_,ha,rfl⟩),hq⟩

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
lemma var_leg (i : R → S) : vars (rename i s) ⊆ Set.range i :=
  (vars_rename s _).trans (Set.image_subset_range ..)

lemma join_fac (t : ℝ) (ρ : R → Pair P) (σ : S → Pair P) (s : Bose P R K Λ) (u) :
    Bose.fac t (Sum.elim ρ σ) (rename Sum.inl s ++ rename Sum.inr u) =
      Bose.fac t ρ s * Bose.fac t σ u := by
  rw [fac_append_impl]
  · rw [fac_rename_impl t ρ Sum.inl_injective.injOn (fun _ _ => rfl),
      fac_rename_impl t σ Sum.inr_injective.injOn (fun _ _ => rfl)]
  · refine Set.disjoint_left.mpr (fun x hx hx' => ?_)
    obtain ⟨_,rfl⟩ := var_leg _ hx
    obtain ⟨_,h⟩ := var_leg _ hx'
    cases h

variable [Finite Λ] {p : TF P K} {t : ℝ} {A : Factor P K Λ}

/-- Free access to the listed reads. Room can be taken at all backgrounds
divisible by A, for fixed cost. -/
def Access (p : TF P K) (t : ℝ) (f : E → P) (A : Factor P K Λ) (z : Λ → K)
    (V : List (E → ℝ)) : Prop :=
  ∃ (R : Type) (ρ : R → Pair P) (s : Bose P R K Λ) (c : ℝ),
    (∀ v ∈ V, Readable s f z v) ∧
    ∀ B, A ∣ B → val p t ρ B s = B.price p + ↑c

lemma Access.nil : Access p t f A z [] :=
  ⟨Empty,Empty.elim, [],0, by simp,by simp [val,fac_nil_impl]⟩

lemma Access.append {V W} (hv : Access p t f A z V) (hw : Access p t f A z W) :
    Access p t f A z (V ++ W) := by
  obtain ⟨R,ρ,s,c,hv,hs⟩ := hv
  obtain ⟨S,σ,u,d,hw,hu⟩ := hw
  refine ⟨_, Sum.elim ρ σ, rename Sum.inl s ++ rename Sum.inr u, c+d, ?_, fun B h => ?_⟩
  · intro v h q
    rcases List.mem_append.mp h with h|h
    · exact rename_read (hv v h q) Sum.inl (fun _ hx => List.mem_append.mpr (.inl hx))
    · exact rename_read (hw v h q) Sum.inr (fun _ hx => List.mem_append.mpr (.inr hx))
  · unfold val at *
    rw [join_fac,←mul_assoc,hu _ (dvd_mul_of_dvd_left h _), hs _ h, EReal.coe_add, add_assoc]

variable [Fintype I] {M : Mask E I} [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

lemma norm_price (A : Factor P K Λ) :
    (A * M.raw t f z).price p = (A * M.fac t f z).price p + ↑(M.base t) := by
  rw [fac,←mul_assoc, Factor.price_mul_cash,add_assoc,← EReal.coe_add,neg_add_cancel,
    EReal.coe_zero,add_zero]

lemma room_pad (A : Factor P K Λ) :
    val p t (M.loc f) A (M.allTaps f id (Signal.C z)) =
      (A * M.fac t f z).price p + ↑(M.base t) := by
  rw [← norm_price]
  simpa only [raw,val,List.append_nil] using
    (val_all (r:=id) (p:=p) (t:=t) (s:=[]) A (M.loc f) (fun _ => rfl) (Signal.C z))

variable [MetricSpace P] [Nontrivial E] (hp : p.Realizes) (ht : 0 < t)
    (hf : Isometry f)

include hp ht hf

section
variable (hm : M.Proper)
include hm

lemma le_price_fac_impl (A : Factor P K Λ) (z : Λ → K) :
    A.price p ≤ (A * M.fac t f z).price p := by
  have h := lower (s:=[]) A (M.loc f) hp ht hf hm id Function.injective_id
    (fun _ => rfl) (by simp) (Signal.C z) (by simp)
  rw [List.append_nil] at h
  apply (EReal.addLECancellable_coe (M.base t)).add_le_add_iff_right.mp
  rw [← norm_price]
  simpa only [raw,val,fac_nil_impl,mul_one] using h

lemma room_add (A : Factor P K Λ) (ρ : R → Pair P)
    {g} (hg : Integrable g (nu t))
    (hr : ∀ᵐ q ∂nu t, 0 ≤ g q ∧ Signal.C z ∈ span s f q (M.profile q - g q)) :
    val p t ρ (A * M.fac t f z) s ≤
      val p t ρ A s + ↑(∫ q, g q ∂nu t) := by
  have hs (i : I) : Sum.inl i ∉ vars (rename Sum.inr s) := by
    intro h
    obtain ⟨_,e⟩ := var_leg _ h
    cases e
  have e := upper A (Sum.elim (M.loc f) ρ) hp ht hf hm Sum.inl_injective (fun _ => rfl)
    hs hg (hr.mono (fun _ h => ⟨h.1, rename_read h.2 Sum.inr (fun _ => id)⟩))
  have er : rename (Sum.inl (β:=R)) (M.taps f id (Signal.C z)) =
      M.taps f Sum.inl (Signal.C z) := by rw [rename_taps_impl,Signal.rename_C]; rfl
  rw [← er,val,join_fac,val,fac_rename_impl t ρ Sum.inr_injective.injOn (fun _ _ => rfl),
      mul_comm (Bose.fac t (M.loc f) _),← mul_assoc,← raw,norm_price, mul_right_comm A,
      add_right_comm _ (M.base t : EReal) (↑(∫ q, g q ∂nu t))] at e
  exact (EReal.addLECancellable_coe _).add_le_add_iff_right.mp e

lemma repeat_mask (hd : M.fac t f z ∣ A) : (A * M.fac t f z).price p = A.price p := by
  refine le_antisymm ?_ (le_price_fac_impl hp ht hf hm ..)
  obtain ⟨B,rfl⟩ := hd
  rw [mul_comm _ B]
  apply (EReal.addLECancellable_coe (M.base t)).add_le_add_iff_right.mp
  rw [← room_pad,← room_pad]
  have h := room_add hp ht hf hm B (M.loc f) (z:=z)
    (s:=M.allTaps f id (Signal.C z)) (integrable_zero _ _ _)
    (ae_of_all _ (fun q => ⟨le_rfl,all_read M f _ _ (fun _ => id) (by simp)⟩))
  simpa using h

end

lemma access_one {v} (hv : Avail p t f A z v) : Access p t f A z [v] := by
  cases hv with
  | held a h hz =>
    refine ⟨Empty,Empty.elim, [(Signal.C z, a.mapX f)], 0, ?_, fun B hd => ?_⟩
    · intro v hv q
      obtain rfl := List.mem_singleton.mp hv
      exact AddSubgroup.subset_closure ⟨a,List.mem_singleton.mpr rfl,le_rfl⟩
    · rw [Has.eq (Has.held (a:=a.mapX f) (h.dvd hd) hz)]
      simp [val,fac_nil_impl]
  | @mask J _ N h hd =>
    refine ⟨_,N.loc f,N.allTaps f id (Signal.C z),N.base t,?_,fun B he => ?_⟩
    · intro v hv q
      obtain rfl := List.mem_singleton.mp hv
      exact all_read N f _ _ (fun _ => id) le_rfl
    · rw [room_pad,repeat_mask hp ht hf h (hd.trans he)]

variable (hm : M.Proper)
include hm
lemma price_fac_le_impl
    {A : Factor P K Λ} {z : Λ → K} {g : E → ℝ} (hg : Integrable g (nu t))
    (V : List (E → ℝ)) (hv : ∀ v ∈ V, Avail p t f A z v)
    (hr : ∀ᵐ q ∂nu t, 0 ≤ g q ∧ ∃ v ∈ V, M.profile q - g q ≤ v q) :
    (A * M.fac t f z).price p ≤ A.price p + ↑(∫ q, g q ∂nu t) := by
  have ac : Access p t f A z V := by
    clear hr
    induction V with
    | nil => exact .nil
    | cons v V ih =>
      obtain ⟨h,hv⟩ := List.forall_mem_cons.mp hv
      exact Access.append (access_one hp ht hf h) (ih hv)
  obtain ⟨R,ρ,s,c,hv,he⟩ := ac
  apply (EReal.addLECancellable_coe c).add_le_add_iff_right.mp
  rw [← he _ (dvd_mul_right ..),add_right_comm,← he A dvd_rfl]
  refine room_add hp ht hf hm A ρ hg ?_
  filter_upwards [hr] with q h
  obtain ⟨h,v,hv',w⟩ := h
  exact ⟨h,span_incr w (fun _ => id) (hv v hv' q)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Mask
