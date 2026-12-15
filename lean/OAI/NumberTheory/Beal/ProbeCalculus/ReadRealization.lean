module
public import OAI.NumberTheory.Beal.ProbeCalculus.ReadComap

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)} {C : ∀ i, Env (Z i)}
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {D : ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
variable {H : ι → Type} [∀ i, Finite (H i)] [∀ i, Nonempty (H i)]
variable {Γ : Ctx L D} {Δ : Ctx L H}

namespace Ctx

theorem request_more (Γ : Ctx L D) (p : ProbeRequest L X) (x : ∀ i, D i → X i)
    (b : ∀ i, Body (L.lab i) (D i)) :
    (Γ.more b).request p x = (Γ.request p x).more (fun i => (b i).comap Prod.fst) := by
  refine Ctx.ext (by funext; simp [request]) ?_
  funext i
  simp only [request, att_b, more_b, Body.comap_add]
  exact add_right_comm ..

variable {b : ∀ i, Body (L.lab i) (D i)}

theorem Free.price_add (h : Γ.Free b) (c : ∀ i, Body (L.lab i) (D i)) :
    (Γ.more (fun i => b i + c i)).price = (Γ.more c).price := by
  have k := (h.ext (Γ.more_ext c)).price
  simp only [Body.comap_id, more_more] at k
  exact (show (fun i => b i + c i) = fun i => c i + b i from funext fun _ => add_comm ..) ▸ k

theorem Free.charge (h : Γ.Free b) (p : ProbeRequest L X) (x : ∀ i, D i → X i) :
    (Γ.more b).charge p x = Γ.charge p x := by
  change ((Γ.more b).request p x).price - _ - _ = (Γ.request p x).price - _ - _
  rw [request_more, (h.ext (Γ.request_ext p x)).price, h.price]

end Ctx

namespace Read
open Ctx

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    {R S : Read L A} {b c : ∀ i, Body (L.lab i) (X i)}

def Realizes (R : Read L A) (b : ∀ i, Body (L.lab i) (X i)) : Prop :=
  ∀ ⦃D : ι → Type⦄ [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    ⦃Γ : Ctx L D⦄ ⦃x : ∀ i, D i → X i⦄,
    Γ.Assigns A x →
    Γ.eval R x = (Γ.more (fun i => (b i).comap (x i))).price - Γ.price

variable [Costs] {x : ∀ i, D i → X i}

/-- Can evaluate a sup by adding the realizing body first. -/
theorem Realizes.eval_sup (h : R.Realizes b) (hx : Γ.Assigns A x) (S : Read L A) :
    Γ.eval (R ⊔ S) x =
      Γ.eval R x + (Γ.more (fun i => (b i).comap (x i))).eval S x := by
  rw [sup_comm, Ctx.eval_sup hx, h hx, h (hx.ext (Γ.request_ext S.rep x))]
  let c i := (b i).comap (x i)
  have e : ((Γ.request S.rep x).more (fun i => (b i).comap (fun z => x i z.1))) =
      (Γ.more c).request S.rep x := by
    rw [request_more]
    simp only [c, Body.comap_comap, Function.comp_def]
  rw [e]
  change ((Γ.request S.rep x).price - _ - _) + _ =
    (Γ.more c).price - _ + (((Γ.more c).request S.rep x).price - _ - _)
  abel

theorem realizes_bot : (⊥ : Read L A).Realizes (fun _ => 0) := by
  intro D _ _ Γ x hx
  simp only [eval_bot hx, Body.comap_zero, (free_zero Γ).price, sub_self]

theorem Realizes.sup (h : R.Realizes b) (k : S.Realizes c) :
    (R ⊔ S).Realizes (fun i => b i + c i) := by
  intro D _ _ Γ x hx
  rw [h.eval_sup hx, h hx]
  have hx' : (Γ.more (fun i => (b i).comap (x i))).Assigns A x :=
    hx.ext (Γ.more_ext _)
  rw [k hx', more_more]
  simp only [Body.comap_add]
  abel

theorem realizes_finset_sup {κ : Type*} {d : Finset κ}
    {R : κ → Read L A} {b : κ → ∀ i, Body (L.lab i) (X i)}
    (h : ∀ j ∈ d, (R j).Realizes (b j)) :
    (d.sup R).Realizes (fun i => ∑ j ∈ d, b j i) := by
  classical
  induction d using Finset.induction with
  | empty => simpa using (realizes_bot (L := L) (A := A))
  | @insert j d hj ih =>
    simp only [Finset.sup_insert, Finset.sum_insert hj]
    exact (h j (by simp)).sup (ih fun k hk => h k (by simp [hk]))

theorem Realizes.cost (h : R.Realizes b) :
    R.cost = Asymptotic.mk u (fun i => (Body.tap (L.lab i) 0 id + b i).cost (A i)) := by
  rw [Read.cost, h (assigns_base ..), price_base, sub_zero]
  simp only [Body.comap_id]
  rfl

theorem Realizes.comap [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]
    (h : R.Realizes b) {f : ∀ i, Y i → X i}
    (hf : ∀ᶠ i in u, (B i).Local (A i) (f i)) :
    (R.comap f : Read L B).Realizes (fun i => (b i).comap (f i)) := by
  intro D _ _ Γ x hx
  rw [eval_comap hx, h (hx.map hf)]
  simp only [Body.comap_comap, Function.comp_def]

theorem realizes_add_tap_zero_iff (f : ∀ i, X i → Y i) :
    R.Realizes (fun i => Body.tap (L.lab i) 0 (f i) + b i) ↔ R.Realizes b := by
  unfold Realizes
  refine forall_congr' fun D => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun Γ => forall_congr' fun x => imp_congr_right fun hx => ?_
  simp only [Body.comap_add, Body.comap_tap]
  rw [← Free.price_add (hx.2.map f) (fun i => (b i).comap (x i))]
  rfl

theorem Realizes.add_tap_zero (h : R.Realizes b) (f : ∀ i, X i → Y i) :
    R.Realizes (fun i => Body.tap (L.lab i) 0 (f i) + b i) :=
  (realizes_add_tap_zero_iff f).mpr h

omit [Costs] in
theorem Realizes.congr (h : R.Realizes b) (hbc : ∀ᶠ i in u, b i = c i) :
    R.Realizes c := by
  intro D _ _ Γ x hx
  rw [h hx]
  exact congrArg (· - Γ.price)
    (price_congr rfl (hbc.mono fun _ hi => by simp only [more_b, hi]))

theorem Realizes.of_frame (h : R.Realizes b)
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in u,
      (b i).FrameLE (c i) ε ∧ (c i).FrameLE (b i) ε) :
    R.Realizes c := by
  intro D _ _ Γ x hx
  rw [h hx]
  have p : FLE L b c := fun ε he' => (he ε he').mono fun _ => And.left
  have q : FLE L c b := fun ε he' => (he ε he').mono fun _ => And.right
  exact congrArg (· - Γ.price) (le_antisymm
    (price_le_of_fle rfl ((p.comap x).add_left Γ.b))
    (price_le_of_fle rfl ((q.comap x).add_left Γ.b)))

theorem Realizes.ub (h : R.Realizes b) (k : S.Realizes c) {d : ι → ℝ}
    (he : ∀ᶠ i in u, (b i).FrameLE (c i) (d i)) :
    R.UB S (Asymptotic.mk u d) := by
  intro D _ _ Γ x hx
  rw [h hx, k hx, sub_add_eq_add_sub]
  refine sub_le_sub ?_ le_rfl
  unfold price
  rw [← Asymptotic.mk_add]
  apply Asymptotic.mk_mono
  filter_upwards [he, Γ.sep] with i hi hs
  exact (((hi.comap (x i)).add_left (Γ.b i)).cost (Γ.A i)
    (hs.add_right _) (hs.add_right _))

theorem Realizes.le (h : R.Realizes b) (k : S.Realizes c)
    (he : ∀ᶠ i in u, b i ≤ c i) : R ≤ S := by
  apply le_iff_ub_zero.mpr
  rw [← map_zero (Asymptotic.mk u)]
  exact h.ub k (he.mono fun _ hi => Body.frameLE_of_le hi)

omit [Costs] in
private theorem mix_le_max (x y : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    (1-t)*x + t*y ≤ max x y := by
  calc
    _ ≤ (1-t) * max x y + t * max x y :=
      add_le_add (mul_le_mul_of_nonneg_left (le_max_left ..) (sub_nonneg.mpr ht.2))
        (mul_le_mul_of_nonneg_left (le_max_right ..) ht.1)
    _ = _ := by ring

theorem le_sup_of_slide {Rm : Read L A} {bm : ∀ i, Body (L.lab i) (X i)}
    (h : R.Realizes b) (k : S.Realizes c) (hm : Rm.Realizes bm)
    (he : ∀ᶠ i in u, ∃ t ∈ Set.Icc (0:ℝ) 1, Body.Slide t (b i) (c i) (bm i)) :
    Rm ≤ R ⊔ S := by
  apply le_of_eval
  intro D _ _ Γ x hx hz
  have h0 := (eval_mono hx le_sup_left).trans hz.le
  have h1 := (eval_mono hx le_sup_right).trans hz.le
  rw [h hx, sub_nonpos] at h0
  rw [k hx, sub_nonpos] at h1
  rw [hm hx, sub_nonpos]
  refine le_trans ?_ (max_le h0 h1)
  unfold price
  rw [← Asymptotic.mk_max]
  apply Asymptotic.mk_mono
  filter_upwards [he, Γ.sep] with i hi hs
  obtain ⟨t,ht,hslide⟩ := hi
  exact (Costs.cost_slide (Γ.A i) ((Body.Slide.refl (Γ.b i)).add (hslide.comap (x i))) ht
    (hs.add_right _) (hs.add_right _) (hs.add_right _)).trans (mix_le_max _ _ ht)

end Read

section Body

variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
variable {b : ∀ i, Body (L.lab i) (Y i)}

abbrev ProbeRequest.ofBody (h : Valid L b) (f : ∀ i, X i → Y i) : ProbeRequest L X :=
  ⟨_, Raw.ofBody h, f⟩

theorem Read.realizes_mk_ofBody [Costs] [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    (h : Valid L b) (f : ∀ i, X i → Y i) :
    (mk A (ProbeRequest.ofBody h f)).Realizes (fun i => (b i).comap (f i)) := by
  intro D _ _ Γ x hx
  rw [Ctx.eval_mk hx]
  simp only [Body.comap_comap]
  exact Γ.inc_ofBody h _

end Body

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
