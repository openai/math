module

public import OAI.NumberTheory.BSD.C02.Compare.Wisp

/-!
# Signal operations

Pullback and pushforward of signals on finite alphabets.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Rehearsal

abbrev Signal (K α : Type) := Wisp (α → K)

namespace Wisp

variable {K α β γ : Type}
open scoped Classical

def pull (f : β → α) (x : Signal K α) : Signal K β :=
  x.map (· ∘ f)

def inflate (α : Type) (x : Wisp K) : Signal K α :=
  x.map fun k _ => k

@[simp] theorem pull_id (x : Signal K α) : x.pull id = x :=
  x.map_id

@[simp] theorem pull_pull (x : Signal K α) (f : β → α) (g : γ → β) :
    (x.pull f).pull g = x.pull (f ∘ g) :=
  x.map_map ..

@[simp] theorem pull_inflate (x : Wisp K) (f : β → α) :
    (x.inflate α).pull f = x.inflate β :=
  x.map_map ..

@[simp] theorem pull_bonus (f : β → α) (x : Signal K α) (c : ℝ) :
    (x.bonus c).pull f = (x.pull f).bonus c :=
  x.map_bonus ..

theorem send_pull (f : β → α) (x : Signal K α) (g) :
    (x.pull f).send g = (x.send g).pull f :=
  x.send_map ..

theorem scale_pull (f : β → α) (x : Signal K α) (c) :
    (x.pull f).scale c = (x.scale c).pull f :=
  x.scale_map ..

theorem dilate_pull (f : β → α) (x : Signal K α) (c) :
    (x.pull f).dilate c = (x.dilate c).pull f :=
  x.dilate_map ..

@[simp] theorem pull_one [One K] (f : β → α) :
    (1 : Signal K α).pull f = 1 :=
  map_one_of rfl

@[simp] theorem pull_mul [Mul K] (f : β → α) (x y : Signal K α) :
    (x * y).pull f = x.pull f * y.pull f :=
  map_mul_of (fun _ _ => rfl) x y

@[simp] theorem pull_prod [CommMonoid K] {ι : Type*} (f : β → α)
    (s : Finset ι) (x : ι → Signal K α) :
    (∏ i ∈ s, x i).pull f = ∏ i ∈ s, (x i).pull f :=
  map_prod_of rfl (fun _ _ => rfl) ..

@[simp] theorem inflate_bonus (α : Type) (x : Wisp K) (c : ℝ) :
    (x.bonus c).inflate α = (x.inflate α).bonus c :=
  x.map_bonus ..

theorem send_inflate (α : Type) (x : Wisp K) (g) :
    (x.inflate α).send g = (x.send g).inflate α :=
  x.send_map ..

theorem scale_inflate (α : Type) (x : Wisp K) (c) :
    (x.inflate α).scale c = (x.scale c).inflate α :=
  x.scale_map ..

theorem dilate_inflate (α : Type) (x : Wisp K) (c) :
    (x.inflate α).dilate c = (x.dilate c).inflate α :=
  x.dilate_map ..

@[simp] theorem inflate_one [One K] (α : Type) :
    (1 : Wisp K).inflate α = 1 :=
  map_one_of rfl

@[simp] theorem inflate_mul [Mul K] (α : Type) (x y : Wisp K) :
    (x * y).inflate α = x.inflate α * y.inflate α :=
  map_mul_of (fun _ _ => rfl) x y

@[simp] theorem inflate_prod [CommMonoid K] {ι : Type*} (α : Type)
    (s : Finset ι) (x : ι → Wisp K) :
    (∏ i ∈ s, x i).inflate α = ∏ i ∈ s, (x i).inflate α :=
  map_prod_of rfl (fun _ _ => rfl) ..

section

variable [CommSemiring K]

def trace (x : Signal K α) : Wisp K :=
  x.map fun c => ∑ᶠ a, c a

def push (f : α → β) (x : Signal K α) : Signal K β :=
  x.map fun c b => ∑ᶠ a, if f a = b then c a else 0

/-- Special case: sum over first factor. -/
def close (x : Signal K (α × β)) : Signal K β :=
  x.map fun c b => ∑ᶠ a, c (a,b)

@[simp] theorem trace_bonus (x : Signal K α) (c : ℝ) :
    (x.bonus c).trace = (x.trace).bonus c :=
  x.map_bonus ..

theorem send_trace (x : Signal K α) (g) :
    (x.trace).send g = (x.send g).trace :=
  x.send_map ..

theorem scale_trace (x : Signal K α) (c) :
    (x.trace).scale c = (x.scale c).trace :=
  x.scale_map ..

theorem dilate_trace (x : Signal K α) (c) :
    (x.trace).dilate c = (x.dilate c).trace :=
  x.dilate_map ..

@[simp] theorem push_bonus (f : α → β) (x : Signal K α) (c : ℝ) :
    (x.bonus c).push f = (x.push f).bonus c :=
  x.map_bonus ..

theorem send_push (f : α → β) (x : Signal K α) (g) :
    (x.push f).send g = (x.send g).push f :=
  x.send_map ..

theorem scale_push (f : α → β) (x : Signal K α) (c) :
    (x.push f).scale c = (x.scale c).push f :=
  x.scale_map ..

theorem dilate_push (f : α → β) (x : Signal K α) (c) :
    (x.push f).dilate c = (x.dilate c).push f :=
  x.dilate_map ..

@[simp] theorem close_bonus (x : Signal K (α × β)) (c : ℝ) :
    (x.bonus c).close = (x.close).bonus c :=
  x.map_bonus ..

theorem send_close (x : Signal K (α × β)) (g) :
    (x.close).send g = (x.send g).close :=
  x.send_map ..

theorem scale_close (x : Signal K (α × β)) (c) :
    (x.close).scale c = (x.scale c).close :=
  x.scale_map ..

theorem dilate_close (x : Signal K (α × β)) (c) :
    (x.close).dilate c = (x.dilate c).close :=
  x.dilate_map ..

@[simp] theorem trace_mul_inflate [Finite α] (x : Signal K α) (y : Wisp K) :
    (x * y.inflate α).trace = x.trace * y := by
  let := Fintype.ofFinite α
  simp only [mul_def, trace, inflate, join_map, join_map', map_join,
    finsum_eq_sum_of_fintype, Finset.sum_mul, Pi.mul_apply]

@[simp] theorem trace_inflate_mul [Finite α] (x : Wisp K) (y : Signal K α) :
    (x.inflate α * y).trace = x * y.trace := by
  rw [mul_comm, trace_mul_inflate, mul_comm]

theorem trace_pull {f : β → α} (hf : Function.Bijective f) (x : Signal K α) :
    (x.pull f).trace = x.trace := by
  rw [trace, trace, pull, map_map]
  congr 1
  funext c
  exact finsum_comp (g := c) f hf

@[simp] theorem trace_push [Finite α] [Finite β] (f : α → β) (x : Signal K α) :
    (x.push f).trace = x.trace := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  rw [trace, trace, push, map_map]
  congr 1
  funext c
  simp only [Function.comp_apply, finsum_eq_sum_of_fintype]
  rw [Finset.sum_comm]
  simp

theorem projection [Finite α] (f : α → β) (x : Signal K α) (y : Signal K β) :
    (x * y.pull f).push f = x.push f * y := by
  let := Fintype.ofFinite α
  simp only [mul_def, pull, push, join_map, join_map', map_join]
  congr 1
  ext c d b
  simp only [Pi.mul_apply, finsum_eq_sum_of_fintype, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => by split <;> simp [*]

theorem trace_projection [Finite α] [Finite β] (f : α → β)
    (x : Signal K α) (y : Signal K β) :
    (x * y.pull f).trace = (x.push f * y).trace := by
  rw [← projection, trace_push]

theorem close_eq [Finite α] [Finite β] (x : Signal K (α × β)) :
    x.close = x.push Prod.snd := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  rw [close, push]
  congr 1
  ext c b
  simp [finsum_eq_sum_of_fintype, Fintype.sum_prod_type]

@[simp] theorem trace_close [Finite α] [Finite β] (x : Signal K (α × β)) :
    x.close.trace = x.trace := by rw [close_eq, trace_push]

@[simp] theorem close_mul_pull [Finite α] [Finite β]
    (x : Signal K (α × β)) (y : Signal K β) :
    (x * y.pull Prod.snd).close = x.close * y := by
  rw [close_eq, close_eq, projection]

@[simp] theorem close_pull_mul [Finite α] [Finite β]
    (x : Signal K (α × β)) (y : Signal K β) :
    (y.pull Prod.snd * x).close = y * x.close := by
  rw [mul_comm, close_mul_pull, mul_comm]

@[simp] theorem close_fst (x : Signal K α) (β : Type) :
    (x.pull (Prod.fst : α × β → α)).close = x.trace.inflate β := by
  rw [close, pull, map_map, inflate, trace, map_map]
  rfl

theorem trace_pair [Finite β] [Finite γ] {f : α → β} {g : α → γ}
    (h : Function.Bijective (fun a => (f a, g a)))
    (x : Signal K β) (y : Signal K γ) :
    (x.pull f * y.pull g).trace = x.trace * y.trace := by
  have e := trace_pull h (x.pull Prod.fst * y.pull Prod.snd)
  rw [pull_mul, pull_pull, pull_pull] at e
  exact e.trans (by rw [← trace_close, close_mul_pull, close_fst, trace_inflate_mul])

theorem close_pull {δ : Type} (x : Signal K (α × β))
    {f : δ → α} (hf : Function.Bijective f) (g : γ → β) :
    (x.pull (Prod.map f g)).close = x.close.pull g := by
  simp only [close, pull, map_map]
  congr 1
  ext c b
  exact finsum_comp (g := fun a => c (a,g b)) _ hf

end

/-- Push through a dependent product, assuming a scalar identity. -/
theorem cast_prod {ι : Type} [Fintype ι] {A : ι → Type} {B C : Type}
    [CommMonoid B] [CommMonoid C] (x : ∀ i, Wisp (A i))
    (f : ∀ i, A i → B) (g : ∀ i, A i → C) (h : B → C)
    (eq : ∀ a : ∀ i, A i, h (∏ i, f i (a i)) = ∏ i, g i (a i)) :
    (∏ i, (x i).map (f i)).map h = ∏ i, (x i).map (g i) := by
  conv_lhs => arg 2; arg 2; ext i; rw [← mk_repr (x i), map_mk]
  conv_rhs => arg 2; ext i; rw [← mk_repr (x i), map_mk]
  rw [prod_mk, prod_mk, map_mk]
  exact mk_eq (.refl _) (fun _ _ _ => .rfl) (fun _ => rfl)
    (fun j => eq (fun i => (x i).repr.val (j i)))

variable [CommSemiring K] {ι : Type} [Fintype ι] {X : ι → Type} [∀ i, Finite (X i)]

theorem trace_pi {f : ∀ i, α → X i} (h : Function.Bijective (fun a i => f i a))
    (x : ∀ i, Signal K (X i)) :
    (∏ i, (x i).pull (f i)).trace = ∏ i, (x i).trace := by
  rw [trace]
  simp only [trace, pull]
  refine cast_prod x _ _ _ (fun c => ?_)
  simp only [Finset.prod_apply, Function.comp_apply]
  rw [finsum_comp (g := fun a : ∀ i, X i => ∏ i, c i (a i)) _ h]
  let : ∀ i, Fintype (X i) := fun _ => Fintype.ofFinite _
  simp only [finsum_eq_sum_of_fintype, Fintype.prod_sum]

theorem close_pi {Y : ι → Type} {f : ∀ i, α → X i} (h : Function.Bijective (fun a i => f i a))
    (x : ∀ i, Signal K (X i × Y i)) (g : ∀ i, β → Y i) :
    (∏ i, (x i).pull (Prod.map (f i) (g i))).close =
      ∏ i, (x i).close.pull (g i) := by
  simp only [close, pull, map_map]
  refine cast_prod x _ _ _ (fun c => ?_)
  ext b
  simp only [Finset.prod_apply, Function.comp_apply, Prod.map_apply]
  rw [finsum_comp (g := fun a : ∀ i, X i => ∏ i, c i (a i, g i b)) _ h]
  let : ∀ i, Fintype (X i) := fun _ => Fintype.ofFinite _
  simp only [finsum_eq_sum_of_fintype, Fintype.prod_sum]

end Wisp

namespace Wisp

variable {K α β : Type}
open scoped Classical

def atom (s : Arena2) (A : Slot) (w : A → ℝ) (f : A → α) : Wisp α :=
  mk (.atom s w f)

theorem map_atom (s : Arena2) (A : Slot) (w : A → ℝ) (f : A → α) (g : α → β) :
    (atom s A w f).map g = atom s A w (fun i => g (f i)) :=
  map_mk ..

theorem send_atom (s : Arena2) (A : Slot) (w : A → ℝ) (f : A → α) (r) :
    (atom s A w f).send r = atom (r s) A w f := by
  rw [atom, send_mk, Silk.send_atom, atom]

theorem scale_atom (s : Arena2) (A : Slot) (w : A → ℝ) (f : A → α) (c) :
    (atom s A w f).scale c = atom s A (fun a => c * w a) f :=
  scale_mk ..

variable [CommSemiring K]

/-- Full record of label. Partial records by pullback. -/
def record (K : Type) [CommSemiring K] (s : Arena2) (A : Slot) : Signal K A :=
  atom s A 0 (fun i a => if i = a then 1 else 0)

@[simp] theorem send_record (s : Arena2) (A : Slot) (r) :
    (record K s A).send r = record K (r s) A :=
  send_atom ..

@[simp] theorem scale_record (s : Arena2) (A : Slot) (c) :
    (record K s A).scale c = record K s A := by
  simp only [record, scale_atom, Pi.zero_apply, mul_zero]
  rfl

@[simp] theorem dilate_record (s : Arena2) (A : Slot) (c) :
    (record K s A).dilate c = record K (c • s) A := by
  simp [dilate]

open Transcendence.Tensor

theorem record_pull {A B : Slot} {f : B → A} (hf : Function.Bijective f) (s : Arena2) :
    (record K s A).pull f = record K s B := by
  simp only [record, atom, pull, map_mk]
  symm
  refine mk_eq (.ofBijective _ hf) (fun t i j => ?_) (fun _ => rfl) (fun i => ?_)
  · change (_ → i = j) ↔ (_ → f i = f j)
    rw [hf.injective.eq_iff]
  · ext a
    change (if i = a then (1:K) else 0) = (if f i = f a then 1 else 0)
    simp only [hf.injective.eq_iff]

theorem record_pair {A B C : Slot} {f : A → B} {g : A → C}
    (h : Function.Bijective (fun i => (f i,g i))) (s : Arena2) :
    record K s A = (record K s B).pull f * (record K s C).pull g := by
  simp only [record, atom, pull, map_mk, mul_mk]
  have e (i j) : i = j ↔ f i = f j ∧ g i = g j :=
    h.injective.eq_iff.symm.trans (iff_of_eq (Prod.mk.injEq ..))
  refine mk_eq (.ofBijective _ h) (fun t i j => ?_) (fun _ => (add_zero _).symm)
    (fun i => ?_)
  · change (_ → i = j) ↔ (_ → f i = f j) ∧ (_ → g i = g j)
    rw [e, imp_and]
  · ext a
    change (if i = a then (1:K) else 0) =
      (if f i = f a then 1 else 0) * (if g i = g a then 1 else 0)
    by_cases w : f i = f a <;> simp [e, w]

theorem record_pi {A : Slot} {ι : Type} [Fintype ι] {X : ι → Slot}
    {f : ∀ i, A → X i} (h : Function.Bijective (fun a i => f i a)) (s : Arena2) :
    record K s A = ∏ i, (record K s (X i)).pull (f i) := by
  simp only [record, atom, pull, map_mk, prod_mk]
  have e (a b) : a = b ↔ ∀ i, f i a = f i b :=
    h.injective.eq_iff.symm.trans funext_iff
  refine mk_eq (.ofBijective _ h) (fun t a b => ?_)
    (fun _ => (Finset.sum_const_zero ..).symm) (fun a => ?_)
  · change (_ → a = b) ↔ ∀ i, _ → f i a = f i b
    rw [e, forall_comm]
  · ext b
    simp only [Silk.pi, Silk.map, Silk.atom, Equiv.ofBijective_apply,
      Finset.prod_apply, Function.comp_apply]
    simp [e, Finset.prod_ite_zero]

theorem record_mark_pi {A M : Slot} {ι : Type} [Fintype ι] {X : ι → Slot}
    {m : A → M} {f : ∀ i, A → X i}
    (h : Function.Bijective (fun a => (m a, fun i => f i a))) (s : Arena2) :
    record K s A = (record K s M).pull m * ∏ i, (record K s (X i)).pull (f i) := by
  let C : Slot := .of (∀ i, X i)
  rw [record_pair (C := C) h, record_pi (A := C)
    (f := fun i x => x i) (Function.bijective_id (α := ∀ i, X i))]
  simp [Function.comp_def]

/-- Close the row against a record at 0. -/
def cap {A : Slot} (x : Signal K A) : Wisp K :=
  (x * record K 0 A).trace

variable {A : Slot}

theorem Live.cap {x : Signal K A} (hx : x.Live) : x.cap.Live := by
  obtain ⟨c,h,hc⟩ := hx
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hc
  have d : (fun b => if a = b then 1 else 0) ∈ (record K 0 A).values := by
    rw [record, atom, values_mk]
    exact ⟨a,rfl⟩
  refine ⟨c a, ?_, ha⟩
  rw [Wisp.cap, trace, values_map]
  exact ⟨_, mul_mem_values h d, by simp [finsum_eq_sum_of_fintype]⟩

@[simp] theorem cap_bonus (x : Signal K A) (c : ℝ) :
    (x.bonus c).cap = x.cap.bonus c := by simp [cap]

theorem cap_pull {B : Slot} {f : A → B} (hf : Function.Bijective f) (x : Signal K B) :
    (x.pull f).cap = x.cap := by
  rw [cap, ← record_pull hf, ← pull_mul, trace_pull hf, cap]

theorem cap_pair {B C : Slot} {f : A → B} {g : A → C}
    (h : Function.Bijective (fun a => (f a,g a))) (x : Signal K B) (y : Signal K C) :
    (x.pull f * y.pull g).cap = x.cap * y.cap := by
  rw [cap, record_pair h, mul_mul_mul_comm, ← pull_mul, ← pull_mul, trace_pair h]
  rfl

theorem cap_pi {ι : Type} [Fintype ι] {X : ι → Slot}
    {f : ∀ i, A → X i} (h : Function.Bijective (fun a i => f i a))
    (x : ∀ i, Signal K (X i)) :
    (∏ i, (x i).pull (f i)).cap = ∏ i, (x i).cap := by
  rw [cap, record_pi h, ← Finset.prod_mul_distrib]
  simp only [← pull_mul]
  exact trace_pi h _

end Wisp
end OAI.NumberTheory.BSD.C02.Rehearsal
