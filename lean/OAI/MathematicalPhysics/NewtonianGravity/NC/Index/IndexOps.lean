module

public import OAI.MathematicalPhysics.NewtonianGravity.NC.Index
public import OAI.MathematicalPhysics.NewtonianGravity.NC.Bridges
import OAI.MathematicalPhysics.NewtonianGravity.NC.CommonArith
import OAI.MathematicalPhysics.NewtonianGravity.NC.List

public section

namespace OAI.MathematicalPhysics.NewtonianGravity.NC.Index

open Filter
universe u

variable {α : Type u} {m : Mode} {C : Ctx α}
variable {β γ : Type*} [Encode β] [Encode γ] {w w' : α → List β}
variable {δ : Type*} {D : Ctx δ} {p : δ → α}
variable {r s t : ℝ}

/-! ## Formation and transport -/

theorem of_each (hl : Runs .nc C (fun a => (w a).length))
    (hq : Each m C (fun a => (w a).length) (fun a i => (w a)[i]?)) :
    Index m C w where
  length := hl
  query := by
    intro δ D p e i hi
    have ht : Runs .nc D (fun a => i a < (w (p a)).length) := by nc
    apply Runs.cases ht.up
    · exact hq (e.trans (.on ..)) (hi.on _) D.mem_on
    · exact (Runs.const none).congr <| D.eventually_on.mpr <| Eventually.of_forall fun a ha =>
        (List.getElem?_eq_none (Nat.le_of_not_gt ha)).symm

/-- Suffices to answer in-bounds queries; here all bounds are unconditional. -/
theorem of_getElem (hl : Runs .nc C (fun a => (w a).length))
    (hq : ∀ {δ : Type u} {D : Ctx δ} {p}, Ext C D p →
      ∀ {i : δ → ℕ}, Runs .nc D i → ∀ h : ∀ a, i a < (w (p a)).length,
        Runs m D (fun a => (w (p a))[i a]'(h a))) :
    Index m C w := by
  apply of_each hl
  intro δ D p e i hi hb
  let s := {a | i a < (w (p a)).length}
  apply Runs.of_subtype (s := s) hb
  have hr := hq (e.trans (.pull D (Subtype.val : s → δ))) (hi.pull _) fun a => a.property
  exact hr.mk_some.congr (Eventually.of_forall fun a =>
    (List.getElem?_eq_getElem a.property).symm)

@[nc_via] theorem up (h : Index .nc C w) : Index m C w where
  length := h.length
  query e _ hi := (h.query e hi).up

theorem rate_mono (h : Index (.rate r) C w) (hrs : r ≤ s) : Index (.rate s) C w where
  length := h.length
  query e _ hi := (h.query e hi).rate_mono hrs

@[nc_forward] theorem lift (h : Index m C w) (e : Ext C D p) :
    Index m D (fun a => w (p a)) :=
  of_each (h.length.lift e) fun e' _ => Each.access (f := fun a i => (w a)[i]?) (m := m)
    h.each h.length.small (e.trans e')

theorem pull (h : Index m C w) (p : δ → α) :
    Index m (C.pull p) (fun a => w (p a)) :=
  h.lift (.pull C p)

theorem on (h : Index m C w) (s : Set α) :
    Index m (C.on s) w :=
  h.lift (.on C s)

theorem of_subtype {s : Set α} (hs : ∀ᶠ a in C.l, a ∈ s)
    (h : Index m (C.pull (Subtype.val : s → α)) (fun a => w a.val)) :
    Index m C w where
  length := Runs.of_subtype hs h.length
  query := by
    intro δ D p e i hi
    let t := {a | p a ∈ s}
    apply Runs.of_subtype (s := t) (e.tendsto.eventually hs)
    exact h.query (p := fun a : t => ⟨_, a.property⟩)
      (.of_pull (e.trans (.pull _ Subtype.val))) (hi.pull _)

theorem of_subtype_on {s : Set α}
    (h : Index m (C.pull (Subtype.val : s → α)) (fun a => w a.val)) :
    Index m (C.on s) w :=
  of_subtype C.mem_on (h.lift (.of_pull ((Ext.on C s).trans (.pull _ Subtype.val))))

theorem getElem? (h : Index m C w) {i : α → ℕ} (hi : Runs .nc C i) :
    Runs m C (fun a => (w a)[i a]?) :=
  h.query (.refl C) hi

theorem getElem (h : Index m C w) {i : α → ℕ} (hi : Runs .nc C i)
    (hb : ∀ a, i a < (w a).length) :
    Runs m C (fun a => (w a)[i a]'(hb a)) :=
  (h.getElem? hi).of_some (Eventually.of_forall fun a => List.getElem?_eq_getElem (hb a))

theorem query_of_nc (h : Index .nc C w) (e : Ext C D p) {i : δ → ℕ} (hi : Runs m D i) :
    Runs m D (fun a => (w (p a))[i a]?) :=
  hi.supply ((h.lift e).query (.more _) Runs.extra)

theorem rate_query (h : Index (.rate r) C w) (e : Ext C D p) {i : δ → ℕ}
    (hi : Runs (.rate s) D i) (hs : 0 ≤ s) (hr : 0 ≤ r) :
    Runs (.rate (s + r)) D (fun a => (w (p a))[i a]?) :=
  hi.rate_supply ((h.lift e).query (.more _) Runs.extra) hs hr

/-! ## Substitutions

To produce elements using indexing algorithms at a different input or size,
`feed` and `rate_feed` assume NC computation of the new length separately.
-/

theorem over (h : Index m C w) :
    Runs m (C.over _ h.length.small) (fun a => (w a.1)[a.2]?) :=
  h.query (.over _) (.index _)

theorem feed (h : Index .nc C w)
    (hp : Tendsto p D.l C.l) (hb : D.Poly (fun a => C.n (p a)))
    (hn : Runs m D (fun a => C.n (p a))) (hi : Runs m D (fun a => C.inp (p a)))
    (hl : Runs .nc D (fun a => (w (p a)).length)) :
    Index m D (fun a => w (p a)) := by
  apply of_each hl
  intro ε E q e i hi' hiw
  exact h.over.feed (p := fun a => (p (q a), i a))
    (C.tendsto_over (hp.comp e.tendsto) hiw) (e.poly hb) (hn.lift e)
    (((hi.lift e).pair hi'.up).encode)

theorem rate_feed (h : Index (.rate r) C w)
    (hp : Tendsto p D.l C.l) (hb : RateBound D.l D.n t (fun a => C.n (p a)))
    (hn : Runs (.rate s) D (fun a => C.n (p a)))
    (hi : Runs (.rate s) D (fun a => C.inp (p a)))
    (hl : Runs .nc D (fun a => (w (p a)).length)) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    Index (.rate (s + r * t)) D (fun a => w (p a)) := by
  apply of_each hl
  intro ε E q e i hi' hiw
  have rb := e.rate hb
  exact h.over.rate_feed (p := fun a => (p (q a), i a))
    (C.tendsto_over (hp.comp e.tendsto) hiw) rb (hn.lift e)
    (((hi.lift e).pair hi'.up).encode) hr hs

theorem supply {z : α → γ} (hz : Runs m C z)
    (hl : Runs .nc C (fun a => (w a).length))
    (h : Index .nc (C.more z hz.small) w) :
    Index m C w :=
  h.feed (p := fun a => a) tendsto_id IsPoly.self Runs.n (Runs.inp.pair hz).encode hl

/-! ## Case splits -/

theorem cases_mode {q : α → Prop} (hq : Runs m C q)
    (hl : Runs .nc C (fun a => (w a).length))
    (ht : Index m (C.on {a | q a}) w)
    (hf : Index m (C.on {a | ¬ q a}) w) :
    Index m C w where
  length := hl
  query := by
    intro δ D p e i hi
    exact Runs.cases (hq.lift e)
      (ht.query ((e.trans (.on ..)).of_on D.mem_on) (hi.on _))
      (hf.query ((e.trans (.on ..)).of_on D.mem_on) (hi.on _))

theorem cases {q : α → Prop} (hq : Runs .nc C q)
    (ht : Index m (C.on {a | q a}) w)
    (hf : Index m (C.on {a | ¬ q a}) w) :
    Index m C w :=
  cases_mode hq.up (Runs.cases hq ht.length hf.length) ht hf

theorem ite_on {q : α → Prop} [DecidablePred q] (hq : Runs .nc C q)
    (ht : Index m (C.on {a | q a}) w)
    (hf : Index m (C.on {a | ¬ q a}) w') :
    Index m C (fun a => if q a then w a else w' a) :=
  cases hq
    (ht.congr (C.mem_on.mono fun _ ha => (ite_eq_left ha).symm))
    (hf.congr (C.mem_on.mono fun _ ha => (ite_eq_right ha).symm))

@[nc]
theorem ite {q : α → Prop} [DecidablePred q] (hq : Runs .nc C q)
    (ht : Index m C w) (hf : Index m C w') :
    Index m C (fun a => if q a then w a else w' a) :=
  ite_on hq (ht.on _) (hf.on _)

/-- The premises include explicit `Ext` proofs, useful for the `nc` tactic. -/
@[nc]
theorem dite {q : α → Prop} [DecidablePred q] (hq : Runs .nc C q)
    {x : (a : α) → q a → List β} {y : (a : α) → ¬ q a → List β}
    (ht : Ext C (C.pull (Subtype.val : {a // q a} → α)) Subtype.val →
      Index m (C.pull (Subtype.val : {a // q a} → α)) (fun a => x a.val a.property))
    (hf : Ext C (C.pull (Subtype.val : {a // ¬ q a} → α)) Subtype.val →
      Index m (C.pull (Subtype.val : {a // ¬ q a} → α)) (fun a => y a.val a.property)) :
    Index m C (fun a => if h : q a then x a h else y a h) :=
  cases hq
    (of_subtype_on ((ht (.pull ..)).congr (Eventually.of_forall fun a =>
      (dite_eq_left a.property).symm)))
    (of_subtype_on ((hf (.pull ..)).congr (Eventually.of_forall fun a =>
      (dite_eq_right a.property).symm)))

theorem finite_cases [Finite γ] {z : α → γ} (hz : Runs .nc C z)
    (h : ∀ i, Index m (C.on {a | z a = i}) w) :
    Index m C w where
  length := hz.finite_cases fun i => (h i).length
  query := by
    intro δ D p e i hi
    exact Runs.finite_cases (hz.lift e).up fun j =>
      (h j).query ((e.trans (.on ..)).of_on D.mem_on) (hi.on _)

theorem finite_bind [Finite γ] {z : α → γ} (hz : Runs .nc C z)
    {f : α → γ → List β} (h : ∀ i, Index m C (fun a => f a i)) :
    Index m C (fun a => f a (z a)) :=
  finite_cases hz fun i => ((h i).on _).congr
    (C.mem_on.mono fun _ ha => (congrArg _ ha).symm)

/-! ## Short lists -/

theorem of_runs (h : Runs m C w)
    (hl : Runs .nc C (fun a => (w a).length)) :
    Index m C w where
  length := hl
  query e _ hi := (h.lift e).getElem?_list hi.up

@[nc_via]
theorem of_runs_nc (h : Runs .nc C w) :
    Index m C w := (of_runs h h.length).up

theorem runs (h : Index m C w) (hl : C.Poly (fun a => (w a).length)) :
    Runs m C w := Runs.of_index h.length.up hl h.each

@[nc high]
theorem const (w : List β) : Index m C (fun _ => w) :=
  of_runs_nc (.const _)

/-! ## Basic operations -/

@[nc]
theorem append (h : Index m C w) (h' : Index m C w') :
    Index m C (fun a => w a ++ w' a) where
  length := by
    simp only [List.length_append]
    nc [h.length, h'.length]
  query := by
    intro δ D p e i hi
    simp only [List.getElem?_append]
    exact Runs.ite (by nc [h.length]) (h.query e hi) (h'.query e (by nc [h.length]))

@[nc]
theorem replicate {n} (hn : Runs .nc C n) {f : α → β} (hf : Runs m C f) :
    Index m C (fun a => List.replicate (n a) (f a)) where
  length := by simpa only [List.length_replicate]
  query := by
    intro δ D p e i hi
    simp only [List.getElem?_replicate]
    nc

theorem singleton {f : α → β} (hf : Runs m C f) : Index m C (fun a => [f a]) :=
  replicate (Runs.const 1) hf

@[nc]
theorem cons {f : α → β} (hf : Runs m C f) (h : Index m C w) :
    Index m C (fun a => f a :: w a) :=
  (singleton hf).append h

@[nc]
theorem reverse (h : Index m C w) :
    Index m C (fun a => (w a).reverse) := by
  apply of_getElem (by simpa only [List.length_reverse] using h.length)
  intro δ D p e i hi hb
  simp only [List.getElem_reverse]
  apply (h.lift e).getElem
  nc [h.length]

@[nc]
theorem take (h : Index m C w) {n} (hn : Runs .nc C n) :
    Index m C (fun a => (w a).take (n a)) where
  length := by
    simp only [List.length_take]
    nc [h.length]
  query := by
    intro δ D p e i hi
    simp only [List.getElem?_take]
    nc [h.query e hi]

@[nc]
theorem drop (h : Index m C w) {n} (hn : Runs .nc C n) :
    Index m C (fun a => (w a).drop (n a)) where
  length := by
    simp only [List.length_drop]
    nc [h.length]
  query := by
    intro δ D p e i hi
    simp only [List.getElem?_drop]
    exact h.query e (by nc)

@[nc]
theorem fit (h : Index m C w) {n} (hn : Runs .nc C n)
    {f : α → β} (hf : Runs m C f) :
    Index m C (fun a => NC.fit (n a) (f a) (w a)) := by
  unfold NC.fit
  nc [h.length]

@[nc]
theorem range {n} (hn : Runs .nc C n) : Index m C (fun a => List.range (n a)) := by
  apply of_getElem (by simpa only [List.length_range])
  intro δ D p e i hi hb
  simp only [List.getElem_range]
  exact hi.up

@[nc]
theorem range' {start len step} (hs : Runs m C start) (hl : Runs .nc C len)
    (hp : Runs m C step) :
    Index m C (fun a => List.range' (start a) (len a) (step a)) := by
  apply of_getElem (by simpa only [List.length_range'])
  intro δ D p e i hi hb
  simp only [List.getElem_range']
  nc

@[nc]
theorem ofFn {n} (hn : Runs .nc C n) {f : (a : α) → Fin (n a) → β}
    (hf : ∀ {δ : Type u} {D : Ctx δ} {p}, Ext C D p → ∀ {i : δ → ℕ},
      Runs .nc D i → ∀ hb : ∀ a, i a < n (p a),
        Runs m D (fun a => f (p a) ⟨i a, hb a⟩)) :
    Index m C (fun a => List.ofFn (f a)) := by
  apply of_getElem (by simpa only [List.length_ofFn])
  intro δ D p e i hi hb
  simp only [List.getElem_ofFn]
  exact hf e hi _

@[nc]
theorem zip (h : Index m C w) {v : α → List γ} (h' : Index m C v) :
    Index m C (fun a => (w a).zip (v a)) := by
  apply of_getElem
  · simp only [List.length_zip]
    nc [h.length, h'.length]
  intro δ D p e i hi hb
  simp only [List.getElem_zip]
  exact ((h.lift e).getElem hi _).pair ((h'.lift e).getElem hi _)

@[nc]
theorem zipIdx (h : Index m C w) {n} (hn : Runs m C n) :
    Index m C (fun a => (w a).zipIdx (n a)) := by
  apply of_getElem (by simpa only [List.length_zipIdx] using h.length)
  intro δ D p e i hi hb
  simp only [List.getElem_zipIdx]
  exact ((h.lift e).getElem hi _).pair (by nc)

/-! ## Substitution -/

theorem map_modes {m'} (h : Index m' C w) {f : α → β → γ}
    (hf : ∀ {δ : Type u} {D : Ctx δ} {p}, Ext C D p → ∀ {b : δ → β},
      Runs m' D b → (∀ a, b a ∈ w (p a)) →
      Runs m D (fun a => f (p a) (b a))) :
    Index m C (fun a => (w a).map (f a)) := by
  apply of_getElem (by simpa only [List.length_map] using h.length)
  intro δ D p e i hi hb
  simp only [List.getElem_map]
  exact hf e ((h.lift e).getElem hi _) (fun _ => List.getElem_mem _)

@[nc]
theorem map (h : Index m C w) {f : α → β → γ}
    (hf : ∀ {δ : Type u} {D : Ctx δ} {p}, Ext C D p → ∀ {b : δ → β},
      Runs m D b → (∀ a, b a ∈ w (p a)) →
      Runs m D (fun a => f (p a) (b a))) :
    Index m C (fun a => (w a).map (f a)) :=
  h.map_modes hf

@[nc 2000]
theorem map_range {n} (hn : Runs .nc C n) {f : α → ℕ → β}
    (hf : ∀ {δ : Type u} {D : Ctx δ} {p}, Ext C D p → ∀ {i : δ → ℕ},
      Runs .nc D i → (∀ a, i a < n (p a)) →
      Runs m D (fun a => f (p a) (i a))) :
    Index m C (fun a => (List.range (n a)).map (f a)) :=
  (range (m := .nc) hn).map_modes fun e _ hi hb =>
    hf e hi (fun a => List.mem_range.mp (hb a))

/-- Flattening, given a common block size. -/
theorem flatMap {m'} (h : Index m' C w) {f : α → β → List γ}
    {k} (hk : Runs .nc C k)
    (hb : ∀ᶠ a in C.l, UniformBlocks (w a) (f a) (k a))
    (hf : ∀ {δ : Type u} {D : Ctx δ} {p}, Ext C D p → ∀ {b : δ → β},
      Runs m' D b → (∀ a, b a ∈ w (p a)) →
      Index m D (fun a => f (p a) (b a))) :
    Index m C (fun a => (w a).flatMap (f a)) := by
  let s := {a | UniformBlocks (w a) (f a) (k a)}
  apply of_subtype (s := s) hb
  apply of_getElem
  · have hm : Runs .nc C (fun a => (w a).length * k a) := by nc [h.length]
    exact (hm.pull _).congr (Eventually.of_forall fun a => a.property.length.symm)
  intro δ D p e0 i hi hiw
  let q := fun a => (p a).val
  have e : Ext C D q := (Ext.pull _ _).trans e0
  have bl (a) : UniformBlocks (w (q a)) (f (q a)) (k (q a)) := (p a).property
  have hv := (h.lift e).getElem (by nc) (fun a => (bl a).div_lt (hiw a))
  have hr := hf e hv (fun _ => List.getElem_mem _)
  exact (hr.getElem (by nc) (fun a => (bl a).mod_lt (hiw a))).congr
    (Eventually.of_forall fun a => ((bl a).getElem (hiw a)).symm)

@[nc]
theorem flatMap_fit (h : Index m C w) {f : α → β → List γ} {g : α → β → γ}
    {k} (hk : Runs .nc C k)
    (hf : ∀ {δ : Type u} {D : Ctx δ} {p}, Ext C D p → ∀ {b : δ → β},
      Runs m D b → (∀ a, b a ∈ w (p a)) →
      Index m D (fun a => NC.fit (k (p a)) (g (p a) (b a)) (f (p a) (b a)))) :
    Index m C (fun a => (w a).flatMap
      (fun b => NC.fit (k a) (g a b) (f a b))) :=
  h.flatMap hk (Eventually.of_forall fun _ _ _ => length_fit ..) hf

@[nc 2000]
theorem flatMap_range_fit {n} (hn : Runs .nc C n)
    {f : α → ℕ → List β} {g : α → ℕ → β} {k} (hk : Runs .nc C k)
    (hf : ∀ {δ : Type u} {D : Ctx δ} {p}, Ext C D p → ∀ {i : δ → ℕ},
      Runs .nc D i → (∀ a, i a < n (p a)) →
      Index m D (fun a => NC.fit (k (p a)) (g (p a) (i a)) (f (p a) (i a)))) :
    Index m C (fun a => (List.range (n a)).flatMap
      (fun i => NC.fit (k a) (g a i) (f a i))) :=
  (range (m := .nc) hn).flatMap hk (Eventually.of_forall fun _ _ _ => length_fit ..)
    fun e _ hi hb => hf e hi (fun a => List.mem_range.mp (hb a))

@[nc]
theorem flatten_replicate (h : Index m C w) {n} (hn : Runs .nc C n) :
    Index m C (fun a => (List.replicate (n a) (w a)).flatten) := by
  have t : Index m C (fun a =>
      (List.replicate (n a) true).flatMap fun _ => w a) :=
    (replicate (m := .nc) hn (.const true)).flatMap h.length
      (Eventually.of_forall fun _ _ _ => rfl) fun e _ _ _ => h.lift e
  simpa only [List.flatMap_replicate] using t

@[nc]
theorem flatMap_replicate (h : Index m C w) {f : α → β → γ}
    {k} (hk : Runs .nc C k)
    (hf : ∀ {δ : Type u} {D : Ctx δ} {p}, Ext C D p → ∀ {b : δ → β},
      Runs m D b → (∀ a, b a ∈ w (p a)) →
      Runs m D (fun a => f (p a) (b a))) :
    Index m C (fun a => (w a).flatMap (fun b => List.replicate (k a) (f a b))) :=
  h.flatMap hk (Eventually.of_forall fun _ _ _ => List.length_replicate)
    fun e _ hb hm => replicate (hk.lift e) (hf e hb hm)

/-- Like `flatMap`, but here it suffices to index each block in NC
given NC access to its parameter (an element of the outer word).
Useful when substituting into a rate-generated word. -/
theorem flatMap_nc (h : Index m C w) {f : α → β → List γ}
    {k} (hk : Runs .nc C k)
    (hb : ∀ᶠ a in C.l, UniformBlocks (w a) (f a) (k a))
    (hf : ∀ {δ : Type u} {D : Ctx δ} {p}, Ext C D p → ∀ {b : δ → β},
      Runs .nc D b → (∀ a, b a ∈ w (p a)) →
      Index .nc D (fun a => f (p a) (b a))) :
    Index m C (fun a => (w a).flatMap (f a)) := by
  apply h.flatMap hk hb
  intro δ D p e b hr hm
  refine supply hr ((hk.lift e).congr ?_)
    (hf (e.trans (.more _)) Runs.extra hm)
  exact (e.tendsto.eventually hb).mono fun a ha => (ha _ (hm a)).symm

end OAI.MathematicalPhysics.NewtonianGravity.NC.Index
