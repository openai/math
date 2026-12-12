import OAI.Geometry.ExoticSphere.SlotAction.Colors
import OAI.Geometry.ExoticSphere.SlotAction.DecoratedWords
import OAI.Geometry.ExoticSphere.SlotAction.LinearGrammar

/-!
Slot words define a linear grammar for gluing band and vertex inputs.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace SlotAction

open Incidence Manifold.TorusGluing
open OAI.CategoryTheory.DG (DisjointSupports SubstitutionSystem)

variable {b : Color} {I J K : Type}

instance (b : Color) (s : Slot) : Decidable (s ∈ SlotAction.slots b) := by
  cases b with
  | band => exact inferInstanceAs (Decidable (s = 0))
  | vertex i => exact inferInstanceAs (Decidable (Incident i s))
  | ambient _ => exact isTrue trivial

theorem slots_nonempty (b : Color) : (SlotAction.slots b).Nonempty := by
  cases b with
  | band => exact ⟨0,rfl⟩
  | vertex i => exact touches_some i
  | ambient _ => exact ⟨0,trivial⟩

theorem vertices_nonempty (h : b ≠ .band) : (vertices b).Nonempty := by
  cases b with
  | band => exact (h rfl).elim
  | vertex i => exact ⟨i,rfl⟩
  | ambient c => exact ⟨lo 0,low_live 0 c⟩

def port (b : Color) (s : Slot) := if b = .band then 0 else s

theorem port_eq {s} (h : s ∈ SlotAction.slots b) : port b s = s := by
  unfold port; split
  · next e => subst b; exact (show s = 0 from h).symm
  · rfl

def uses (lane : Slot → Word I) : Set I :=
  {i | ∃ s t, (i,t) ∈ lane s}

@[ext] structure SlotOperation (a : I → Color) (b : Color) where
  slotWord (s : Slot) : Word I
  nodup (s) : LinearWord (slotWord s)
  dest {s i t} : (i, t) ∈ slotWord s → s ∈ SlotAction.slots b
  band {i s t r u} : a i = .band →
    (i, t) ∈ slotWord s → (i, u) ∈ slotWord r → s = r
  fixed {i s t} : a i ≠ .band → (i, t) ∈ slotWord s → s ∈ SlotAction.slots (a i) ∧ t = 1
  core {i} : i ∈ uses slotWord → vertices (a i) ⊆ vertices b
  low {i s} : i ∈ uses slotWord → lo s ∈ vertices (a i) →
    (slotWord s).head? = some (i, 1)
  high {i s} : i ∈ uses slotWord → hi s ∈ vertices (a i) →
    (slotWord s).getLast? = some (i, 1)

variable {a : I → Color} {z : J → Color} {y : K → Color}

namespace SlotOperation

variable (q : SlotOperation a b)

/-- Input support. -/
abbrev used := uses q.slotWord

theorem out {s} (h : s ∉ SlotAction.slots b) : q.slotWord s = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  rintro ⟨_, _⟩ k
  exact h (q.dest k)

theorem used_mem {i s t} (h : (i, t) ∈ q.slotWord s) : i ∈ q.used :=
  ⟨_, _, h⟩

theorem dest_nonP {i} (h : i ∈ q.used) (e : a i ≠ .band) : b ≠ .band := by
  obtain ⟨j, hj⟩ := vertices_nonempty e
  exact vertices_nonP (q.core h hj)

theorem source {i s t} (h : (i, t) ∈ q.slotWord s) : port (a i) s ∈ SlotAction.slots (a i) := by
  by_cases e : a i = .band
  · rw [e]; rfl
  rw [port, ite_eq_right e]
  exact (q.fixed e h).1

theorem member {i s} (e : a i ≠ .band) (h : i ∈ q.used) (hs : s ∈ SlotAction.slots (a i)) :
    (i, 1) ∈ q.slotWord s := by
  rcases (slots_iff e).mp hs with hl|hr
  · exact List.mem_of_mem_head? (q.low h hl)
  · exact List.mem_of_mem_getLast? (q.high h hr)

theorem port_use {i s} (h : i ∈ q.used) (hs : s ∈ SlotAction.slots (a i)) :
    ∃ r t, (i, t) ∈ q.slotWord r ∧ port (a i) r = s := by
  by_cases e : a i = .band
  · rw [e] at hs
    obtain ⟨r, t, ht⟩ := h
    exact ⟨r, t, ht, by rw [port, ite_eq_left e]; exact (show s = 0 from hs).symm⟩
  exact ⟨s, 1, q.member e h hs, port_eq hs⟩

theorem unique {i s r t u} (h : (i, t) ∈ q.slotWord s) (k : (i, u) ∈ q.slotWord r)
    (l : port (a i) s = port (a i) r) : s = r := by
  by_cases e : a i = .band
  · exact q.band e h k
  simpa [port, e] using l

theorem sole {i i' p} (h : i ∈ q.used) (h' : i' ∈ q.used)
    (e : p ∈ vertices (a i)) (e' : p ∈ vertices (a i')) : i = i' := by
  obtain ⟨s, hs⟩ := touches_some p
  rcases hs with rfl|rfl
  · exact congrArg Prod.fst (Option.some.inj ((q.low h e).symm.trans (q.low h' e')))
  · exact congrArg Prod.fst (Option.some.inj ((q.high h e).symm.trans (q.high h' e')))

section sub

variable (f : ∀ i, SlotOperation z (a i))

def substitutedWord (s : Slot) : Word J :=
  relabel (q.slotWord s) (fun i => (f i).slotWord (port (a i) s))

theorem mem_substitutedWord {s j u} : (j, u) ∈ q.substitutedWord f s ↔
    ∃ i t, (i, t) ∈ q.slotWord s ∧
      ∃ v, (j, v) ∈ (f i).slotWord (port (a i) s) ∧ t*v = u :=
  mem_relabel ..

theorem uses_substitutedWord {j} : j ∈ uses (q.substitutedWord f) ↔
    ∃ i ∈ q.used, j ∈ (f i).used := by
  constructor
  · rintro ⟨s, u, h⟩
    obtain ⟨i, _, hi, _, hj, _⟩ := (q.mem_substitutedWord f).mp h
    exact ⟨i, q.used_mem hi, (f i).used_mem hj⟩
  · rintro ⟨i, hi, s, v, hj⟩
    obtain ⟨r, t, hr, rfl⟩ := q.port_use hi ((f i).dest hj)
    exact ⟨r, t*v, (q.mem_substitutedWord f).mpr ⟨i, t, hr, v, hj, rfl⟩⟩

private theorem fixed_sub {s j u} (e : z j ≠ .band) (h : (j, u) ∈ q.substitutedWord f s) :
    s ∈ SlotAction.slots (z j) ∧ u = 1 := by
  obtain ⟨i, t, hi, v, hj, rfl⟩ := (q.mem_substitutedWord f).mp h
  have ei := (f i).dest_nonP ((f i).used_mem hj) e
  obtain ⟨-, rfl⟩ := q.fixed ei hi
  rw [port, ite_eq_right ei] at hj
  obtain ⟨l, rfl⟩ := (f i).fixed e hj
  exact ⟨l, TorusMatrix.left_one _⟩

private theorem validInput_sub {s j} (h : j ∈ uses (q.substitutedWord f))
    (e : lo s ∈ vertices (z j)) :
    (q.substitutedWord f s).head? = some (j, 1) := by
  obtain ⟨i, hi, hj⟩ := (q.uses_substitutedWord f).mp h
  have ei := (f i).core hj e
  obtain ⟨w, hw⟩ := List.head?_eq_some_iff.mp (q.low hi ei)
  obtain ⟨v, hv⟩ := List.head?_eq_some_iff.mp ((f i).low hj e)
  simp only [substitutedWord, hw, relabel_cons, twist_one]
  rw [show port (a i) s = s by rw [port, ite_eq_right (vertices_nonP ei)], hv]
  rfl

private theorem validOutput_sub {s j} (h : j ∈ uses (q.substitutedWord f))
    (e : hi s ∈ vertices (z j)) :
    (q.substitutedWord f s).getLast? = some (j, 1) := by
  obtain ⟨i, hi, hj⟩ := (q.uses_substitutedWord f).mp h
  have ei := (f i).core hj e
  obtain ⟨w, hw⟩ := List.getLast?_eq_some_iff.mp (q.high hi ei)
  obtain ⟨v, hv⟩ := List.getLast?_eq_some_iff.mp ((f i).high hj e)
  simp only [substitutedWord, hw, relabel_append, relabel_cons, relabel_nil, List.append_nil,
      twist_one]
  rw [show port (a i) s = s by rw [port, ite_eq_right (vertices_nonP ei)], hv, ← List.append_assoc]
  exact List.getLast?_eq_some_iff.mpr ⟨_, rfl⟩

variable (hf : DisjointSupports fun i => (f i).used)

def sub (hf : DisjointSupports fun i => (f i).used) : SlotOperation z b where
  slotWord := q.substitutedWord f
  nodup s :=
    linear_relabel _ _ (q.nodup s) (fun i => (f i).nodup _)
      (fun i i' _ _ _ h h' => hf ((f i).used_mem h) ((f i').used_mem h'))
  dest h := by
    obtain ⟨_, _, hi, _⟩ := (q.mem_substitutedWord f).mp h
    exact q.dest hi
  band e h h' := by
    obtain ⟨i, t, hi, v, hj, _⟩ := (q.mem_substitutedWord f).mp h
    obtain ⟨i', t', hi', v', hj', _⟩ := (q.mem_substitutedWord f).mp h'
    obtain rfl := hf ((f i).used_mem hj) ((f i').used_mem hj')
    exact q.unique hi hi' ((f i).band e hj hj')

  fixed := q.fixed_sub f
  core h := by
    obtain ⟨i, hi, hj⟩ := (q.uses_substitutedWord f).mp h
    exact ((f i).core hj).trans (q.core hi)
  low := q.validInput_sub f
  high := q.validOutput_sub f

theorem slotWord_sub (s) : (q.sub f hf).slotWord s =
    relabel (q.slotWord s) (fun i => (f i).slotWord (port (a i) s)) := rfl

theorem used_sub : (q.sub f hf).used = {j | ∃ i ∈ q.used, j ∈ (f i).used} :=
  Set.ext fun _ => q.uses_substitutedWord f

theorem sub_sub (g : ∀ j, SlotOperation y (z j)) (hg h) :
    (q.sub f hf).sub g hg = q.sub (fun i => (f i).sub g hg) h := by
  apply SlotOperation.ext; funext s
  rw [slotWord_sub, slotWord_sub, relabel_assoc, slotWord_sub]
  apply relabel_congr
  intro i t _
  rw [slotWord_sub]
  apply relabel_congr
  intro j u hj
  by_cases e : z j = .band
  · simp only [port, ite_eq_left e]
  · rw [show port (a i) s = s by
      rw [port, ite_eq_right ((f i).dest_nonP ((f i).used_mem hj) e)]]

end sub

def enlarge (c : Color) (dest : SlotAction.slots b ⊆ SlotAction.slots c)
    (core : vertices b ⊆ vertices c) : SlotOperation a c where
  slotWord := q.slotWord
  nodup := q.nodup
  dest h := dest (q.dest h)
  band := q.band
  fixed := q.fixed
  core h := (q.core h).trans core
  low := q.low
  high := q.high

def ascribe (c : Color) (e : b = c) : SlotOperation a c :=
  q.enlarge c (by rw [e]) (by rw [e])

def vac (a : I → Color) (b : Color) : SlotOperation a b where
  slotWord _ := []
  nodup := by simp [LinearWord]
  dest := by simp
  band := by simp
  fixed := by simp
  core := by simp [uses]
  low := by simp [uses]
  high := by simp [uses]

theorem used_empty : q.used = ∅ ↔ q = vac a b := by
  constructor
  · intro e
    apply SlotOperation.ext; funext s
    apply List.eq_nil_iff_forall_not_mem.mpr
    rintro ⟨_, _⟩ h
    have := q.used_mem h
    rw [e] at this
    exact this
  · rintro rfl
    simp [used, vac, uses]

section

variable (a) (i : I)

private def single (s : Slot) : Word I :=
  if s ∈ SlotAction.slots (a i) then [(i, 1)] else []

private theorem mem_single {s j t} :
    (j, t) ∈ single a i s ↔ s ∈ SlotAction.slots (a i) ∧ j = i ∧ t = 1 := by
  by_cases h : s ∈ SlotAction.slots (a i) <;> simp [single, h]

private theorem uses_single {j} : j ∈ uses (single a i) ↔ j = i := by
  constructor
  · rintro ⟨_, _, h⟩; exact ((mem_single a i).mp h).2.1
  · rintro rfl
    obtain ⟨s, h⟩ := slots_nonempty (a j)
    exact ⟨s, 1, (mem_single a j).mpr ⟨h, rfl, rfl⟩⟩

def var : SlotOperation a (a i) where
  slotWord := single a i
  nodup s := by unfold single; split <;> simp [LinearWord]
  dest h := ((mem_single a i).mp h).1
  band := by
    intro j s t r u e h k
    obtain ⟨hs, rfl, _⟩ := (mem_single _ _).mp h
    obtain ⟨hr, _⟩ := (mem_single _ _).mp k
    rw [e] at hs hr
    exact (show s = 0 from hs).trans (show r = 0 from hr).symm
  fixed _ h := by
    obtain ⟨hs, rfl, ht⟩ := (mem_single a i).mp h
    exact ⟨hs, ht⟩
  core h := by rw [(uses_single a i).mp h]
  low := by
    intro j s h k
    obtain rfl := (uses_single a i).mp h
    simp [single, (slots_iff (vertices_nonP k)).mpr (.inl k)]
  high := by
    intro j s h k
    obtain rfl := (uses_single a i).mp h
    simp [single, (slots_iff (vertices_nonP k)).mpr (.inr k)]

theorem slotWord_var (s) : (var a i).slotWord s =
    if s ∈ SlotAction.slots (a i) then [(i, 1)] else [] := rfl

theorem used_var : (var a i).used = {i} :=
  Set.ext fun _ => uses_single a i

theorem var_sub (f : ∀ j, SlotOperation z (a j)) (hf) : (var a i).sub f hf = f i := by
  apply SlotOperation.ext; funext s
  by_cases hs : s ∈ SlotAction.slots (a i)
  · simp [slotWord_sub, slotWord_var, hs, port_eq hs]
  rw [out _ hs, out _ hs]

end

theorem sub_vars (f : ∀ i, SlotOperation a (a i)) (hf)
    (h : ∀ i ∈ q.used, f i = var a i) :
    q.sub f hf = q := by
  apply SlotOperation.ext; funext s
  rw [slotWord_sub]
  apply relabel_id
  intro i t hi
  rw [h i (q.used_mem hi), slotWord_var, ite_eq_left (q.source hi)]

end SlotOperation

instance : LinearGrammar Color where
  Op x := SlotOperation x.color
  used := SlotOperation.used
  var x := SlotOperation.var x.color
  sub := SlotOperation.sub
  ascribe := SlotOperation.ascribe
  vac x := SlotOperation.vac x.color
  used_var _ := SlotOperation.used_var _
  used_sub := SlotOperation.used_sub
  var_sub := SlotOperation.var_sub _
  sub_vars := SlotOperation.sub_vars
  sub_sub := SlotOperation.sub_sub
  ascribe_refl _ := rfl
  used_empty := SlotOperation.used_empty

instance : SubstitutionSystem Color := asGrammar _

end SlotAction

end

end OAI.Geometry.ExoticSphere
