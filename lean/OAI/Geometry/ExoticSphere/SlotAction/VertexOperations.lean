import OAI.Geometry.ExoticSphere.SlotAction.SlotOperations

/-!
A vertex operation consists of an optional vertex input and an ordered word of band inputs in each
slot.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace SlotAction
open Incidence Manifold.TorusGluing
open OAI.CategoryTheory.DG (DisjointSupports SubstitutionSystem SubstitutionMap)

inductive VertexColor (signed : Bool) (v : Set Seam)
  | band
  | vertex (i : Seam) (hi : i ∈ v)
deriving DecidableEq

abbrev SignedColor := VertexColor true Set.univ

abbrev vertex (i : Seam) : SignedColor := .vertex i trivial

variable {σ σ' : Bool} {v v' : Set Seam}
  {I J K : Type}

def VertexColor.color : VertexColor σ v → Color
  | band => .band
  | vertex i _ => .vertex i

abbrev VertexColor.slots (b : VertexColor σ v) := SlotAction.slots b.color

@[ext] structure VertexOperation (a : I → VertexColor σ v) (b : VertexColor σ v) where
  /-- Vertex input. -/
  vertexInput : Option I
  /-- Band inputs. -/
  bandWord : Slot → Word I
  core {i} : vertexInput = some i → a i = b ∧ b ≠ .band
  band {s i t} : (i, t) ∈ bandWord s → a i = .band ∧ s ∈ b.slots ∧ (σ = false → t = 1)
  nodup (s) : LinearWord (bandWord s)
  unique {s s' i t t'} : (i, t) ∈ bandWord s → (i, t') ∈ bandWord s' → s = s'

variable {a : I → VertexColor σ v} {b : VertexColor σ v}
  {z : J → VertexColor σ v} {w : K → VertexColor σ v}

namespace VertexOperation

variable (q : VertexOperation a b)

def used : Set I :=
  {i | q.vertexInput = some i ∨ ∃ s t, (i,t) ∈ q.bandWord s}

theorem used_vertexInput {i : I} (h : q.vertexInput = some i) : i ∈ q.used := Or.inl h

theorem used_bandWord {s i t} (h : (i, t) ∈ q.bandWord s) : i ∈ q.used :=
  Or.inr ⟨s, t, h⟩

theorem ne_band {s i t} (h : (i, t) ∈ q.bandWord s) : q.vertexInput ≠ some i := by
  intro k
  exact (q.core k).2 ((q.core k).1.symm.trans (q.band h).1)

theorem vertexInput_none (hb : b = .band) : q.vertexInput = none := by
  cases e : q.vertexInput
  · rfl
  · exact ((q.core e).2 hb).elim

theorem out {s} (h : s ∉ b.slots) : q.bandWord s = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  rintro ⟨_, _⟩ k
  exact h (q.band k).2.1

theorem at_zero (hb : b = .band) {s i t} (h : (i, t) ∈ q.bandWord s) : s = 0 := by
  subst b; exact (q.band h).2.1

section sub

variable (f : ∀ i, VertexOperation z (a i))

def substitutedVertex := q.vertexInput.bind (fun i => (f i).vertexInput)

def base (s : Slot) := q.vertexInput.elim [] fun i => (f i).bandWord s

def substituteBands (s : Slot) := relabel (q.bandWord s) fun i => (f i).bandWord 0

def substitutedBands (s : Slot) := q.base f s ++ q.substituteBands f s

private theorem vertex_sub {j} (h : q.substitutedVertex f = some j) : z j = b ∧ b ≠ .band := by
  obtain ⟨i, hi, k⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨((f i).core k).1.trans (q.core hi).1, (q.core hi).2⟩

theorem mem_base {s j t} : (j, t) ∈ q.base f s ↔
    ∃ i, q.vertexInput = some i ∧ (j, t) ∈ (f i).bandWord s := by
  unfold base; cases q.vertexInput <;> simp

theorem mem_substituteBands {s j t} : (j, t) ∈ q.substituteBands f s ↔
    ∃ i u, (i, u) ∈ q.bandWord s ∧ ∃ l, (j, l) ∈ (f i).bandWord 0 ∧ u*l = t :=
  mem_relabel ..

private theorem band_sub {s j t} (h : (j, t) ∈ q.substitutedBands f s) :
    z j = .band ∧ s ∈ b.slots ∧ (σ = false → t = 1) := by
  rcases List.mem_append.mp h with hb|hc

  · obtain ⟨i, hi, k⟩ := (q.mem_base f).mp hb
    rw [← (q.core hi).1]
    exact (f i).band k
  · obtain ⟨i, u, hi, l, k, rfl⟩ := (q.mem_substituteBands f).mp hc
    exact ⟨((f i).band k).1, (q.band hi).2.1, fun e => by
      rw [(q.band hi).2.2 e, ((f i).band k).2.2 e, TorusMatrix.left_one]⟩

variable (hf : DisjointSupports fun i => (f i).used)
include hf

private theorem sep_base {s s' j t t'}
    (hb : (j, t) ∈ q.base f s) (hc : (j, t') ∈ q.substituteBands f s') : False := by
  obtain ⟨i, hi, k⟩ := (q.mem_base f).mp hb
  obtain ⟨i', u, hi', _, k', _⟩ := (q.mem_substituteBands f).mp hc
  obtain rfl := hf ((f i).used_bandWord k) ((f i').used_bandWord k')
  exact q.ne_band hi' hi

private theorem nodup_sub (s) : LinearWord (q.substitutedBands f s) := by
  apply linear_append
  · unfold base
    cases q.vertexInput with
    | none => simp [LinearWord]
    | some i => exact (f i).nodup s
  · exact linear_relabel _ _ (q.nodup s) (fun i => (f i).nodup 0)
      (fun i i' _ _ _ h k => hf ((f i).used_bandWord h) ((f i').used_bandWord k))
  · exact fun _ _ _ => q.sep_base f hf

private theorem newunique {s s' j t t'}
    (h : (j, t) ∈ q.substitutedBands f s) (k : (j, t') ∈ q.substitutedBands f s') : s = s' := by
  rcases List.mem_append.mp h with h|h <;> rcases List.mem_append.mp k with k|k
  · obtain ⟨i, hi, h⟩ := (q.mem_base f).mp h
    obtain ⟨i', hi', k⟩ := (q.mem_base f).mp k
    obtain rfl := Option.some.inj (hi.symm.trans hi')
    exact (f i).unique h k
  · exact (q.sep_base f hf h k).elim
  · exact (q.sep_base f hf k h).elim
  · obtain ⟨i, _, hi, _, hi₁, _⟩ := (q.mem_substituteBands f).mp h
    obtain ⟨i', _, hi', _, hi₁', _⟩ := (q.mem_substituteBands f).mp k
    obtain rfl := hf ((f i).used_bandWord hi₁) ((f i').used_bandWord hi₁')
    exact q.unique hi hi'

def sub : VertexOperation z b where
  vertexInput := q.substitutedVertex f
  bandWord := q.substitutedBands f
  core := q.vertex_sub f
  band := q.band_sub f
  nodup := q.nodup_sub f hf
  unique := q.newunique f hf

theorem vertexInput_sub :
    (q.sub f hf).vertexInput = q.vertexInput.bind (fun i => (f i).vertexInput) := rfl

theorem bandWord_sub (s) : (q.sub f hf).bandWord s =
    (q.vertexInput.elim [] fun i => (f i).bandWord s) ++
      relabel (q.bandWord s) (fun i => (f i).bandWord 0) := rfl

theorem used_sub : (q.sub f hf).used = {j | ∃ i ∈ q.used, j ∈ (f i).used} := by
  ext j
  change (q.substitutedVertex f = some j ∨ ∃ s t, (j, t) ∈ q.substitutedBands f s) ↔ _
  constructor
  · rintro (h|⟨s,t,h⟩)
    · obtain ⟨i, hi, k⟩ := Option.bind_eq_some_iff.mp h
      exact ⟨i, q.used_vertexInput hi, (f i).used_vertexInput k⟩
    rcases List.mem_append.mp h with h|h
    · obtain ⟨i, hi, k⟩ := (q.mem_base f).mp h
      exact ⟨i, q.used_vertexInput hi, (f i).used_bandWord k⟩
    · obtain ⟨i, _, hi, _, k, _⟩ := (q.mem_substituteBands f).mp h
      exact ⟨i, q.used_bandWord hi, (f i).used_bandWord k⟩
  · rintro ⟨i,(hi|⟨s,u,hi⟩),hj⟩
    · rcases hj with hj|⟨s,t,k⟩
      · exact .inl (Option.bind_eq_some_iff.mpr ⟨i, hi, hj⟩)
      exact .inr ⟨s, t, List.mem_append.mpr (.inl ((q.mem_base f).mpr ⟨i, hi, k⟩))⟩
    have e := (q.band hi).1
    rcases hj with hj|⟨s',t,k⟩
    · exact (((f i).core hj).2 e).elim
    obtain rfl := (f i).at_zero e k
    exact .inr ⟨s, u*t, List.mem_append.mpr (.inr ((q.mem_substituteBands f).mpr ⟨i, u, hi, t, k,
            rfl⟩))⟩

theorem bandWord_sub_P (e : b = .band) (s) : (q.sub f hf).bandWord s =
    relabel (q.bandWord s) (fun i => (f i).bandWord 0) := by
  rw [bandWord_sub, q.vertexInput_none e]
  rfl

theorem sub_sub (g : ∀ j, VertexOperation w (z j)) (hg h) :
    (q.sub f hf).sub g hg = q.sub (fun i => (f i).sub g hg) h := by
  apply VertexOperation.ext
  · simp only [vertexInput_sub, Option.bind_assoc]
  funext s
  rw [bandWord_sub, vertexInput_sub, bandWord_sub, bandWord_sub, relabel_append, relabel_assoc]
  have e :
      relabel (q.bandWord s) (fun i => ((f i).sub g hg).bandWord 0) =
      relabel (q.bandWord s) (fun i => relabel ((f i).bandWord 0) (fun j => (g j).bandWord 0)) :=
    relabel_congr fun i _ k => (f i).bandWord_sub_P g hg (q.band k).1 _
  rw [e]
  cases q.vertexInput <;> simp [bandWord_sub]

end sub

def ascribe (d : VertexColor σ v) (e : b = d) : VertexOperation a d where
  vertexInput := q.vertexInput
  bandWord := q.bandWord
  core h := by rw [← e]; exact q.core h
  band h := by rw [← e]; exact q.band h
  nodup := q.nodup
  unique := q.unique

def vac (a : I → VertexColor σ v) (b : VertexColor σ v) : VertexOperation a b where
  vertexInput := none
  bandWord _ := []
  core := by simp
  band := by simp
  nodup := by simp [LinearWord]
  unique := by simp

theorem used_empty : q.used = ∅ ↔ q = vac a b := by
  constructor
  · intro e
    have n {i} (h : i ∈ q.used) : False := by rw [e] at h; exact h
    apply VertexOperation.ext
    · cases h : q.vertexInput
      · rfl
      · exact (n (q.used_vertexInput h)).elim
    funext s
    apply List.eq_nil_iff_forall_not_mem.mpr
    rintro ⟨_, _⟩ h
    exact n (q.used_bandWord h)
  · rintro rfl
    simp [used, vac]

def var (a : I → VertexColor σ v) (i : I) : VertexOperation a (a i) where
  vertexInput := if a i = .band then none else some i
  bandWord s := if a i = .band ∧ s = 0 then [(i, 1)] else []
  core := by
    intro j
    split <;> simp
    rintro rfl; exact ⟨rfl, by assumption⟩
  band := by
    intro s j t
    split
    · next e =>
      simp only [List.mem_singleton, Prod.mk.injEq]
      rintro ⟨rfl, rfl⟩
      rw [e.1, e.2]
      exact ⟨rfl, rfl, fun _ => rfl⟩
    · simp
  nodup s := by split <;> simp [LinearWord]
  unique := by
    intro s r j t u
    split
    · next e =>
      split
      · next e' => exact fun _ _ => e.2.trans e'.2.symm
      · simp
    · simp

theorem vertexInput_var (i : I) :
    (var a i).vertexInput = if a i = .band then none else some i := rfl

theorem bandWord_var (i : I) (s) :
    (var a i).bandWord s = if a i = .band ∧ s = 0 then [(i, 1)] else [] := rfl

theorem used_var (i : I) : (var a i).used = {i} := by
  ext j
  by_cases e : a i = .band <;> simp [used, vertexInput_var, bandWord_var, e, eq_comm]

theorem var_sub (i : I) (f : ∀ i, VertexOperation z (a i)) (hf) :
    (var a i).sub f hf = f i := by
  by_cases e : a i = .band
  · apply VertexOperation.ext
    · exact ((var a i).sub f hf).vertexInput_none e |>.trans ((f i).vertexInput_none e).symm
    funext s
    by_cases es : s = 0
    · simp only [bandWord_sub_P _ _ _ e, bandWord_var, ite_eq_left (And.intro e es), relabel_cons,
          twist_one,
        relabel_nil, List.append_nil]
      rw [es]
    have h : s ∉ (a i).slots := by rw [e]; exact es
    rw [out _ h, out _ h]
  apply VertexOperation.ext
  · simp [vertexInput_sub, vertexInput_var, e]
  funext s
  simp [bandWord_sub, vertexInput_var, bandWord_var, e]

theorem sub_vars (f : ∀ i, VertexOperation a (a i)) (hf)
    (h : ∀ i ∈ q.used, f i = var a i) :
    q.sub f hf = q := by
  have n {i} (e : q.vertexInput = some i) : a i ≠ .band := by
    rw [(q.core e).1]; exact (q.core e).2
  apply VertexOperation.ext
  · rw [vertexInput_sub]
    cases e : q.vertexInput
    · rfl
    · simp [h _ (q.used_vertexInput e), vertexInput_var, n e]
  funext s
  have k : relabel (q.bandWord s) (fun i => (f i).bandWord 0) = q.bandWord s := by
    apply relabel_id
    intro i t hi
    rw [h i (q.used_bandWord hi), bandWord_var, ite_eq_left ⟨(q.band hi).1, rfl⟩]
  rw [bandWord_sub, k]
  cases e : q.vertexInput
  · rfl
  · simp [h _ (q.used_vertexInput e), bandWord_var, n e]

end VertexOperation

instance : LinearGrammar (VertexColor σ v) where
  Op x := VertexOperation x.color
  used := VertexOperation.used
  var x := VertexOperation.var x.color
  sub := VertexOperation.sub
  ascribe := VertexOperation.ascribe
  vac x := VertexOperation.vac x.color
  used_var _ := VertexOperation.used_var
  used_sub := VertexOperation.used_sub
  var_sub := VertexOperation.var_sub
  sub_vars := VertexOperation.sub_vars
  sub_sub := VertexOperation.sub_sub
  ascribe_refl _ := rfl
  used_empty := VertexOperation.used_empty

instance : SubstitutionSystem (VertexColor σ v) := asGrammar _

namespace VertexColor

variable (h : σ ≤ σ') (hv : v ⊆ v')

def lift (_h : σ ≤ σ') (hv : v ⊆ v') : VertexColor σ v → VertexColor σ' v'
  | .band => .band
  | .vertex i hi => .vertex i (hv hi)

@[simp] theorem lift_eq_P : lift h hv b = .band ↔ b = .band := by
  cases b <;> simp [lift]

@[simp] theorem slots_lift : (lift h hv b).slots = b.slots := by cases b <;> rfl

end VertexColor

variable (h : σ ≤ σ') (hv : v ⊆ v')

def VertexOperation.lift (q : VertexOperation a b) :
    VertexOperation (fun i => VertexColor.lift h hv (a i)) (VertexColor.lift h hv b) where
  vertexInput := q.vertexInput
  bandWord := q.bandWord
  core e :=
    ⟨congrArg _ (q.core e).1, fun k => (q.core e).2 ((VertexColor.lift_eq_P h hv).mp k)⟩
  band := by
    intro s i t e
    obtain ⟨e₁, e₂, e₃⟩ := q.band e
    simp only [VertexColor.lift_eq_P, VertexColor.slots_lift]
    exact ⟨e₁, e₂, fun f => e₃ (le_bot_iff.mp (show σ ≤ false from le_trans h f.le))⟩
  nodup := q.nodup
  unique := q.unique

theorem VertexOperation.lift_var (i : I) :
    (VertexOperation.var a i).lift h hv = VertexOperation.var (fun i => VertexColor.lift h hv (a i))
      i := by
  apply VertexOperation.ext
  · simp [lift, vertexInput_var]
  · funext s; simp [lift, bandWord_var]

def VertexColor.changeOfColors : ChangeOfColors (VertexColor.lift h hv) where
  op := VertexOperation.lift h hv
  support _ := rfl
  variable_eq _ _ := VertexOperation.lift_var _ _ _
  substitution _ _ _ _ := rfl

def VertexColor.rename : SubstitutionMap (VertexColor.lift h hv) :=
  (VertexColor.changeOfColors h hv).rename

namespace VertexOperation

section
open OAI.CategoryTheory.DG (TermContext SubstitutionSystem)

variable {x y : TermContext (VertexColor σ v)}

theorem var_eq (i : x.Pos) :
    SubstitutionSystem.var x i = VertexOperation.var x.color i := rfl

theorem sub_eq (q : SubstitutionSystem.Term x b)
    (f : ∀ i, SubstitutionSystem.Term y (x.color i)) (hf) :
    SubstitutionSystem.sub q f hf = VertexOperation.sub (a := x.color) (z := y.color) q f hf := rfl

end

variable {x y : Inputs (VertexColor σ v)}

theorem var_eq' (i : x.ι) : LinearGrammar.var x i = VertexOperation.var x.color i := rfl

theorem sub_eq' (q : LinearGrammar.Op x b) (f : ∀ i, LinearGrammar.Op y (x.color i)) (hf) :
    LinearGrammar.sub q f hf = VertexOperation.sub (a := x.color) (z := y.color) q f hf := rfl

theorem vertexInput_ascribe (q : LinearGrammar.Op x b) (d : VertexColor σ v) (e : b = d) :
    (LinearGrammar.ascribe q d e).vertexInput = q.vertexInput := rfl

theorem bandWord_ascribe (q : LinearGrammar.Op x b) (d : VertexColor σ v) (e : b = d) :
    (LinearGrammar.ascribe q d e).bandWord = q.bandWord := rfl

end VertexOperation

end SlotAction

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace SlotAction
open Incidence Manifold.TorusGluing

def mirror (s : Slot) : TorusMatrix :=
  if s = 4 ∨ s = 5 then TorusMatrix.midpointReflection else TorusMatrix.swap

def bridge (i : Seam) (s : Slot) : TorusMatrix :=
  if lo s = i then 1 else mirror s

theorem mirror_square (s : Slot) : mirror s * mirror s = 1 := by
  unfold mirror; split <;> rfl

@[simp] theorem rev_mirror (s : Slot) : rev (mirror s) = true := by
  unfold mirror; split <;> rfl

theorem bridge_square (i : Seam) (s : Slot) :
    bridge i s * bridge i s = 1 := by
  unfold bridge; split
  · rfl
  · exact mirror_square s

@[simp] theorem bridge_low (s : Slot) : bridge (lo s) s = 1 := by simp [bridge]

@[simp] theorem bridge_high (s : Slot) :
    bridge (hi s) s = mirror s := by simp [bridge,(lo_lt s).ne]

variable {σ : Bool} {v : Set Seam} {b : VertexColor σ v} {I J : Type}

namespace VertexColor

def slotTurn : VertexColor σ v → Slot → TorusMatrix
  | .vertex i _, s => bridge i s
  | .band, _ => 1

@[simp] theorem color_eq_P : b.color = .band ↔ b = .band := by
  cases b <;> simp [color]

theorem slotTurn_of_vertices {i : Seam} (h : i ∈ vertices b.color) :
    b.slotTurn = bridge i := by
  cases b with
  | band => exact (show False from h).elim
  | vertex j hj =>
    rw [show i = j from h]
    rfl

end VertexColor

def wrap (t : TorusMatrix) (core fill : Word I) :=
  if rev t then twist t fill ++ core else core ++ twist t fill

@[simp] theorem wrap_empty (t : TorusMatrix) (w : Word I) :
    wrap t w [] = w := by simp [wrap]

theorem wrap_more (t : TorusMatrix) (w y z : Word I) :
    wrap t (wrap t w y) z = wrap t w (y ++ z) := by
  cases e : rev t <;> simp [wrap, e, twist_append, List.append_assoc]

theorem mem_wrap {t : TorusMatrix} {w y : Word I} {p} :
    p ∈ wrap t w y ↔ p ∈ w ∨ p ∈ twist t y := by
  unfold wrap; split <;> simp [or_comm]

theorem relabel_wrap (t : TorusMatrix) (w y : Word I) (f : I → Word J) :
    relabel (wrap t w y) f = wrap t (relabel w f) (relabel y f) := by
  cases e : rev t <;> simp [wrap, e, relabel_twist]

variable {a : I → VertexColor σ v} {z : J → VertexColor σ v}

namespace VertexOperation

variable (q : VertexOperation a b)

def branchWord : Word I := q.vertexInput.elim [] fun i => [(i, 1)]

def markedWord (s : Slot) : Word I :=
  if s ∈ b.slots then wrap (b.slotTurn s) q.branchWord (q.bandWord s)
  else []

theorem mem_branchWord {i t} : (i, t) ∈ q.branchWord ↔ q.vertexInput = some i ∧ t = 1 := by
  unfold branchWord; cases q.vertexInput <;> simp [eq_comm]

theorem mem_markedWord {s i t} : (i, t) ∈ q.markedWord s ↔
    s ∈ b.slots ∧
      ((q.vertexInput = some i ∧ t = 1) ∨ (∃ u, (i, u) ∈ q.bandWord s ∧ b.slotTurn s * u = t)) := by
  by_cases h : s ∈ b.slots <;> simp [markedWord, h, mem_wrap, q.mem_branchWord, mem_twist]

theorem branchWord_not {s t t' i} (h : (i, t) ∈ q.branchWord)
    (k : (i, t') ∈ twist (b.slotTurn s) (q.bandWord s)) : False := by
  obtain ⟨_, k', _⟩ := (mem_twist ..).mp k
  exact q.ne_band k' (q.mem_branchWord.mp h).1

private theorem linear_markedWord (s) : LinearWord (q.markedWord s) := by
  have ht : LinearWord q.branchWord := by
    unfold branchWord; cases q.vertexInput <;> simp [LinearWord]
  have hl := (linear_twist (b.slotTurn s) _).mpr (q.nodup s)
  unfold markedWord
  split
  · unfold wrap
    split
    · exact linear_append _ _ hl ht fun _ _ _ k h => q.branchWord_not h k
    · exact linear_append _ _ ht hl fun _ _ _ => q.branchWord_not
  · simp [LinearWord]

private theorem band_markedWord {i s t} (e : (a i).color = .band)
    (h : (i, t) ∈ q.markedWord s) : ∃ u, (i, u) ∈ q.bandWord s := by
  rcases (q.mem_markedWord.mp h).2 with ⟨h',_⟩|⟨u,k,_⟩
  · obtain ⟨e', ne⟩ := q.core h'
    exact (ne (e'.symm.trans (VertexColor.color_eq_P.mp e))).elim
  exact ⟨u, k⟩

private theorem fixed_markedWord {i s t} (e : (a i).color ≠ .band)
    (h : (i, t) ∈ q.markedWord s) : s ∈ (a i).slots ∧ t = 1 := by
  obtain ⟨hs, k⟩ := q.mem_markedWord.mp h
  rcases k with ⟨h',ht⟩|⟨_,k,_⟩
  · rw [(q.core h').1]; exact ⟨hs, ht⟩
  · exact (e (VertexColor.color_eq_P.mpr (q.band k).1)).elim

theorem uses_markedWord : uses q.markedWord = q.used := by
  ext i
  constructor
  · rintro ⟨_, _, h⟩
    rcases (q.mem_markedWord.mp h).2 with ⟨e,_⟩|⟨_,k,_⟩
    · exact q.used_vertexInput e
    · exact q.used_bandWord k
  · rintro (h|⟨s,u,k⟩)
    · obtain ⟨s, hs⟩ := slots_nonempty b.color
      exact ⟨s, 1, q.mem_markedWord.mpr ⟨hs, .inl ⟨h, rfl⟩⟩⟩
    exact ⟨s, _, q.mem_markedWord.mpr ⟨(q.band k).2.1, .inr ⟨_, k, rfl⟩⟩⟩

private theorem markedWord_vertices {i p} (h : i ∈ uses q.markedWord)
    (k : p ∈ vertices (a i).color) :
    p ∈ vertices b.color ∧ q.vertexInput = some i := by
  rw [q.uses_markedWord] at h
  rcases h with h|⟨_,_,m⟩
  · exact ⟨by simpa only [(q.core h).1] using k, h⟩
  · exact (vertices_nonP k (VertexColor.color_eq_P.mpr (q.band m).1)).elim

def includeColors : SlotOperation (fun i => (a i).color) b.color where
  slotWord := q.markedWord
  nodup := q.linear_markedWord
  dest h := (q.mem_markedWord.mp h).1
  band e h h' := by
    obtain ⟨_, k⟩ := q.band_markedWord e h
    obtain ⟨_, k'⟩ := q.band_markedWord e h'
    exact q.unique k k'
  fixed := q.fixed_markedWord
  core h := fun _ k => (q.markedWord_vertices h k).1
  low := by
    intro i s h k
    obtain ⟨ks, e⟩ := q.markedWord_vertices h k
    have hs : s ∈ b.slots := (slots_iff (vertices_nonP ks)).mpr (.inl ks)
    simp [markedWord, hs, VertexColor.slotTurn_of_vertices ks, wrap, branchWord, e]
  high := by
    intro i s h k
    obtain ⟨ks, e⟩ := q.markedWord_vertices h k
    have hs : s ∈ b.slots := (slots_iff (vertices_nonP ks)).mpr (.inr ks)
    rw [markedWord, ite_eq_left hs, VertexColor.slotTurn_of_vertices ks, bridge_high, wrap,
        ite_eq_left (rev_mirror s),
      branchWord, e]
    exact List.getLast?_eq_some_iff.mpr ⟨_, rfl⟩

theorem used_includeColors : q.includeColors.used = q.used := q.uses_markedWord

theorem slotWord_includeColors (s) (hs : s ∈ b.slots) :
    q.includeColors.slotWord s = wrap (b.slotTurn s) q.branchWord (q.bandWord s) :=
  ite_eq_left hs

theorem slotWord_includeColors_P (e : b = .band) : q.includeColors.slotWord 0 = q.bandWord 0 := by
  subst b
  rw [q.slotWord_includeColors 0 rfl]
  simp [VertexColor.slotTurn, wrap, branchWord, q.vertexInput_none rfl]

theorem includeColors_var (i : I) :
    (VertexOperation.var a i).includeColors = SlotOperation.var (fun i => (a i).color) i := by
  apply SlotOperation.ext; funext s
  by_cases hs : s ∈ (a i).slots
  · rw [SlotOperation.slotWord_var, ite_eq_left hs]
    by_cases e : a i = .band
    · rw [e] at hs
      obtain rfl : s = 0 := hs
      rw [slotWord_includeColors_P _ e, bandWord_var, ite_eq_left (And.intro e rfl)]
    rw [slotWord_includeColors _ s hs]
    simp [bandWord_var, branchWord, vertexInput_var, e]
  rw [SlotOperation.out _ hs, SlotOperation.out _ hs]

variable (f : ∀ i, VertexOperation z (a i))

private def substitutionWords (s : Slot) (i : I) : Word J :=
  (f i).includeColors.slotWord (port (a i).color s)

private theorem substituteBands_substitutionWords (s : Slot) :
    q.substituteBands f s = relabel (q.bandWord s) (substitutionWords f s) := by
  apply relabel_congr
  intro i t h
  unfold substitutionWords
  rw [port, ite_eq_left (VertexColor.color_eq_P.mpr (q.band h).1),
    (f i).slotWord_includeColors_P (q.band h).1]

private theorem branchWord_substitutionWords (hf) (s : Slot) (hs : s ∈ b.slots) :
    relabel q.branchWord (substitutionWords f s) = wrap (b.slotTurn s) (q.sub f hf).branchWord
      (q.base f s) := by
  simp only [branchWord, vertexInput_sub, base]
  cases e : q.vertexInput with
  | none => simp
  | some i =>
    simp only [Option.elim, Option.bind_some, relabel_cons, relabel_nil, List.append_nil, twist_one]
    change substitutionWords f s i = wrap _ (f i).branchWord ((f i).bandWord s)
    have hs' : s ∈ (a i).slots := by rw [(q.core e).1]; exact hs
    rw [substitutionWords, port_eq hs', (f i).slotWord_includeColors s hs', show (a i).slotTurn =
        b.slotTurn from
      congrArg _ (q.core e).1]

theorem includeColors_sub (hf) (hf') :
    (q.sub f hf).includeColors = q.includeColors.sub (fun i => (f i).includeColors) hf' := by
  apply SlotOperation.ext; funext s
  by_cases hs : s ∈ b.slots
  · rw [slotWord_includeColors _ _ hs, SlotOperation.slotWord_sub, q.slotWord_includeColors s hs]
    change wrap _ _ (q.base f s ++ q.substituteBands f s) =
      relabel (wrap _ _ _) (substitutionWords f s)
    rw [relabel_wrap, q.branchWord_substitutionWords f hf s hs, wrap_more,
        q.substituteBands_substitutionWords f s]
  rw [SlotOperation.out _ hs, SlotOperation.out _ hs]

end VertexOperation

def changeOfColorsIncludeColors (σ : Bool) (v : Set Seam) :
    ChangeOfColors (VertexColor.color (σ := σ) (v := v)) where
  op := VertexOperation.includeColors
  support := VertexOperation.used_includeColors
  variable_eq _ := VertexOperation.includeColors_var
  substitution := VertexOperation.includeColors_sub

def includeColors (σ : Bool) (v : Set Seam) := (changeOfColorsIncludeColors σ v).rename

end SlotAction

end

end OAI.Geometry.ExoticSphere
