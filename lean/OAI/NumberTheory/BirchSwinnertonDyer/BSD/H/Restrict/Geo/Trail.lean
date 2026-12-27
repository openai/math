module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Geo.Junction
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Geo.Tiles

/-!
# Folding paths into chords
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Finset
open scoped Classical BigOperators

namespace BSD.H.Restrict.Geo

variable {ι : Type} {r : Round ι}

open P2 SharedCat Primary

/-! ## Running through finite linear orders -/

section
variable {α β : Type} [LinearOrder α]

def run (z : β) (f : α → β → β) (F : Finset α) : β :=
  (F.sort (· ≥ ·)).foldr f z

def Initial (F : Finset α) : Prop := ∀ ⦃i⦄, i ∈ F → ∀ ⦃j⦄, j < i → j ∈ F

variable (z : β) (f : α → β → β)

lemma run_empty : run z f ∅ = z := by simp [run]

lemma run_max {F i} (h : ∀ j ∈ F, j < i) :
    run z f (insert i F) = f i (run z f F) := by
  rw [run,sort_insert _ (fun j m ↦ (h j m).le) (fun m ↦ (h _ m).false)]
  rfl

lemma run_congr {g : α → β → β} {F} (h : ∀ i ∈ F, f i = g i) :
    run z f F = run z g F := by
  induction F using Finset.induction_on_max with
  | empty => rw [run_empty,run_empty]
  | insert i F hi ih =>
    rw [run_max _ _ hi,run_max _ _ hi,h i (mem_insert_self ..), ih]
    exact fun j m ↦ h j (mem_insert_of_mem m)

variable [Fintype α]

def past (i : α) : Finset α := {j | j < i}

@[simp] lemma mem_past {i j : α} : j ∈ past i ↔ j < i := by simp [past]

lemma initial_past (i : α) : Initial (past i) :=
  fun _ h _ l ↦ mem_past.mpr (l.trans (mem_past.mp h))

lemma initial_univ : Initial (univ : Finset α) := fun _ _ _ _ ↦ mem_univ _

lemma Initial.induct {motive : Finset α → Prop} {F} (h : Initial F)
    (empty : motive ∅) (step : ∀ i, motive (past i) → motive (insert i (past i))) :
    motive F := by
  induction F using Finset.induction_on_max with
  | empty => exact empty
  | insert i F hi ih =>
    have e : F = past i := by
      ext j; rw [mem_past]
      exact ⟨hi j,fun l ↦ (mem_insert.mp (h (mem_insert_self i F) l)).resolve_left l.ne⟩
    subst F
    exact step i (ih (initial_past i))

lemma run_step (i) : run z f (insert i (past i)) = f i (run z f (past i)) :=
  run_max z f (fun _ ↦ mem_past.mp)

lemma telescope (g : Finset α → ℝ) :
    ∑ i : α, (g (insert i (past i)) - g (past i)) = g univ - g ∅ := by
  suffices h : ∀ F, Initial F →
      ∑ i ∈ F, (g (insert i (past i)) - g (past i)) = g F - g ∅ from h _ initial_univ
  intro F hf
  refine hf.induct (motive:=fun F ↦ ∑ i ∈ F, (g (insert i (past i)) - g (past i)) = g F - g ∅) ?_ ?_
  · simp
  · intro i ih; rw [sum_insert (by simp),ih]; ring

end

namespace Mesh
variable [LinearOrder ι] [Fintype ι]

/-- Pixel with one command per axis. -/
@[ext]
structure Trail (M : Mesh r) where
  pixel : M.Pixel
  cmd : ∀ i, M.Cmd i

namespace Trail
variable {M : Mesh r}

def site (p : M.Trail) := M.site p.pixel

def OK (p : M.Trail) (s : Stage r) : Prop :=
  ∀ i, (p.cmd i).OK s (p.site i)

def Same (p q : M.Trail) (i : WithBot ι) : Prop := p.site i = q.site i ∧ p.cmd i = q.cmd i

/-- Compatible paths: at the first disagreement their steps separate. -/
def Pair (p q : M.Trail) : Prop :=
  ∀ i, (∀ l < i, p.Same q l) → ¬ p.Same q i →
    Cmd.Apart (p.cmd i) (q.cmd i) (p.site i) (q.site i)

lemma ext_same {p q : M.Trail} (h : ∀ i, p.Same q i) : p = q :=
  Trail.ext (M.pixel_ext (fun i ↦ (h i).1)) (funext fun i ↦ (h i).2)

lemma Same.symm {p q : M.Trail} {i} (h : p.Same q i) : q.Same p i :=
  ⟨h.1.symm,h.2.symm⟩

lemma Pair.symm {p q : M.Trail} (h : p.Pair q) : q.Pair p :=
  fun i e ne ↦ (h i (fun l hl ↦ (e l hl).symm) (fun x ↦ ne x.symm)).symm

variable {I : Ink ι} {X : Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable (p : M.Trail) (V : Venue r I X) (s : Stage r)

/-- Node of a trail after an initial segment. -/
def node :=
  run (Slab.root V) (fun i S ↦ S.step V s (p.site i) (p.cmd i))

def chord := (p.node V s univ).toChord

lemma node_empty : p.node V s ∅ = Slab.root V := run_empty ..

lemma node_step (i) :
    p.node V s (insert i (past i)) =
      (p.node V s (past i)).step V s (p.site i) (p.cmd i) := run_step ..

lemma node_congr {q : M.Trail} {t : Stage r} {F}
    (h : ∀ i ∈ F, p.Same q i) (he : ∀ i ∈ F, s.face i = t.face i) :
    p.node V s F = q.node V t F := by
  apply run_congr
  intro i m; funext S
  rw [(h i m).1,(h i m).2,S.step_congr V s (he i m)]

structure Sound (F : Finset (WithBot ι)) (S : Slab I X) : Prop where
  good : ⊥ ∈ F → S.Good V
  len : S.len = size (⊤:X) * ∏ i ∈ F, M.area s i
  lo (i) : S.frame.lo i = if i ∈ F then (p.cmd i).lo s (p.site i) else 0
  hi (i) : S.frame.hi i = if i ∈ F then (p.cmd i).hi s (p.site i) else 1
  box : ⊥ ∈ F → S.frame.B = Slab.box s (p.site ⊥) (p.cmd ⊥)
  paint (i : ι) : (i : WithBot ι) ∈ F → S.frame.P i = V.paint i (p.cmd i).label

lemma Sound.start {i} (h : p.Sound V s (past i) (p.node V s (past i))) :
    (p.node V s (past i)).Start V i := by
  cases i with
  | bot =>
    rw [show past (⊥ : WithBot ι) = ∅ by ext; simp, node_empty]
    rfl
  | coe i =>
    exact ⟨h.good (mem_past.mpr (WithBot.bot_lt_coe i)),
      by simpa using h.lo i, by simpa using h.hi i⟩

private lemma update {i} {S : Slab I X} (h : S.Start V i) :
    (S.step V s (p.site i) (p.cmd i)).frame.lo =
        Function.update S.frame.lo i ((p.cmd i).lo s (p.site i)) ∧
    (S.step V s (p.site i) (p.cmd i)).frame.hi =
        Function.update S.frame.hi i ((p.cmd i).hi s (p.site i)) := by
  cases i with
  | bot => change S = Slab.root V at h; subst S; exact ⟨rfl,rfl⟩
  | coe i => exact ⟨rfl,rfl⟩

variable {s} [CompleteSpace X]

lemma OK.sound {p : M.Trail} (hp : p.OK s) {F} (h : Initial F) :
    p.Sound V s F (p.node V s F) := by
  apply h.induct (motive:=fun F ↦ p.Sound V s F (p.node V s F))
  · rw [node_empty]
    constructor <;> simp [Slab.root,Chord.len,Frame.full]
  · intro i ih
    rw [node_step]
    have st := ih.start
    constructor
    · exact fun _ ↦ st.good (hp i)
    · rw [st.step_len (hp i), ih.len, prod_insert (by simp)]
      ring
    · intro j
      rw [(p.update V s st).1]
      obtain rfl|ne := eq_or_ne j i
      · simp
      · rw [Function.update_of_ne ne,ih.lo]; simp [ne]
    · intro j
      rw [(p.update V s st).2]
      obtain rfl|ne := eq_or_ne j i
      · simp
      · rw [Function.update_of_ne ne,ih.hi]; simp [ne]
    · intro _
      cases i
      · rfl
      · exact ih.box (mem_past.mpr (WithBot.bot_lt_coe _))
    · intro j m
      cases i with
      | bot => simp at m
      | coe i =>
        rw [Slab.step_coe]
        simp only [Frame.step]
        obtain rfl|ne := eq_or_ne j i
        · rw [Function.update_self]
        · rw [Function.update_of_ne ne,ih.paint]
          exact (mem_insert.mp m).resolve_left (by simpa using ne)

variable {p}

lemma OK.start (hp : p.OK s) (i) :
    (p.node V s (past i)).Start V i := (hp.sound V (initial_past i)).start

lemma OK.node_len_pos (hp : p.OK s) {F} (h : Initial F) :
    0 < (p.node V s F).len := by
  rw [(hp.sound V h).len]
  exact mul_pos V.good.mass (prod_pos (fun i _ ↦ M.area_pos ..))

lemma OK.le (hp : p.OK s) : (p.chord V s).base ≤ (p.chord V s).tip :=
  ((hp.sound V initial_univ).good (mem_univ _)).le

lemma OK.len (hp : p.OK s) :
    (p.chord V s).len = size (⊤:X) * M.vol s :=
  (hp.sound V initial_univ).len

lemma Pair.apart {q : M.Trail} (h : p.Pair q)
    (hp : p.OK s) (hq : q.OK s) (ne : p ≠ q) :
    (p.chord V s).Apart (q.chord V s) := by
  let R F := ¬ (∀ i ∈ F, p.Same q i) →
    (p.node V s F).Apart (q.node V s F).toChord
  suffices R univ from this (fun e ↦ ne (ext_same (fun i ↦ e i (mem_univ _))))
  refine initial_univ.induct (motive:=R) ?_ ?_
  · exact fun e ↦ (e (by simp)).elim
  · intro i ih e
    rw [p.node_step,q.node_step]
    by_cases x : ∀ j ∈ past i, p.Same q j
    · rw [← p.node_congr V s x (t:=s) (by simp)]
      exact (hp.start V i).apart (hp i)
        (h i (by simpa using x) (fun y ↦ e (by simp only [forall_mem_insert]; exact ⟨y,x⟩)))
    · have a := (hp.start V i).within (hp i)
      have b := (hq.start V i).within (hq i)
      exact Or.imp (fun r ↦ a.2.trans (r.trans b.1))
        (fun r ↦ b.2.trans (r.trans a.1)) (ih x)

/-- Normal steps always use the prescribed label. -/
def Targets (p : M.Trail) (L : ∀ i, Label r i) : Prop :=
  ∀ i k, p.cmd i = some k → k.label = L i

lemma OK.exchange (hp : p.OK s)
    {L : ∀ i, Label r i} (ht : p.Targets L)
    (P : I.Pattern) (hP : ∀ i, P i = V.paint i (some (L i)))
    (y : WithBot ι → ℝ) (hy : Cube y)
    (ey : ∀ i, y i = M.upper (p.pixel.1 i) * extent s i)
    {b c} (hb : M.Band b c p.pixel) :
    (p.chord V s).tip ≤ (p.chord V s).base ⊔
      V.g.jacket V.tint (band s (L ⊥) b c) P y := by
  let S := p.node V s univ
  have sm := hp.sound V initial_univ
  have g : S.Good V := sm.good (mem_univ _)
  obtain ⟨k,hk⟩ : ∃ k, p.cmd ⊥ = some k := by
    cases e : p.cmd ⊥ with
    | some k => exact ⟨_,rfl⟩
    | none =>
      have u := hp ⊥
      rw [e] at u
      exact (u rfl).elim
  have box : S.frame.B = M.column s (L ⊥) p.pixel.2 := by
    change (p.node V s univ).frame.B = _
    rw [sm.box (mem_univ _), hk, ← ht ⊥ k hk]
    rfl
  have exch : S.frame.roof V ≤
      S.frame.rim V ⊔ V.g.jacket V.tint S.frame.B P y := by
    apply g.frame.exchange P hy
    · change (p.node V s univ).frame.hi ⊥ ≤ _
      rw [sm.hi,_root_.ite_eq_left (mem_univ _), ey,hk]
      exact le_rfl
    · intro i
      unfold S
      rw [sm.paint i (mem_univ _),sm.lo,sm.hi,_root_.ite_eq_left (mem_univ _),
          _root_.ite_eq_left (mem_univ _),hP,ey]
      cases e : p.cmd (i:WithBot ι) with
      | some k =>
        rw [← ht i k e]
        exact Or.inl ⟨rfl,le_rfl⟩
      | none =>
        right
        refine ⟨fun c hc ↦ (V.inj hc i).ne (show none ≠ some (L i) by simp),?_⟩
        rw [Cmd.lo,Option.elim_none,sub_sub_cancel]
        exact le_rfl
  change S.tip ≤ _
  rw [g.tip]
  exact sup_le le_sup_left (exch.trans (sup_le_sup g.rim
    (V.good.jacket_le (by rfl) (box.le.trans (M.column_band s (L ⊥) hb))
      (M.band_placed ..).usable hy.1 le_rfl hy.2 (by simp))))

end Trail
end Mesh
end BSD.H.Restrict.Geo

end OAI.NumberTheory.BirchSwinnertonDyer
