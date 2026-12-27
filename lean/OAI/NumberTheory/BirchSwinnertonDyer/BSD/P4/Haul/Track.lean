module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Safe
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RefinesPole.PlacePins


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Haul

open _root_.CategoryTheory CategoryTheory P2 SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log

variable {α β I : Type} {b : Budget α}

open Short

/-- Edge datum, positive thickness not required (even zero edge
is allowed). Compact family in the controlled sense. -/
@[ext] structure Track (b : Budget α) (I : Type) where
  x : I
  y : I
  ne : x ≠ y
  e : Cut (Ctrl b.u Seam)
  short : Seam.Short b.u e.val

namespace Track

variable (t : Track b I)

def cut : Cut (OTb b I) := seamCut t.x t.y t.e
def gate : Gate b I := .edge t.x t.y t.e
def ends : Set I := {t.x,t.y}
abbrev cuts := [t.cut]

lemma wf : t.gate.WF := ⟨t.ne,t.short⟩
@[simp] lemma x_mem : t.x ∈ t.ends := .inl rfl
@[simp] lemma y_mem : t.y ∈ t.ends := .inr rfl
lemma ends_cases {v : I} (hv : v ∈ t.ends) : v = t.x ∨ v = t.y := hv

@[simps]
def flip : Track b I where
  x := t.y
  y := t.x
  ne := t.ne.symm
  e := revCut t.e
  short := t.short.rev


@[simp] lemma cut_flip : t.flip.cut = t.cut := by simp [cut]
@[simp] lemma gate_flip : t.flip.gate = t.gate.rev := rfl
@[simp] lemma ends_flip : t.flip.ends = t.ends := by simp [ends, Set.pair_comm]
@[simp] lemma flip_flip : t.flip.flip = t := by apply Track.ext <;> simp

@[simps]
def pull (r : β → α) : Track (b.comp r) I where
  x := t.x
  y := t.y
  ne := t.ne
  e := t.e.onIndex r (.refl _)
  short := t.short.reindex r (.refl _)

lemma cut_pull (r : β → α) :
    (t.pull r).cut = (TMap.ofHom (Twist.reindexHom r (.refl _))).cut t.cut := by
  apply Subtype.ext
  simp [cut]
  rfl

lemma gate_pull (r : β → α) :
    (t.pull r).gate = t.gate.reindex r (.refl _) := rfl
@[simp] lemma ends_pull (r : β → α) : (t.pull r).ends = t.ends := rfl

end Track

abbrev Span (b : Budget α) := Cut (Ctrl b.u ℝ)

def arch (v : I) (s : Span b) : Cut (OTb b I) :=
  unaryCut v ((atlas (Ctrl b.u Pole)).cut false s)

namespace Track

variable (t : Track b I)

/-- Arch mark at one endpoint. -/
abbrev marked (v : I) (s : Span b) := [arch v s,t.cut]


lemma arch_rule (s : Span b) :
    ∃ d : Span b, FrameRule t.cut (arch t.x s) (arch t.y d) := by
  obtain ⟨d,h⟩ := RefinesPole.exists_costPin_ctrl Pole t.e (.of_edge t.short)
    (fun _ => .infinite ratInf) (.const ..) s
  exact ⟨d,.costPin t.ne h⟩

variable [Finite I] [LinearOrder I] {v u : I}

private lemma guard_x (s : Span b) (hu : u ∈ t.ends) :
    ∃ d : Span b, (Panel.ofList (t.marked t.x s)).Guard (arch u d) := by
  rcases t.ends_cases hu with rfl | rfl
  · exact ⟨s,Panel.guard_mem List.mem_cons_self⟩
  obtain ⟨d,h⟩ := t.arch_rule s
  exact ⟨d,(Panel.guard_rule h).subset (List.Perm.swap ..).subset⟩

lemma guard (hv : v ∈ t.ends) (s : Span b) (hu : u ∈ t.ends) :
    ∃ d : Span b, (Panel.ofList (t.marked v s)).Guard (arch u d) := by
  rcases t.ends_cases hv with rfl | rfl
  · exact guard_x t s hu
  · simpa only [marked,flip_x,cut_flip] using t.flip.guard_x s (by simpa)

omit [Finite I] [LinearOrder I] in
lemma contact (hv : v ∈ t.ends) (q : Cut (Ctrl b.u Pole)) :
    Contact t.cut (unaryCut v q) := by
  rcases t.ends_cases hv with rfl | rfl
  · exact .seam t.ne _ _
  rw [← t.cut_flip]
  exact .seam t.flip.ne _ _

lemma safe_pin (hv : v ∈ t.ends) (q : Cut (Ctrl b.u Pole)) :
    (Panel.ofList [unaryCut v q,t.cut]).Safe :=
  (Panel.safe_contact (t.contact hv q)).subperm (List.Perm.swap ..).subperm

lemma safe (hv : v ∈ t.ends) (s : Span b) : (Panel.ofList (t.marked v s)).Safe :=
  t.safe_pin hv _

end Track
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Haul
