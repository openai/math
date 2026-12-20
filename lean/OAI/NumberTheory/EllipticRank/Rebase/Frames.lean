module
public import OAI.NumberTheory.RankCircuits.HX.Leak

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096

open HX.Obj
variable {G : Scale} {κ : Sig G} {C : HX G κ} {o : Obs G}
variable {X Y Z X' Y' Z' : C.Obj}

/-- Relation for descent from `X` to `X'`. -/
abbrev Trace (X X' : C.Obj) := (X ×ₕ X').Sub

def Match (r : Trace X X') (x : X.El o) (x' : X'.El o) := x.pair x' ∈ₕ r

/-- Arrow preserves upper and lower bindings (given as domain and kernel). -/
def DomLower (f : X ⟶ₕ Y) (r : Trace X X') (s : Trace Y Y') :=
  f.image r.dom ≤ s.dom ∧ f.image r.ker ≤ s.ker

/-- Graph of partial map onto target. -/
structure Partial (r : Trace X X') : Prop where
  vert : r.vert = ⊥
  range : r.range = ⊤

/-- Relation exhibiting target as `U/L`. Functional, domain `U`,
onto target, kernel `L`. -/
structure Frames (r : Trace X X') (L U : X.Sub) : Prop extends Partial r where
  ker : r.ker = L
  dom : r.dom = U

/-- Arrow `f` descends to `f'`. -/
structure Sends (r : Trace X X') (s : Trace Y Y') (f : X ⟶ₕ Y) (f' : X' ⟶ₕ Y') : Prop where
  source : Partial r
  target : Partial s
  sends {o : Obs G} {x : X.El o} {x' : X'.El o} :
    Match r x x' → Match s (f x) (f' x')

variable {r : Trace X X'} {s : Trace Y Y'} {t : Trace Z Z'}
variable {L U : X.Sub} {K V : Y.Sub}
variable {f : X ⟶ₕ Y} {f' : X' ⟶ₕ Y'}

namespace Match
variable {x y : X.El o} {x' y' : X'.El o}
theorem zero : Match r (0 : X.El o) 0 := by simp [Match]
theorem add (h : Match r x x') (k : Match r y y') : Match r (x+y) (x'+y') :=
  by rw [Match,show (x+y).pair (x'+y') = x.pair x' + y.pair y' by ext <;> simp]; exact r.add_mem h k
theorem neg (h : Match r x x') : Match r (-x) (-x') :=
  by rw [Match,show (-x).pair (-x') = -(x.pair x') by ext <;> simp]; exact r.neg_mem h
theorem sub (h : Match r x x') (k : Match r y y') : Match r (x-y) (x'-y') := by
  simpa [sub_eq_add_neg] using h.add k.neg
theorem dom (h : Match r x x') : x ∈ₕ r.dom := Sub.mem_dom.mpr ⟨_,h⟩
theorem diff (h : Match r x x') (k : Match r y x') : x-y ∈ₕ r.ker :=
  Sub.mem_ker.mpr (show Match r (x-y) 0 by simpa using h.sub k)
end Match

namespace Partial
variable (h : Partial r)
include h

theorem lift (x' : X'.El o) : ∃ x, Match r x x' :=
  Sub.mem_range.mp (by simp [h.range])

theorem eq {x : X.El o} {x' y'} (m : Match r x x') (n : Match r x y') : x' = y' :=
  sub_eq_zero.mp <| Sub.mem_bot.mp <| h.vert.le <|
    Sub.mem_vert.mpr (show Match r 0 (x'-y') by simpa using m.sub n)

theorem frame : Frames r r.ker r.dom := ⟨h,rfl,rfl⟩

theorem pull_iff {x : X.El o} {x'} (m : Match r x x') (D : X'.Sub) :
    x ∈ₕ r.relPreimage D ↔ x' ∈ₕ D := by
  rw [Sub.mem_relPreimage]
  refine ⟨?_,fun k => ⟨_,k,m⟩⟩
  rintro ⟨y',k,e⟩
  rwa [h.eq m e]

end Partial

/-- Descend a subobject by relation. -/
def Trace.down (r : Trace X X') := r.relImage
@[legal] theorem Trace.legal_down : Legal (@Trace.down G κ C) := by unfold down; legal

theorem mem_down {x' : X'.El o} :
    x' ∈ₕ r.down U ↔ ∃ x ∈ₕ U, Match r x x' := Sub.mem_relImage

theorem Match.down {x : X.El o} {x'} (m : Match r x x') (a : x ∈ₕ U) : x' ∈ₕ r.down U :=
  mem_down.mpr ⟨_,a,m⟩

theorem down_mono (r : Trace X X') : Monotone r.down := by
  intro _ _ h _ _ k
  obtain ⟨_,l,m⟩ := mem_down.mp k
  exact m.down (h l)

namespace Frames
theorem of_match
    (uniq : ∀ {x : X.El ⊤} {x' y'}, Match r x x' → Match r x y' → x' = y')
    (lift : ∀ x' : X'.El ⊤, ∃ x, Match r x x')
    (lower : ∀ x : X.El ⊤, Match r x 0 ↔ x ∈ₕ L)
    (upper : ∀ x : X.El ⊤, (∃ x', Match r x x') ↔ x ∈ₕ U) :
    Frames r L U := by
  refine ⟨⟨?_,?_⟩,Sub.ext (fun x => Sub.mem_ker.trans (lower x)),
    Sub.ext (fun x => Sub.mem_dom.trans (upper x))⟩
  · ext x
    rw [Sub.mem_vert,Sub.mem_bot]
    exact ⟨fun h => uniq h Match.zero, by rintro rfl; exact Match.zero⟩
  · ext x
    exact iff_of_true (Sub.mem_range.mpr (lift x)) (by simp)

variable (h : Frames r L U)
include h

theorem lower {x : X.El o} : Match r x 0 ↔ x ∈ₕ L :=
  by rw [← h.ker]; exact Sub.mem_ker.symm

theorem upper {x : X.El o} {x'} (m : Match r x x') : x ∈ₕ U :=
  by rw [← h.dom]; exact m.dom

theorem post {x : X.El o} (a : x ∈ₕ U) : ∃ x', Match r x x' :=
  Sub.mem_dom.mp (h.dom.ge a)

theorem lower_iff {x : X.El o} {x'} (m : Match r x x') : x ∈ₕ L ↔ x' = 0 :=
  ⟨fun a => h.eq m (h.lower.mpr a),by rintro rfl; exact h.lower.mp m⟩

theorem down : r.down U = ⊤ := by
  apply top_unique
  intro _ x _
  obtain ⟨_,m⟩ := h.lift x
  exact m.down (h.upper m)

theorem down_iff {x : X.El o} {x'} (m : Match r x x') (D : X.Sub) :
    x' ∈ₕ r.down D ↔ x ∈ₕ D ⊔ L := by
  rw [mem_down,Sub.mem_sup]
  constructor
  · rintro ⟨y,k,j⟩
    exact ⟨_,k,_,h.ker.le (m.diff j), by abel⟩
  · rintro ⟨y,k,l,a,rfl⟩
    exact ⟨_,k,by simpa using m.sub (h.lower.mpr a)⟩

theorem dim_down (D : X.Sub) :
    (r.down D).dim = (D ⊓ U).dim - (D ⊓ L).dim := by
  let t := r ⊓ D.prod ⊤
  have k : t.ker = D ⊓ L := by
    ext; rw [← h.ker]; simp [t,and_comm]
  have d : t.dom = D ⊓ U := by
    ext; rw [← h.dom]; simp [t,Sub.mem_dom,and_comm]
  have v : t.vert = ⊥ := by
    rw [← h.vert]
    ext; simp [t]
  have g := t.dim_vert_add_dom.trans t.dim_ker_add_range.symm
  rw [v,d,k,Sub.dim_bot] at g
  change t.range.dim = _
  linarith

theorem dim : X'.dim = U.dim - L.dim := by
  have g := r.dim_vert_add_dom.trans r.dim_ker_add_range.symm
  rw [h.vert,h.range,h.dom,h.ker,Sub.dim_bot,Sub.dim_top] at g
  linarith

end Frames

end OAI.NumberTheory.RankCircuits.Square
