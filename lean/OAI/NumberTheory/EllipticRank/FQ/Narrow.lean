module
public import OAI.NumberTheory.EllipticRank.FQ.Qualified
public import OAI.NumberTheory.EllipticRank.FQ.ShelfSpace

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.FQ
open Gems OAI.NumberTheory.RankCircuits Flow
set_option synthInstance.maxSize 4096

/-- Certificate that a probe vocabulary uses not too many labels, each of bounded size.
Presented by a small-type index into probe labels, in lieu of cardinal lifts. -/
structure Spine {P : Ports} (book : P.Label → Prop) where
  Key : Type
  lab : Key → P.Label
  covers (x) : book x → x ∈ Set.range lab
  space : Space 6 Key
  val (i) : Space 6 (P.Val (lab i))

variable {P : Ports} {book : P.Label → Prop}

namespace Spine

variable (s : Spine book)

def dry (b : Clock.dry.Label → Prop) : Spine b where
  Key := Empty
  lab := Empty.elim
  covers x := x.elim
  space := Space.countable
  val i := i.elim

/-- Code for one read. Exact reads may just return fibers. -/
abbrev Line (Ω : Type) : Type :=
  ℝ × ((Ω → Set Ω) ⊕ Σ i, Ω → P.Val (s.lab i))

variable {Ω : Type}

theorem space_line [Finite Ω] : Space 7 (s.Line Ω) :=
  .prod .real (.sum .countable (.sigma (s.space.mono (by decide))
    (fun i => .arrow .countable (s.val i))))

def test : s.Line Ω → Test P Ω
  | ⟨d,.inl f⟩ => .exact d f
  | ⟨d,.inr ⟨i,f⟩⟩ => .probe d (s.lab i) f

def render (l : List (s.Line Ω)) : Test P Ω :=
  (l.map s.test).sum

theorem covers_read (r : Read P Ω) (q : Admits book r.band) :
    ∃ a, s.test a ≤ {r} ∧ {r} ≤ s.test a := by
  rcases r with ⟨d,A|p,f⟩
  · let g (x) := { y | f x = f y }
    change Ω → A at f
    refine ⟨⟨d,.inl g⟩, ?_, ?_⟩
    · change Test.exact d g ≤ (Test.exact d f : Test P _)
      refine Test.exact_le.mpr fun x y h => ?_
      unfold g
      rw [h.eq le_rfl]
    · change Test.exact d f ≤ (Test.exact d g : Test P _)
      refine Test.exact_le.mpr fun x y h => ?_
      exact show y ∈ g x from h.eq le_rfl ▸ (show y ∈ g y from rfl)
  · obtain ⟨i,rfl⟩ := s.covers p q
    exact ⟨⟨d,.inr ⟨i,f⟩⟩,le_rfl,le_rfl⟩

theorem covers_test (t : Test P Ω) (q : Qualified book t) :
    ∃ l, s.render l ≤ t ∧ t ≤ s.render l := by
  induction t using Test.induction with
  | zero => exact ⟨[], le_rfl, le_rfl⟩
  | step r t ih =>
    obtain ⟨qr,qt⟩ := Qualified.add_iff.mp q
    obtain ⟨a,L,M⟩ := s.covers_read r (qr r (by simp))
    obtain ⟨l,h,k⟩ := ih qt
    refine ⟨a::l, ?_⟩
    simpa [render] using And.intro (add_le_add L h) (add_le_add M k)

end Spine

variable {W : Type} {K : Clock} {b : Book K}

abbrev Spines (b : Book K) := (v : K.V) → Spine (b v)

namespace Spines

variable (α : W → Type) (s : Spines b)

def spine : (v : Option K.V) → Spine (admits b v)
  | none => Spine.dry _
  | some v => s v

abbrev Code : Type :=
  Σ (n : ℕ) (f : Fin n → W) (v : Option K.V),
    (Fin n → ℝ) × List ((s.spine v).Line (Ctx.ofFamily α f).Ω)

theorem space [∀ w, Finite (α w)] (hw : Space 6 W) : Space 7 (s.Code α) :=
  .sigma .countable fun _ =>
  .sigma (.arrow .countable hw) fun _ =>
  .sigma .countable fun v =>
  .prod (.arrow .countable .real) (s.spine v).space_line.list

def render : s.Code α → Query α K
  | ⟨_,f,v,d,l⟩ => ⟨.ofFamily α f, v, d, (s.spine v).render l⟩

variable {α}

section
variable (c : Ctx α) {n : ℕ} (a : Fin n ≃ c.I)

def index : Ctx.Reindex (.ofFamily α (c.slot ∘ a)) c :=
  let e := c.symbols.trans (Equiv.piCongrLeft' _ a.symm)
  ⟨a,e.symm,fun _ => rfl,fun i x => congrFun (e.apply_symm_apply x).symm i⟩

end

/-- Prices of qualified queries are covered by the narrow codes; use reindexing
and monotonicity. -/
theorem covers (q : Query α K) (h : Qualified (admits b q.v) q.t) :
    ∃ c, ∀ (p : Db α K), p.Invariant → p q = p (s.render α c) := by
  let a := (Fintype.equivFin q.c.I).symm
  let r := index q.c a
  obtain ⟨l,x,y⟩ := (s.spine q.v).covers_test (q.t.pull r.b) h.pull
  refine ⟨⟨_,q.c.slot ∘ a,q.v,q.s ∘ a,l⟩,fun p i => (i.reindex r q.v q.s q.t).symm.trans ?_⟩
  exact le_antisymm (i.mono _ _ (add_le_add le_rfl y)) (i.mono _ _ (add_le_add le_rfl x))

end Spines
