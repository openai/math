module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route.Layout
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Region
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.BasinBasic

/-!
# Grid for arithmetic routing

* Find an eligible layout away from any countable set.
* Supports and dormant chamber on layout.
* Mixed docking: all agree, but make computations transparent —
  triple scopes give `plate`, target gives `none`.
* Hence the zone growth predicates needed for positive stars.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route.Layout

open P4 Motion

variable {C : Context} {X : Finset ℝ}

variable {p : Layout}

def Viable (p : Layout) (C : Context) := C.Zone (p.zone Finset.univ)

lemma Viable.live (v : p.Viable C) (s) : C.Zone (p.zone s) :=
  Context.Zone.mono v (p.mono (Finset.subset_univ _))

lemma Viable.target (v : p.Viable C) : C.Zone p.X := v.live VX
lemma Viable.triple (v : p.Viable C) (j) : C.Zone (p.T j).all := v.live (Route.triple j)

lemma all_zone (p : Layout) : p.X ∪ p.zone aux = p.zone Finset.univ :=
  (p.split split_aux).union_eq

theorem fresh (hX : C.Zone X) {t : Set ℝ} (ht : t.Countable)
    {b ℓ} (hb : 0 < b) (hl : 0 < ℓ) (bw : ℝ) (k : ℤ) :
    ∃ p : Layout, p.X = X ∧ p.Viable C ∧
      Disjoint (p.zone aux) X ∧ Disjoint (p.zone aux : Set ℝ) t ∧
      ∀ j, Ready (p.T j) b ℓ bw k := by
  have chars : ¬ (C.model.axes \ (t ∪ X)).Countable := fun h =>
    C.model.not_countable_axes ((h.union (ht.union X.finite_toSet.countable)).mono
      (by exact fun _ x => or_iff_not_imp_right.mpr fun y => ⟨x,y⟩))
  obtain ⟨f,hf⟩ := Basin.increasing chars
  have d : Disjoint (X : Set ℝ) (Set.range (fun n => (f n).val)) := by
    rw [Set.disjoint_left]
    rintro _ hx ⟨i,rfl⟩; exact (f i).property.2 (.inr hx)
  obtain ⟨p,rfl,hp,hz⟩ := layout_away X hb hl bw k (fun i => (f i).val) hf d
  refine ⟨p,rfl,?_,Finset.disjoint_coe.mp (d.symm.mono_left hz),?_,hp⟩
  · rw [Viable,← all_zone]
    refine hX.union ⟨hz.trans ?_⟩
    rintro _ ⟨i,rfl⟩; exact (f i).property.1
  · refine .mono_left hz (Set.disjoint_left.mpr ?_)
    rintro _ ⟨i,rfl⟩ h; exact (f i).property.2 (.inl h)

/-- Choose value by presence of X, and whether size >1.
Defined to reduce in the auxiliary triple expressions.
-/
@[instance_reducible]
def select {α : Type*} (pure target mixed : α) (s : Scope) : α :=
  if .pos .x ∈ s then
    if s.card = 1 then target else mixed
  else pure

variable {s t : Scope}

lemma select_aux {α : Type*} (h : s ⊆ aux) (a b c : α) :
    select a b c s = a :=
  ite_eq_right (fun e => by simpa [aux] using h e)

lemma select_cases (s : Scope) :
    s = VX ∨ s ⊆ aux ∨
      ∀ {α : Type} (a b c : α), select a b c s = c := by
  by_cases h : .pos .x ∈ s
  · by_cases g : s.card = 1
    · exact .inl (Finset.eq_of_subset_of_card_le
        (Finset.singleton_subset_iff.mpr h) (by simp [g])).symm
    · exact .inr (.inr (fun _ _ _ => by rw [select,ite_eq_left h,ite_eq_right g]))
  · exact .inr (.inl (fun _ hx => Finset.mem_erase.mpr
      ⟨ne_of_mem_of_not_mem hx h, Finset.mem_univ _⟩))

def mixed (p : Layout) (i : Motion.Place) : Docking :=
  some (fun x => if x ∈ p.X then Dock.full else i.dock x)

@[instance_reducible]
def dial (p : Layout) (s : Scope) (i : Motion.Place) : Docking :=
  select (Docking.plate i) none (p.mixed i) s

lemma dial_aux (h : s ⊆ aux) (i) : p.dial s i = Docking.plate i := select_aux h ..

lemma dial_VX (p : Layout) (i) : p.dial VX i = none := rfl

lemma dial_mixed (p : Layout) (s : Scope) (i) :
    Set.EqOn (p.dial s i).dock (p.mixed i).dock (p.zone s) := by
  rcases select_cases s with rfl|h|h
  · intro x hx; exact (ite_eq_left (show x ∈ p.X from hx)).symm
  · rw [dial_aux h]
    intro x hx; exact (ite_eq_right (fun k => Finset.disjoint_left.mp (p.either h) k hx)).symm
  · rw [dial,h]
    exact fun _ _ => rfl

lemma dial_eq (p : Layout) (h : s ⊆ t) (i) :
    Set.EqOn (p.dial s i).dock (p.dial t i).dock (p.zone s) :=
  fun _ hx => (p.dial_mixed s i hx).trans (p.dial_mixed t i (p.mono h hx)).symm

/-- Active log cutoffs. `q` globally patched, zero on target. -/
@[instance_reducible]
def knobs (q : ℝ → ℝ) (s : Scope) :=
  select q (fun _ => 0) q s

lemma knobs_aux (q) (h : s ⊆ aux) : knobs q s = q := select_aux h ..

lemma knobs_eq {q} (hq : Set.EqOn q (fun _ => 0) p.X) (s) :
    Set.EqOn (knobs q s) q (p.zone s) := by
  rcases select_cases s with rfl|h|h
  · exact hq.symm
  · rw [knobs_aux q h]; exact fun _ _ => rfl
  · rw [knobs,h]; exact fun _ _ => rfl

namespace Viable
variable (v : p.Viable C)

@[instance_reducible]
def supp (v : p.Viable C) : Supports C.R.W.arch where
  S s := C.RS (p.zone s)
  mono := C.RS_mono.comp p.mono
  closed _ := C.RS_closed _
  comm h _ hx _ hy := (v.live _).RS_comm (v.live _) (p.separate h) hx hy

@[instance_reducible]
def chamber (v : p.Viable C) : Chamber C.R.W.arch Motion.Place.cost where
  toSupports := v.supp
  p s i := C.p (p.zone s) (p.dial s i).dock
  mem s i := (v.live s).p_mem _
  weight s := (v.live s).p_weight ..
  empty i := C.p_empty _
  target i := v.target.p_full
  union s t i := by
    rw [(v.live _).p_congr (p.dial_mixed s i),
      (v.live _).p_congr (p.dial_mixed t i),
      (v.live _).p_congr (p.dial_mixed (s ∪ t) i),
      (v.live s).p_mul (v.live t), p.zone_union]

lemma air_aux (h : s ⊆ aux) (i) :
    v.chamber.p s i = (v.live s).air.p i :=
  congrArg (fun k : Docking => C.p (p.zone s) k.dock) (dial_aux h i)

lemma pureGrow (h : s ⊆ t) (ht : t ⊆ aux) (q) :
    C.Grows (p.zone s) Docking.plate q (p.zone t) Docking.plate q (v.chamber.p (t \ s)) :=
  ⟨p.mono h,v.live t,fun _ _ _ => rfl,fun _ _ => rfl,fun i => by
    rw [← p.minus h]; exact v.air_aux (Finset.sdiff_subset.trans ht) i⟩

lemma mixedGrow {q} (hq : Set.EqOn q (fun _ => 0) p.X) (i : Motion.Place) (h : s ⊆ t) :
    C.Grows (p.zone s) (fun _ => p.dial s i) (knobs q s)
      (p.zone t) (fun _ => p.dial t i) (knobs q t)
      ((v.chamber.atIndex i).p (t \ s)) :=
  ⟨p.mono h,v.live t,fun _ => p.dial_eq h i,
   fun _ hx => (knobs_eq hq s hx).trans (knobs_eq hq t (p.mono h hx)).symm,
   fun _ => by
     rw [← p.minus h]
     exact (v.live _).p_congr (p.dial_eq Finset.sdiff_subset i)⟩

-- Auxiliary triple reductions.
lemma airBL (j : Tri) : v.chamber.p (VBL j) = (v.live (VBL j)).air.p := rfl
lemma airLC (j : Tri) : v.chamber.p (VLC j) = (v.live (VLC j)).air.p := rfl

end Viable
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route.Layout
