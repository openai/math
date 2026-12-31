module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Holds
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DropBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.Profile.Mass

/-!
# Transitions between children

Assembly will use one broad hub at a time, with all child hubs. Here we
show that transitions among those are automatic: no choices, exact
commutation. The input laws needed for this are only the index laws on
the parent, even though a complete root system will ask for more.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open scoped Ac

variable {R : Arith}

theorem Node.Valid.mono {x : Node R} {r w} (h : x.Valid r w)
    {i j : Ix} (hi : 0 ≤ i) (hij : i ≤ j) : x.L i ≤ x.L j := by
  apply sup_eq_right.mp
  rw [← h.sup hi (hi.trans hij), sup_eq_right.mpr hij]

theorem Node.Valid.rational {x : Node R} {r w} (h : x.Valid r w)
    {i : Ix} (hi : 0 ≤ i) : x.X.Rational (x.L i) := by
  rw [← Arith.Bundle.d_ne_bot, show x.X.d (x.L i) = 0 from h.clear hi]
  exact EReal.zero_ne_bot

namespace Hub

theorem proj_epic (x : Hub R) (i) : (x.proj i).Epic :=
  x.X.dropProj_epic _

theorem projG_epic (x : Hub R) (i) : (x.projG i).Epic :=
  x.X.dropGen_epic _

variable {x : Hub R} {r w : ℝ} (h : x.toNode.Valid r w) {i j : Ix}

include h

theorem ker_projG (hi : 0 ≤ i) : (x.projG i).ker = x.L i :=
  (h.rational hi).ker_dropGen

theorem steps_proj (hi : 0 ≤ i) (K : Set GField) :
    x.Steps (x.child i) K i (x.proj i) where
  link :=
    { epic := x.proj_epic _
      ker := ker_projG h hi
      push _ := rfl }
  push _ _ := rfl

theorem proj_between (hi : 0 ≤ i) (hij : i ≤ j) :
    x.proj i ≫ₐ x.between i j = x.proj j := by
  have le : (x.proj i).ker ≤ (x.proj j).ker := by
    have hi' : (x.proj i).ker = x.X.sat (x.L i) := Sb.ker_proj _
    have hj' : (x.proj j).ker = x.X.sat (x.L j) := Sb.ker_proj _
    rw [hi', hj', (h.rational hi).sat_le_sat (h.rational (hi.trans hij))]
    exact h.mono hi hij
  have hex := (x.proj_epic i).exists_desc _ le
  rw [between, dite_eq_left hex]
  exact hex.choose_spec

theorem projG_between (hi : 0 ≤ i) (hij : i ≤ j) :
    x.projG i ≫ₐ (x.child i).X.map (x.child j).X (x.between i j) = x.projG j :=
  (x.X.map_seq (x.child i).X (x.child j).X (x.proj i) _).symm.trans
    (congrArg _ (proj_between h hi hij))

theorem between_self (hi : 0 ≤ i) : x.between i i = aid _ := by
  apply (x.proj_epic i).cancel.mp
  rw [proj_between h hi le_rfl, Mor.seq_aid]

theorem between_between {k : Ix} (hi : 0 ≤ i) (hij : i ≤ j) (hjk : j ≤ k) :
    x.between i j ≫ₐ x.between j k = x.between i k := by
  apply (x.proj_epic i).cancel.mp
  rw [← Mor.seq_assoc, proj_between h hi hij,
    proj_between h (hi.trans hij) hjk, proj_between h hi (hij.trans hjk)]

theorem steps_between {d : Ix} (hi : 0 ≤ i) (hd : 0 ≤ d) (hij : i + d = j) (K : Set GField) :
    (x.child i).Steps (x.child j) K d (x.between i j) := by
  have le : i ≤ j := hij ▸ le_add_of_nonneg_right hd
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · apply Mor.Epic.of_seq (f := x.proj i)
    rw [proj_between h hi le]
    exact x.proj_epic _
  · change _ = (x.projG i).push (x.L (i + d))
    rw [hij, ← ker_projG h (hi.trans le), ← projG_between h hi le, Mor.ker_seq,
      (x.projG_epic i).push_pull]
  · intro k _
    change Mor.push _ ((x.projG i).push (x.L (i + (d + k)))) = (x.projG j).push _
    rw [← Mor.seq_push, projG_between h hi le, ← add_assoc, hij]
  · intro F _ f
    change Mor.push _ ((x.projG i).push (x.slot F f)) = (x.projG j).push _
    rw [← Mor.seq_push, projG_between h hi le]

end Hub

/-!
## Rich hubs

All immediate children of a root work, or more generally an
acceptable target exists for each decrement.
-/

namespace Hub

/-- A scalar root hub. -/
structure Rooted (x : Hub R) (A : Palettes R) (K : Set GField) (r W : ℝ) : Prop where
  works : x.Works A K r W
  child {w i} : Hop W w i → (x.child i).Works A K r w

/-- Hops available, without requiring specific models for their targets. -/
structure Rich (x : Hub R) (A : Palettes R) (K : Set GField) (r w : ℝ) : Prop where
  works : x.Works A K r w
  step {v i} : Hop w v i → ∃ y f, x.Steps y K i f ∧ y.Works A K r v

variable {x : Hub R} {A : Palettes R} {K : Set GField} {r W w : ℝ}

theorem Rooted.rich (h : x.Rooted A K r W) : x.Rich A K r W :=
  ⟨h.works, fun hi => ⟨_, _, steps_proj h.works.toValid hi.nn K, h.child hi⟩⟩

theorem Rooted.child_rich (h : x.Rooted A K r W) {i} (hi : Hop W w i) :
    (x.child i).Rich A K r w :=
  ⟨h.child hi, fun hj => ⟨_, _, steps_between h.works.toValid hi.nn hj.nn rfl K,
    h.child (hi.trans hj)⟩⟩

/-- Joint rank in the fitting case. -/
theorem Rich.rank_joint (h : x.Rich A K r w) {i : Ix} (hi : 0 ≤ i)
    {F} (hF : F ∈ K) (f : Profile F.G) (hfit : i.degree + f.mass ≤ w) :
    R.rank (x.L i ⊔ x.slot F f).obj = r * (i.degree + f.mass) := by
  have hs : i.degree ≤ w := (le_add_of_nonneg_right f.mass_nonneg).trans hfit
  obtain ⟨y,g,hg,hy⟩ := h.step (Hop.of_le hi hs)
  have hp := hg.push hF f
  have he := x.X.epic_map y.X hg.link.epic
  have hr := (len R.G).sb_pull (x.X.map y.X g) (y.slot F f)
  rw [he.range, inf_top_eq, ← hp, Mor.pull_push, hp, hg.link.ker] at hr
  change R.rank (x.slot F f ⊔ x.L i).obj = R.rank _ + R.rank _ at hr
  rw [sup_comm, hr, (hy.active hF).slot_rank, h.works.rank_L hi,
    min_eq_right (le_sub_iff_add_le'.mpr hfit), min_eq_right hs, mul_add, add_comm]

end Hub

theorem Spindle.Valid.steps {s : Spindle R} {A K r} (h : s.Valid A K r)
    {w v i} (hi : Hop w v i) : (s.hub w).Steps (s.hub v) K i (s.rad w v i) :=
  ⟨h.shaft.link hi, h.push hi⟩

theorem Spindle.Valid.rich {s : Spindle R} {A K r} (h : s.Valid A K r)
    {w} (hw : 0 ≤ w) : (s.hub w).Rich A K r w :=
  ⟨h.holds hw, fun hi => ⟨_, _, h.steps hi, h.holds hi.tgt⟩⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
