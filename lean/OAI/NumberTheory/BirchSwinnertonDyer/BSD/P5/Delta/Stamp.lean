module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Drive
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Bell

/-!
# Sharp stamps and pairs
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta

open _root_.CategoryTheory CategoryTheory P2 P3.Stars P4

variable {s : Setting} {i j : ℝ} {I : Finset ℝ}

/-- Choose a coefficient at the root (or none). -/
abbrev Stamp := Option ℝ

@[instance_reducible] def Stamp.mark (root : ℝ) : Stamp → Motif
  | none => .stripe
  | some c => .lead root c

@[instance_reducible] def Stamp.label (s : Setting) : Stamp → Wrd Unit
  | none => 1
  | some c => .ins (.plus s.Y) () c

/-- Interaction with added spectators, possibly carrying the coefficient. -/
def Stamp.Plus (root : ℝ) (J : Finset ℝ) (q : Motif) : Stamp → Prop
  | none => q.Fits J
  | some c => q = .lead root c

namespace Venue
variable (S : Venue s.k) (p : Stamp)

abbrev book := S.base.tag (p.label s)
lemma book_valid : (S.book p).Valid s.C := S.valid.tag _

@[instance_reducible] def badge : Blank S.scene (p.mark S.root) where
  fits := by cases p; exact True.intro; exact S.root_mem
  dress := ((S.book p).wire s.C).dressB s.v (0:ℤ) S.rim
  valid := (S.book_valid p).dressB ..
  support := S.lining_support
  cell := by cases p; exact S.lining_cell; exact S.coat_cell _

/-- Sector action on small band at this stamp. -/
abbrev sharp (h : S.Calm) : SectorProj S.face (S.badge p).raw :=
  (S.book_valid p).bandPrism h (0 : ℤ) S.rim

/-- Lifted coordinates at active axes, using matching absolute
windings. -/
def listen (r : s.k.Sky) (i : ℝ) : ℝ :=
  if i = S.root then 0
  else s.span i S.root (s.wind i S.root (S.wind i ()) r) r

lemma on_listen {σ} (a : IsSector S.face σ) :
    s.k.On S.face (S.listen ⁻¹' σ) := by
  constructor
  · have read (i) : Measurable (fun r => S.listen r i) := by
      unfold listen
      split
      · exact measurable_const
      exact ((s.k.measurable_val i).sub (s.k.measurable_val S.root)).add
        ((measurable_of_countable (fun z : ℤ => z * s.k.l)).comp
          ((s.wind _ _ _).measurable))
    induction a with
    | le => exact measurableSet_le ((read _).sub (read _)) measurable_const
    | inter _ _ x y => exact x.inter y
    | compl _ x => exact x.compl
    | empty => exact MeasurableSet.empty
  · intro x y e
    have eq i (hi : i ∈ S.face) : S.listen x i = S.listen y i := by
      unfold listen
      split; exact rfl
      unfold Setting.span
      rw [e i hi,e _ S.root_mem,
        Setting.Uses.wind hi S.root_mem _ (show Set.EqOn x y S.face from fun _ h => e _ h)]
    exact a.congr_mem fun i hi j hj => by rw [eq i hi,eq j hj]

variable {S}

lemma Calm.small (h : S.Calm) (hi : S.Leaf i) :
    s.Small (S.wind i ()) := by
  obtain ⟨a,b,l,g⟩ := h i ((S.prim 0).mem_leaves.mpr hi)
  exact ⟨a,b,l,fun _ => g 1⟩

lemma Calm.wind (h : S.Calm) (hi : S.Leaf i) {r n} (m : s.k.Meets S.toAster n r) :
    s.wind i S.root (S.wind i ()) r = s.k.winding n r i S.root :=
  Setting.wind_match (h.small hi) (by
    unfold Setting.Match Setting.span
    rw [← Calendar.sub_time_abs]
    exact m i hi)

lemma Calm.read {σ r n} (h : S.Calm) (m : s.k.Meets S.toAster n r)
    (a : IsSector S.face σ) :
    S.listen r ∈ σ ↔ s.k.time n r ∈ σ := by
  have eq i (hi : i ∈ S.face) : S.listen r i = s.k.time n r i - s.k.time n r S.root := by
    by_cases e : i = S.root
    · simp [e,listen]
    rw [s.k.sub_time_abs,listen, ite_eq_right e,h.wind ⟨hi,e⟩ m]
    rfl
  exact a.congr_mem fun i hi j hj => by rw [eq i hi,eq j hj,sub_sub_sub_cancel_right]

end Venue

/-- A pair on which to vary just one window. -/
structure Duo (s : Setting) where
  leaf : ℝ
  root : ℝ
  first : leaf ∈ s.k.axes
  second : root ∈ s.k.axes
  ne : leaf ≠ root
  n : ℕ

namespace Duo

variable (d : Duo s)

abbrev face : Finset ℝ := {d.leaf,d.root}

@[instance_reducible] def pair (w : Window) : Venue s.k where
  face := d.face
  root := d.root
  root_mem := by simp [face]
  wind i _ := if i = d.leaf then w else 0
  n := d.n
  live := by simp [face,Set.insert_subset_iff,d.first,d.second]

lemma leaf_iff (w) : (d.pair w).Leaf i ↔ i = d.leaf := by
  simp [Aster.Leaf,pair,face]
  grind [d.ne]

lemma leaf_wind (w) : (d.pair w).wind d.leaf () = w := ite_eq_left rfl

lemma shrink {w v} (l : v ≤ w) : (d.pair w).Shrink (d.pair v) := by
  refine ⟨rfl,rfl,fun i h _ => ?_,rfl⟩
  obtain rfl := (d.leaf_iff _).mp h
  rw [leaf_wind,leaf_wind]
  exact l

variable (Y : Ground s) (h : Disjoint d.face Y.face)

abbrev withPair (h : Disjoint d.face Y.face) (w : Window) : Scene s :=
  (d.pair w).scene.plus Y h

lemma joint (w) : (d.pair w).scene.Joint Y (d.withPair Y h w) :=
  Scene.joint_plus ..

lemma inc {w v} (l : v ≤ w) : (d.withPair Y h w).Inc (d.withPair Y h v) :=
  (d.shrink l).inc.joint (d.joint ..) (d.joint ..)

end Duo

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
