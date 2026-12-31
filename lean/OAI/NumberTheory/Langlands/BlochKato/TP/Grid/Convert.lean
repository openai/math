module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Setup
public import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Rotate
public import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Zone

/-!
# Converting a batch across a deleted edge
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Grid

open Function Filter Studio
open scoped ENNReal

variable {P S : Type} [AddCommGroup P] [AddCommGroup S] [Lattice P] [PartialOrder S] [Turn S]
variable {I : ℕ → Type}
variable {x : ℕ} {d : Plan P S I} {g : Mesh I P} {c : Plan P S (Expand g)}
variable {y : ℕ} {A B : Set Pair}

namespace Space

variable (s : Space P S)

def spin (x y : ℕ) (d : Plan P S I) (r : Air P S) (g : Mesh I P) :
    Plan P S (Expand g) :=
  fun n j ↦ s.rotate x y (r n) j.m (d n j.i)

abbrev net (x : ℕ) (d : Plan P S I) (r : Air P S) : Mesh I P :=
  s.mesh (s.widths x d) r

/-- Conversion at the critical viewing cost. -/
abbrev cv (x y : ℕ) (d : Plan P S I) (r : Air P S) :
    Plan P S (Expand (s.net x d r)) :=
  s.spin x y d r (s.net x d r)

/-- Coordinate changes are local to this edge. Also used with y=x. -/
abbrev Local (x y : ℕ) (d : Plan P S I) {g : Mesh I P} (c : Plan P S (Expand g)) :=
  ∀ᶠ n in Scale.uf.f, ∀ j, Around {x,y} (c n j) (d n j.i)

variable {s} {r : Air P S}

omit [Lattice P] [PartialOrder S] [Turn S] in
theorem Local.focus (hl : Local x y d c) (hd : Focused d) : Focused c := by
  obtain ⟨a,h⟩ := hd
  refine ⟨{x,y} ∪ a, ?_⟩
  filter_upwards [hl,h] with n hl h j
  exact (hl j).axes (by
      rw [Finset.coe_union, Finset.coe_insert, Finset.coe_singleton]
      exact Set.subset_union_left)
    ((h _).trans Finset.subset_union_right)

theorem View.good (v : s.View x d c) (ok : s.OK) (hd : s.Good d)
    (hp : s.Cheap x d g) (hl : Local x y d c) : s.Good c :=
  ok.slices_good hd v.slices (hl.focus hd.axes) hp

theorem View.links [IsOrderedAddMonoid P] (v : s.View x d c) (hl : Local x y d c) :
    ∀ᶠ n in Scale.uf.f, ∀ j, s.Link x y j.m (c n j) (d n j.i) := by
  filter_upwards [v.fresh, v.thin, v.slices, hl] with n f t sl a j
  exact ⟨a j, (sl j).rest, (t j).fresh.trans (f j).symm⟩

theorem spin_local : Local x y d (s.spin x y d r g) :=
  Eventually.of_forall fun _ _ ↦ rotate_around

theorem spin_zoned (h : Step x y A B) (hd : Zoned B d) :
    Zoned A (s.spin x y d r g) := by
  rw [h.eq] at hd
  refine Eventually.mono hd fun n hn j k hk ↦ ?_
  by_cases hw : k ∈ Pair.within {x,y}
  · exact rotate_in hw
  rw [spin, rotate_out hw]
  exact hn j.i k (by simp [hk,hw])

theorem spin_free (h : Step x y A B) (hd : Zoned A d) :
    Local x x d (s.spin x y d r g) := by
  refine Eventually.mono hd fun n hn j ↦ ?_
  rw [spin, rotate_free (read_zero_of (fun k hk ↦ hn _ k (h.fresh hk)))]
  exact slim_par.around (by simp)

theorem View.cv_exact (v : s.View x d (s.cv x y d r))
    [IsOrderedAddMonoid P] (ok : s.OK) : s.Exact x d (s.net x d r) :=
  ok.mesh_exact _ v.tall r

theorem View.cv_zone (v : s.View x d (s.cv x y d r))
    [IsOrderedAddMonoid P] (ok : s.OK) (h : Step x y A B) (hd : s.zone B I d) :
    s.zone A _ (s.cv x y d r) :=
  ⟨v.good ok hd.1 (v.cv_exact ok).cheap spin_local, spin_zoned h hd.2⟩

end Space

namespace System.OK

variable [IsOrderedAddMonoid P] [IsOrderedAddMonoid S]
variable {X : World P S} {U : System X} (ok : U.OK)
include ok

theorem spin (h : x ≠ y) (hI : ∀ n, Finite (I n)) (hd : X.s.Tall d) (w : RowsOf I ℝ) :
    ∀ᶠ r in fresh P S, U.Screen x d (X.s.spin x y d r (X.s.mesh w r)) := by
  filter_upwards [ok.setup hI x y w hd, X.s.fresh_tested hI x y d] with r setup tested
  exact setup _ (hd.mono fun n hn j ↦
    ⟨(ok.stage _).rotate_bridge h (hn _).1 (tested ..) (ok.space.mesh_ready j),
      Space.rotate_slim⟩)

theorem cv (h : x ≠ y) (hd : X.s.Good d) :
    ∀ᶠ r in fresh P S, U.Screen x d (X.s.cv x y d r) :=
  ok.spin h hd.finite hd.high _

end System.OK

end OAI.NumberTheory.Langlands.BlochKato.TP.Grid
