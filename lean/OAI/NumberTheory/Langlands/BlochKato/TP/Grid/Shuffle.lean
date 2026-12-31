module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Convert
public import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Beam

/-!
# Scatter-gather
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Grid

open Function Filter Studio
open scoped ENNReal


section

variable {I : ℕ → Type} {P : Type}

def scatter (g : Mesh I P) : Deck I (Expand g) P :=
  fun _ j ↦ ⟨{j.m}, fun _ ↦ some j.i⟩

open Classical in
def gather (g f : Mesh I P) : Deck (Expand g) I P :=
  fun n i ↦ ⟨f n i, fun m ↦ if h : m ∈ g n i then some ⟨i,m,h⟩ else none⟩

variable {Z : Type} {g : Mesh I P} {n : ℕ} {i : I n} {m : P}

theorem gather_mem (f : Mesh I P) (hm : m ∈ g n i) (a : Z) (w : Expand g n → Z) :
    (gather g f n i).pick m a w = w ⟨i,m,hm⟩ := by simp [Card.pick, gather, hm]

theorem gather_out (f : Mesh I P) (hm : m ∉ g n i) (a : Z) (w : Expand g n → Z) :
    (gather g f n i).pick m a w = a := by simp [Card.pick, gather, hm]

end

variable {P S : Type} [AddCommGroup P] [AddCommGroup S] [Lattice P] [PartialOrder S] [Turn S]
variable {I : ℕ → Type}
variable {x : ℕ} {d : Plan P S I} {g : Mesh I P} {c : Plan P S (Expand g)}
variable {y : ℕ}

namespace Space

/-- Cell twists linked to their parents. -/
structure Shuffle (s : Space P S) (x y : ℕ) (d : Plan P S I)
    {g : Mesh I P} (c : Plan P S (Expand g)) : Prop where
  links : ∀ᶠ n in Scale.uf.f, ∀ j, s.Link x y j.m (c n j) (d n j.i)
  widths : ∀ᶠ n in Scale.uf.f, ∀ j, s.bed.w (c n j) x = s.bed.pole j.m

variable {s : Space P S}

theorem Shuffle.scatter_paths (h : s.Shuffle x y d c) : s.Paths x y d c (scatter g) := by
  filter_upwards [h.links,h.widths] with n l w j
  refine ⟨critical_singleton (l j).agree.off.right (w j).symm, fun m hm ↦ ?_⟩
  obtain rfl := Finset.mem_singleton.mp hm
  exact (l j).symm

variable [IsOrderedAddMonoid P]

theorem Shuffle.gather_paths (h : s.Shuffle x y d c)
    {f} (hf : Nets f) (hp : s.Exact x d f) :
    s.Paths x y c d (gather g f) := by
  filter_upwards [h.links,hf,hp] with n l hf hp i
  refine ⟨⟨hf i, hp i⟩, fun m hm ↦ ?_⟩
  by_cases hk : m ∈ g n i
  · rw [gather_mem _ hk]
    exact l ⟨i,m,hk⟩
  rw [gather_out _ hk]
  exact link_par .refl (.refl ((hf i).nonneg m hm))

theorem View.shuffle (v : s.View x d c) (hl : Local x y d c) :
    s.Shuffle x y d c :=
  ⟨v.links hl, v.thin.mono fun _ h j ↦ (h j).width⟩

end Space

variable {X : World P S} {A : System X}
variable {z : A.ambient I} {w : A.ambient (Expand g)}

namespace System

omit [PartialOrder S] [Turn S] in
theorem echo_scatter :
    A.Echo x c (scatter g) z w ↔
      ∀ᶠ ω in X.T.env, ∀ j : Expand g (X.T.idx ω),
        X.T.rep w ω j - X.T.rep z ω j.i ∈ (A.stage _).ker x j.m (c _ j) := by
  simp [Echo, Model.Echo, scatter, Card.pick]

variable [IsOrderedAddMonoid P]

theorem Echo.to_gather (h : A.Echo x c (scatter g) z w) (hs : X.s.Shuffle x y d c) :
    A.Echo x d (gather g g) w z := by
  filter_upwards [echo_scatter.mp h,X.pull hs.links] with ω h l i m hm
  rw [gather_mem _ hm]
  exact Model.ker_mono _ (l ⟨i,m,hm⟩).agree
    (by simpa using Submodule.neg_mem _ (h ⟨i,m,hm⟩))

theorem Echo.to_scatter {f} (h : A.Echo x d (gather g f) w z)
    (hs : X.s.Shuffle x y d c) (hf : ∀ᶠ n in Scale.uf.f, ∀ i, g n i ⊆ f n i) :
    A.Echo x c (scatter g) z w := by
  rw [echo_scatter]
  filter_upwards [h,X.pull hs.links,X.pull hf] with ω h l hf j
  have hh := h j.i j.m (hf _ j.mem)
  rw [gather_mem _ j.mem] at hh
  exact Model.ker_mono _ (l j).agree.symm (by simpa using Submodule.neg_mem _ hh)

theorem beam_iff (v : X.s.View x d c) : A.Beam x z w ↔ A.Echo x c (scatter g) z w := by
  rw [echo_scatter]
  constructor
  · intro h
    filter_upwards [h,X.pull v.thin] with ω h t j
    exact Model.ker_mono _ (t j).fresh.symm (h j)
  intro h
  filter_upwards [h,X.pull v.thin] with ω h t j
  exact Model.ker_mono _ (t j).fresh (h j)

end System

namespace Gauge

variable {u : Gauge A} {D : Domain P S} [IsOrderedAddMonoid P]

theorem ClosedOn.beam (h : u.ClosedOn D x y) (hd : D I d) (hc : D (Expand g) c)
    (v : X.s.View x d c) (hl : Space.Local x y d c) (hp : X.s.Exact x d g)
    (hz : z ∈ A.w d) (hw : w ∈ A.w c) (b : A.Beam x z w) :
    z ∈ u.val d ↔ w ∈ u.val c := by
  have hs := v.shuffle hl
  have e := (System.beam_iff v).mp b
  exact ⟨fun h0 ↦ h hd hc hs.scatter_paths h0 hw e,
    fun h0 ↦ h hc hd (hs.gather_paths v.nets hp) h0 hz (e.to_gather hs)⟩

variable [IsOrderedAddMonoid S]

theorem RuleOn.closed (h : u.RuleOn D) (ok : A.OK)
    (tall : ∀ {I} {d : Plan P S I}, D I d → X.s.Tall d) (x : ℕ) :
    u.ClosedOn D x x := by
  intro I J d e hd he C hc z w hz hw b
  rw [Space.paths_diag] at hc
  exact h.read hd he hc hz hw (ok.read (tall hd) (tall he) hc (h.le hd hz) hw b)

omit [IsOrderedAddMonoid S] in
theorem Closed.rule (h : u.Closed) : u.Rule :=
  ⟨h.le, fun hd he _ _ hc _ _ hz hw b ↦
    h.reads _ _ hd he (Space.paths_diag.mpr hc) hz hw (b.echo he.high hc)⟩

end Gauge

end OAI.NumberTheory.Langlands.BlochKato.TP.Grid
