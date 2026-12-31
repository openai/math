module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Mill

/-!
## Transfer of the Tate chaser grammar

The triviality of the transferred Rack is equivalent to:
* a condition on one transferred vertex tuple (product before
  transfer), evaluated from check/win conditions on its reps;
* in the Mill setting, the vanishing of grindstone length, assuming
  the kernel description at each stage.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open scoped ENNReal
open Point Filter

variable {V E : Type} {x y : E → V}
variable {I : Type} {src : I → Point} {u : Ultrafilter I} {s : I → ℝ≥0∞}
  {κ : I → Cardinal.{0}}

namespace Rack

section

variable {R : Type} [Ring R]
variable (D : Rack R x y)

def gains (i : V) : Submodule R (D.v i) :=
  LinearMap.range (D.vh i) ⊔ LinearMap.range (D.vs i)

def spent (i : E) : Submodule R (D.e i) :=
  LinearMap.range (D.el i) ⊔ LinearMap.range (D.er i) ⊔ LinearMap.range (D.ek i)

lemma mem_gains (i : V) (z : D.v i) :
    z ∈ D.gains i ↔ ∃ h s, z = D.vh i h + D.vs i s := by
  rw [gains, Submodule.mem_sup]
  constructor
  · rintro ⟨_, ⟨h, rfl⟩, _, ⟨s, rfl⟩, rfl⟩
    exact ⟨h, s, rfl⟩
  · rintro ⟨h, s, rfl⟩
    exact ⟨_, ⟨h, rfl⟩, _, ⟨s, rfl⟩, rfl⟩

lemma mem_spent (i : E) (z : D.e i) :
    z ∈ D.spent i ↔ ∃ l r k, z = D.el i l + D.er i r + D.ek i k := by
  simp only [spent, Submodule.mem_sup]
  constructor
  · rintro ⟨_, ⟨_, ⟨l, rfl⟩, _, ⟨r, rfl⟩, rfl⟩, _, ⟨k, rfl⟩, rfl⟩
    exact ⟨l, r, k, rfl⟩
  · rintro ⟨l, r, k, rfl⟩
    exact ⟨_, ⟨_, ⟨l, rfl⟩, _, ⟨r, rfl⟩, rfl⟩, _, ⟨k, rfl⟩, rfl⟩

def Win (a : ∀ i, D.v i) : Prop :=
  ∀ i, a i ∈ D.gains i

def Check (a : ∀ i, D.v i) : Prop :=
  ∀ i : E, D.evy i (a (y i)) - D.evx i (a (x i)) ∈ D.spent i

lemma trivial_iff : D.Trivial ↔ ∀ a, D.Check a → D.Win a := by
  simp only [Trivial, Check, Win, mem_spent, mem_gains]

end

variable (P : Transfer src u s κ) (D : ∀ i, Rack (src i).R x y)

lemma transfer_gains (j : V) :
    (P.rack D).gains j = P.submodule (fun i => (D i).gains j) := by
  unfold gains
  rw [P.submodule_sup, P.submodule_range, P.submodule_range]; rfl

lemma transfer_spent (j : E) :
    (P.rack D).spent j = P.submodule (fun i => (D i).spent j) := by
  unfold spent
  rw [P.submodule_sup, P.submodule_sup, P.submodule_range, P.submodule_range, P.submodule_range]
  rfl

def unpack : P.Obj (fun i => ∀ j, (D i).v j) →ₗ[P.target.R] (∀ j, (P.rack D).v j) :=
  LinearMap.pi fun j => P.lin (fun _ => LinearMap.proj j)

lemma rep_unpack (a : P.Obj (fun i => ∀ j, (D i).v j)) (j : V) :
    ∀ᶠ ω in P.env, P.rep (unpack P D a j) ω = P.rep a ω j :=
  P.rep_lin (X := fun i => ∀ j, (D i).v j) (Y := fun i => (D i).v j) (fun _ => LinearMap.proj j) a

lemma surjective_unpack [Finite V] : Function.Surjective (unpack P D) := by
  classical
  cases nonempty_fintype V
  intro a
  let f (j : V) : P.Obj (fun i => ∀ j, (D i).v j) :=
    P.lin (fun i => LinearMap.single (src i).R (fun j => (D i).v j) j) (a j)
  refine ⟨∑ j, f j, ?_⟩
  rw [map_sum]
  funext k
  rw [Finset.sum_apply, Finset.sum_eq_single k]
  · apply P.ext
    filter_upwards [rep_unpack P D (f k) k,
      P.rep_lin (fun i => LinearMap.single (src i).R (fun j => (D i).v j) k) (a k)] with _ h h'
    rw [h, show P.rep (f k) _ = _ from h']; simp
  · intro j _ ne
    apply P.ext
    filter_upwards [rep_unpack P D (f j) k,
      P.rep_lin (fun i => LinearMap.single (src i).R (fun j => (D i).v j) j) (a j),
      P.rep_zero (X := fun i => (D i).v k)] with _ h h' h0
    rw [h, show P.rep (f j) _ = _ from h', h0]
    simp [ne.symm]
  · simp

lemma win_unpack [Finite V] (a : P.Obj (fun i => ∀ j, (D i).v j)) :
    (P.rack D).Win (unpack P D a) ↔ ∀ᶠ ω in P.env, (D (P.idx ω)).Win (P.rep a ω) := by
  unfold Win
  rw [eventually_all]
  refine forall_congr' fun j => ?_
  rw [transfer_gains, P.mem_submodule]
  exact eventually_congr ((rep_unpack P D a j).mono fun ω h => by rw [h])

lemma check_unpack [Finite E] (a : P.Obj (fun i => ∀ j, (D i).v j)) :
    (P.rack D).Check (unpack P D a) ↔ ∀ᶠ ω in P.env, (D (P.idx ω)).Check (P.rep a ω) := by
  unfold Check
  rw [eventually_all]
  refine forall_congr' fun j => ?_
  rw [transfer_spent, P.mem_submodule]
  apply eventually_congr
  let v := unpack P D a
  filter_upwards [P.rep_lin (fun i => (D i).evx j) (v (x j)),
    P.rep_lin (fun i => (D i).evy j) (v (y j)),
    P.rep_sub ((P.rack D).evy j (v (y j))) ((P.rack D).evx j (v (x j))),
    rep_unpack P D a (x j), rep_unpack P D a (y j)]
    with ω hx hy h ex ey
  change P.rep ((P.rack D).evx j _) _ = _ at hx
  change P.rep ((P.rack D).evy j _) _ = _ at hy
  rw [h, hx, hy, ex, ey]

lemma transfer_trivial [Finite V] [Finite E] :
    (P.rack D).Trivial ↔ ∀ a : P.Obj (fun i => ∀ j, (D i).v j),
      (∀ᶠ ω in P.env, (D (P.idx ω)).Check (P.rep a ω)) →
      (∀ᶠ ω in P.env, (D (P.idx ω)).Win (P.rep a ω)) := by
  rw [trivial_iff, (surjective_unpack P D).forall]
  simp only [check_unpack, win_unpack]

end Rack

section Zero

variable (P : Transfer src u s κ)

lemma submodule_zero {X : I → Type}
    [∀ i, AddCommGroup (X i)] [∀ i, Module (src i).R (X i)]
    (A : ∀ i, Submodule (src i).R (X i)) :
    P.target.length (P.submodule A) = 0 ↔ P.submodule A = ⊥ := by
  constructor
  · intro h
    have lim := P.tendsto_submodule_length A
    rw [h] at lim
    simp only [length_submodule] at lim
    rw [← P.submodule_bot]
    refine le_antisymm (P.submodule_le_iff.mpr ?_) ?_
    · exact lim
    rw [P.submodule_bot]
    exact bot_le
  · intro h
    rw [h, length_bot]

lemma hilt_zero (D : ∀ i, Hilt (src i).R) :
    P.target.length (P.hilt D).K = 0 ↔
      ∀ a : P.Obj (fun i => (D i).A),
        (∀ᶠ ω in P.env, P.rep a ω ∈ (D (P.idx ω)).Z) →
        (∀ᶠ ω in P.env, (D (P.idx ω)).o (P.rep a ω) = 0) := by
  rw [P.hilt_K]
  refine (submodule_zero P (fun i => (D i).K)).trans ?_
  rw [← P.hilt_K, Hilt.K, ← le_bot_iff, Submodule.map_le_iff_le_comap, P.hilt_Z]
  change (P.submodule (fun i => (D i).Z) ≤
    LinearMap.ker (P.lin (fun i => (D i).o))) ↔ _
  rw [← P.submodule_ker]
  rfl

end Zero

namespace Mill

variable {R : Type} [Ring R] (M : Mill R x y)

/-- At Tate output we require both directions of the cut kernel. -/
def Clear (g : ∀ i, (M.t i).Cart) : Prop :=
  ∀ n i z, (M.cut g i).f n z = 0 ↔ z ∈ (M.rack n).gains i

lemma check_iff (n : ℕ) (g : ∀ i, (M.t i).Cart) (a : ∀ i, (M.A i).X n) :
    (M.rack n).Check a ↔ a ∈ ((M.blade g).stage n).Z := by
  rw [Hilt.mem_Z]
  constructor
  · intro h
    choose l r k e using (fun i => ((M.rack n).mem_spent i _).mp (h i))
    exact ⟨fun i => (l i, r i, k i), funext e⟩
  · rintro ⟨f, h⟩ i
    exact ((M.rack n).mem_spent i _).mpr ⟨(f i).1, (f i).2.1, (f i).2.2, congrFun h i⟩

lemma win_iff (n : ℕ) (g : ∀ i, (M.t i).Cart) (clear : M.Clear g) (a : ∀ i, (M.A i).X n) :
    (M.rack n).Win a ↔ ((M.blade g).stage n).o a = 0 :=
  ⟨fun h => funext fun i => (clear n i _).mpr (h i),
   fun h i => (clear n i _).mp (congrFun h i)⟩

lemma transfer_iff {A : Point} (P : Transfer (fun _ => A) u s κ) (k : I → ℕ)
    [Finite V] [Finite E]
    (M : Mill A.R x y) (g : ∀ i, (M.t i).Cart) (clear : M.Clear g) :
    (P.rack (fun i => M.rack (k i))).Trivial ↔
      P.target.length (P.grindstone (M.blade g) k).K = 0 := by
  rw [Rack.transfer_trivial, Transfer.grindstone, hilt_zero]
  refine forall_congr' fun a => imp_congr ?_ ?_
  · exact eventually_congr (Eventually.of_forall fun _ => M.check_iff _ g _)
  · exact eventually_congr (Eventually.of_forall fun _ => M.win_iff _ g clear _)

/-- The Mill with output slot the input one. -/
@[instance_reducible]
def unrestored : Mill R x y :=
  { M with t := M.v, out := fun _ => Stop.identity _ }

lemma clear_unrestored (g : ∀ i, (M.unrestored.t i).Cart) : M.unrestored.Clear g := by
  intro n i z
  rw [Rack.mem_gains]
  exact ((g i).step_zero z).trans (exists_congr fun _ => exists_congr fun _ => eq_comm)

lemma Primed.unrestored {M : Mill R x y} (h : M.Primed) : M.unrestored.Primed :=
  { h with t_cart := h.v_cart, out := fun _ => Stop.nat_identity }

end Mill
end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
