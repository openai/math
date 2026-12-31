module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Wide
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Family.Axis
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Append

/-!
# A two-sided bandwidth budget for appending stock uniformly
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Family.World

open Oscillator Literal Filter

variable {p : ℕ} [Fact p.Prime] {N L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}
variable [Finite L] [∀ n, Finite (Ls n)]
variable {A : Family p N κ} {u v w : A.World}

variable {a b : ℝ} {S : A.Basket}

/-- Two-sided broad budget; at zero this is precisely `Wide`.
For each strict budget bound, the fee window is common across
scenes in a component (on a large set of components). -/
def Bandwidth (u v : A.World) (a : ℝ) : Prop :=
  ∀ z : ℝ, a < z → ∀ᶠ n in A.U, ∃ b : ℝ, ∀ i,
    Append (A.scene n i) (u.k n) (v.k n) ∧
    Bounded (A.scene n i) 1 (u.k n) (v.k n) b (b+z)

lemma Bandwidth.mono (h : u.Bandwidth v a) (k : a ≤ b) : u.Bandwidth v b :=
  fun _ hz => h _ (k.trans_lt hz)

lemma Bandwidth.le (h : u.Bandwidth v a) : u ≤ v :=
  let ⟨r⟩ := (inferInstance : Nonempty A.Route)
  (h _ (lt_add_one a)).mono fun n hh => (hh.choose_spec (r n)).2.sub

lemma Bandwidth.trans (h : u.Bandwidth v a) (k : v.Bandwidth w b) :
    u.Bandwidth w (a+b) := by
  intro z hz
  obtain ⟨x,ha,hx⟩ := exists_between (lt_sub_iff_add_lt.mpr hz)
  filter_upwards [h _ ha,k (z-x) (by linarith)] with _ ⟨c,h⟩ ⟨d,k⟩
  refine ⟨c+d,fun i => ?_⟩
  obtain ⟨ha,hc⟩ := h i
  obtain ⟨hb,hd⟩ := k i
  exact ⟨ha.trans hb hd.sub hd.source hd.target,(hc.trans hd).mono le_rfl (by linarith)⟩

lemma diag_bandwidth {v : ℕ → A.World}
    (h : ∀ z, a < z → ∀ᶠ i in atTop, u.Bandwidth (v i) z) :
    ∀ᶠ g in A.diagonal, u.Bandwidth (diag g v) a := by
  have mk : ∀ g, Monotone fun z => ∀ᶠ n in A.U, ∃ b : ℝ, ∀ i,
      Append (A.scene n i) (u.k n) ((diag g v).k n) ∧
      Bounded (A.scene n i) 1 (u.k n) ((diag g v).k n) b (b+z) := by
    intro _ _ _ hz h
    filter_upwards [h] with _ ⟨b,h⟩
    exact ⟨b,fun i => ⟨(h i).1,(h i).2.mono le_rfl (by gcongr)⟩⟩
  refine Vertical.World.eventually_gt mk ?_
  intro z hz
  obtain ⟨x,ha,hx⟩ := exists_between hz
  filter_upwards [diag_k v,eventually_slow ((h _ ha).mono fun _ h => h _ hx)]
    with g e h
  rwa [e]

/-- Paying for added stock, in all broad sections. -/
def Room (u : A.World) (S : A.Basket) (a : ℝ) : Prop :=
  ∀ r, (u.via r).Afford S a

lemma room_iff :
    u.Room S a ↔ ∀ z, a < z → ∀ᶠ n in A.U, ∀ i,
      Charge (A.scene n i) 1 (u.k n) (S n) z :=
  ⟨fun h z hz => uniform fun r => h r z hz,
   fun h r z hz => (h z hz).mono fun _ h => h (r _)⟩

lemma diag_room {v : ℕ → A.World} {S : ℕ → A.Basket}
    (h : ∀ᶠ i in atTop, (v i).Room (S i) a) :
    ∀ᶠ g in A.diagonal, (diag g v).Room (splice g S) a := by
  simp only [room_iff] at h ⊢
  refine Vertical.World.eventually_gt (fun _ _ _ hz h => h.mono fun _ h i => (h i).mono hz) ?_
  intro z hz
  filter_upwards [diag_k v,eventually_slow (h.mono fun _ h => h _ hz)] with _ e h
  rwa [e]

lemma splice_room {S : ℕ → A.Basket} (h : ∀ i, u.Room (S i) a) :
    ∃ g, Tendsto g A.U atTop ∧ u.Room (splice g S) a := by
  obtain ⟨g,t,k⟩ := (tendsto_slow.and (diag_room (.of_forall h))).exists
  rw [diag_const] at k
  exact ⟨_,t,k⟩

lemma Room.buy (h : u.Room S a)
    (hp : ∀ᶠ n in A.U, ∀ i, Program (A.scene n i) (u.k n) (S n)) :
    ∃ v, u.Bandwidth v a ∧ ∀ n, S n ⊆ (v.k n).stock := by
  obtain ⟨r⟩ := (inferInstance : Nonempty A.Route)
  refine ⟨⟨_, ((u.via r).add _ (h r).legal).good, u.safe⟩, ?_, fun _ => Set.subset_union_right⟩
  intro z hz
  filter_upwards [room_iff.mp h z hz,hp] with _ h hp
  exact ⟨0,by rw [zero_add]; exact fun i => ⟨.add (hp i),(h i).bounded⟩⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Family.World
