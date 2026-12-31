module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Corner.Window
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Stalk

/-!
# Corner: locality of beam identities

Probes track a window, label and local valuation data.
Approaching a germ means fine labels with phases tending to
the target on a wheel, Spots shrinking to the face. Depth stays within bound.

A local assertion (one that holds eventually) remains local nearby.
An assertion local at every ray point holds uniformly in phase, by compactness.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.Corner

open Filter Topology
variable {p : ℕ} [Fact p.Prime]

theorem p_one (p : ℕ) [Fact p.Prime] : 1 < (p:ℝ) :=
  Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt

theorem Fine_anti {m n : ℕ} (h : m ≤ n) {L : Label} (k : L.Fine n) : L.Fine m :=
  ⟨h.trans k.1, (Nat.cast_le.mpr h).trans k.2.1,
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) L.pos.le).trans k.2.2⟩

theorem eventually_face {x : Ray p} {U : Spot p} (h : x.face ∈ U) :
    ∀ᶠ y in 𝓝 x, y.face ∈ U := by
  obtain ⟨K,k⟩ := (Face.step_iff _).mp U.step
  filter_upwards [Ray.continuous_face.continuousAt.eventually (x.face.eventually_loc K)] with y hy
  exact (k hy).mpr h

structure Probe (p : ℕ) [Fact p.Prime] where
  U : Spot p
  face : Face p
  mem : face ∈ U
  Δ : ℝ
  W : Window (U.lens Δ)
  L : Label

namespace Probe
variable (T : Probe p)

def phase : Wheel p := ((-Real.log T.L.d : ℝ) : Wheel p)

def run : ScriptWord p →+* T.W.End := ScriptWord.localEval T.face T.W.P.run

abbrev Family := Intpt → T.W.V
abbrev Beam := T.W.Beam T.L

@[simp] theorem pen (i n) : T.run (ScriptWord.pen i n) = T.W.P.run i n :=
  ScriptWord.localEval_pen ..

theorem comm {s : Set ℕ} {i : ℕ} (hi : i ∉ s)
    {a} (ha : a ∈ ScriptWord.uses p s) :
    T.W.Commutes i (T.run a) := by
  classical
  intro r
  let B := Subring.centralizer ({T.W.P.run i r} : Set T.W.End)
  have h : ScriptWord.uses p s ≤ B.comap T.run := by
    apply ScriptWord.uses_le
    · intro U
      rw [Subring.mem_comap, run, ScriptWord.localEval_bit]
      split
      · exact one_mem B
      · exact zero_mem B
    intro j hj n
    rw [Subring.mem_comap,T.pen]
    rintro _ rfl
    exact T.W.j.commute (ne_of_mem_of_not_mem hj hi).symm _ _
  exact (h ha _ rfl).symm

end Probe

/-- Local filter: narrow face neighborhood, narrow phase neighborhood,
and high accuracy of beams. -/
def near (D : ℝ) (x : Ray p) : Filter (Probe p) where
  sets := {s | ∃ n, ∃ U : Spot p, x.face ∈ U ∧ ∃ I ∈ 𝓝 x.wheel,
    ∀ T : Probe p, T.Δ ≤ D → T.L.Fine n → T.U ≤ U → T.phase ∈ I → T ∈ s}
  univ_sets := ⟨0,⊤,trivial,Set.univ,univ_mem,fun _ _ _ _ _ => trivial⟩
  sets_of_superset := by
    rintro _ _ ⟨_,_,u,_,i,h⟩ k
    exact ⟨_,_,u,_,i, fun T d l v y => k (h T d l v y)⟩
  inter_sets := by
    rintro _ _ ⟨m,U,u,_,i,h⟩ ⟨n,V,v,_,j,k⟩
    exact ⟨max m n,U ⊓ V,⟨u,v⟩,_, inter_mem i j, fun T d l w y =>
      ⟨h T d (Fine_anti (le_max_left ..) l) (w.trans inf_le_left) y.1,
       k T d (Fine_anti (le_max_right ..) l) (w.trans inf_le_right) y.2⟩⟩

namespace near
variable (D : ℝ) (x : Ray p)

theorem depth : ∀ᶠ T in near D x, T.Δ ≤ D :=
  ⟨0,⊤,trivial,Set.univ,univ_mem,fun _ d _ _ _ => d⟩

theorem fine (n) : ∀ᶠ T in near D x, T.L.Fine n :=
  ⟨n,⊤,trivial,Set.univ,univ_mem,fun _ _ h _ _ => h⟩

theorem phase : Tendsto Probe.phase (near D x) (𝓝 x.wheel) :=
  fun _ h => ⟨0,⊤,trivial,_,h,fun _ _ _ _ k => k⟩

theorem spot {U : Spot p} (h : x.face ∈ U) : ∀ᶠ T in near D x, T.U ≤ U :=
  ⟨0,U,h,Set.univ,univ_mem,fun _ _ _ k _ => k⟩

theorem fresh (i) : ∀ᶠ T in near D x, T.L.x ≠ i :=
  (fine D x (i+1)).mono fun _ h => (Nat.lt_of_succ_le h.1).ne'

theorem comm (a : ScriptWord p) : ∀ᶠ T in near D x, T.W.Commutes T.L.x (T.run a) := by
  obtain ⟨n,hn⟩ := a.exists_level
  filter_upwards [fine D x (n+1)] with T h
  exact T.comm (s:=Set.Iic n) (Nat.lt_of_succ_le h.1).not_ge hn

variable {D x}

theorem mono {E} (h : D ≤ E) : near D x ≤ near E x := by
  rintro _ ⟨_,_,u,_,i,k⟩
  exact ⟨_,_,u,_,i,fun T d => k T (d.trans h)⟩

theorem locally {P : Probe p → Prop} (h : ∀ᶠ T in near D x, P T) :
    ∀ᶠ y in 𝓝 x, ∀ᶠ T in near D y, P T := by
  obtain ⟨_,_,u,_,i,k⟩ := h
  filter_upwards [eventually_face u,
    Ray.continuous_wheel.continuousAt.eventually (eventually_eventually_nhds.mpr i)]
    with y v j
  exact ⟨_,_,v,_,j,k⟩

attribute [local instance] Ray.logFact

theorem uniform {P : Probe p → Prop} (h : ∀ x, ∀ᶠ T in near D x, P T)
    (w : Face p) :
    ∃ n, ∃ U : Spot p, w ∈ U ∧ ∀ T : Probe p, T.Δ ≤ D → T.L.Fine n → T.U ≤ U → P T := by
  let Q := fun I : Set (Wheel p) => ∃ n, ∃ U : Spot p, w ∈ U ∧
    ∀ T : Probe p, T.Δ ≤ D → T.L.Fine n → T.U ≤ U → T.phase ∈ I → P T
  suffices Q Set.univ by
    obtain ⟨_,_,u,k⟩ := this
    exact ⟨_,_,u,fun T d l v => k T d l v trivial⟩
  refine isCompact_univ.induction_on (p:=Q) ⟨0,⊤,trivial,fun _ _ _ _ => False.elim⟩ ?_ ?_ ?_
  · rintro _ _ le ⟨_,_,u,k⟩
    exact ⟨_,_,u,fun T d l v i => k T d l v (le i)⟩
  · rintro _ _ ⟨m,U,u,k⟩ ⟨n,V,v,h⟩
    refine ⟨max m n,U ⊓ V,⟨u,v⟩, fun T d l s => Or.rec ?_ ?_⟩
    · exact k T d (Fine_anti (le_max_left ..) l) (s.trans inf_le_left)
    · exact h T d (Fine_anti (le_max_right ..) l) (s.trans inf_le_right)
  · intro y _
    obtain ⟨x,e⟩ := Ray.homeo.surjective (w,y)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    obtain ⟨_,_,u,_,i,k⟩ := h x
    exact ⟨_,mem_nhdsWithin_of_mem_nhds i,_,_,u,k⟩

end near

end OAI.NumberTheory.Langlands.BlochKato.TP.Local.Corner
