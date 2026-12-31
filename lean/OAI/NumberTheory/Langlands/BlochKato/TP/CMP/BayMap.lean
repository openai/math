module
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Bight

/-!
# Transport of dark parts

In particular refitting doesn't change vanishing local to a set on
the root.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

open Studio
open scoped DC

lemma Checkers.compl {v U p} (h : Checkers v U p) :
    Checkers v Uᶜ (Pin.base v - p) := by
  intro x
  by_cases m : x.rational = v
  · by_cases u : x ∈ U <;> simp [h x,m,u]
  · simp [h x,m]

namespace Port

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
variable {R : Type} [Ring R]

variable {F F' : Fabric R (Paint K)} {Z Z' : DC R} {k k' : Set (Paint K)}
  {s s' : Finset ℕ} {i i' : ℕ}
  {r : Port F k Z s i} {r' : Port F' k' Z' s' i'}
  {v : VPlace} {a b : Paint K} {α : Z ⟶d Z'}
  {U V : Set PinPoint}
variable {C C' : Curve R} {f : C.Fil} {f' : C'.Fil}
  {σ : C.A →ₗ[R] Z} {σ' : C'.A →ₗ[R] Z'} {m : C.Hom C'}

theorem Fare.more (h : r.Fare r' α a) (g : r'.Gain (b-a)) :
    r.Fare r' α b where
  axes := h.axes
  fee := by simpa using g.pegs.add h.fee
  travels p := fun _ x => by
    rw [Submodule.mem_comap]

    simpa [add_assoc] using g.step ((p.widen h.axes).add h.fee) (h.travels p x)

theorem Fare.as_drip (h : r.Fare r' α a) (j : r'.Joined) :
    ∃ d, r.Fare r' α (drip K i' d) :=
  let ⟨d,g⟩ := j.reach h.fee; ⟨d,h.more g⟩

theorem Fare.send_bight {d} (h : r.Fare r' α (drip K i' d)) (eq : i = i') (t) :
    r.bight v U (t + d v) ≤ (r'.bight v U t).comap α.f := by
  subst i'
  rintro z ⟨p,x,u⟩
  refine ⟨p - jet d, ?_, fun w e l => ?_⟩
  · unfold lot
    rw [map_sub, neg_sub, sub_eq_neg_add]
    exact h.travels (Pegs.tack r.here _).neg x
  · simp only [Voice.sub_apply,jet_apply,e]
    exact le_sub_iff_add_le.mpr (u w e l)

theorem dark_of_bight (o : r.raft.On f σ)
    (sync : Raft.Sync f f' σ σ' α m)
    (h : ∀ t, ∃ u, r.bight v U u ≤ (r'.bight v V t).comap α.f) :
    r.dark f σ v U ≤ (r'.dark f' σ' v V).comap (m.loc v) := by
  intro y hy
  rw [Submodule.mem_comap,dark, Submodule.mem_iInf]
  intro t
  obtain ⟨u,g⟩ := h t
  obtain ⟨w,s⟩ := sync.awake v t
  obtain ⟨z,hz⟩ := o.dense v (max u w) y

  have matches₀ : r.raft.Matches f σ v u (σ z) y :=
    ⟨z, by simp, f.anti v (le_max_left ..) hz⟩
  have b := (bay_iff o matches₀).mp (iInf_le (r.bay f σ v U) u hy)
  exact ⟨α.f (σ z),g b,m.glob z,by rw [sync.stamp]; simp,by
    rw [← m.comm, ← map_sub]; exact s (f.anti v (le_max_right ..) hz)⟩

/-- Any paid same-root arrow preserves dark vanishing. -/
theorem Fare.dark_le (h : r.Fare r' α a) (j : r'.Joined)
    (o : r.raft.On f σ) (sync : Raft.Sync f f' σ σ' α m) (eq : i = i') :
    r.dark f σ v U ≤ (r'.dark f' σ' v U).comap (m.loc v) :=
  let ⟨_,g⟩ := h.as_drip j
  dark_of_bight o sync (fun t => ⟨_, g.send_bight eq t⟩)

end Port
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
