module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spin

/-!
# Chopped sandwich condition
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric

open Scale DC

variable {R : Type} [Ring R]

section

variable {D : Type} [AddCommGroup D] [PartialOrder D]
variable {F : Fabric R D} {A a d : D}

namespace CRT

theorem slice (h : F.CRT a (A-a)) {x : F.A} (hx : x ∈ (F.w d).space) :
    ∃ y, y - x ∈ (F.w (d-a)).space ∧ y ∈ (F.w (d-(A-a))).space := by
  have s : (F.w (d-a)).space ⊔ (F.w (d-(A-a))).space = (F.w d).space := by
    rw [← DC.Sub.sup_space, h.sup]
  obtain ⟨z,hz,y,hy,e⟩ := Submodule.mem_sup.mp (s.symm ▸ hx)
  exact ⟨y, by simpa [← e] using (F.w _).space.neg_mem hz, hy⟩

theorem meetSlice (h : F.CRT a (A-a)) {x : F.A}
    (hx : x ∈ (F.w (d-a)).space) (hy : x ∈ (F.w (d-(A-a))).space) :
    x ∈ (F.w (d-A)).space := by
  have s := h.inf (d-A)
  rw [show d-A+a = d-(A-a) by abel, show d-A+(A-a) = d-a by abel] at s
  rw [← s]
  exact ⟨hy, hx⟩

end CRT
end

variable {I : Batch}
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

namespace Spin

variable {F G : Fabric R (HD I K)} {p : F.Spin} {q : G.Spin}

/-- Sandwich law `ν π ν = ν` at a chopped mark. Here `π` projects to `a`
along its disjoint complement on the marked slot. The ambient formulation lets
the condition be transported through subquotients. -/
def Tuned (p : F.Spin) : Prop :=
  ∀ (b : I.Blocks) (A a : HP I K) (j : ℕ), Chop b A a →
  ∀ d, Laid b.ν d → ∀ x y : F.A, x ∈ (F.w d).space →
    y - (p.mix b.ν).f x ∈ (F.w (d - mark j a)).space →
    y ∈ (F.w (d - (mark j A - mark j a))).space →
    (p.mix b.ν).f y - (p.mix b.ν).f x ∈ (F.w (d - mark j A)).space

namespace Tuned

theorem sub (h : q.Tuned) (f : F.A ⟶d G.A)
    (hw : ∀ d, F.w d = (G.w d).comap f)
    (hf : ∀ b x, f.f ((p.mix b).f x) = (q.mix b).f (f.f x)) :
    p.Tuned := by
  have hw' (d) (x : F.A) : x ∈ (F.w d).space ↔ f.f x ∈ (G.w d).space := by
    rw [hw]; rfl
  intro b A a j c d hd x y hx hy hz
  simp only [hw', map_sub, hf] at hx hy hz ⊢
  exact h b A a j c d hd _ _ hx hy hz

theorem quotient (h : p.Tuned) (f : F.A ⟶d G.A)
    (hw : ∀ d, (F.w d).space.map f.f = (G.w d).space)
    (hf : ∀ b x, f.f ((p.mix b).f x) = (q.mix b).f (f.f x))
    (hc : ∀ (a b : HP I K) (j : ℕ), a ⊓ b = 0 →
      F.CRT (mark j a) (mark j b) ∧ G.CRT (mark j a) (mark j b)) :
    q.Tuned := by
  intro b A a j c d hd x y hx hy hz
  specialize hc a (A-a) j c.apart
  rw [map_sub] at hc
  rw [← hw] at hx
  obtain ⟨u,hu,rfl⟩ := Submodule.mem_map.mp hx
  obtain ⟨v,hv,v2⟩ := hc.1.slice (p.stay hd _ hu)
  have lift {e} {z : F.A} (hz : z ∈ (F.w e).space) :
      f.f z ∈ (G.w e).space := by rw [← hw]; exact ⟨_, hz, rfl⟩
  have base := lift (h b A a j c d hd u v hu hv v2)
  rw [map_sub, hf, hf] at base
  have err : y - f.f v ∈ (G.w (d - mark j A)).space := by
    refine hc.2.meetSlice ?_ ((G.w _).space.sub_mem hz (lift v2))
    have hv' := lift hv
    rw [map_sub, hf] at hv'
    simpa using (G.w _).space.sub_mem hy hv'
  have fix := q.stay (hd.sub (c.laid.mark j)) _ err
  rw [map_sub] at fix
  simpa using (G.w _).space.add_mem fix base

end Tuned
end Spin
section

variable {D P : Type} [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
variable [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
variable {F : Fabric R D}

/-- Finite-level sandwich calculation for a single block. -/
theorem chopped_sum (m : P →+ D) (hm : Monotone m)
    (hc : ∀ a b, a ⊓ b = 0 → F.CRT (m a) (m b))
    (d : D) {ι : Type} (s : Finset ι) (hne : s.Nonempty)
    (a : ι → P) (A : P) (hn : ∀ i ∈ s, 0 ≤ a i) (ha : (∑ i ∈ s, a i) = A)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → a i ⊓ a j = 0)
    (x : F.A) (y : ι → F.A)
    (hy : ∀ i ∈ s, y i - x ∈ (F.w (d - m (a i))).space)
    (hz : ∀ i ∈ s, y i ∈ (F.w (d - (m A - m (a i)))).space) :
    (∑ i ∈ s, y i) - x ∈ (F.w (d - m A)).space := by
  classical
  let z := (∑ i ∈ s, y i) - x
  have one (i) (hi : i ∈ s) : z ∈ (F.w (d - m (a i))).space := by
    unfold z
    rw [← Finset.sum_erase_add _ _ hi, add_sub_assoc]

    refine (F.w _).space.add_mem ((F.w _).space.sum_mem ?_) (hy _ hi)
    intro j hj
    obtain ⟨hne',hj⟩ := Finset.mem_erase.mp hj
    refine F.mono (sub_le_sub_left ?_ d) (hz _ hj)
    rw [← map_sub, ← ha, ← Finset.sum_erase_eq_sub hj]
    exact hm (Finset.single_le_sum
      (fun _ hk => hn _ (Finset.mem_of_mem_erase hk))
      (Finset.mem_erase.mpr ⟨hne'.symm, hi⟩))
  have many (t : Finset ι) (ht : t ⊆ s) :
      z ∈ (F.w (d - m (∑ i ∈ t, a i))).space := by
    induction t using Finset.induction with
    | empty =>
      obtain ⟨i,hi⟩ := hne
      rw [Finset.sum_empty]
      exact F.mono (sub_le_sub_left (hm (hn i hi)) d) (one i hi)
    | @insert i t hi ih =>
      rw [Finset.sum_insert hi, map_add]
      obtain ⟨his,hts⟩ := Finset.insert_subset_iff.mp ht
      have hcrt := hc (a i) (∑ j ∈ t, a j)
        (Chop.inf_sum_of_zero (hn i his) fun j hj =>
          hd i his j (hts hj) (by rintro rfl; contradiction))
      refine CRT.meetSlice (a := m (a i)) ?_ (one i his) ?_
      · simpa using hcrt
      · simpa using ih hts
  rw [← ha]
  exact many s le_rfl

end
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
