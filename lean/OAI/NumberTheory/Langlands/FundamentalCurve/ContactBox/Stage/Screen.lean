module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Segment.Reflection
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Chip

/-!
# A segment displaying an activated axis
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox


open Set

namespace Stage

variable {K : Type} [TopologicalSpace K] [MeasurableSpace K] {I C : Type}
  {X : Stage K I C} {i : I} {H : ℝ}

/-- A display of a stage in a segment; passive subspace goes to pure cuts. -/
structure Screen (X : Stage K I C) (i : I) (H : ℝ) where
  S : Segment H
  map : BoundedLatticeHom X.L S.W
  rank x : S.density (map x) = rk x
  bar t : map (X.axis i t) = S.bar t
  pure {x} (h : X.Built {i}ᶜ univ x) : S.Pure (map x)
  separate (s : Set I) (t : Set C) :
    ∃ (L R : Segment H) (T : L.Sewn R S), T.Stitch ∧
      (∀ g, Seed.In (insert i s) t g → map (X.lit g) ∈ range T.left) ∧
      (∀ g, Seed.In (insert i sᶜ) tᶜ g → map (X.lit g) ∈ range T.right)

namespace Screen

variable (p : X.Screen i H)

lemma gaps (x y) : gap (p.map x) (p.map y) / H = gap x y := by
  rw [gap, ← map_inf, sub_div]
  exact congrArg₂ _ (p.rank _) (p.rank _)

variable {s s' : Set I} {t t' : Set C} {L R : Segment H} {T : L.Sewn R p.S}

def Houses (T : L.Sewn R p.S) (s t) :=
  ∀ g, Seed.In s t g → p.map (X.lit g) ∈ range T.left

lemma Houses.built {p : X.Screen i H} {T : L.Sewn R p.S}
    (h : p.Houses T s t) {x} (hx : X.Built s t x) : p.map x ∈ range T.left := by
  induction hx with
  | bot => rw [map_bot]; exact ⟨⊥,map_bot _⟩
  | top => rw [map_top]; exact ⟨⊤,map_top _⟩
  | lit hg => exact h _ hg
  | inf _ _ ih ik =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := ik
    exact ⟨a ⊓ b,by rw [map_inf,map_inf,ha,hb]⟩
  | sup _ _ ih ik =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := ik
    exact ⟨a ⊔ b,by rw [map_sup,map_sup,ha,hb]⟩

lemma split (s t) : ∃ (L R : Segment H) (T : L.Sewn R p.S),
    T.Stitch ∧ p.Houses T (insert i s) t ∧ p.Houses T.swap (insert i sᶜ) tᶜ :=
  p.separate ..

lemma sharp (h : T.SharpOne) {x y}
    (lx : p.map x ∈ range T.left) (ry : p.map y ∈ range T.right)
    (pure : p.S.Pure (p.map y)) :
    rk (x ⊓ y) = rk x * rk y := by
  obtain ⟨a,ha⟩ := lx
  obtain ⟨b,hb⟩ := ry
  rw [← hb] at pure
  have e : R.Pure b := T.swap.pure_left pure
  rw [← p.rank, ← p.rank x, ← p.rank y, map_inf, ← ha, ← hb, ← h.rect _ _ e,
    h.density _ _ e, T.left_density]
  rw [Segment.Sewn.right,T.swap.left_density]

lemma product_pure (ds : s ∩ s' ⊆ {i}) (dt : Disjoint t t') {x y}
    (hx : X.Built s t x) (hy : X.Built s' t' y) (pure : p.S.Pure (p.map y)) :
    rk (x ⊓ y) = rk x * rk y := by
  obtain ⟨_,_,_,st,l,r⟩ := p.split s t
  refine p.sharp st.sharp.1 (l.built (hx.mono (subset_insert ..) subset_rfl))
    (r.built (hy.mono ?_ dt.subset_compl_left)) pure
  intro j hj
  by_cases h : j ∈ s
  · exact Or.inl (ds ⟨h,hj⟩)
  · exact Or.inr h

include p in
lemma product (ds : Disjoint s s') (dt : Disjoint t t') {x y}
    (hx : X.Built s t x) (hy : X.Built s' t' y) :
    rk (x ⊓ y) = rk x * rk y := by
  by_cases hi : i ∈ s
  · exact p.product_pure (by rw [ds.inter_eq];exact empty_subset _) dt hx hy
      (p.pure (hy.mono (by simpa using disjoint_left.mp ds hi) (subset_univ _)))
  rw [inf_comm,mul_comm]
  exact p.product_pure (by rw [ds.symm.inter_eq];exact empty_subset _) dt.symm hy hx
    (p.pure (hx.mono (by simpa) (subset_univ _)))

end Screen
end Stage

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
