module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutRekey

/-! Operations on cuts under reindexing. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cut
variable {S : PP Mat} {a b : Mat} (φ : Key ↪ Key)

@[simp] theorem rekey_inj {X Y : Cut S} : rekey φ X = rekey φ Y ↔ X = Y := by
  simp only [le_antisymm_iff, rekey_le_rekey]

theorem In.exists_frame {X : Cut S} {s} (h : X.In s) :
    ∃ (a : Mat) (e : Frame a) (p : S.pred a), X = place e p ∧ e.range ⊆ s := by
  let e := Frame.keys X.keys
  have he : e.range = X.keys := Frame.range_keys _
  exact ⟨_, e, shadow e X, (place_shadow (he.symm ▸ X.in_keys)).symm, he.symm ▸ in_iff.mp h⟩

theorem place_in_iff (e : Frame a) (p : S.pred a) (s : Set Key) :
    (place e p).In s ↔ ∀ x, S.model.mem p x → ∀ i, e i ∉ s → S.model.matVec x i = 0 := by
  constructor
  · intro h x hx i hi
    rw [← e.pack_coord]
    exact h (pack_mem_place.mpr hx) _ hi
  · rintro h _ ⟨x, hx, rfl⟩ k hk
    by_cases he : k ∈ e.range
    · obtain ⟨i, rfl⟩ := he
      rw [Frame.pack_coord]
      exact h x hx i hk
    exact e.pack_in x k he

@[simp] theorem rekey_in {X : Cut S} {s} :
    (rekey φ X).In s ↔ X.In (φ ⁻¹' s) := by
  obtain ⟨a, e, p, rfl⟩ := X.exists_place
  rw [rekey_place, place_in_iff, place_in_iff]; rfl

theorem In.rekey {X : Cut S} {s} (h : X.In s) :
    (X.rekey φ).In (φ '' s) :=
  (rekey_in φ).mpr (h.mono (Set.subset_preimage_image ..))

@[simp] theorem keys_rekey (X : Cut S) :
    (X.rekey φ).keys = X.keys.map φ := by
  rw [← Finset.coe_inj, Finset.coe_map]
  apply Set.Subset.antisymm
  · exact in_iff.mp (X.in_keys.rekey φ)
  · exact Set.image_subset_iff.mpr (in_iff.mp ((rekey_in φ).mp (in_keys _)))

theorem rekey_congr {X : Cut S} {s} (hX : X.In s) {φ ψ : Key ↪ Key}
    (h : Set.EqOn φ ψ s) :
    rekey φ X = rekey ψ X := by
  obtain ⟨a, e, p, rfl, he⟩ := hX.exists_frame
  have he' : e.rekey φ = e.rekey ψ := Frame.ext fun i => h (he (e.mem_range i))
  simp [he']

@[simp] theorem shadow_rekey (e : Frame a) (X : Cut S) :
    shadow (e.rekey φ) (rekey φ X) = shadow e X := by
  obtain ⟨a, e, p, rfl⟩ := X.exists_place
  simp [shadow_place_change]

@[simp] theorem rekey_bot : rekey φ (⊥ : Cut S) = ⊥ := by
  rw [← place_bot (.single 0), rekey_place, place_bot, place_bot]

private theorem axis_eq_place (K : Finset Key) (e : Frame a) (he : e.range = K) :
    (axis K : Cut S) = place e ⊤ := by
  apply ext; simp [he]

@[simp] theorem rekey_axis (K : Finset Key) :
    rekey φ (axis K : Cut S) = axis (K.map φ) := by
  rw [axis, rekey_place]
  exact (axis_eq_place _ _ (by simp)).symm

theorem rekey_unit (h : φ 0 = 0) :
    rekey φ (unit : Cut S) = unit := by
  have he : (Frame.single 0).rekey φ = Frame.single 0 := Frame.ext fun _ => h
  simp [unit, he]

@[simp] theorem rekey_push (u : Idx a → Key) (p : S.pred a) :
    rekey φ (push u p) = push (φ ∘ u) p := by
  obtain ⟨b, e, v, rfl⟩ := Frame.exists_factor u
  rw [← place_push, rekey_place]
  exact place_push ..

theorem rekey_tensor_of (φ ψ ω : Key ↪ Key)
    {X Y : Cut S} {s t} (hx : X.In s) (hy : Y.In t)
    (h : ∀ k ∈ s, ∀ l ∈ t, ω (k+l) = φ k + ψ l) :
    rekey ω (X ⊗ᵤ Y) = rekey φ X ⊗ᵤ rekey ψ Y := by
  obtain ⟨a, e, p, rfl, he⟩ := hx.exists_frame
  obtain ⟨b, f, q, rfl, hf⟩ := hy.exists_frame
  have h' : ω ∘ e.cross f = (e.rekey φ).cross (f.rekey ψ) := by
    funext u; cases u using Mat.prodCases
    exact h _ (he (e.mem_range _)) _ (hf (f.mem_range _))
  simp [tensor_place, h']

theorem rekey_tensor (h : ∀ k l, φ (k+l) = φ k + φ l) (X Y : Cut S) :
    rekey φ (X ⊗ᵤ Y) = rekey φ X ⊗ᵤ rekey φ Y :=
  rekey_tensor_of _ _ _ X.in_keys Y.in_keys fun k _ l _ => h k l

@[simp] theorem rk_rekey {G : Type} [AddCommGroup G] [PartialOrder G]
    {T : RankPP Mat G} (X : Cut T) :
    (X.rekey φ).rk = X.rk := by
  obtain ⟨a, e, p, rfl⟩ := X.exists_place
  simp

@[simp] theorem rekey_sup (X Y : Cut S) :
    rekey φ (X ⊔ Y) = (X.rekey φ) ⊔ (Y.rekey φ) := by
  obtain ⟨a, e, p, q, rfl, rfl⟩ := exists_joint X Y
  simp only [← place_sup, rekey_place]

@[simp] theorem rekey_inf (X Y : Cut S) :
    rekey φ (X ⊓ Y) = (X.rekey φ) ⊓ (Y.rekey φ) := by
  obtain ⟨a, e, p, q, rfl, rfl⟩ := exists_joint X Y
  simp only [← place_inf, rekey_place]

variable (h : ∀ i k, φ (Key.pushBit i k) = Key.pushBit i (φ k))
include h

theorem rekey_graph (e : Frame a) (f : Frame b) (u : Mor a b) :
    rekey φ (graph e f u : Cut S) = graph (e.rekey φ) (f.rekey φ) u := by
  simp [graph, Frame.rekey_pair h]

theorem rekey_prod (X Y : Cut S) :
    rekey φ (X.prod Y) = (X.rekey φ).prod (Y.rekey φ) := by
  obtain ⟨a, e, p, q, rfl, rfl⟩ := exists_joint X Y
  simp only [← place_prod, rekey_place, Frame.rekey_pair h]

theorem rekey_diag (X : Cut S) :
    rekey φ (X.diag) = (X.rekey φ).diag := by
  obtain ⟨a, e, p, rfl⟩ := X.exists_place
  simp only [← place_diag, rekey_place, Frame.rekey_pair h]

theorem rekey_seq (R V : Cut S) :
    rekey φ (R ≫ₖ V) = (R.rekey φ) ≫ₖ (V.rekey φ) := by
  classical
  obtain ⟨K, ⟨p, rfl⟩, q, rfl⟩ := (R.ev_pair.and V.ev_pair).exists
  simp only [← place_seq, rekey_place, Frame.rekey_pair h]

theorem rekey_image (R X : Cut S) :
    rekey φ (R.image X) = (R.rekey φ).image (X.rekey φ) := by
  classical
  obtain ⟨K, ⟨p, rfl⟩, q, rfl⟩ := (R.ev_pair.and X.ev_place).exists
  simp only [← place_image, rekey_place, Frame.rekey_pair h]

theorem rekey_dom (R : Cut S) :
    rekey φ (R.dom) = (R.rekey φ).dom := by
  obtain ⟨a, b, e, f, p, rfl⟩ := R.exists_place_pair
  simp only [← place_dom, rekey_place, Frame.rekey_pair h]

theorem rekey_ran (R : Cut S) :
    rekey φ (R.ran) = (R.rekey φ).ran := by
  obtain ⟨a, b, e, f, p, rfl⟩ := R.exists_place_pair
  simp only [← place_ran, rekey_place, Frame.rekey_pair h]

theorem rekey_ker (R : Cut S) :
    rekey φ (R.ker) = (R.rekey φ).ker := by
  obtain ⟨a, b, e, f, p, rfl⟩ := R.exists_place_pair
  simp only [← place_ker, rekey_place, Frame.rekey_pair h]

theorem rekey_mulVal (R : Cut S) :
    rekey φ (R.mulVal) = (R.rekey φ).mulVal := by
  obtain ⟨a, b, e, f, p, rfl⟩ := R.exists_place_pair
  simp only [← place_mulVal, rekey_place, Frame.rekey_pair h]

theorem rekey_rev (R : Cut S) :
    rekey φ (R.rev) = (R.rekey φ).rev := by
  obtain ⟨a, b, e, f, p, rfl⟩ := R.exists_place_pair
  simp only [← place_rev, rekey_place, Frame.rekey_pair h]

theorem rekey_add (R V : Cut S) :
    rekey φ (R + V) = (R.rekey φ) + (V.rekey φ) := by
  classical
  obtain ⟨K, ⟨p, rfl⟩, q, rfl⟩ := (R.ev_pair.and V.ev_pair).exists
  simp only [← place_add, rekey_place, Frame.rekey_pair h]

theorem rekey_neg (R : Cut S) :
    rekey φ (-R) = -(R.rekey φ) := by
  obtain ⟨a, b, e, f, p, rfl⟩ := R.exists_place_pair
  simp only [← place_neg, rekey_place, Frame.rekey_pair h]

theorem rekey_sub (R V : Cut S) :
    rekey φ (R - V) = (R.rekey φ) - (V.rekey φ) := by
  simp [sub_def, rekey_add φ h, rekey_neg φ h]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cut
