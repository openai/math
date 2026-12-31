module

public import OAI.AlgebraicGeometry.Langlands.Betti.PartitionForm

/-! Extension after multiplying by a cutoff button. -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.Betti.Form

open Function Filter Topology Set

variable {X Y : Type} [TopologicalSpace X] [PlotSpace X]
  [TopologicalSpace Y] [PlotSpace Y] {f : Y → X}

lemma extend_weight (h : LocalIso f) (i : Injective f)
    (b : Form X) (hb : b.supp ⊆ range f) (a : Form Y) :
    ∃ c : Form X, c.supp ⊆ b.supp ∧ pull h.holo c = pull h.holo b * a := by
  cases isEmpty_or_nonempty Y with
  | inl hy =>
    exact ⟨0,by rw [supp_zero]; exact empty_subset _,eq_of_agree fun y => isEmptyElim y⟩
  | inr hy =>
    let g := invFun f
    have e : g ∘ f = id := funext (leftInverse_invFun i)
    have hg (y) : IsoAt g (f y) := by
      rw [← (h.isoAt (x := y)).comp_iff,e]
      exact (Window.refl Y).isoAt trivial
    let r := Raw.pull g a.raw
    have hr (x) (hx : x ∈ b.supp) : r.Regular x := by
      obtain ⟨y,rfl⟩ := hb hx
      exact (a.regular _).pull (hg y).holoAt
    refine ⟨cut b r hr, supp_cut .., ?_⟩
    apply ext
    intro n p z hp
    rw [ev_pull _ _ hp, ev_mul, ev_pull _ _ hp, ev_cut _ _ _ (h.holo.plot hp)]
    change _ * a.ev ((g ∘ f) ∘ p) z = _
    rw [e, id_comp]

lemma extend_near [Nice X] (h : LocalIso f) (i : Injective f)
    {K : Set X} (k : IsClosed K) (m : K ⊆ range f) (a : Form Y) :
    ∃ c : Form X, ∀ x ∈ K, ∀ᶠ z in 𝓝 x, ∀ y, f y = z → Agree (pull h.holo c) a y := by
  obtain ⟨b,s,_,hs,e⟩ := psmooth_cutoff k (h.isOpenMap.isOpen_range) m
  obtain ⟨c,_,hc⟩ := extend_weight h i (cR s) (by rwa [supp_cR]) a
  refine ⟨c, fun x hx => (e x hx).mono ?_⟩
  rintro _ hz y rfl
  have ha := (agree_cR_one s hz).pull h.holo
  rw [map_one] at ha
  rw [hc]
  simpa using ha.mul (agree_refl a y)

lemma two_button [Nice X] {s t : Set X} (hs : IsOpen s) (ht : IsOpen t) (h : s ∪ t = univ) :
    ∃ b c : Form X, b + c = 1 ∧ b.supp ⊆ s ∧ c.supp ⊆ t := by
  let W : Bool → Set X := fun b => cond b s t
  have w (i) : IsOpen (W i) := by cases i; exact ht; exact hs
  have hw : ⋃ i, W i = univ := eq_univ_of_forall fun x => by
    rcases show x ∈ s ∪ t from h.symm ▸ mem_univ x with a|b
    · exact mem_iUnion.mpr ⟨true,a⟩
    · exact mem_iUnion.mpr ⟨false,b⟩
  obtain ⟨_,p,v⟩ := psmooth_partition W w hw
  exact ⟨p.piece true, p.piece false, by simpa [add_comm] using p.piece_sum,
    by rw [p.piece_supp]; exact v true, by rw [p.piece_supp]; exact v false⟩

end OAI.AlgebraicGeometry.Langlands.Betti.Form
