module

public import OAI.Geometry.PlaneColoring.Cover.CarrierBuild.Junction
public import OAI.Geometry.PlaneColoring.Cover.CarrierBuild.WallMiddle
public import OAI.Geometry.PlaneColoring.Cover.CarrierBuild.DiskCrown

/-! The local models needed by the final carrier all exist. -/

public section
namespace OAI.Geometry.PlaneColoring.Cover.CarrierBuild

variable {H : Cover} [H.Shapes]

lemma wheel_unique {v} (hv : v ∈ corners H)
    {W W' : Wheel H} (h : v ∈ W.K) (h' : v ∈ W'.K) : W = W' := by
  obtain ⟨i,rfl⟩ := wheel_vertex W hv h
  obtain ⟨j,e⟩ := wheel_vertex W' hv h'
  have hs := Shapes.wheel_single W (W.vert_mem i)
  exact Shape.wheel_inj.mp
    (Shapes.vertex_eq (W.vert_mem i) (W'.vert_mem j) e.symm hs)

variable [H.Knots]

lemma exists_focus {v} (hv : v ∈ corners H) :
    ∃ a ∈ H.narrow v, ∀ W : Wheel H, v ∈ W.K → a = W.center := by
  by_cases h : ∃ W : Wheel H, v ∈ W.K
  · obtain ⟨W,h⟩ := h
    obtain ⟨i,rfl⟩ := wheel_vertex W hv h
    refine ⟨W.center, by rw [W.narrow]; simp, fun W' h' => ?_⟩
    rw [wheel_unique hv h h']
  · obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < (H.narrow v).card by
      rw [Crown.narrow_card hv.2]; decide)
    exact ⟨_,ha,fun W hw => (h ⟨W,hw⟩).elim⟩

variable [H.Good] [H.HasParity] {P : Post}

theorem exists_final (G : H.Surgery P) {δ} (hδ : 0 < δ) : Nonempty (Final G δ) := by
  obtain ⟨M⟩ := exists_middle G hδ
  obtain ⟨R⟩ := Radial.exists_radial (V := corners H) hδ (fun _ hK =>
    (Crown.finite H hK).subset (fun _ hx => ⟨hx.1.2,hx.2⟩))
  have exists_disk (v) (hv : v ∈ corners H) :
      ∃ D : Resolution H v (R.r v), ∀ W : Wheel H, v ∈ W.K → D.south = W.center := by
    obtain ⟨a,ha,h⟩ := exists_focus hv
    obtain ⟨D,rfl⟩ := exists_resolution hv.2 (R.r_pos hv) ha
    exact ⟨D,h⟩
  choose D h using exists_disk
  exact ⟨⟨M,R,fun {v} => D v,fun W v hv => h v hv W⟩⟩

theorem hasCarriers (G : H.Surgery P) : P.HasCarriers := by
  intro ε hε
  obtain ⟨F⟩ := exists_final G (half_pos hε)
  exact ⟨F.carrier, fun x => (F.close x).trans_eq (add_halves ε)⟩

end OAI.Geometry.PlaneColoring.Cover.CarrierBuild
