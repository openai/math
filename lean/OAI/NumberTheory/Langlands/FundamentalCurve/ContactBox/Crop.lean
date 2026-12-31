module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Viewer

/-!
# Enlarging one ambient axis by actual prefixes
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox

variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
    [IsTopologicalGroup K] [CompactSpace K]
    {I : Type} {T : Tray K I} {w u : Shape I}

lemma Rack.Placement.id_val {R R' : Rack T w} (p : R.Placement R' T.idRoute) (x) :
    (p.lift x).val = p.map x.val := by
  have f : Circuit.fresh T.idRoute.step = ∅ := Finset.ext fun d => by
    simp [Circuit.mem_fresh, Tray.idRoute]
  rw [p.lift_val, f, Circuit.dom_empty, top_inf_eq]

lemma Rack.Placement.id_lit {R R' : Rack T w} (p : R.Placement R' T.idRoute) (g) :
    p.map (R.lit g) = R'.lit g := by
  rw [p.lit]
  cases g <;> simp [Seed.byPad, Tray.idRoute]

variable [Fintype I]

lemma Rack.Erosion.prefix_val {D : u.Slice w} {R : Rack T u} {R' : Rack T w}
    (p : R.Erosion R' D) (h : D.a = 0) (x) :
    (p.lift x).val = p.map x.val := by
  have z : p.map ⊥ = ⊥ := by
    rw [p.bot, h]
    symm
    refine eq_of_le_of_rk_ge bot_le ?_
    simp [R'.basic.rk_axis, R'.basic.zero, min_eq_left (w.pos _).le]
  have e := p.maps.good.restore x
  rw [z,bot_sup_eq] at e
  exact e

variable [SecondCountableTopology K] {S : Site K} {E : Engine S}
    (D : u.Slice w) (a : D.a = 0) {j : I} (ne : D.i ≠ j)

lemma Vitrine.join_lift (Z : Vitrine E T) (x) :
    (Z.erode D a ne).lift ((Z.via u).lift x) =
      (Z.via w).lift ((E.erode T D).lift x) := by
  ext
  rw [Rack.Placement.id_val, (Z.erode D a ne).prefix_val a, Rack.Placement.id_val,
    (E.erode T D).prefix_val a]
  let p := Z.erode D a ne
  let q := E.erode T D
  have b : (Z.via w).map (q.map ⊥) = p.map ⊥ := by
    rw [q.bot,p.bot]; exact (Z.via w).id_lit _
  have t : (Z.via w).map (q.map ⊤) = p.map ⊤ := by
    rw [q.top,p.top]; exact (Z.via w).id_lit _
  suffices ∀ y, p.map ((Z.via u).map y) = (Z.via w).map (q.map y) from this _
  intro y
  have h : (E.rack T u).Small := E.small u T.v
  induction h y with
  | bot => rw [map_bot,b]
  | top => rw [map_top,t]
  | lit =>
    rw [Rack.Placement.id_lit, p.lit, q.lit, map_sup, b, map_inf, t,
      Rack.Placement.id_lit]
  | inf _ _ f g => simp [f,g]
  | sup _ _ f g => simp [f,g]

variable {ι : Type} {U : UFrame ι} {V : ι → Tray K I} [U.CI] [HasRoll]

/-- Compatibility with actual enlargement of the ambient box. -/
theorem Viewer.crop_pad (Z : Viewer E U V) (x) :
    Z.crop D a ne (Z.pad u x) = Z.pad w ((E.street U V).lift D x) := by
  change _ = Z.pad w ((E.film U V u).slice (E.film U V w) (fun n => E.erode (V n) D) x)
  obtain ⟨x,rfl⟩ := (E.film U V u).onto x
  rw [crop,pad,pad,Film.slice_cls,Film.pad_cls,Film.pad_cls,Film.slice_cls]
  exact congrArg _ (funext fun n => (Z.boxes n).join_lift D a ne _)

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
