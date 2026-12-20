module
public import OAI.NumberTheory.BSD.C11.Mural.Spans

/-! # Changing the cell order -/

@[expose] public section
noncomputable section
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj

namespace OAI.NumberTheory.BSD

variable {ι κ : Type} [PartialOrder ι] [PartialOrder κ] [Finite ι] [Finite κ]
variable {C : Stage} {X Y X' Y' : C.Obj}

namespace Mural

omit [Finite ι] [Finite κ] in
theorem single_pull (e : ι ≃ κ) (he : Monotone e) (j : κ) :
    LowerSet.Single (e.symm j)
      (LowerSet.pullAlong e he (.Iio j)) (LowerSet.pullAlong e he (.Iic j)) :=
  ⟨by simp, by simp [le_iff_eq_or_lt, e.eq_symm_apply]⟩

variable (m : Mural ι X Y) (e : ι ≃ κ) (he : Monotone e)

theorem exists_linearize :
    ∃ iso : (m.net.push e he).obj ≅ₒ Y, m.Tracks (Mural.mk _ iso) e X.id Y.id := by
  let N := m.net.push e he
  let S (j) := (N.lo j).sub ×ₒ (m.net.hi (e.symm j)).sub
  let a (j) : S j ⟶ₒ X :=
    ((N.lo j).incl ∘ₒ fst _ _) + ((m.net.hi _).incl ∘ₒ snd _ _)
  let b (j) : S j ⟶ₒ Y := m.paint _ ∘ₒ snd _ _
  have plan : Plan N a b (fun j => m.pin (e.symm j)) := by
    refine ⟨fun j => ?_, fun j => ?_, m.diag.reindex e.symm, fun j => ?_⟩
    · refine Eq.trans ?_ (m.net.sup_hi (single_pull e he j))
      change _ = N.lo j ⊔ _
      ext
      rw [Hom.mem_range, Cut.mem_sup]
      exact ⟨by rintro ⟨⟨x,z⟩,rfl⟩; exact ⟨_,x.2,_,z.2,rfl⟩,
        fun ⟨_,hx,_,hz,h⟩ => ⟨(⟨_,hx⟩,⟨_,hz⟩),h⟩⟩
    · ext ⟨x,z⟩
      rw [Hom.mem_ker, Hom.mem_comap, Hom.comp_apply, paint_eq_zero,
        ← m.net.inf_hi (single_pull e he j)]
      change z.val ∈ N.lo j ⊓ _ ↔ x.val + z.val ∈ N.lo j
      rw [Cut.mem_inf, and_iff_left (show z.val ∈ m.net.hi _ from z.2)]
      refine ⟨(N.lo j).add_mem x.2, fun h => ?_⟩
      simpa using (N.lo j).sub_mem h x.2
    · rw [Hom.range_comp,
        Hom.range_eq_top.mpr (show Function.Surjective (snd _ _) from fun x => ⟨(0,x),rfl⟩),
        Hom.map_top, range_paint, range_pin]
  refine ⟨plan.build.iso, ?_⟩
  change m.Tracks plan.build _ _ _
  intro i x y t
  obtain ⟨j,rfl⟩ := e.symm.surjective i
  rw [e.apply_symm_apply, (plan.presents j).ink_iff]
  obtain ⟨u,rfl,rfl⟩ := t
  exact ⟨(0,u),zero_add _,rfl⟩

/-- Enlarge the order on the cells (e.g., linearize) and transport the framing.
The new cells have bigger endpoints but are canonically the same subquotients. -/
def linearize : Mural κ X Y :=
  ⟨m.net.push e he, (m.exists_linearize e he).choose⟩

theorem net_linearize : (m.linearize e he).net = m.net.push e he := rfl

theorem tracks_linearize : m.Tracks (m.linearize e he) e X.id Y.id :=
  (m.exists_linearize e he).choose_spec

@[simp] theorem pin_linearize (i) : (m.linearize e he).pin (e i) = m.pin i :=
  (m.tracks_linearize e he).pin_comm e.injective i

@[simp] theorem piece_linearize (i) : (m.linearize e he).piece (e i) = m.piece i := by
  rw [← range_pin, ← range_pin, pin_linearize]

@[simp] theorem split_linearize (V) : (m.linearize e he).Split V ↔ m.Split V := by
  rw [Split, e.surjective.forall]
  simp only [pin_linearize, Split]

theorem hi_linearize (i) :
    (m.linearize e he).net.hi (e i) =
      (m.linearize e he).net.lo (e i) ⊔ m.net.hi i := by
  have t := single_pull e he (e i)
  rw [e.symm_apply_apply] at t
  exact (m.net.sup_hi t).symm

theorem ink_linearize (i) (x y) :
    (m.linearize e he).Ink (e i) x y ↔
      ∃ z ∈ (m.linearize e he).net.lo (e i), ∃ x', m.Ink i x' y ∧ z + x' = x := by
  have add {z x y} (hz : z ∈ (m.linearize e he).net.lo (e i))
      (t : m.Ink i x y) : (m.linearize e he).Ink (e i) (z+x) y := by
    simpa using ((m.linearize e he).ker_ink.mpr hz).add (m.tracks_linearize e he t)
  constructor
  · intro t
    have hx := t.mem_hi
    rw [hi_linearize, Cut.mem_sup] at hx
    obtain ⟨z,hz,x',hx',rfl⟩ := hx
    obtain ⟨_,t'⟩ := m.dom_ink.mpr hx'
    rw [t.unique (add hz t')]
    exact ⟨z,hz,x',t',rfl⟩
  · rintro ⟨z,hz,x',t,rfl⟩; exact add hz t

theorem back_linearize (i V) :
    (m.linearize e he).back (e i) V =
      (m.linearize e he).net.lo (e i) ⊔ m.back i V := by
  ext x
  simp only [Cut.mem_sup, mem_back, ink_linearize]
  exact ⟨fun ⟨_,hy,_,hz,_,t,h⟩ => ⟨_,hz,_,⟨_,hy,t⟩,h⟩,
    fun ⟨_,hz,_,⟨_,hy,t⟩,h⟩ => ⟨_,hy,_,hz,_,t,h⟩⟩

variable {φ : Type} [PartialOrder φ] [Finite φ]

/-- Universal property for maps out of a linearization. -/
theorem linearize_tracks {n : Mural φ X' Y'} {d : κ → φ} {f g} (hd : StrictMono d)
    (h : m.Tracks n (d ∘ e) f g) : (m.linearize e he).Tracks n d f g := by
  intro j x y t
  obtain ⟨i,rfl⟩ := e.surjective j
  obtain ⟨z,hz,x',t',rfl⟩ := (m.ink_linearize ..).mp t
  have le : f.map ((m.linearize e he).net.lo (e i)) ≤ n.net.lo (d (e i)) :=
    h.net (s := LowerSet.pullAlong e he (.Iio (e i))) (t := .Iio _) fun _ hj => hd hj
  simpa using (n.ker_ink.mpr (Hom.map_le.mp le hz)).add (h t')

theorem linearize_eq {n : Mural κ X Y} (h : m.Tracks n e X.id Y.id) :
    m.linearize e he = n :=
  (Matches.of_tracks (e := OrderIso.refl _) (f := .refl X) (g := .refl Y)
    (m.linearize_tracks e he strictMono_id h)).eq

@[simp] theorem linearize_refl : m.linearize (.refl ι) monotone_id = m :=
  m.linearize_eq _ _ (.refl m)

theorem linearize_trans (d : κ ≃ φ) (hd : Monotone d) :
    m.linearize (e.trans d) (hd.comp he) = (m.linearize e he).linearize d hd :=
  m.linearize_eq _ _ ((m.tracks_linearize e he).trans ((m.linearize e he).tracks_linearize d hd))

theorem Tracks.linearize {m : Mural ι X Y} {n : Mural ι X' Y'} {f g}
    (h : m.Tracks n id f g) :
    (m.linearize e he).Tracks (n.linearize e he) id f g :=
  m.linearize_tracks e he strictMono_id (h.trans (n.tracks_linearize e he))

theorem Matches.linearize {m : Mural ι X Y} {n : Mural ι X' Y'} {f g}
    (h : m.Matches n (.refl _) f g) :
    (m.linearize e he).Matches (n.linearize e he) (.refl _) f g :=
  .of_tracks (Tracks.linearize e he h.tracks)

/-- Pure reindexing. -/
def reindex (e : ι ≃o κ) : Mural κ X Y :=
  m.linearize e.toEquiv e.monotone

theorem matches_reindex (e : ι ≃o κ) :
    m.Matches (m.reindex e) e (.refl X) (.refl Y) :=
  .of_tracks (m.tracks_linearize _ _)

theorem apply_linearize (i U) : (m.linearize e he).apply (e i) U =
    m.apply i ((m.linearize e he).net.lo (e i) ⊔ U) := by
  let L := (m.linearize e he).net.lo (e i)
  ext
  simp only [mem_apply, ink_linearize, Cut.mem_sup]
  constructor
  · rintro ⟨_,hx,z,hz,x',t,rfl⟩
    exact ⟨x',⟨_,L.neg_mem hz,_,hx,neg_add_cancel_left _ _⟩,t⟩
  · rintro ⟨_,⟨z,hz,x,hx,rfl⟩,t⟩
    exact ⟨x,hx,_,L.neg_mem hz,_,t,neg_add_cancel_left _ _⟩

end Mural

instance {α : Type*} [Finite α] : Finite (LinearExtension α) := inferInstanceAs (Finite α)

instance {α : Type*} [Fintype α] : Fintype (LinearExtension α) :=
  inferInstanceAs (Fintype α)

omit [Finite ι] in
def Net.order : ι ≃ LinearExtension ι := Equiv.refl _

omit [Finite ι] in
theorem Net.order_mono : Monotone (Net.order (ι := ι)) := toLinearExtension.monotone

omit [Finite ι] in
theorem Net.prior_eq_Iio [Std.Total (α := ι) (· ≤ ·)] (i : ι) : prior i = LowerSet.Iio i := by
  refine le_antisymm ?_ (Iio_le_prior i)
  intro j hj
  change toLinearExtension j < toLinearExtension i at hj
  rcases total_of (· ≤ ·) j i with h|h
  · exact lt_of_le_of_ne h (fun e => hj.ne (congrArg _ e))
  · exact (hj.not_ge (toLinearExtension.monotone h)).elim

namespace Mural
variable (m : Mural ι X Y)

theorem apply_lo_sup (i U) :
    m.apply i (m.net.lo i ⊔ U) = m.apply i U := by
  apply le_antisymm _ (m.apply_mono i le_sup_right)
  intro y hy
  obtain ⟨x,hx,t⟩ := m.mem_apply.mp hy
  obtain ⟨z,hz,x',hx',rfl⟩ := Cut.mem_sup.mp hx
  exact m.mem_apply.mpr ⟨x',hx', by simpa using t.sub (m.ker_ink.mpr hz)⟩

/-- Our choice of linearization. -/
abbrev toLinear : Mural (LinearExtension ι) X Y := m.linearize Net.order Net.order_mono

theorem lo_toLinear (i) :
    m.toLinear.net.lo (Net.order i) = m.net (Net.prior i) := rfl

theorem apply_toLinear (i U) : m.toLinear.apply (Net.order i) U =
    m.apply i (m.net (Net.prior i) ⊔ U) :=
  m.apply_linearize Net.order Net.order_mono i U

variable [C.Full]

theorem map_pin_linear (i U) :
    (m.pin i).map (m.linear U) = m.apply i (m.net (Net.prior i) ⊔ U) := by
  rw [← (m.split_linear U).apply_back, m.back_linear]
  exact eq_of_forall_ge_iff fun _ => by
    rw [apply_le, apply_le, inf_comm (_ ⊔ _), ← inf_assoc, inf_idem]

theorem map_pin_linear_eq [Std.Total (α := ι) (· ≤ ·)] (i U) :
    (m.pin i).map (m.linear U) = m.apply i U := by
  rw [map_pin_linear, Net.prior_eq_Iio]; exact m.apply_lo_sup ..

theorem linear_eq_iSup [Std.Total (α := ι) (· ≤ ·)] (U) :
    m.linear U = ⨆ i, m.apply i U := by
  let := Fintype.ofFinite ι
  simpa only [m.map_pin_linear_eq] using (Ortho.iSup_map m.sum_pin (m.split_linear U)).symm

theorem linear_toLinear (U) : m.toLinear.linear U = m.linear U := by
  let := Fintype.ofFinite ι
  rw [m.toLinear.linear_eq_iSup, ← Net.order.surjective.iSup_comp]
  simpa only [apply_toLinear, map_pin_linear] using Ortho.iSup_map m.sum_pin (m.split_linear U)

end Mural
end OAI.NumberTheory.BSD
