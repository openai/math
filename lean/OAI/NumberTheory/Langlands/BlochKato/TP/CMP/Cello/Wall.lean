module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello.Patch

/-!
# Walls of the rectangle
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello


variable {E : Point} {X : Sys E.R Area} {I : Finset ℕ}
  {w v u : Windows} {r i : ℕ}

/-- Union of single-leaf drops. -/
def wall (hr : r ∈ I) (w v : Windows) :=
  nullZone I ⊔ ⨆ i : I.erase r, (fan hr (taper w v i)).area

variable {hr : r ∈ I}

lemma wall_null : nullZone I ≤ wall hr w v := le_sup_left

lemma wall_piece (hi : i ∈ I.erase r) :
    (fan hr (taper w v i)).area ≤ wall hr w v :=
  (le_iSup (fun i : I.erase r => (fan hr (taper w v i)).area) ⟨i,hi⟩).trans le_sup_right

lemma wall_le {U : Area} (hn : nullZone I ≤ U)
    (hw : ∀ i ∈ I.erase r, (fan hr (taper w v i)).area ≤ U) :
    wall hr w v ≤ U := sup_le hn (iSup_le fun i => hw i i.2)

lemma taper_null (hi : i ∈ I.erase r) (hz : v i = 0) :
    (fan hr (taper w v i)).area ≤ nullZone I :=
  Fan.area_le.mpr ⟨by rfl, Set.eq_empty_of_forall_notMem (fun x hx => by
    have : 0 < taper w v i i _ := Fan.pos hx hi
    simp [hz] at this)⟩

lemma taper_congr (he : v i = u i) : taper w v i = taper w u i := by
  unfold taper; rw [he]

lemma Thinner.wall_fan (h : Thinner I r v w) :
    wall hr w v ≤ (fan hr w).area :=
  wall_le null_fan (fun _ _ => Fan.area_mono h.taper_le.fan_le)

lemma Thinner.wall_upper (h : Thinner I r u w) :
    wall hr u v ≤ wall hr w v := by
  refine wall_le wall_null (fun i hi => le_trans ?_ (wall_piece hi))
  apply Fan.area_mono
  apply Thinner.fan_le
  intro j hj
  rcases eq_or_ne j i with rfl|e
  · simp
  · simpa [e] using h j hj

lemma wall_add (hi : i ∈ I.erase r) (hz : u i = 0)
    (he : ∀ j, j ≠ i → v j = u j) :
    wall hr w v = (fan hr (taper w v i)).area ⊔ wall hr w u := by
  refine le_antisymm (wall_le (wall_null.trans le_sup_right) ?_)
    (sup_le (wall_piece hi) (wall_le wall_null ?_))
  · intro j hj
    rcases eq_or_ne j i with rfl|e
    · exact le_sup_left
    · rw [taper_congr (he j e)]
      exact (wall_piece hj).trans le_sup_right
  · intro j hj
    rcases eq_or_ne j i with rfl|e
    · exact (taper_null hj hz).trans wall_null
    · rw [← taper_congr (he j e)]
      exact wall_piece hj

namespace Run
variable {D : Deck} (c : Run X D)

lemma dark_top : c.dark hr w v ⊤ = zeroOn X I (wall hr w v) := by
  ext
  rw [Scope.mem_dark,wall,c.vanish_sup,c.vanish_iSup,and_iff_right c.vanish_null]
  simp [Scope.ky_top_zero]

lemma loose_wall (fi : I ⊆ D.base) (hw : Tight c.a.h I r w)
    (le : Thinner I r v w) : Loose X I (wall hr w v) := by
  suffices aux : ∀ t : Finset ℕ, t ⊆ I.erase r →
      ∀ v, Thinner I r v w → (∀ j ∈ I.erase r, j ∉ t → v j = 0) →
      Loose X I (wall hr w v) from aux _ le_rfl v le (fun _ h n => (n h).elim)
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro _ v _ hz
    have e : wall hr w v = nullZone I := le_antisymm
      (wall_le le_rfl (fun i hi => taper_null hi (hz i hi (by simp)))) wall_null
    rw [e]
    exact c.null_loose
  | @insert i t _ ih =>
    intro ht v hv hz
    have hi := ht (Finset.mem_insert_self ..)
    let u : Windows := Function.update v i 0
    have hui : u i = 0 := Function.update_self ..
    have he (j) (e : j ≠ i) : u j = v j := Function.update_of_ne e ..
    have hu : Thinner I r u (taper w v i) := by
      intro j hj
      rcases eq_or_ne j i with rfl|e
      · rw [hui]; exact Win.zero_le _
      · rw [he j e,taper_ne e]; exact hv j hj
    have smaller := ih ((Finset.subset_insert ..).trans ht) u (hu.trans hv.taper_le)
      (fun j hj hjt => by
        rcases eq_or_ne j i with rfl|e
        · exact hui
        rw [he j e]; exact hz _ hj (by simp [e,hjt]))
    rw [wall_add hi hui (fun j e => (he j e).symm)]
    refine c.sup_loose (c.loose_fan ..) smaller (fun x hx => ?_)
    rw [← Scope.ky_top_zero (S:=c.toScope), ← c.dark_top]
    refine c.raise_top fi hw hu hv.taper_le _ ?_
    rw [c.dark_top]
    exact zeroOn_down (le_inf hu.wall_fan hv.taper_le.wall_upper) hx

lemma loose_step (fi : I ⊆ D.base) (hw : Tight c.a.h I r w)
    (le : Thinner I r v w) {U : Area}
    (eq : U ⊓ (fan hr w).area = wall hr w v)
    (l : Loose X I (U ⊔ (fan hr w).area)) : Loose X I U :=
  c.back_loose l (eq.symm ▸ c.loose_wall fi hw le)

/-- If the overlap with a previously realized grid is a wall, we can
change a dark value to full depth while keeping zero on that previous
grid. -/
lemma shadow (fi : I ⊆ D.base) (hw : Tight c.a.h I r w)
    (le : Thinner I r v w) {U : Area}
    (sub : (fan hr w).area ⊓ U ≤ wall hr w v)
    (l : Loose X I ((fan hr w).area ⊔ U))
    {d : WithTop ℝ} (quant : d ≠ ⊤ → c.a.Good I r w ∧ c.a.Good I r v)
    (hd : ↑c.toll ≤ d)
    (x) (hx : x ∈ c.dark hr w v d) :
    ∃ z ∈ zeroOn X I U, z - x ∈ c.ky hr w d := by
  obtain ⟨y,hy,e⟩ := c.raise fi hw le .refl (fun h => ⟨(quant h).1,quant h⟩) hd x hx
  rw [c.dark_top] at hy
  obtain ⟨z,hz,h0⟩ := c.pair l (x:=y) (y:=0) (by rw [sub_zero]; exact zeroOn_down sub hy)
  rw [← Scope.ky_top_zero (S:=c.toScope)] at hz
  rw [sub_zero] at h0
  refine ⟨_,h0,?_⟩
  rw [← sub_add_sub_cancel z y x]
  exact Submodule.add_mem _ (Scope.of_top hz) e

end Run

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello
