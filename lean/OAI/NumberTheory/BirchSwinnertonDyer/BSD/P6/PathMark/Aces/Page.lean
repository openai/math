module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Aces.Vanish

/-!
# The two-step filtration argument for GL

In `reduce_columns` we subtract a total boundary to cancel the highest
horizontal component without changing any higher one. Reducing to columns 0
and 1 gives the surjectivity and kernel statements in `pageGL`.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

noncomputable section

namespace BSD.P6.PathMark.Aces

open Paint

variable {C : Type 1} [Category.{0} C] [Preadditive C] [Ship C]
  {A : Aces C} [Plain A] {k : ℕ} {d : ℤ}

/-- Cancel a horizontal boundary of a vertical cycle, up to a vertical boundary. -/
theorem cancel_noise (x : Cy (A.Tube k) d) (hx : Nice d x.val)
    (h : mark x ∈ A.noise k d) :
    ∃ y : Row (A.Tube (k+1)), ∃ z, Nice d y ∧ bd y = 0 ∧ Nice (d+1) z ∧ x.val = cut y + bd z := by
  obtain ⟨y,hy,e⟩ := h
  obtain ⟨u,hu,rfl⟩ := A.chip.nice_rep hy
  rw [score_mark] at e
  let v := x - (⟨_,cut_cy u⟩ : Cy (A.Tube k) d)
  have hv : mark v = 0 := by unfold v; rw [map_sub,e,sub_self]
  obtain ⟨z,hz,g⟩ := A.chip.nice_fill v (hx.sub hu.cut) hv
  refine ⟨u,z,hu,bd_cy _,hz,?_⟩
  rw [g]; exact (add_sub_cancel _ _).symm


/-- If a row is a horizontal boundary modulo vertical,
hit its top by a total boundary. -/
theorem hit_noise (x : Cy (A.Tube k) (d-k)) (hx : Nice (d-k) x.val)
    (h : mark x ∈ A.noise _ _) :
    ∃ y ∈ A.tone (d+1), δ y k = x.val ∧ ∀ j > k, δ y j = 0 := by
  obtain ⟨y,z,hy,by0,hz,e⟩ := cancel_noise x hx h
  refine ⟨strip (k+1) y + strip k (sgn k • z), ?_, ?_, ?_⟩
  · refine Submodule.add_mem _ (tone_strip ?_) (tone_strip ?_)
    · rwa [show d+1-(↑(k+1 : ℕ))=d-k by omega]
    · rw [show d+1-k=d-k+1 by omega]; exact hz.smul _
  · rw [δ_apply,e]
    simp [smul_smul,add_comm]
  · intro j hj
    rw [map_add,δ_strip_succ,by0,map_zero,smul_zero,zero_add,Pi.add_apply,δ_apply]
    have hi : j+1 ≠ k := by omega
    simp [hi,hj.ne']

omit [Preadditive C] [Ship C] [Plain A] in
theorem top_cy {u : A.Canvas} (hu : u ∈ A.tone d)
    (h : δ u k = 0) (e : u (k+1) = 0) :
    u k ∈ Cy (A.Tube k) (d-k) := by
  rw [δ_apply,e,map_zero,add_zero] at h
  refine mem_cy.mpr ⟨(hu k).grade, ?_⟩
  simpa [smul_smul] using congrArg (sgn k • ·) h

omit [Preadditive C] [Ship C] [Plain A] in
theorem top_chord {u : A.Canvas} (hu : u ∈ A.tone d)
    (g : u (k+1) ∈ Cy (A.Tube (k+1)) (d-(k+1 : ℕ))) (h : δ u k = 0) :
    mark ⟨_,g⟩ ∈ A.chord _ _ := by
  refine chord_mem.mpr ⟨groove_mark _ (hu _), ?_⟩
  rw [score_mark, mark_zero]
  refine ⟨(-sgn k) • u k, ?_, ?_⟩
  · rw [show d-(↑(k+1 : ℕ))+1 = d-k by omega]
    exact (hu k).grade.smul _
  · rw [δ_apply,add_eq_zero_iff_neg_eq] at h
    rw [map_smul,neg_smul,h]

variable [Linear ℚ C]

/-- If total boundary below column r, we may reduce to at most column r. -/
theorem reduce_columns {u : A.Canvas} (hu : u ∈ A.tone d)
    (r : ℕ) (h : ∀ j ≥ r, δ u j = 0) :
    ∃ y ∈ A.tone (d+1), ∃ v ∈ A.tone d,
      u = v + δ y ∧ δ u = δ v ∧ ∀ j > r, v j = 0 := by
  have e : ∀ j > r + d.toNat, u j = 0 := fun j hj => tone_over hu (by omega)
  generalize d.toNat = n at e
  induction n generalizing u with
  | zero => exact ⟨0,Submodule.zero_mem _,u,hu,by simp,rfl,e⟩
  | succ n ih =>
    let k := r+n
    have g := top_cy hu (h (k+1) (by omega)) (e _ (by omega))
    obtain ⟨z,hz,ez,tz⟩ := hit_noise ⟨_,g⟩ (hu _) (chord_vanish (top_chord hu g (h k (by omega))))
    have dz : δ z ∈ A.tone d := by simpa using tone_δ hz
    have p : δ (u - δ z) = δ u := by simp
    have t (j) (hj : k < j) : (u - δ z) j = 0 := by
      rw [Pi.sub_apply]
      by_cases s : j=k+1
      · subst j; rw [ez]; exact sub_self _
      · rw [e j (by omega),tz j (by omega),sub_self]
    obtain ⟨y,hy,v,hv,eq,ev,tv⟩ := ih (Submodule.sub_mem _ hu dz) (by rwa [p]) t
    exact ⟨y+z, Submodule.add_mem _ hy hz, v,hv,
      by rw [map_add, ← add_assoc, ← eq,sub_add_cancel],
      p.symm.trans ev,tv⟩

theorem onto_red (u : A.K d) : ∃ x, A.red x = u := by
  obtain ⟨u,rfl⟩ := ink_rep u
  obtain ⟨hu,h0⟩ := mem_lap.mp u.property
  obtain ⟨y,hy,v,hv,e,p,t⟩ := reduce_columns hu 0 (by simp [h0])
  rw [h0] at p
  have g : v 0 ∈ Cy (A.Tube 0) d := by
    simpa using top_cy hv (congrFun p.symm 0) (t 1 (by decide))
  let x : Cy C d := ⟨push A.peel (v 0), push_cy _ g⟩
  have hx : Cured x.val := (hv 0).cured.push _
  refine ⟨⟨mark x,light_mark x hx⟩,?_⟩
  have vx : A.vstrip x.val = v := by
    funext j
    simp only [vstrip,x,LinearMap.comp_apply,push_push,peel_bare,push_id]
    cases j; exact strip_here _
    simp [t]
  symm; rw [A.red_mark x hx,ink_eq]
  refine ⟨y,hy,?_⟩
  change δ y = u.val - A.vstrip x.val
  rw [vx,e]; simp

omit [Linear ℚ C] in
theorem hit_zero (x : Cy (A.Tube 0) d) (hx : Nice d x.val)
    (h : mark x ∈ A.noise _ _) :
    ∃ y ∈ A.tone (d+1), δ y 0 = x.val ∧ ∀ j > 0, δ y j = 0 := by
  have H := hit_noise (A := A) (d := d) (k := 0)
  rw [Nat.cast_zero, sub_zero] at H
  exact H x hx h

theorem kernel_red (x : Light C d) :
    A.red x = 0 ↔ ∃ y, deficit (parcel C) y = x := by
  rw [← noise_bare (A := A)]
  obtain ⟨x,hx,rfl⟩ := light_rep x
  rw [A.red_mark x hx, ink_zero]
  let z : Cy (A.Tube 0) d := ⟨_,push_cy A.bare x.property⟩
  have gz : Nice d z.val := ⟨at_cy _, hx.push _, trivial⟩
  change (∃ u ∈ A.tone (d+1), δ u = strip 0 z.val) ↔ mark z ∈ A.noise 0 d
  constructor
  · rintro ⟨u,hu,e⟩
    obtain ⟨_, -, v, hv, -, p, t⟩ := reduce_columns hu 1 (fun j hj => by
      rw [e,strip_away]; omega)
    rw [e] at p
    have g : v 1 ∈ Cy (A.Tube 1) d := by
      simpa using top_cy (k := 1) hv (by rw [← p]; simp) (t 2 (by decide))
    have ng : Nice d (v 1) := by simpa using hv 1
    refine ⟨mark ⟨_,g⟩, groove_mark _ ng, ?_⟩
    symm
    rw [score_mark, mark_eq]
    refine ⟨v 0, by simpa using (hv 0).grade, ?_⟩
    change bd (v 0) = z.val - cut (v 1)
    rw [eq_sub_iff_add_eq]
    simpa [δ_apply] using congrFun p.symm 0
  · intro h
    obtain ⟨y,hy,e,t⟩ := hit_zero z gz h
    refine ⟨y,hy,?_⟩
    funext j; cases j
    · simpa using e
    · simp [t]

end BSD.P6.PathMark.Aces

namespace BSD.P6.PathMark.Aces

open Paint

theorem pageGL {C : Type 1} [Category.{0} C] [Preadditive C] [Linear ℚ C]
    (A : Aces C) (P : Parcel C) (h : A.Halves) : A.GL P := by
  let : Ship C := ⟨P⟩
  have : Plain A := ⟨h⟩
  exact ⟨fun _ => onto_red _, kernel_red⟩

end BSD.P6.PathMark.Aces

end
end OAI.NumberTheory.BirchSwinnertonDyer
