module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Filtration

/-!
# Pure Hodge complexes

A criterion on a complex with two decreasing filtrations. We don't include
monotonicity or boundedness in this criterion.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Function

namespace BSD.Plate.DG

variable {A B C : DG} {i j k : ℤ}

structure Pure (A : DG) (r : ℤ) (F G : ℤ → A.Sub) : Prop where
  adapted_f (p) : (F p).Adapted
  adapted_g (q) : (G q).Adapted
  split (i p : ℤ) (x : A.H) : A.H.Deg i x →
    ∃ y ∈ (F p).hIm, ∃ z ∈ (G (i+r+1-p)).hIm, x = y + z
  disjoint (i p : ℤ) (x : A.H) : A.H.Deg i x →
    x ∈ (F p).hIm → x ∈ (G (i+r+1-p)).hIm → x = 0

namespace Pure

variable {r p q : ℤ} {F G : ℤ → A.Sub}

theorem swap (h : A.Pure r F G) : A.Pure r G F where
  adapted_f := h.adapted_g
  adapted_g := h.adapted_f
  split i q x dx := by
    obtain ⟨y,hy,z,hz,e⟩ := h.split i (i+r+1-q) x dx
    exact ⟨z,by simpa using hz,y,hy,e.trans (add_comm ..)⟩
  disjoint i q x dx hg hf := h.disjoint i _ x dx hf (by simpa)

theorem split_deg (h : A.Pure r F G) (i p) {x} (dx : A.H.Deg i x) :
    ∃ y z, A.H.Deg i y ∧ y ∈ (F p).hIm ∧ A.H.Deg i z ∧ z ∈ (G (i+r+1-p)).hIm ∧
      x = y + z := by

  obtain ⟨y,hy,z,hz,rfl⟩ := h.split i p x dx
  exact ⟨_,_,deg_part .., Sub.part_mem _ hy _, deg_part .., Sub.part_mem _ hz _,
    dx.eq.symm.trans (map_add ..)⟩

theorem ge (h : A.Pure r F G) (anti : Antitone G)
    (f : (F p).hIm = ⊤) (g : (G q).hIm = ⊤) :
    A.H.GE (p+q-r) := by
  intro i hi x dx
  exact h.disjoint i p x dx (by simp [f])
    (Sub.hIm_mono (anti (by omega : i+r+1-p ≤ q)) (by simp [g]))

theorem le (h : A.Pure r F G) (anti : Antitone G)
    (f : (F p).hIm = ⊥) (g : (G q).hIm = ⊥) :
    A.H.LE (p+q-r-2) := by
  intro i hi x dx
  obtain ⟨y,hy,z,hz,rfl⟩ := h.split i p x dx
  have y0 : y = 0 := by simpa [f] using hy
  have z0 : z = 0 := by
    simpa [g] using Sub.hIm_mono (anti (by omega : q ≤ i+r+1-p)) hz
  simp [y0,z0]

theorem of_family {I : Type} {B : I → DG} {t k : I → ℤ}
    {F' G' : (a : I) → ℤ → (B a).Sub}
    (f : (a : I) → A.H.Hom (B a).H (k a))
    (bij : Bijective (fun x a ↦ f a x))
    (h : ∀ a, (B a).Pure (t a) (F' a) (G' a))
    (u v : I → ℤ) (twist : ∀ a, u a + v a + r = k a + t a)
    (ef : ∀ p x, x ∈ (F p).hIm ↔ ∀ a, f a x ∈ (F' a (p+u a)).hIm)
    (eg : ∀ q x, x ∈ (G q).hIm ↔ ∀ a, f a x ∈ (G' a (q+v a)).hIm)
    (af : ∀ p, (F p).Adapted)
    (ag : ∀ q, (G q).Adapted) :
    A.Pure r F G := by
  have eq i p a : i+k a+t a+1-(p+u a) = i+r+1-p+v a := by
    specialize twist a
    omega
  refine ⟨af,ag,?_,?_⟩
  · intro i p x dx
    choose y hy z hz e using fun a ↦ (h a).split _ (p+u a) _ ((f a).deg dx)
    obtain ⟨y,rfl⟩ := bij.2 y
    obtain ⟨z,rfl⟩ := bij.2 z
    exact ⟨y,(ef p y).mpr hy,z,(eg _ z).mpr (by simpa only [eq] using hz),
      bij.1 (funext fun a ↦ (e a).trans (map_add ..).symm)⟩

  · intro i p x dx xf xg
    exact bij.1 (funext fun a ↦ by
      simp only [map_zero]
      exact (h a).disjoint _ _ _ ((f a).deg dx) ((ef p x).mp xf a) (by rw [eq]; exact (eg ..).mp xg a))

variable {t : ℤ} {F' G' : ℤ → B.Sub}

theorem of_along (h : B.Pure t F' G')
    (f : A.H.Hom B.H k) (u v : ℤ) (twist : u + v + r = k + t)
    (ef : ∀ p, (F p).Along (F' (p+u)) f)
    (eg : ∀ q, (G q).Along (G' (q+v)) f) :
    A.Pure r F G := by
  refine of_family (B := fun _ : Unit ↦ B) (k := fun _ ↦ k) (fun _ ↦ f) ?_ (fun _ ↦ h)
    (fun _ ↦ u) (fun _ ↦ v) (fun _ ↦ twist) ?_ ?_
    (fun p ↦ (ef p).adapted.mpr (h.adapted_f _)) (fun q ↦ (eg q).adapted.mpr (h.adapted_g _))
  · have hf := (ef 0).bijective
    refine ⟨fun x y e ↦ hf.1 (congrFun e ()), fun y ↦ ?_⟩
    obtain ⟨x,e⟩ := hf.2 (y ())
    exact ⟨x,funext fun _ ↦ e⟩
  · exact fun p x ↦ by simp [(ef p).mem]
  · exact fun q x ↦ by simp [(eg q).mem]
theorem iff_along
    (f : A.H.Hom B.H k) (u v : ℤ) (twist : u + v + r = k + t)
    (ef : ∀ p, (F p).Along (F' (p+u)) f)
    (eg : ∀ q, (G q).Along (G' (q+v)) f) :
    A.Pure r F G ↔ B.Pure t F' G' :=
  ⟨fun h ↦ h.of_along (f.inverse (ef 0).bijective) (-u) (-v) (by omega)
    (fun p ↦ by simpa using (ef (p + -u)).inverse) (fun q ↦ by simpa using (eg (q + -v)).inverse),
   fun h ↦ h.of_along f u v twist ef eg⟩

theorem transfer
    (f : A.H.Hom B.H)
    (ef : ∀ p, (F p).Along (F' p) f)
    (eg : ∀ q, (G q).Along (G' q) f) :
    A.Pure r F G ↔ B.Pure r F' G' :=
  iff_along f 0 0 (by omega) (by simpa) (by simpa)

theorem transfer_bijective
    (f : A.Hom B) (hf : Bijective f)
    (ef : ∀ p x, f x ∈ F' p ↔ x ∈ F p)
    (eg : ∀ q x, f x ∈ G' q ↔ x ∈ G q) :
    A.Pure r F G ↔ B.Pure r F' G' :=
  transfer f.H (fun p ↦ along_of_bijective hf (ef p)) (fun q ↦ along_of_bijective hf (eg q))

end Pure
end BSD.Plate.DG

end OAI.NumberTheory.BirchSwinnertonDyer
