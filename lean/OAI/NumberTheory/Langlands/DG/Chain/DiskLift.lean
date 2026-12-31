module

public import OAI.NumberTheory.Langlands.DG.Chain.Homology

/-! # A degreewise disk lifting property -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.DG.Chain

variable {A B : Ch} (f : Chain A B)

/-- Disk lifting in degree n. -/
def DiskLift (n : ℤ) : Prop :=
  ∀ a b, Deg (n+1) a → A.d a = 0 → Deg n b → f a = B.d b →
    ∃ x, Deg n x ∧ A.d x = a ∧ f x = b

private theorem surj (n : ℤ) : Function.Surjective (A.π n) :=
  Submodule.mkQ_surjective _

private theorem eq_iff (n : ℤ) (x y : A.cycles n) :
    A.π n x = A.π n y ↔ ∃ t, Deg (n-1) t ∧ A.d t = x.val - y.val :=
  Submodule.Quotient.eq _

private theorem zero_iff (n : ℤ) (x : A.cycles (n+1)) :
    A.π (n+1) x = 0 ↔ ∃ t, Deg n t ∧ A.d t = x.val := by
  rw [← map_zero (A.π (n+1)), eq_iff]
  simp

variable {f} {n : ℤ}

theorem DiskLift.surj_h (h : f.DiskLift n) : Function.Surjective (f.homology n) := by
  intro β
  obtain ⟨b,rfl⟩ := surj n β
  obtain ⟨x,dx,z,e⟩ := h 0 b (Deg.zero ..) (map_zero _) b.property.1
    ((map_zero _).trans b.property.2.symm)
  exact ⟨A.π _ ⟨x,dx,z⟩, by rw [homology_π]; exact congrArg _ (Subtype.ext e)⟩


theorem DiskLift.inj_h (h : f.DiskLift n) : Function.Injective (f.homology (n+1)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a
  obtain ⟨x,rfl⟩ := surj _ a
  rw [homology_π,zero_iff,zero_iff]
  rintro ⟨b,db,e⟩
  obtain ⟨y,dy,z,_⟩ := h _ _ x.property.1 x.property.2 db e.symm
  exact ⟨y,dy,z⟩

theorem diskLift_of
    (hs : ∀ b, Deg (n-1) b → ∃ x, Deg (n-1) x ∧ f x = b)
    (h : Function.Surjective (f.homology n))
    (k : Function.Injective (f.homology (n+1))) : f.DiskLift n := by
  intro a b ha da hb e
  have : A.π (n+1) ⟨a,ha,da⟩ = 0 :=
    k (by rw [homology_π,map_zero,zero_iff]; exact ⟨b,hb,e.symm⟩)
  obtain ⟨x,dx,z⟩ := (zero_iff _ _).mp this
  change A.d x = a at z
  let y : B.cycles n := ⟨b - f x,hb.sub (f.deg dx),by
    change B.d _ = 0
    rw [map_sub,f.d,z,e,sub_self]⟩
  obtain ⟨u,hu⟩ := h (B.π n y)
  obtain ⟨v,rfl⟩ := surj _ u
  rw [homology_π,eq_iff] at hu
  obtain ⟨w,dw,ew⟩ := hu
  obtain ⟨t,dt,rfl⟩ := hs _ dw
  change B.d (f t) = f v.val - (b - f x) at ew
  refine ⟨x + (v.val - A.d t),dx.add (v.property.1.sub (by simpa using dt.d)),?_,?_⟩
  · rw [map_add,z,map_sub,v.property.2,A.dd,sub_zero,add_zero]
  · rw [map_add,map_sub,← f.d,ew,sub_sub_cancel,add_sub_cancel]

end OAI.NumberTheory.Langlands.DG.Chain
