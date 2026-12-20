module

public import OAI.NumberTheory.BSD.RADCOM.EC.Coord.Condition

/-!
# Combining reconstruction factors for frames

A frame lax with reconstruction factor d reconstructs d times
the input section; adding factors by concatenation we'll be able
to recover genuine frames. We keep fields of definition in the
same package for convenience.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM

open AG

variable {X Y : Space KB} {L : Line X} {M : Line Y}
variable {ι κ : Type} {r : RP} {v : Abs r} {K : NF} {C : ℝ} {d d' : ℚ}

namespace Frame

/-- Reconstruction with factor d; sections and coordinates over K. -/
structure Lax [X.GalStable] [Fintype ι] (F : Frame X ι) (L : Line X) (K : NF)
    (d : ℚ) : Prop where
  sec_mem (i : ι) : F.sec i ∈ L.sects
  sec_over (i : ι) : (F.sec i).Over K
  reconstruct ⦃s⦄ : s ∈ L.sects → F.synth (F.coord s) = (d : KB) • s
  coord_mem ⦃s⦄ : s ∈ L.sects → s.Over K → ∀ i, F.coord s i ∈ K

variable {F : Frame X ι}

section
variable [X.GalStable] [Fintype ι]

lemma For.lax (hF : F.For L) (hK : F.Over K) : F.Lax L K 1 :=
  ⟨hF.sec_mem, hK.sec_over, fun _ hs => by simpa using hF.synth_coord hs,
    fun _ hs => hK.coord_mem hF hs⟩

lemma Lax.isFor (h : F.Lax L K 1) : F.For L :=
  ⟨h.sec_mem, fun _ hs => by simpa using h.reconstruct hs⟩

lemma Lax.over (h : F.Lax L K d) : F.Over K :=
  ⟨h.sec_over, fun i j => h.coord_mem (h.sec_mem j) (h.sec_over j) i⟩

end

/-! ## Reindex -/

def reindex (F : Frame X ι) (e : ι ≃ κ) : Frame X κ where
  sec i := F.sec (e.symm i)
  coord := LinearMap.pi fun i => (LinearMap.proj (e.symm i)).comp F.coord

lemma Lax.reindex [X.GalStable] [Fintype ι] [Fintype κ]
    (h : F.Lax L K d) (e : ι ≃ κ) :
    (F.reindex e).Lax L K d where
  sec_mem i := h.sec_mem (e.symm i)
  sec_over i := h.sec_over (e.symm i)
  reconstruct s hs := by
    exact (e.symm.sum_comp (fun i => F.coord s i • F.sec i)).trans (h.reconstruct hs)
  coord_mem _ hs hk i := h.coord_mem hs hk (e.symm i)

lemma Loss.reindex [X.Group] (h : F.Loss v L C) (e : ι ≃ κ) :
    (F.reindex e).Loss v L C :=
  ⟨h.nonneg, fun i => h.sec (e.symm i), fun _ hs _ hb i => h.coord hs hb (e.symm i)⟩

/-! ## Concatenation -/

def concat (F : Frame X ι) (G : Frame X κ) : Frame X (ι ⊕ κ) where
  sec := Sum.elim F.sec G.sec
  coord := LinearMap.pi (Sum.elim
    (fun i => (LinearMap.proj i).comp F.coord)
    (fun i => (LinearMap.proj i).comp G.coord))

variable {G : Frame X κ}

lemma Lax.concat [X.GalStable] [Fintype ι] [Fintype κ]
    (h : F.Lax L K d) (k : G.Lax L K d') :
    (F.concat G).Lax L K (d+d') where
  sec_mem
    | .inl i => h.sec_mem i
    | .inr i => k.sec_mem i
  sec_over
    | .inl i => h.sec_over i
    | .inr i => k.sec_over i
  reconstruct s hs := by
    rw [synth_apply, Fintype.sum_sum_type, Rat.cast_add, add_smul]
    exact congrArg₂ (· + ·) (h.reconstruct hs) (k.reconstruct hs)
  coord_mem _ hs hk
    | .inl i => h.coord_mem hs hk i
    | .inr i => k.coord_mem hs hk i

lemma Loss.concat [X.Group] (h : F.Loss v L C) (k : G.Loss v L C) :
    (F.concat G).Loss v L C where
  nonneg := h.nonneg
  sec
    | .inl i => h.sec i
    | .inr i => k.sec i
  coord _ hs _ hb
    | .inl i => h.coord hs hb i
    | .inr i => k.coord hs hb i

/-! ## Scaling -/

/-- Scale frame elements. -/
def scale (F : Frame X ι) (q : ℚ) : Frame X ι where
  sec i := (q : KB) • F.sec i
  coord := F.coord

lemma Lax.scale [X.GalStable] [Fintype ι] (h : F.Lax L K d) (q : ℚ) :
    (F.scale q).Lax L K (q*d) where
  sec_mem i := L.sects.smul_of_tower_mem _ (h.sec_mem i)
  sec_over i := (h.sec_over i).smul (SubfieldClass.ratCast_mem K q)

  reconstruct _ hs := by
    rw [Rat.cast_mul, mul_smul, ← h.reconstruct hs, synth_apply, synth_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_comm .. |>.symm
  coord_mem _ hs hk i := h.coord_mem hs hk i

lemma Loss.scale [X.Group] (h : F.Loss v L C) (q : ℚ)
    {D : ℝ} (hD : 1 ≤ D) (hle : v.abs (q : KB) ≤ D) :
    (F.scale q).Loss v L (D*C) where
  nonneg := mul_nonneg (zero_le_one.trans hD) h.nonneg
  sec i x := by
    show L.size v ((q : KB) • F.sec i) x ≤ D * C
    rw [Line.size_smul]
    exact mul_le_mul hle (h.sec i x) (L.size_nonneg ..) (zero_le_one.trans hD)
  coord _ hs _ hb i :=
    (h.mono (le_mul_of_one_le_left h.nonneg hD)).coord hs hb i

/-! ## Change of space -/

def via (F : Frame X ι) (f : Y.Fn →ₗ[KB] X.Fn)
    (g : X.Fn →ₗ[KB] Y.Fn) : Frame Y ι where
  sec i := g (F.sec i)
  coord := F.coord.comp f

variable {f : Y.Fn →ₗ[KB] X.Fn} {g : X.Fn →ₗ[KB] Y.Fn}

lemma via_sec (i) : (F.via f g).sec i = g (F.sec i) := rfl

lemma via_coord (s) : (F.via f g).coord s = F.coord (f s) := rfl

lemma via_synth [Fintype ι] (x) : (F.via f g).synth x = g (F.synth x) := by
  simp only [synth_apply, via_sec, map_sum, map_smul]

lemma via_proj (h : ∀ i, f (g (F.sec i)) = F.sec i) :
    (F.via f g).proj = F.proj := by
  ext i j
  rw [proj_apply, proj_apply, via_sec, via_coord, h]

lemma Lax.via [X.GalStable] [Y.GalStable] [Fintype ι]
    (h : F.Lax L K 1)
    (hf : ∀ s ∈ M.sects, f s ∈ L.sects)
    (hg : ∀ s ∈ L.sects, g s ∈ M.sects)
    (hfK : ∀ s ∈ M.sects, s.Over K → (f s).Over K)
    (hgK : ∀ s ∈ L.sects, s.Over K → (g s).Over K)
    (hid : ∀ s ∈ M.sects, g (f s) = (d : KB) • s) :
    (F.via f g).Lax M K d where
  sec_mem i := hg _ (h.sec_mem i)
  sec_over i := hgK _ (h.sec_mem i) (h.sec_over i)
  reconstruct _ hs := by
    rw [via_synth, via_coord, h.isFor.synth_coord (hf _ hs), hid _ hs]
  coord_mem _ hs hk := h.coord_mem (hf _ hs) (hfK _ hs hk)

lemma Loss.via [X.Group] [Y.Group] (h : F.Loss v L C) {D : ℝ}
    (hD : C ≤ D) (hs : ∀ i, F.sec i ∈ L.sects)
    (hf : ∀ s ∈ M.sects, f s ∈ L.sects)
    (hfb : ∀ s ∈ M.sects, ∀ B, (∀ y, M.size v s y ≤ B) →
      ∀ x, L.size v (f s) x ≤ B)
    (hgb : ∀ s ∈ L.sects, (∀ x, L.size v s x ≤ C) →
      ∀ y, M.size v (g s) y ≤ D) :
    (F.via f g).Loss v M D where
  nonneg := h.nonneg.trans hD
  sec i := hgb _ (hs i) (h.sec i)
  coord _ hs _ hb := (h.mono hD).coord (hf _ hs) (hfb _ hs _ hb)

end Frame
end OAI.NumberTheory.BSD.RADCOM
