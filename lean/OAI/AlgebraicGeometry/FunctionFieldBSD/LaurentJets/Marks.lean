module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentJets.Inflate
public import Mathlib.Data.Int.Interval
public import Mathlib.Basic.Finite.Prod

/-!
# Restricting jets to individual marks
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Surf

namespace Jet

variable {k S : Type} [Field k] {d : ℕ} {w : Option ℕ}
variable {z z' : Jet k S d w} {i j : ℤ}


lemma finite_conv (z z' : Jet k S d w) (i j : ℤ) :
    Function.HasFiniteSupport
      (fun p : ℤ × ℤ ↦ cf p.1 p.2 z * cf (i-p.1) (j-p.2) z') := by
  obtain ⟨m,hm⟩ := z.bdd_cf
  obtain ⟨n,hn⟩ := z'.bdd_cf
  refine ((Set.finite_Icc (0 : ℤ) d).prod (Set.finite_Icc m (j-n))).subset ?_
  intro p h
  change cf _ _ z * cf _ _ z' ≠ 0 at h
  have h₁ := left_ne_zero_of_mul h
  have h₂ := right_ne_zero_of_mul h
  exact ⟨⟨(cf_box h₁).1, (cf_box h₁).2.1.le⟩,
    hm _ _ h₁, le_sub_comm.mp (hn _ _ h₂)⟩

lemma cf_mul_apply (hp : Box d w i j) (z z' : Jet k S d w) (s : S) :
    cf i j (z*z') s =
      ∑ᶠ p : ℤ × ℤ, cf p.1 p.2 z s * cf (i-p.1) (j-p.2) z' s := by
  rw [cf_mul hp, finsum_apply (finite_conv ..)]
  rfl

variable {S' : Type}

private def reindexL (f : S' → S) : Jet k S d w →ₗ[k] Jet k S' d w :=
  assemble (fun i j ↦ (LinearMap.funLeft k k f).comp (cf i j)) fun z ↦ by
    obtain ⟨m,hm⟩ := z.bdd_cf
    refine ⟨m, fun i j _ h ↦ hm i j (fun he ↦ h ?_)⟩
    simp [he]

variable (f : S' → S)

private lemma cf_reindexL (z : Jet k S d w) (s : S') :
    cf i j (reindexL f z) s = cf i j z (f s) := by
  by_cases hp : Box d w i j
  · rw [reindexL, cf_assemble _ _ hp]; rfl
  rw [cf_zero_of_not_box hp, cf_zero_of_not_box hp]
  rfl

/-- Restrict along a map of mark sets. -/
@[no_expose] def reindex : Jet k S d w →ₐ[k] Jet k S' d w :=
  AlgHom.ofLinearMap (reindexL f)
    (by
      refine ext fun _ _ ↦ funext fun _ ↦ ?_
      rw [cf_reindexL, cf_one, cf_one]; split_ifs <;> rfl)
    fun _ _ ↦ by
      refine ext_box fun _ _ hp ↦ funext fun _ ↦ ?_
      simp only [cf_mul_apply hp, cf_reindexL]

@[simp] lemma cf_reindex (z : Jet k S d w) (s : S') :
    cf i j (reindex f z) s = cf i j z (f s) := cf_reindexL f z s

@[simp] lemma reindex_single (c : S → k) :
    reindex f (single i j c : Jet k S d w) = single i j (fun s ↦ c (f s)) := by
  refine ext fun _ _ ↦ funext fun _ ↦ ?_
  rw [cf_reindex, cf_single, cf_single]
  split_ifs <;> rfl

@[simp] lemma reindex_cn (c : S → k) :
    reindex f (cn c : Jet k S d w) = cn (fun s ↦ c (f s)) :=
  reindex_single f _

@[simp] lemma reindex_mono : reindex f (mono i j : Jet k S d w) = mono i j :=
  reindex_single f (i := i) (j := j) 1

@[simp] lemma reindex_x : reindex f (x : Jet k S d w) = x :=
  reindex_single f (i := 1) (j := 0) 1

@[simp] lemma reindex_e : reindex f (e : Jet k S d w) = e :=
  reindex_single f (i := 1) (j := -1) 1

@[simp] lemma reindex_t : reindex f (t i : Jet k S d w) = t i :=
  reindex_single f (i := 0) (j := i) 1

@[simp] lemma reindex_resize {d' : ℕ} {w' : Option ℕ} (z : Jet k S d w) :
    reindex f (resize d' w' z) = resize d' w' (reindex f z) := by
  refine ext_box fun _ _ hp ↦ funext fun _ ↦ ?_
  rw [cf_reindex, cf_resize hp, cf_resize hp, cf_reindex]

@[simp] lemma reindex_cut {d' : ℕ} (h : d' ≤ d) (z : Jet k S d w) :
    reindex f (cut h z) = cut h (reindex f z) := reindex_resize f z

@[simp] lemma reindex_paint (b : ℕ) (z : Jet k S d) :
    reindex f (paint b z) = paint b (reindex f z) := reindex_resize f z

@[simp] lemma reindex_boost (q : ℕ) [NeZero q] (z : Jet k S d w) :
    reindex f (boost q z) = boost q (reindex f z) := by
  refine ext fun _ _ ↦ funext fun _ ↦ ?_
  rw [cf_reindex, cf_boost, cf_boost]
  split_ifs
  · rw [cf_reindex]
  · rfl

@[simp] lemma reindex_inflate (q : ℕ) [NeZero q] {d' : ℕ} (h : d' ≤ q*d) (z : Jet k S d) :
    reindex f (inflate q h z) = inflate q h (reindex f z) := by
  rw [inflate_apply, reindex_cut, reindex_boost f q z, inflate_apply]

variable {D : Dir} {m : ℤ}

lemma Bound.reindex (h : z.Bound D m) : (reindex f z).Bound D m := by
  intro a b he
  apply h
  intro hn
  exact he (funext fun s ↦ by rw [cf_reindex, hn]; rfl)

/-- Restrict to one mark. -/
abbrev spot (s : S) : Jet k S d w →ₐ[k] Jet k Unit d w :=
  reindex fun _ ↦ s

lemma ext_spot (h : ∀ s : S, spot s z = spot s z') : z = z' := by
  refine ext fun a b ↦ funext fun s ↦ ?_
  simpa only [spot, cf_reindex] using congrArg (fun u ↦ cf a b u ()) (h s)

lemma bound_iff_spot :
    z.Bound D m ↔ ∀ s : S, (spot s z).Bound D m := by
  refine ⟨fun h _ ↦ h.reindex _, ?_⟩
  intro h a b he
  by_contra! hn
  apply he
  funext s
  simpa only [spot, cf_reindex] using! (congrFun ((h s).cf_zero hn) ())

lemma Bound.spot (s : S) (h : z.Bound D m) : (spot s z).Bound D m := h.reindex _

lemma spot_surjective (s : S) : Function.Surjective (spot s : Jet k S d w → _) :=
  fun u ↦ ⟨reindex (fun _ ↦ ()) u, ext fun _ _ ↦ funext fun _ ↦ by
    rw [spot, cf_reindex, cf_reindex]⟩

variable [Finite S]

lemma exists_spots (g : S → Jet k Unit d w) : ∃ z : Jet k S d w, ∀ s, spot s z = g s := by
  let a : ℤ → ℤ → S → k := fun i j s ↦ cf i j (g s) ()
  have ha : Bounded d w a := by
    choose m hm using fun s ↦ (g s).exists_vert
    obtain ⟨m₀,hb⟩ := (Set.finite_range m).bddBelow
    refine ⟨m₀, fun i j _ he ↦ ?_⟩
    by_contra! hn
    apply he
    funext s
    dsimp only [a]
    rw [(hm s).cf_zero (show j < m s from hn.trans_le (hb ⟨s,rfl⟩))]
    rfl
  refine ⟨ofCf a, fun s ↦ ext_box fun i j hp ↦ funext fun _ ↦ ?_⟩
  rw [spot, cf_reindex, cf_ofCf ha hp]

/-- Product over the marks. -/
def spots : Jet k S d w ≃ₐ[k] (S → Jet k Unit d w) :=
  AlgEquiv.ofBijective (AlgHom.pi spot)
    ⟨fun _ _ h ↦ ext_spot fun s ↦ congrFun h s,
     fun g ↦ (exists_spots g).imp fun _ h ↦ funext h⟩

lemma spots_apply (z : Jet k S d w) (s : S) : spots z s = spot s z := rfl

lemma spot_spots_symm (g : S → Jet k Unit d w) (s : S) :
    spot s (spots.symm g) = g s :=
  congrFun (spots.apply_symm_apply g) s

end Jet
end OAI.AlgebraicGeometry.FunctionFieldBSD.Surf
