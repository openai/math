module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Compare.HoodPrice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.LanternSong
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Belt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchBand
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Chase

/-!
# Comparison for the residue recurrence
-/
section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Bout

open _root_.CategoryTheory CategoryTheory P2 Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Wide Depth

variable {R : Realization}
open Category Preadditive Limits Shore Rec P3.Paired P3.Vol

open OpenPort Laurent Compare Returns

variable {B : Basin} {Y : Primary} {s : Soundings} {S : Finset Nat.Primes}


abbrev ridge (s : Soundings) (S : Finset Nat.Primes) (n : ℤ) (v : Place ℚ) : ℤ :=
  ⌈-(s.pin S n v)⌉

lemma seam {v : Closings sky (opens S)} :
    ∃ p ∈ S, (v : Place ℚ) = Place.finite p := by
  obtain ⟨v,hv,ne⟩ := v
  cases v with
  | infinite w =>
    exact (ne (by
      change Place.infinite _ ∈ ({Place.infinite _} : Finset (Place ℚ))
      rw [Finset.mem_singleton]
      exact congrArg Place.infinite (Subsingleton.elim _ _))).elim
  | finite p => exact ⟨p,(finite_mem_opens _).mp hv,rfl⟩

lemma ridge_hood (s : Soundings) (S : Finset Nat.Primes) (n : ℤ) :
    Hood (opens S) (s.pin S n) (ridge s S n) where
  sub := Finset.singleton_subset_iff.mpr (arch_mem_opens S)
  eq v h := by
    cases v with
    | infinite => simp
    | finite p => exact s.pin_off (mt (finite_mem_opens _).mpr h) n
  edge v := by
    obtain ⟨p,hp,e⟩ := seam (v := v)
    rw [e,ridge, Soundings.pin_finite,neg_neg,s.depth_mem hp]
    exact s.ceil_eq p n


variable (h : B.Bout Y s S)

abbrev chronicle := belt B S h.guard ⟨Y,h.entry⟩

abbrev fall (B : Basin) (Y : Primary) (n : ℤ) (v : Place ℚ) :
    (archL (B.lane Y n) v ⟶ archL (B.lane Y n) v) :=
  -archLMap v (B.delta Y .p n)

lemma chronicle_lip (n : ℤ) (v : opens S) :
    archProj (B.lane Y n) _ 0 (arch_mem_opens S) v ≫ turn h.chronicle n =
    fall B Y n v ≫ archProj (B.lane Y n) _ 0 (arch_mem_opens S) v := by
  change _ ≫ (𝟙 _ - h.chronicle.blocks.p n) = _
  rw [← neg_sub, comp_neg]
  change -(_ ≫ ((belt B S h.guard ⟨Y,h.entry⟩).blocks - Blocks.basic _).get .p n) = _
  rw [belt_delta, archProj_map _ (B.delta_in h.guard h.entry .p n).free, ← neg_comp]
  rfl


lemma beta_le_ridge (s : Soundings) (n : ℤ) {p : Nat.Primes} (hp : p ∈ S) :
    s.β p n ≤ ridge s S n (.finite p) := by
  rw [ridge,Soundings.pin_finite,neg_neg,s.depth_mem hp]
  exact Int.le_ceil _


def tailMarks (n : ℤ) :
    TailMarks (C := B.lane Y n) (ridge_hood s S n) (turn h.chronicle n)
      (radius2 (B.lane Y n) 0 0 (arch_mem_opens S)) where
  pos v := by
    obtain ⟨p,hp,e⟩ := seam (v := v)
    rw [e]
    exact_mod_cast (h.high p n).trans (beta_le_ridge s n hp)
  op v := fall B Y n v
  moves v := (h.chronicle_lip n v.place).symm
  double v j hj := by
    obtain ⟨p,hp,e⟩ := seam (v := v)
    rw [e] at hj ⊢
    have hj' := (beta_le_ridge s n hp).trans (Int.cast_le.mpr hj)
    have hj'' := (s.nonneg p n).trans hj'
    exact Mat.Allows.neg (archL_allows ((h.brisk .p n p _ hj').mono le_rfl (by
      push_cast; exact mul_le_mul_of_nonneg_right (by norm_num) hj'')))
  drop v := litProj_drop 0 (arch_mem_opens S) _ _ v.place


/-! ## Prices -/

section
-- See also `ARuns.lit` and `EW.archive` in [Gust](../../Gust.lean).
variable {I : Type} {u v l r : I → ℝ} {p : I → Place ℚ}
    {X Y : I → Shore R} {q : I → ℝ} {f : ∀ i, X i ⟶ Y i}

lemma aruns_lit {U V : I → L R} {g : ∀ i, U i ⟶ V i}
    (h : ARuns u v l r g) (hv : Poly u v) :
    Runs u v l r (fun i => ((lit R.W).map (g i)).mat) :=
  let ⟨_,c,b,t⟩ := h.regular hv
  ⟨_,c,R.W.visibleA.pwt b t⟩

lemma ew_archive (h : EW u v p 0 q l r f) (hv : Poly u v)
    (hp : Moderate u (fun i => (p i).sizeR)) (hq : Lin v q) (e : 0 ≤ q)
    (hy : Breeze u Y) :
    Runs u v l r (fun i => (archLMap (p i) (f i)).mat) := by
  have inst i := (hy.point i).good.isoL _ (e i) (p i)
  have ri := hy.runs hv (.const _ 0) hq hp e _ (fun _ => IsIso.hom_inv_id _)
  exact ((aruns_lit h.la hv).post ri h.span.left.neg.exp).congr fun i =>
    congrArg MatSystem.Hom.mat
      (((IsIso.eq_comp_inv _).mpr (archL_rule' _ (hy.point i).good (e i) (h.reaches i).spec)).symm)

end


lemma fall_clear (v : Place ℚ) :
    Returns.Clear _ _ Returns.lane (fun _ => 9) (fun n => fall B Y n v) := by
  obtain ⟨z,hz⟩ := (eventually_pierHigh 0).exists
  have c := B.delta_chases Y hz .p
  have m := add_nonneg (le_max_left 0 z) (le_trans (by norm_num) c.le)
  exact (runs_clear (ew_archive (c 0 _ le_rfl v) ((Poly.refl _).moderate.ell)
    (.const ..) (.const ..) (fun _ => m) (B.clear_lane Y).breeze)).neg

lemma chronicle_fast : Fast _ (turn h.chronicle) := by
  refine ⟨fun n => porch_nonneg _ _,9, by norm_num, ?_⟩
  exact y_clear (B.clear_lane Y).fair.fleet (arch_mem_opens S) (.const _ 0)
    (by norm_num) _ (fun v n => fall B Y n v)
    (fun n v => h.chronicle_lip n v) (fun v => fall_clear v)


public theorem arch_impl :
    ∃ K : ArchKit ((B.song Y).motif.outlay h.stable) (belt B S h.guard ⟨Y,h.entry⟩),
      ∀ m : Marking Y,
        (K.letter (fun _ => le_refl _) (h.paint m)) () () = B.harp.map (B.pool.wickCol m) := by
  have hq : 0 ≤ r₀.ell := by radii₀
  have c := B.clear_lane Y
  have g := c.fair.fleet
  have l := arch_mem_opens S
  have p := hoodPrice g h.stable.tidy (ridge_hood s S) c.breeze hq
  have z := edge_close p h.chronicle_fast
    (radius2_poly g 0 l (.const _ 0)).moderate h.tailMarks
  obtain ⟨f,t⟩ := (B.song Y).lantern.gate h.stable l hq (ridge_hood s S)
    h.chronicle.blocks h.chronicle.isDiff (belt_get B S h.guard ⟨Y,h.entry⟩) (fun n => (c.breeze.point n).good) z
  exact h.arch_of_ticket f t

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Bout
