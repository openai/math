module

public import OAI.NumberTheory.BSD.C04.Wall.Lexact
import OAI.NumberTheory.BSD.C04.Wall.Bidiag
import OAI.NumberTheory.BSD.Cat.Exact

public section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.GOp
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj HeckeWeil.AR

variable {C : Stage} {I : Type*} [AddCommGroup I]
variable {X Y Z : I → C.Obj} {i j k l : I}
variable {a b c : GOp X X}

/-! ## Powers and cover -/

theorem cover_one_left (a : GOp X X) (i) : Cover (1 : GOp X X) a i := by
  rw [Cover, epi_iff.mp iso_one.2, top_sup_eq]

theorem cover_one_right (a : GOp X X) (i) : Cover a (1 : GOp X X) i :=
  (cover_one_left a i).symm

theorem Cover.mul_left (h : a.Cover c j) (h' : b.Cover c i) (hc : Commute a c)
    (e : i + a.deg = j) : (a*b).Cover c j := by
  rw [Cover, mul_eq_comp, range_comp _ _ e]
  apply top_le_iff.mp
  rw [← h]
  refine sup_le ?_ le_sup_right
  rw [a.range_eq e, ← Hom.map_top, ← h', Hom.map_sup]
  exact sup_le_sup_left (range_sq hc.eq i j) _

theorem Cover.mul_right (h : c.Cover a j) (h' : c.Cover b i) (hc : Commute c a)
    (e : i + a.deg = j) : c.Cover (a*b) j :=
  (h.symm.mul_left h'.symm hc.symm e).symm

theorem cover_pow_left (hc : Commute a b) (n : ℕ)
    (h : ∀ k : ℕ, k < n → a.Cover b (i - k • a.deg)) :
    (a^n).Cover b i := by
  induction n generalizing i with
  | zero => rw [pow_zero]; exact cover_one_left ..
  | succ n ih =>
    rw [pow_succ']
    have h0 : a.Cover b i := by simpa only [zero_smul, sub_zero] using h 0 (Nat.zero_lt_succ n)
    refine h0.mul_left (ih ?_) hc (sub_add_cancel ..)
    intro k hk
    simpa only [succ_nsmul', sub_add_eq_sub_sub] using h (k+1) (Nat.succ_lt_succ hk)

theorem cover_pow_right (hc : Commute a b) (n : ℕ)
    (h : ∀ k : ℕ, k < n → a.Cover b (i - k • b.deg)) :
    a.Cover (b^n) i :=
  (cover_pow_left hc.symm n (fun k hk => (h k hk).symm)).symm

/-! ## Criteria for left exactness -/

theorem Mono.joint {f : GOp X Y} (hf : f.Mono) (g : GOp X Z) : f.Joint g :=
  fun i => by rw [mono_iff.mp hf i, bot_inf_eq]

/-- Length of the kernel of the Koszul boundary, indexed by the *bottom* grade. -/
@[expose] noncomputable def nullity (a b : GOp X X) (i : I) : ℝ :=
  len (a.boundary b (i + a.deg) (i + b.deg) (i + a.deg + b.deg)).ker

theorem Cover.nullity_eq (h : a.Cover b (i + a.deg + b.deg)) :
    a.nullity b i =
      (X (i + a.deg)).vol + (X (i + b.deg)).vol - (X (i + a.deg + b.deg)).vol := by
  rw [eq_sub_iff_add_eq, add_comm, ← eq_sub_iff_add_eq, ← len_top (X _), ← h]
  exact len_sup_range_eq_sub (add_right_comm ..) rfl

theorem nullity_le (a b : GOp X X) (i) :
    a.nullity b i ≤ (X (i + a.deg)).vol + (X (i + b.deg)).vol := by
  rw [nullity, ← vol_prod]
  exact Cut.len_le_vol _

theorem Joint.lex_of_nullity_le [C.Strict] (h : a.Joint b) (hc : Commute a b)
    (hnull : ∀ i, a.nullity b i ≤ (X i).vol) : a.Lex b := by
  apply lex_iff.mpr
  rintro i _ _ _ rfl rfl rfl
  refine ⟨h.pair_injective rfl rfl, eq_of_len (Hom.range_le_ker.mpr
    (boundary_pair hc rfl rfl _)) ?_⟩
  rw [h.len_pair_range rfl rfl]
  exact hnull i

theorem len_ker_le_nullity (a b : GOp X X) (k) :
    len (a.ker k) ≤ a.nullity b (k - b.deg) := by
  generalize hi : k - b.deg = i
  rw [sub_eq_iff_eq_add.mp hi]
  rw [a.ker_eq (add_right_comm ..), ← Hom.len_map_of_injective
    (inr_injective (X := X (i + a.deg))), nullity]
  apply len_mono
  apply Hom.map_le.mpr
  intro x hx
  simp only [Hom.mem_ker, boundary_eq_zero, inr_apply, map_zero, Hom.mem_ker.mp hx]

theorem nullity_le_shift (ha : Commute a c) (hb : Commute b c) (hc : c.Mono) (i) :
    a.nullity b i ≤ a.nullity b (i + c.deg) := by
  have ja := add_right_comm i a.deg c.deg
  have kb := add_right_comm i b.deg c.deg
  have hinj : Function.Injective ((c.run _ _).prodMap (c.run _ _)) :=
    Prod.map_injective.mpr ⟨hc ja, hc kb⟩
  rw [nullity, nullity, ← Hom.len_map_of_injective hinj]
  apply len_mono
  apply Hom.map_le.mpr
  intro p hp
  rw [Hom.mem_ker, boundary_eq_zero] at hp ⊢
  rw [Hom.prodMap_apply, swap_apply hb rfl ja,
    swap_apply ha (add_right_comm ..) kb, hp]

/-! ## Constant volume directions

Core estimate: suppose we have cover at target `j` by the (n+1)-st power of
the first operator together with the second operator.
Then (writing `K` for joint kernel, `h n` image length of first
operator to the `n`):
```
  vol j - vol i + |K i| ≤ h n i - h (n+1) i
```
where `j = i + deg`, using the common degree.

Indeed, on image of `a^n`, the map `a` surjects onto
image of `a^(n+1)`, and kills `K`. Modulo image of
`a^(n+1)`, the map `b` surjects, also killing `K`.
Putting these together gives the estimate.
-/

/-- Two complementary length inequalities. -/
private theorem drop {X Y : C.Obj} (a b : X ⟶ₒ Y)
    {K U U' : X.Cut} {V : Y.Cut} (h : U' ≤ U)
    (ha : a.map U = V) (hb : b.map U' ≤ V)
    (hc : b.range ⊔ V = ⊤) (ka : K ≤ a.ker) (kb : K ≤ b.ker) :
    Y.vol - X.vol + len K ≤ len U - len U' := by
  have h₁ : len V ≤ len U - len (U' ⊓ K) := by
    rw [← ha, Hom.len_map, gap_eq]
    exact sub_le_sub_left (len_mono (inf_le_inf h ka)) _
  have h₂ : Y.vol - len V ≤ X.vol - len (U' ⊔ K) := by
    rw [← len_top Y, ← hc, ← gap_eq_sup,
      ← Hom.map_top, Hom.gap_map, gap_of_ge le_top, len_top]
    exact sub_le_sub_left (len_mono (sup_le (b.gc _ _ |>.mp hb)
      (kb.trans (b.comap_mono bot_le)))) _
  have h₃ := (gap_eq U' K).symm.trans (gap_eq_sup U' K)
  linarith only [h₁, h₂, h₃]

theorem range_pow_drop (hc : Commute a b) (ha : i + a.deg = j) (hb : i + b.deg = j)
    (n : ℕ) (h : (a ^ (n+1)).Cover b j) :
    (X j).vol - (X i).vol + len (a.ker i ⊓ b.ker i) ≤
      len ((a ^ n).range i) - len ((a ^ (n+1)).range i) := by
  apply drop (a.run i j) (b.run i j) (V := (a ^ (n+1)).range j)
  · rw [pow_succ]
    exact range_comp_le ..
  · rw [pow_succ', mul_eq_comp, range_comp _ _ ha]
  · exact range_sq (hc.symm.pow_right _).eq i j
  · rw [← b.range_eq hb]
    exact h.symm
  · rw [← a.ker_eq ha]
    exact inf_le_left
  · rw [← b.ker_eq hb]
    exact inf_le_right

theorem mul_drop_le (hc : Commute a b) (ha : i + a.deg = j) (hb : i + b.deg = j) (n : ℕ)
    (h : ∀ k : ℕ, k < n → a.Cover b (j - k • a.deg)) :
    n * ((X j).vol - (X i).vol + len (a.ker i ⊓ b.ker i)) ≤ (X i).vol := by
  suffices n * ((X j).vol - (X i).vol + len (a.ker i ⊓ b.ker i)) ≤
      (X i).vol - len ((a ^ n).range i) from
    this.trans (sub_le_self _ (Cut.len_nonneg _))
  induction n with
  | zero =>
      rw [Nat.cast_zero, zero_mul]
      exact sub_nonneg.mpr (Cut.len_le_vol _)
  | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      refine (add_le_add (ih fun k hk => h k (Nat.lt_succ_of_lt hk))
        (range_pow_drop hc ha hb n (cover_pow_left hc (n+1) h))).trans_eq ?_
      exact sub_add_sub_cancel ..

theorem vol_add_len_inf_ker_le (hc : Commute a b)
    (ha : i + a.deg = j) (hb : i + b.deg = j)
    (h : ∀ i, a.Cover b i) :
    (X j).vol + len (a.ker i ⊓ b.ker i) ≤ (X i).vol := by
  rw [← sub_nonpos, add_sub_right_comm]
  by_contra! hp
  obtain ⟨n, hn⟩ := exists_nat_gt ((X i).vol /
    ((X j).vol - (X i).vol + len (a.ker i ⊓ b.ker i)))
  exact not_lt_of_ge (mul_drop_le hc ha hb n (fun _ _ => h _)) ((div_lt_iff₀ hp).mp hn)

theorem Joint.lex_of_constant [C.Strict] (hj : a.Joint b) (hc : Commute a b)
    (h : ∀ i, a.Cover b i) (hv : ∀ i, (X (i + a.deg)).vol = (X i).vol) :
    a.Lex b := by
  apply hj.lex_of_nullity_le hc
  intro i
  rw [(h _).nullity_eq, hv i, add_right_comm, hv, add_sub_cancel_right]

/-- For an equal-degree pair with constant volumes, cover alone
(along with commutation) already forces left exactness. -/
theorem lex_of_constant [C.Strict] (hc : Commute a b) (hd : a.deg = b.deg)
    (h : ∀ i, a.Cover b i) (hv : ∀ i, (X (i + a.deg)).vol = (X i).vol) :
    a.Lex b := by
  refine Joint.lex_of_constant ?_ hc h hv
  intro i
  symm
  refine eq_of_len bot_le ?_
  have := vol_add_len_inf_ker_le (i := i) hc rfl (by rw [hd]) h
  rw [hv] at this
  rwa [Cut.len_bot, ← add_le_add_iff_left (X i).vol, add_zero]

/-! ## Divisibility and meet -/

theorem Lex.comap_range (h : a.Lex b) (ha : i + a.deg = j) :
    (a.run i j).comap (b.range j) = b.range i := by
  apply le_antisymm
  · intro y hy
    rw [Hom.mem_comap, b.range_eq (sub_add_cancel j _), Hom.mem_range] at hy
    obtain ⟨x,hx⟩ := hy
    have e : i - b.deg + a.deg = j - b.deg := by rw [sub_add_eq_add_sub, ha]
    obtain ⟨z,-,hz⟩ := h.lift e (sub_add_cancel i _) (sub_add_cancel j _) hx
    exact Hom.mem_range.mpr ⟨z,hz⟩
  · exact (Hom.gc ..).mp (range_sq h.commute.eq i j)

theorem Lex.range_inf_range (h : a.Lex b) (j) :
    a.range j ⊓ b.range j = (a*b).range j := by
  rw [a.range_eq (sub_add_cancel j _), ← Hom.map_comap, h.comap_range (sub_add_cancel ..),
    mul_eq_comp, range_comp _ _ (sub_add_cancel j _)]

theorem lex_of_comap_range (hc : Commute a b) (hb : b.Mono)
    (h : ∀ i j, i + a.deg = j → (a.run i j).comap (b.range j) ≤ b.range i) :
    a.Lex b where
  commute := hc
  joint := (hb.joint a).symm
  lift {i j k l} hj hk hl {x y} e := by
    have hy : y ∈ b.range k := by
      apply h k l (by rw [← hl, ← hj, ← hk, add_right_comm])
      rw [Hom.mem_comap, ← e, b.range_eq hl]
      exact Hom.range_mem ..
    rw [b.range_eq hk, Hom.mem_range] at hy
    obtain ⟨z,rfl⟩ := hy
    exact ⟨z, hb hl ((swap_apply hc hj hk l z).symm.trans e.symm), rfl⟩

theorem lex_of_range_inf_range (hc : Commute a b) (ha : a.Mono) (hb : b.Mono)
    (h : ∀ j, a.range j ⊓ b.range j ≤ (a*b).range j) : a.Lex b := by
  apply lex_of_comap_range hc hb
  intro i j e
  have h' := (a.run i j).comap_mono (h j)
  rw [a.range_eq e, ← Hom.map_comap, mul_eq_comp, range_comp _ _ e,
    Hom.comap_map_of_injective (ha e), Hom.comap_map_of_injective (ha e)] at h'
  exact h'

theorem Lex.boundary_injective [C.Strict] (h : a.Lex b)
    (ha : i + a.deg = j) (hb : i + b.deg = k) (hl : j + b.deg = l)
    (hv : (X i).vol = 0) : Function.Injective (a.boundary b j k l) := by
  apply Hom.ker_eq_bot.mp
  symm
  refine eq_of_len_eq bot_le ?_
  rw [← (h.lexact ha hb hl).2, h.joint.len_pair_range ha hb, hv, Cut.len_bot]

theorem Lex.boundary_bijective [C.Strict] (h : a.Lex b)
    (ha : i + a.deg = j) (hb : i + b.deg = k) (hl : j + b.deg = l)
    (hv : (X i).vol = 0) (hv' : (X j).vol + (X k).vol = (X l).vol) :
    Function.Bijective (a.boundary b j k l) := by
  have hc := (h.cover_iff ha hb hl).mpr (by rw [hv, zero_add, hv'])
  have e : k + a.deg = l := by rw [← hl, ← ha, ← hb, add_right_comm]
  exact ⟨h.boundary_injective ha hb hl hv, (boundary_surjective_iff a b e hl).mpr hc⟩

/-! ## Transport to saturated subobjects and kernels -/

/-- Joint saturation, e.g., equivalent to joint injectivity on the quotient
when `U` is stable under both operators. -/
@[expose] def Saturated (a b : GOp X X) (U : ∀ i, (X i).Cut) : Prop :=
  ∀ ⦃i j k⦄, i + a.deg = j → i + b.deg = k →
    (a.run i j).comap (U j) ⊓ (b.run i k).comap (U k) ≤ U i

variable {u : GOp X Y} {a' b' : GOp Y Y}

theorem intertwine_deg (e : u ∘g a = a' ∘g u) : a.deg = a'.deg :=
  add_right_cancel ((congrArg deg e).trans (add_comm ..))

theorem intertwine_apply (e : u ∘g a = a' ∘g u)
    (ha : i + a.deg = j) (hu : i + u.deg = k) (l) (x : X i) :
    u.run j l (a.run i j x) = a'.run k l (u.run i k x) := by
  rw [← Hom.comp_apply, ← Hom.comp_apply, ← run_comp_right _ _ ha,
    ← run_comp_right _ _ hu, e]

theorem intertwine_add_deg (e : u ∘g a = a' ∘g u) (ha : i + a.deg = j) :
    i + u.deg + a'.deg = j + u.deg := by
  rw [← intertwine_deg e, add_right_comm, ha]

theorem Joint.saturated_ker (h : a'.Joint b')
    (ea : u ∘g a = a' ∘g u) (eb : u ∘g b = b' ∘g u) :
    Saturated a b u.ker := by
  intro i j k hj hk
  rw [← ker_comp _ _ hj, ← ker_comp _ _ hk, ea, eb, ker_comp _ _ rfl,
    ker_comp _ _ rfl, ← Hom.comap_inf, h, Hom.comap_bot]
  exact le_rfl

theorem Joint.of_mono (h : a'.Joint b') (hu : u.Mono)
    (ea : u ∘g a = a' ∘g u) (eb : u ∘g b = b' ∘g u) :
    a.Joint b := by
  intro i
  refine le_bot_iff.mp ?_
  rw [← mono_iff.mp hu i]
  refine le_trans ?_ (h.saturated_ker ea eb rfl rfl)
  exact inf_le_inf (Hom.comap_mono _ bot_le) (Hom.comap_mono _ bot_le)

theorem commute_of_mono (h : Commute a' b') (hu : u.Mono)
    (ea : u ∘g a = a' ∘g u) (eb : u ∘g b = b' ∘g u) :
    Commute a b := by
  show a ∘g b = b ∘g a
  change a' ∘g b' = b' ∘g a' at h
  apply hu.cancel
  rw [← assoc, ea, assoc, eb, ← assoc, h, assoc, ← ea, ← assoc, ← eb, assoc]

theorem lex_of_saturated (h : a'.Lex b') (hu : u.Mono)
    (ea : u ∘g a = a' ∘g u) (eb : u ∘g b = b' ∘g u)
    (hs : Saturated a' b' u.range) :
    a.Lex b where
  commute := commute_of_mono h.commute hu ea eb
  joint := h.joint.of_mono hu ea eb
  lift {i j k l} hj hk hl {x y} e := by
    have hj' := intertwine_add_deg ea hj
    have hk' := intertwine_add_deg eb hk
    have hl' := intertwine_add_deg eb hl
    have ha : k + a.deg = l := by rw [← hl, ← hj, ← hk, add_right_comm]
    apply_fun (u.run l (l + u.deg)) at e
    rw [intertwine_apply eb hl rfl, intertwine_apply ea ha rfl] at e
    obtain ⟨z', hx, hy⟩ := h.lift hj' hk' hl' e
    have hz' : z' ∈ u.range _ := by
      apply hs hj' hk'
      rw [Cut.mem_inf, Hom.mem_comap, Hom.mem_comap, hx, hy,
        u.range_eq rfl, u.range_eq rfl]
      exact ⟨Hom.range_mem .., Hom.range_mem ..⟩
    rw [u.range_eq rfl, Hom.mem_range] at hz'
    obtain ⟨z,rfl⟩ := hz'
    exact ⟨z, hu rfl ((intertwine_apply ea hj rfl _ _).trans hx),
      hu rfl ((intertwine_apply eb hk rfl _ _).trans hy)⟩

theorem Lex.of_iso (h : a'.Lex b') (hu : u.Iso)
    (ea : u ∘g a = a' ∘g u) (eb : u ∘g b = b' ∘g u) :
    a.Lex b := by
  refine lex_of_saturated h hu.1 ea eb ?_
  intro i j k _ _
  rw [epi_iff.mp hu.2 i]
  exact le_top

end OAI.NumberTheory.BSD.GOp
