module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Impl.Residual
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Tier

/-! # Completeness and separation -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Impl


open CategoryTheory Limits SharedCat Relay

variable {P : Config} {C : Type*} [Category* C] [Preadditive C]
variable {X : Sys P C} {l : X.Laws}
variable (F : Expansion l)

open P3.Stars

private lemma bound (a : Test P) :
    ∃ n : ℕ, a.times ⊆ spanCut a.face (P.T+n) := by
  have ha (i) : ∃ x : ℝ, ∀ t ∈ a.times, i ∈ a.face → |t i - t a.center| ≤ x := by
    by_cases h : a.Leaf i
    · obtain ⟨lo,hi,_,w⟩ := a.2.2 _ h
      refine ⟨max (-lo) hi, fun t ht _ => ?_⟩
      obtain ⟨l,u⟩ := w () _ (ht i h)
      exact abs_le.mpr ⟨(neg_le_neg (le_max_left (-lo) hi)).trans (by simpa),
                          u.trans (le_max_right ..)⟩
    · refine ⟨0,fun t _ hi => ?_⟩
      have eq : i = a.center := by_contra fun ne => h ⟨hi,ne⟩
      simp [eq]
  choose x hx using ha
  let y := a.face.sup' ⟨_,a.mem⟩ x
  obtain ⟨n,hn⟩ := exists_nat_gt (2*y)
  refine ⟨n, fun t ht i hi j hj => ?_⟩
  have hs (i) (hi : i ∈ a.face) :=
    abs_le.mp ((hx i t ht hi).trans (show x i ≤ y from Finset.le_sup' _ hi))
  linarith [(hs i hi).2, (hs j hj).1, P.pos]


variable {I : Face} {A : C}

private def size (a : Test P) := (bound a).choose

@[reassoc] private lemma span_eval (a : Test P) (sb : I ⊆ a.face) :
    F.packet.spanProj (P.T + size a) I ≫ F.eval a sb = F.eval a sb :=
  F.sector_eval_self (sector_spanCut ..) a sb
    ((bound a).choose_spec.trans (spanCut_restrict sb))


lemma span_complete : F.packet.SpanComplete P.T where
  ext x y h := by
    refine F.eval_ext fun a ha => ?_
    rw [← span_eval F a, ← Category.assoc, h, Category.assoc]
  lift {I A} x hx := by
    obtain rfl|ni := I.eq_empty_or_nonempty
    · exact ⟨0,fun _ => F.empty.eq_of_tgt ..⟩

    have stable (a : Test P) (sb : I ⊆ a.face) (n) (le : size a ≤ n) :
        x (size a) ≫ F.eval a sb = x n ≫ F.eval a sb := by
      rw [← hx _ _ le, Category.assoc, span_eval]
    obtain ⟨y,hy⟩ := F.postExists ni (fun a sb => x (size a) ≫ F.eval a sb) (by
      intro a b f sb
      change _ ≫ X.arr (leOfHom f) = _
      rw [stable a sb _ (le_max_left _ (size b)), stable b _ _ (le_max_right (size a) _),
          Category.assoc,F.eval_arr])
    change ∀ a sb, y ≫ F.eval a sb = _ at hy
    refine ⟨y,fun n => F.eval_ext fun a ha => ?_⟩
    have move : F.packet.spanProj (P.T+n) I ≫ F.eval a ha.ge =
        F.eval a ha.ge ≫ X.cut a (spanCut I (P.T+n)) :=
      F.sector_eval (sector_spanCut ..) _ _
    rw [Category.assoc, move, ← Category.assoc, hy,
        stable a _ _ (le_max_left _ n), Category.assoc, ← move,
        ← Category.assoc, hx _ _ (le_max_right ..)]


variable {n : ℤ}

/-- Cells over all tiers. -/
@[instance_reducible] def tower (P : Config) (r : Center n) :
    Slice.Tower (short P) (initial n) r where
  test k := P.cell k n r
  face _ := rfl
  center _ := rfl
  step k := P.cellShrink (Nat.le_succ k) n r

lemma thick (P : Config) (r : Center n) :
    Slice.Thick (initial n) r.val (P.zone (initial n) r) (tower P r).test := by
  refine ⟨fun _ => .plateau 0 P.T 0.05, fun _ _ => Window.plateau_le_one ..,
    fun t ht i hi _ => Window.plateau_one (by norm_num)
      (offset (c := room _ r) ht i hi), fun M => ?_⟩
  let y := Real.exp (-(P.T+0.05))
  obtain ⟨k,hk⟩ := exists_width_ge (M / (P.scale*y))
  refine ⟨k, fun _ _ _ z hz => ?_⟩
  obtain ⟨zl,zu⟩ := (Window.plateau_pos (by norm_num)).mp hz
  change M ≤ P.window k z
  rw [P.window_eq k ⟨by linarith, zu.le⟩]
  calc
    _ ≤ width k * (P.scale*y) :=
      (div_le_iff₀ (mul_pos P.scale_pos (Real.exp_pos _))).mp hk
    _ = P.scale * (width k * y) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_of_le (by norm_num)
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg zu.le))
          (width_pos k).le)) P.scale_pos.le

lemma chamber_limit (r : Center n) :
    Slice.TowerLimit F (tower P r) (P.zone (initial n) r) :=
  F.tower_limit (domain P) _ (P.sector_zone ..) (thick P r)

@[reassoc] lemma probe_shrink {k m : ℕ} (h : k ≤ m) (r : Center n) :
    F.probe m n r ≫ X.arr (P.cellShrink h n r).le = F.probe k n r :=
  F.eval_arr _ _

@[reassoc] lemma pin_shrink {k m : ℕ} (h : k ≤ m) (r : Center n) :
    pin F m n r ≫ X.arr (P.cellShrink h n r).le = pin F k n r := by
  rw [← root_probe,Category.assoc,probe_shrink F h,root_probe]


lemma pin_root_sep {x y : A ⟶ F.desk n} (r : Center n)
    (h : ∀ k, x ≫ pin F k n r = y ≫ pin F k n r) :
    x ≫ F.clipped.root (initial n) r = y ≫ F.clipped.root (initial n) r := by
  apply (chamber_limit F r).ext
  · rw [← clipped_root,Category.assoc,F.clipped.root_idem]
  · rw [← clipped_root,Category.assoc,F.clipped.root_idem]
  intro k
  change _ ≫ F.probe k n r = _ ≫ F.probe k n r
  rw [Category.assoc, Category.assoc, root_probe, h]

lemma pin_sep {x y : A ⟶ F.desk n}
    (h : ∀ k i, x ≫ pin F k n i = y ≫ pin F k n i) :
    x ≫ F.clipped.unit (initial n) = y ≫ F.clipped.unit (initial n) := by
  apply F.clipped.ext_dst F.clipped.void
  · rw [Category.assoc,F.clipped.unit_idem]
  · rw [Category.assoc,F.clipped.unit_idem]
  intro i hi
  rw [Category.assoc, Category.assoc,F.clipped.unit_root]
  exact pin_root_sep F ⟨i,hi⟩ (fun _ => h ..)

lemma pin_root_lift (x : ℕ → (A ⟶ F.desk n)) (r : Center n)
    (h : ∀ k, x (k+1) ≫ pin F k n r = x k ≫ pin F k n r) :
    ∃ y : A ⟶ F.desk n, y ≫ F.clipped.root (initial n) r = y ∧
      ∀ k, y ≫ pin F k n r = x k ≫ pin F k n r := by
  obtain ⟨y,eq,h'⟩ := (chamber_limit F r).lift (fun k => x k ≫ pin F k n r) (by
    intro k
    change _ ≫ X.arr (P.cellShrink (Nat.le_succ k) ..).le = _
    rw [Category.assoc,pin_shrink F (Nat.le_succ k),h]) (by
    intro k
    change _ ≫ X.zone k n r = _
    rw [Category.assoc,pin_zone])
  rw [← clipped_root] at eq
  refine ⟨y,eq,fun k => ?_⟩
  conv => lhs; rw [← root_probe, ← Category.assoc,eq]
  exact h' k

lemma pin_complete (x : ℕ → (A ⟶ F.desk n))
    (h : ∀ k i, x (k+1) ≫ pin F k n i = x k ≫ pin F k n i) :
    ∃ y, ∀ k i, y ≫ pin F k n i = x k ≫ pin F k n i := by
  choose y eq hy using fun r => pin_root_lift F x r (fun k => h k r)
  refine ⟨∑ r, y r, fun k i => ?_⟩
  rw [Preadditive.sum_comp,Finset.sum_eq_single i]
  · exact hy i k
  · intro j _ ne
    rw [← eq j,Category.assoc,root_pin_zero F _ ne,comp_zero]
  · simp


open P3.Paired

/-- The pivot quasi-isomorphism filter for a residual-supported map
with coordinates and tier gain. -/
def filter {R : ℤ → C} {L : Lines X R} (fit : L.Fits)
    {d : F.desk n ⟶ F.desk n}
    (pre : F.clipped.residual n ≫ d = d)
    (reads : ∃ f : Grid P 0 n 0 n, Reads F d f)
    (gain : ∀ k, ∃ f : Grid P k n (k+1) n, Reads F d f) :
    TierFilter.{0} (ferry F L n) d where
  idx := Center n
  obj k := X.cell k n
  π k := pin F k n
  sep := by
    intro T x y h
    have e : F.clipped.unit (initial n) ≫ d = d := by
      rw [← pre]
      exact Fan.unit_eval_assoc F.clipped (Recipe.residual n) d
    rw [← e, ← Category.assoc, pin_sep F h,Category.assoc]
  complete x h := pin_complete F x (fun k => h k _ (Nat.le_succ k))

  base x y h := by
    rw [ferry, Preadditive.comp_sum, Preadditive.comp_sum]
    exact Finset.sum_congr rfl fun _ _ => by
      rw [← Category.assoc,h,Category.assoc]
  start x y h j := by
    obtain ⟨_,r⟩ := reads
    rw [r.from_lane fit pre,← Category.assoc,h,Category.assoc]
  step k _ x y h j := by
    obtain ⟨_,r⟩ := gain k
    rw [r.read,Preadditive.comp_sum,Preadditive.comp_sum]
    exact Finset.sum_congr rfl fun _ _ => by
      rw [← Category.assoc,h,Category.assoc]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Impl
