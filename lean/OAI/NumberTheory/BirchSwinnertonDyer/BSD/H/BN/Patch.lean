module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.BN.Read
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Cell

/-!
# Piece relations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter MeasureTheory
open scoped RealInnerProductSpace Topology

namespace BSD.H.BN

open World

variable {ι K : Type} [NontriviallyNormedField K] {z : Zoom ι} {v : View K z}
variable {w r : World v} {x y : Run v}

/-- A signal invisible on a frequency set (optionally in a displaced frame). -/
def Gone (w : World v) (c : ι → Base) (P : Page) (d : Plane)
    (S : Set Plane) (x : Run v) : Prop :=
  ∀ b : ℝ, Read w c P S x (fun q => b + ⟪d,q⟫)

structure Patch (w : World v) (c : ι → Base) (P : Page) (d : Plane)
    (U : Cell) (x y : Run v) : Prop where
  inside : Gone w c P d U (x-y)
  outside : Gone w c P d (U : Set Plane)ᶜ y

/-- Weak notion (compatible with physical equality). -/
abbrev Part (w : World v) (c : ι → Base) (P : Page) :=
  Patch w c P 0

/-- Strong notion, allowing arbitrary (fixed) slope. -/
def Piece (w : World v) (c : ι → Base) (P : Page) (U : Cell)
    (x y : Run v) : Prop :=
  ∀ d, Patch w c P d U x y

variable {c c' : ι → Base} {P : Page}
  {S T R : Set Plane} {d : Plane} {a b : ℝ}
  {U V : Cell} {x' y' : Run v}

namespace Gone

lemma mono (h : Gone w c P d S x) (l : w ≤ r) : Gone r c P d S x :=
  fun _ => (h _).mono l

lemma restrict (h : Gone w c P d S x) (l : T ⊆ S) : Gone w c P d T x :=
  fun _ => (h _).restrict l

lemma zero : Gone w c P d S 0 := fun _ => .zero

lemma neg (h : Gone w c P d S x) : Gone w c P d S (-x) :=
  fun _ => (h _).neg

lemma add (h : Gone w c P d S x) (k : Gone w c P d S y) :
    Gone w c P d S (x+y) :=
  fun _ => (h _).add (k _)

lemma sub (h : Gone w c P d S x) (k : Gone w c P d S y) :
    Gone w c P d S (x-y) :=
  fun _ => (h _).sub (k _)

lemma sum {J : Type*} {s : Finset J} {x : J → Run v}
    (h : ∀ j ∈ s, Gone w c P d S (x j)) :
    Gone w c P d S (∑ j ∈ s, x j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert _ _ hj ih =>
    rw [Finset.sum_insert hj]
    simp only [Finset.mem_insert, forall_eq_or_imp] at h
    exact h.1.add (ih h.2)

lemma smul (h : Gone w c P d S x) (r : K) :
    Gone w c P d S (r • x) := by
  intro b
  obtain ⟨a,l⟩ := Deep.exists_deep r
  exact ((h (b-a)).smul l).weaken (by intros; linarith)

lemma ae (h : Gone w c P d S x) (cv : ∀ᵐ q ∂volume, q ∈ R → q ∈ S) :
    Gone w c P d R x :=
  fun _ => (h _).lower (cv.mono fun _ h m => ⟨h m,le_rfl⟩)

lemma empty : Gone w c P d ∅ x :=
  fun _ => Read.null (by simp)

lemma cover (h : Gone w c P d S x) (k : Gone w c P d T x)
    (cv : ∀ q ∈ R, q ∈ S ∪ T) : Gone w c P d R x :=
  fun _ => (h _).cover (k _) cv

lemma cover_finset {J : Type*} (s : Finset J) (U : J → Set Plane)
    (cv : ∀ᵐ q ∂volume, q ∈ S → ∃ i ∈ s, q ∈ U i)
    (h : ∀ i ∈ s, Gone w c P d (U i) x) :
    Gone w c P d S x := by
  classical
  suffices Gone w c P d (⋃ i ∈ s, U i) x from this.ae (by simpa)
  clear cv
  induction s using Finset.induction_on with
  | empty => simpa using (empty (w := w) (c := c) (P := P) (d := d) (x := x))
  | @insert _ _ hj ih =>
    simp only [Finset.mem_insert, forall_eq_or_imp] at h
    exact h.1.cover (ih h.2) (by simp)

lemma shift {e : Base} (h : Gone w c P (d + Base.plane e) S x)
    (eq : ∀ᶠ i in z.ul, c' i = c i + e) : Gone w c' P d S x :=
  fun b => (h b).shift eq (by simp [inner_add_left,add_assoc])

lemma flat (h : Gone w c P 0 S x) (a : ℝ) : Read w c P S x (fun _ => a) := by
  simpa using h a

lemma val (h : Gone w c P 0 Set.univ x) (b : ℝ) : Val w c b x :=
  (h.flat b).cheap_flat.val

end Gone

lemma Like.gone (h : Like w c x y) (P : Page) (S : Set Plane) :
    Gone w c P 0 S (x-y) := by
  intro b
  simp only [inner_zero_left,add_zero]
  obtain ⟨_,l⟩ := exists_gt b
  exact (h _ b l).flat

namespace Patch

lemma mono (h : Patch w c P d U x y) (l : w ≤ r) :
    Patch r c P d U x y :=
  ⟨h.inside.mono l,h.outside.mono l⟩

lemma sub (h : Patch w c P d U x y) (k : Patch w c P d U x' y') :
    Patch w c P d U (x-x') (y-y') :=
  ⟨by rw [sub_sub_sub_comm]; exact h.inside.sub k.inside,h.outside.sub k.outside⟩

lemma add (h : Patch w c P d U x y) (k : Patch w c P d U x' y') :
    Patch w c P d U (x+x') (y+y') :=
  ⟨by rw [add_sub_add_comm]; exact h.inside.add k.inside,h.outside.add k.outside⟩

lemma smul (h : Patch w c P d U x y) (r : K) :
    Patch w c P d U (r • x) (r • y) :=
  ⟨by rw [← smul_sub]; exact h.inside.smul r,h.outside.smul r⟩

lemma top : Patch w c P d ⊤ x x :=
  ⟨by rw [sub_self]; exact .zero,
    by rw [Cell.coe_top, Set.compl_univ]; exact .empty⟩

lemma inf (h : Patch w c P d U x y) (k : Patch w c P d V y y') :
    Patch w c P d (U ⊓ V) x y' := by
  constructor
  · rw [Cell.coe_inf,show x-y' = x-y + (y-y') by abel]
    exact (h.inside.restrict Set.inter_subset_left).add
      (k.inside.restrict Set.inter_subset_right)
  · have g : Gone w c P d ((U : Set Plane)ᶜ ∩ V) y' := by
      rw [show y' = y - (y-y') by abel]
      exact (h.outside.restrict Set.inter_subset_left).sub
        (k.inside.restrict Set.inter_subset_right)
    refine g.cover k.outside ?_
    intro q n
    rw [Cell.coe_inf] at n
    by_cases m : q ∈ V
    · exact Or.inl ⟨fun u => n ⟨u,m⟩,m⟩
    · exact Or.inr m

lemma tiling {J : Type*} {s : Finset J} {V : J → Cell} {y : J → Run v}
    (t : Tiling U s V) (h : ∀ j ∈ s, Patch w c P d (V j) x (y j)) :
    Patch w c P d U x (∑ j ∈ s, y j) := by
  classical
  constructor
  · refine Gone.cover_finset s (fun j => V j) t.cover ?_
    intro i mi
    rw [← Finset.add_sum_erase _ y mi,← sub_sub]
    refine (h i mi).inside.sub (Gone.sum fun j m => ?_)
    obtain ⟨e,mj⟩ := Finset.mem_erase.mp m
    exact (h j mj).outside.restrict fun _ u v =>
      Cell.disjoint_iff.mp (t.disjoint mj mi e) v u
  · exact Gone.sum fun j m => (h j m).outside.restrict fun _ n v => n (t.le m v)

lemma opp (h : Patch w c P d U x y) (cv : ∀ᵐ q ∂volume, q ∈ V ↔ q ∉ U) :
    Patch w c P d V x (x-y) := by
  constructor
  · rw [sub_sub_cancel]
    exact h.outside.ae (cv.mono fun _ e => e.mp)
  · exact h.inside.ae (cv.mono fun _ e m => by_contra fun n => m (e.mpr n))

lemma opp_cut {e : Plane} (h : Patch w c P d (.cut e b) x y) (l : b ≠ 0) :
    Patch w c P d (.cut (-e) (-b)) x (x-y) := by
  apply h.opp
  filter_upwards [Cell.ae_cut e l] with _ h
  rw [Cell.mem_cut (neg_ne_zero.mpr l),Cell.mem_cut l,inner_neg_left,neg_lt_neg_iff,
    not_lt,le_iff_lt_or_eq]
  exact (or_iff_left h.symm).symm



lemma read {f : Plane → ℝ} (h : Part w c P U x y)
    (hx : Read w c P U x f) (l : ∀ q, f q ≤ a) :
    Read w c P Set.univ y f := by
  have inU : Read w c P U y f := by
    rw [show y = x - (x-y) by abel]
    exact hx.sub ((h.inside.flat a).weaken fun q _ => l q)
  exact inU.total ((h.outside.flat a).weaken fun q _ => l q)

lemma of_read (h : Part w c P U x y) (hx : Read w c P U x (fun _ => b)) :
    Cheap w (locs c) b y :=
  (h.read hx (fun _ => le_rfl)).cheap_flat

lemma to_read (h : Part w c P U x y) (hy : Cheap w (locs c) b y) :
    Read w c P U x (fun _ => b) := by
  simpa using (h.inside.flat b).add hy.flat

lemma val (h : Part w c P U x y) (hx : Val w c b x) : Val w c b y :=
  fun _ l => h.of_read (hx _ l).flat

lemma bounded (h : Part w c P U x y) (hx : Bounded w c x) : Bounded w c y := by
  obtain ⟨_,v⟩ := hx
  exact (h.val v).bounded

lemma like (h : Part w c P U x y) (k : Part w c P U x' y')
    (l : Like w c x x') : Like w c y y' :=
  fun b => (h.sub k).val (l b)

lemma uniq (h : Part w c P U x y) (k : Part w c P U x y') :
    Like w c y y' :=
  h.like k .refl

lemma congr (h : Part w c P U x y)
    (lx : Like w c x x') (ly : Like w c y y') : Part w c P U x' y' := by
  constructor
  · rw [show x'-y' = x-y - (x-x') + (y-y') by abel]
    exact (h.inside.sub (lx.gone _ _)).add (ly.gone _ _)
  · rw [show y' = y - (y-y') by abel]
    exact h.outside.sub (ly.gone _ _)

end Patch

namespace Piece

lemma part (h : Piece w c P U x y) : Part w c P U x y := h 0

lemma mono (h : Piece w c P U x y) (l : w ≤ r) : Piece r c P U x y :=
  fun d => (h d).mono l

lemma top : Piece w c P ⊤ x x := fun _ => .top

lemma inf (h : Piece w c P U x y) (k : Piece w c P V y y') :
    Piece w c P (U ⊓ V) x y' :=
  fun d => (h d).inf (k d)

lemma opp_cut (h : Piece w c P (.cut d b) x y) (l : b ≠ 0) :
    Piece w c P (.cut (-d) (-b)) x (x-y) :=
  fun e => (h e).opp_cut l

lemma shift {e : Base} (h : Piece w c P U x y) (eq : ∀ᶠ i in z.ul, c' i = c i + e) :
    Piece w c' P U x y :=
  fun _ => ⟨(h _).inside.shift eq,(h _).outside.shift eq⟩

lemma off (h : Piece w c P U x y)
    (hy : Cheap w (locs c) a y) (l : ∀ q ∈ U, b + ⟪d,q⟫ ≤ a) :
    Cheap w (off c P d) b y :=
  ((hy.flat.weaken l).total ((h d).outside b)).cheap

end Piece

/-- Free availability on an entire ray with linear decay in the intercept.
Used for both displacement and separation. -/
def Weight (w : World v) (c : ι → Base) (P : Page) (d : Plane) (h : ℝ)
    (x : Run v) : Prop :=
  ∃ a, ∀ n : ℝ, 0 ≤ n → Cheap w (off c P (n • d)) (a - n*h) x

variable {h h' : ℝ}

lemma Piece.weight (p : Piece w c P U x y) (by' : Bounded w c y)
    (l : ∀ q ∈ U, ⟪d,q⟫ ≤ h) :
    Weight w c P d h y := by
  obtain ⟨a,ch⟩ := by'.cheap
  refine ⟨a, fun n hn => p.off ch fun q m => ?_⟩
  rw [real_inner_smul_left]
  linarith [mul_le_mul_of_nonneg_left (l q m) hn]

namespace Weight

lemma mono (wx : Weight w c P d h x) (l : h ≤ h') : Weight w c P d h' x := by
  obtain ⟨a,g⟩ := wx
  exact ⟨a, fun n hn => (g n hn).lower (sub_le_sub le_rfl (by gcongr))⟩

lemma zero : Weight w c P d h 0 := ⟨0,fun _ _ => .zero⟩

lemma scalar (k : K) : Weight w c P d 0 (algebraMap K (Run v) k) :=
  ⟨-Real.log ‖k‖,fun _ _ => Cheap.scalar ((Deep.of_log k).mono (by simp))⟩

lemma one : Weight w c P d 0 1 := by rw [← map_one (algebraMap K (Run v))]; exact scalar _

lemma add (wx : Weight w c P d h x) (wy : Weight w c P d h y) :
    Weight w c P d h (x+y) := by
  obtain ⟨a,g⟩ := wx
  obtain ⟨b,k⟩ := wy
  exact ⟨min a b, fun n hn =>
    ((g n hn).lower (sub_le_sub (min_le_left ..) le_rfl)).add
      ((k n hn).lower (sub_le_sub (min_le_right ..) le_rfl))⟩

lemma mul (wx : Weight w c P d h x) (wy : Weight w c P d h' y) :
    Weight w c P d (h+h') (x*y) := by
  obtain ⟨a,g⟩ := wx
  obtain ⟨b,k⟩ := wy
  exact ⟨a+b, fun n hn => ((g n hn).mul (k n hn)).lower (by linarith)⟩

lemma prod {J : Type*} {s : Finset J} {x : J → Run v} {h : J → ℝ}
    (hx : ∀ j ∈ s, Weight w c P d (h j) (x j)) :
    Weight w c P d (∑ j ∈ s, h j) (∏ j ∈ s, x j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.prod_empty]; exact one
  | @insert _ _ hj ih =>
    rw [Finset.sum_insert hj,Finset.prod_insert hj]
    simp only [Finset.mem_insert, forall_eq_or_imp] at hx
    exact hx.1.mul (ih hx.2)

lemma loss (wx : Weight w c P d h x) (eq : off c P d =ᶠ[z.ul] locs c')
    (vx : Val w c b x) : Val w c' (b-h) x := by
  intro r lr
  obtain ⟨a,g⟩ := wx
  obtain ⟨s,ls,sb⟩ := exists_between (show r+h < b by linarith)
  obtain ⟨n,hn,large⟩ : ∃ n : ℝ, 1 < n ∧ s-a ≤ n*(s-(r+h)) := by
    obtain ⟨n,g⟩ := exists_gt (max 1 ((s-a)/(s-(r+h))))
    exact ⟨_,(max_lt_iff.mp g).1,
      ((div_lt_iff₀ (by linarith)).mp (max_lt_iff.mp g).2).le⟩
  refine Cheap.change_pos (Read.cheap ?_) eq
  apply Read.glue ((vx s sb).flat (S := Set.univ))
    ((g n (by linarith)).read (S := Set.univ))
  simp only [Set.mem_univ,true_implies,true_and,real_inner_smul_left]
  refine .of_forall fun q => ?_
  by_cases l : r + ⟪d,q⟫ ≤ s
  · exact Or.inl l
  · right
    nlinarith [mul_nonneg (sub_nonneg.mpr hn.le)
      (sub_nonneg.mpr (not_le.mp l).le)]

lemma change_page {Q : Page} {e : Plane}
    (wx : Weight w c P d h x) (eq : P.place d = Q.place e) :
    Weight w c Q e h x := by
  obtain ⟨a,g⟩ := wx
  refine ⟨a, fun n hn => (g n hn).change_pos (.of_forall fun i => ?_)⟩
  rw [off,off,place_as_map,place_as_map,← P.dilate_place hn,eq,Q.dilate_place hn]

lemma base_page {d : Base} {Q : Page}
    (wx : Weight w c P (Base.plane d) h x) :
    Weight w c Q (Base.plane d) h x :=
  wx.change_page (by simp [Base.plane])

lemma base_loss {d : Base}
    (wx : Weight w c P (Base.plane d) h x) (eq : ∀ᶠ i in z.ul, c' i = c i + d)
    (vx : Val w c b x) : Val w c' (b-h) x := by
  refine wx.loss ?_ vx
  filter_upwards [eq] with i hi
  rw [off,place,add_comm,← map_add,← hi]
  exact P.place_ofBase _

end Weight

end BSD.H.BN

end OAI.NumberTheory.BirchSwinnertonDyer
