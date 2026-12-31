module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio.API
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Jacket
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Price.PullSystem
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Price.Limit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Toll
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SlopesIn
import OAI.NumberTheory.Langlands.Tensor.Scale
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.PortsBasic

/-!
# Extending the prices via models

Simultaneously follow all paths of models; along the path, flags are
approximated uniformly by shrinking multiples of slope flags. Work
on a path category so that tensorator comparisons are free exactly,
and only choose path witnesses after passing to the limit.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio

open CategoryTheory.Langlands

open Arith Filter
open scoped Ac _root_.Topology NNReal

open Tensor (Format)

namespace Draft
variable {R : Arith} [Compatible R] {W : Set R.Place}

abbrev cover (W : Set R.Place) := (album W).trail
abbrev path (W : Set R.Place) := (cover W).cat

abbrev page (x : path W) : library W := ⟨x.1,x.2.1⟩

structure Valid (x : path W) : Prop where
  bounded : Bundle.BoundedSlopes x.1
  approx : Converges x.2.2 (flag (page x))

abbrev here (W : Set R.Place) := (album W).sample

theorem unit : Valid (tUnit (path W)) :=
  ⟨Good.unit (W := W) |>.1, Converges.refl NeutralTensor.unit.boundedSlopes⟩

variable {x y : path W}

theorem tensor [ProductHN R] (hx : Valid x) (hy : Valid y) : Valid (x ⊗ₒ y) :=
  ⟨hx.bounded.tensor hy.bounded,hx.approx.tensor hy.approx⟩

theorem Valid.along (hx : Valid x) (n) : Bundle.BoundedSlopes (here W n x) :=
  hx.approx.bounded n

theorem Valid.flag (hx : Valid x) (c) : (accent (page x) c).Bounded :=
  bounded_scale hx.approx.flagBound c.coe_nonneg

abbrev back (n) (x : path W) := (album W).wireHome n x
abbrev iden (x : path W) (n) := (R.bound W).gen.iso (back n x)

theorem Valid.near (hx : Valid x) (c) :
    ∃ a : ℕ → ℝ, Tendsto a atTop (𝓝 0) ∧
      ∀ n, Near (iden x n) (hue (here W n x) (shrink n * c)) (accent (page x) c) (a n) := by
  obtain ⟨e,he,ne⟩ := hx.approx
  refine ⟨fun n => c * e n, by simpa using he.const_mul (c : ℝ), fun n => ?_⟩
  erw [←hue_scale]
  exact (ne n).near.scale c.coe_nonneg

variable {N : Type}

-- elementary generic price
structure Base (q : Price (R.boundCat W) (RayStar N)) (r : ℝ) : Prop where
  pos : 0 < r
  book : q.BookLaw Bundle.BoundedSlopes
  homogeneous : q.Homogeneous Bundle.BoundedSlopes
  heat {x y : R.boundCat W} : Bundle.BoundedSlopes x → Bundle.BoundedSlopes y →
    ∀ c d (f : Mor x y), q.Heated r c d f (singLaw (hue x c) (hue y d) f.1)

abbrev trial (q : Price (R.boundCat W) (RayStar N)) (n) :=
  q.pull (here W n) (shrink n)

variable {q : Price (R.boundCat W) (RayStar N)} {r : ℝ}
variable (b : Base q r)
include b

theorem emb [ProductHN R] (n) :
    q.Embeds (here W n) (shrink n) Valid Bundle.BoundedSlopes :=
  ⟨unit,tensor,fun hx => hx.along n,fun _ => .refl b.book.toLaw b.book.good_unit,
    fun hx hy _ => .refl b.book.toLaw (b.book.good_tensor (hx.along n) (hy.along n))⟩

variable [SingAPI R.G]

-- Comparing and bounding prices along the path.
theorem link (hx : Valid x) {c d} {t : ℝ}
    (h : Near (.refl _) (accent (page x) c) (hue x.1 d) t) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 (r * t)) ∧
      ∀ n, q.size (shrink n * c) d (back n x).hom ≤ ↑(e n) ∧
        q.size d (shrink n * c) (back n x).inv ≤ ↑(e n) := by
  obtain ⟨a,ha,na⟩ := hx.near c
  refine ⟨fun n => r * (a n + t), by simpa using (ha.add_const t).const_mul r,
    fun n => ⟨?_,?_⟩⟩
  · apply (b.heat (hx.along n) hx.bounded _ _ _).warm b.pos.le
    exact (singLaw_ceiling_iff ..).mpr ((na n).next h).1
  · apply (b.heat hx.bounded (hx.along n) _ _ _).warm b.pos.le
    exact (singLaw_ceiling_iff ..).mpr ((na n).next h).2

variable {A B : Ports (path W)} {L : Type} [Finite L] {F : Format (Book N) L}
  {s : L → ℝ} {f : L → Mor A.obj B.obj}

abbrev plain (A : Ports (path W)) := (cover W).skinless A
abbrev near (A : Ports (path W)) (d : A.pos → ℝ≥0) (t : A.pos → ℝ) :=
  ∀ i, Near (.refl _) (accent (page (A.wire i)) (A.color i))
    (hue ((plain A).wire i) (d i)) (t i)

theorem compare (hf : Allowed Valid A B F s f)
    {c d t u} (h : near A c t) (k : near B d u) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 ((∑ i, r * t i) + ∑ i, r * u i)) ∧
      let z := q.val ((plain A).recolor c) ((plain B).recolor d) F s
        (fun i => (cover W).unmask A B (f i))
      ∀ n, (trial q n).val A B F s f ≤ z + ↑(e n) ∧ z ≤ (trial q n).val A B F s f + ↑(e n) := by
  choose g lg hg using fun i => link b (hf.source i) (h i)
  choose j lj hj using fun i => link b (hf.target i) (k i)
  have h0 : Allowed (C := R.boundCat W) Bundle.BoundedSlopes ((plain A).recolor c) ((plain B).recolor d) F s
      (fun i => (cover W).unmask A B (f i)) :=
    ⟨fun i => (hf.source i).bounded, fun i => (hf.target i).bounded,
      hf.scores, fun i => (((cover W).runs_iff ..).mp (hf.runs i)).recolor c d⟩
  refine ⟨fun n => (∑ i, g i n) + ∑ i, j i n,
    (tendsto_finsetSum _ (fun i _ => lg i)).add (tendsto_finsetSum _ (fun i _ => lj i)),
    fun n => ?_⟩
  rw [trial,pull_plain]
  simp only [here, Skin.lay_sample]
  exact b.book.refit_near h0 (fun i => (hf.source i).along n) (fun i => (hf.target i).along n)
    _ _ (fun i => back n (A.wire i)) (fun i => back n (B.wire i))
    (fun i => hg i n) (fun i => hj i n)

set_option backward.isDefEq.respectTransparency.types false in
omit b [SingAPI R.G] in
theorem near_zero (ha : A.Good Valid) : ∃ t, near A 0 t := by
  choose t ht using fun i => bounded_iff.mp ((ha i).flag (A.color i))
  exact ⟨t,fun i => by simpa only [Pi.zero_apply,hue_zero] using! ht i⟩

abbrev Settled (q : Price (R.boundCat W) (RayStar N)) :=
  Price.Settles Valid (trial q) (Ultrafilter.of (atTop : Filter ℕ))


theorem exists_settled : ∃ p, Settled q p := by
  refine Price.exists_settles _ _ _ (fun _ => rfl) ?_
  intro A B L _ F s f hf
  obtain ⟨_,h⟩ := near_zero hf.source
  obtain ⟨_,k⟩ := near_zero hf.target
  obtain ⟨e,l,m⟩ := compare b hf h k
  obtain ⟨u,hu⟩ := l.bddAbove_range
  exact ⟨_,Eventually.of_forall fun n =>
    (m n).1.trans (add_le_add le_rfl (WithBot.coe_le_coe.mpr (hu (Set.mem_range_self n))))⟩

variable {p : Price (path W) (RayStar N)} (z : Settled q p)
include z

theorem matches_hues (hf : Allowed Valid A B F s f)
    {c d} (h : near A c 0) (k : near B d 0) :
    p.val A B F s f =
      q.val ((plain A).recolor c) ((plain B).recolor d) F s
        (fun i => (cover W).unmask A B (f i)) := by
  obtain ⟨e,l,m⟩ := compare b hf h k
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at l
  have l' : Tendsto (fun n => (↑(e n) : WithBot ℝ))
      (Ultrafilter.of (atTop : Filter ℕ)) (𝓝 0) :=
    (WithBot.continuous_coe.tendsto _).comp (l.mono_left (Ultrafilter.of_le _))
  apply le_antisymm
  · simpa only [add_zero] using le_of_tendsto_of_tendsto' (z.val hf)
      (tendsto_const_nhds.add l') (fun n => (m n).1)
  · simpa only [add_zero] using le_of_tendsto_of_tendsto' tendsto_const_nhds
      ((z.val hf).add l') (fun n => (m n).2)

abbrev ink {x y : path W} (f : Mor x y) := ((cover W).strip f).1

theorem heated (hx : Valid x) (hy : Valid y) (c d) (f : Mor x y) :
    p.Heated r c d f (singLaw (accent (page x) c) (accent (page y) d) (ink f)) := by
  refine ⟨capped (hx.flag c) (hy.flag d) _, ?_⟩
  intro s t st
  apply tendsto_nhds_unique (z.cost (.leaf hx) (.leaf hy) (.forward fun _ _ => st))
  have l := mild (i := iden x) (j := iden y) (hf := hx.flag c) (hg := hy.flag d) (ink f)
    (hx.near c) (hy.near d) (div_nonneg (sub_nonneg.mpr st) b.pos.le) b.pos
  refine (l.mono_left (Ultrafilter.of_le _)).congr' (Eventually.of_forall fun n => ?_)
  symm
  change (trial q n).cost _ _ _ = _
  rw [trial,Price.pull_wire]
  exact (b.heat (hx.along n) (hy.along n) _ _ _).cost st

theorem free {x : library W}
    {m m' : ℕ → Facsimile W (bundle x)}
    (hx : Valid (W := W) ⟨x.1,x.2,m⟩) (hy : Valid (W := W) ⟨x.1,x.2,m'⟩) (c) :
    p.FreeIso c (X := ⟨x.1,x.2,m⟩) (Y := ⟨x.1,x.2,m'⟩) ((cover W).wrapIso (.refl _)) := by
  have e : (singLaw (accent x c) (accent x c) (aid _)) (Set.Ioi 0) = 0 :=
    (singLaw_ceiling_iff ..).mpr (Mor.aid_scoreCost _)
  constructor
  · refine le_trans ((heated b z hx hy _ _ _).warm b.pos.le e) ?_
    simp
  · refine le_trans ((heated b z hy hx _ _ _).warm b.pos.le e) ?_
    simp

variable [ProductHN R]
omit [SingAPI R.G] in
theorem homog : p.Homogeneous Valid where
  eq hf c hc := by
    refine tendsto_nhds_unique (z.val ⟨hf.source,hf.target,(hf.scores.mul _).map _,
      fun i => (hf.runs i).scale c⟩) ?_
    refine (Tensor.tendsto_mul_price tendsto_const_nhds (z.val hf)
      (.inr (by exact_mod_cast hc))).congr ?_
    exact fun n => (((emb b n).homogeneous b.homogeneous).eq hf _ hc).symm

-- Back from paths to plain flags.

section
omit b z [SingAPI R.G] [ProductHN R]

def follow (x : library W) : ℕ → Facsimile W (bundle x) :=
  have : Nonempty (ℕ → Facsimile W (bundle x)) := ⟨fun _ => .refl _⟩
  Classical.epsilon (fun m => Converges m (flag x))

abbrev enlist (W : Set R.Place) : TFun (library W) (path W) :=
  (cover W).attach (album W).peel (fun x => (x.2,follow x))

theorem enlisted {x : library W} (h : Good x) : Valid (enlist W x) :=
  ⟨h.1,Classical.epsilon_spec h.2⟩

end

theorem lift : p.Embeds (enlist W) 1 Good Valid where
  good_unit := Good.unit
  good_tensor := Good.tensor
  maps_good := enlisted
  unit _ := free b z (x := tUnit _) unit (enlisted Good.unit) _
  mul {x y} hx hy _ := free b z (x := x ⊗ₒ y) (tensor (enlisted hx) (enlisted hy))
    (enlisted (hx.tensor hy)) _

theorem restored : Librarian r q (p.pull (enlist W) 1) where
  book := (lift b z).bookLaw (z.bookLaw fun n => (emb b n).bookLaw b.book)
  homogeneous := (lift b z).homogeneous (homog b z)
  width := (z.width 0).symm
  heat {x y} hx hy c d f := by
    have h := heated b z (enlisted hx) (enlisted hy) c d ((enlist W).map f)
    refine ⟨h.capped, fun st => ?_⟩
    rw [Price.pull_wire,one_mul,one_mul]
    exact h.cost st
  agree {A B c d} hc hd {L} _ {F s f} hf := by
    have h (A : Ports (library W)) {c} (hc : SameHues A c) :
        near (ferry (enlist W) A) c 0 := by
      intro i
      change Near (.refl _) (accent (A.wire i) _) _ 0
      rw [hc i]
      exact .refl _
    let g := fun i => lay (enlist W) A B (f i)
    have hf' : Allowed Valid (ferry (enlist W) A) (ferry (enlist W) B) F s g :=
      ⟨fun i => enlisted (hf.source i),fun i => enlisted (hf.target i),hf.scores,
        fun i => lay_runs _ (hf.runs i)⟩
    rw [pull_plain]
    unfold vessel
    rw [show (fun i => 1 * A.color i) = A.color by simp, show (fun i => 1 * B.color i) = B.color by simp]
    refine (matches_hues b z hf' (h A hc) (h B hd)).trans ?_
    congr 1
    ext i
    exact Skin.unmask_attach ..

end Draft

open Draft

variable {R : Arith} [Compatible R] {W : Set R.Place} [SlopeTensor R] [∀ v : W, v.val.Central]
  [SingAPI R.G] [ProductHN R] {N : Type} {q : System W N} {r : ℝ}

public theorem extend (law : q.Core r) (cal : q.Calibration r) :
    ∃ p, Librarian r q.gen p := by
  have b : Base q.gen r := ⟨law.pos,law.gen,law.homogeneous,cal.gen⟩
  obtain ⟨_,z⟩ := exists_settled b
  exact ⟨_, restored b z⟩

public theorem hasLibrarian (h : HasPrices W N) : HasLibrarian W N := by
  intro r hr
  obtain ⟨q,law,cal⟩ := h r hr
  obtain ⟨p,k⟩ := extend law.toCore cal
  exact ⟨q,p,law,cal,k⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio
