module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track.Spindle
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track.Tight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track.Joint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weld
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.Enter
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FrameRename

/-!
# Products of spot projections

Tight decreases prescribe idempotents in the ordinary wide-null scalar.
Here: construction and externality.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
namespace BSD.P3.Track

open P2 Refinement SharedCat Log

section
variable (R : Realization) (z : ℝ) (p : Nat.Primes)

abbrev inkRef := tintpole p R.ref

theorem ink_nn : 0 ≤ mass (inkRef R p) := mass_ord_nonneg _ R.ref_nn

abbrev Lo := WideNullLayout (Axis z) Seam R.ref_nn
abbrev Hi := WideNullLayout (Axis z) Seam (ink_nn R p)
abbrev route : (Lo R z).Inclusion (Hi R z p) := inlay p R.ref_nn

end

variable {R : Realization} [R.World] {z : ℝ} {c p : Nat.Primes}
variable (M : Refinement R z c p) (σ : SeatMode p)

@[instance_reducible]
def stockwide :=
  (R.frame.baseChange (spin R c) (spin_support R c)).rename
    (renameAxes (incl z) R.ref_nn) (M := richer M) (rich_gain M)

instance : (stockwide M).Framed := by
  have : (R.frame.baseChange (spin R c) (spin_support R c)).Framed :=
    R.frame.framed_baseChange _ _
  exact ScalarCore.framed_renameAxes _ _ (rich_gain M)

abbrev stock := (stockwide M).restrict (wideNull_le_wide R.ref_nn)

variable {D E : Fine p (Axis z)} {U V : Plain (Axis z)}

omit [R.World] in
theorem loFirm (u : (Lo R z).Good U) : Firm R.ref U := (Firm.null_iff _).mp u

omit [R.World] in
theorem hiGreen (d : (Hi R z p).Good D) : D.Green :=
  ((Firm.null_iff _).mp d).green

omit [R.World] in
theorem lightSpot (c : Nat.Primes) (d : (Hi R z p).Good D) (u : (Lo R z).Good U)
    (h : Tight D U) (i) : Ready R.ref U (h.key σ c i) :=
  h.ready σ c (hiGreen d) (loFirm u) i

section
variable (d : (Hi R z p).Good D) (u : (Lo R z).Good U) (h : Tight D U)

open Classical in
def spot (i : Axis z) : End ((stock M).raw u) :=
  if h.time i = 0 then 1 else
    lace R c (fun n => (shine R n (lightSpot σ c d u h i)).coeHom)
      (fun _ _ e => shine_red R _ e)

theorem spot_off (i) (z : h.time i = 0) : spot M σ d u h i = 1 := _root_.ite_eq_left z

theorem spot_on (i) (z : h.time i ≠ 0) (n) :
    (pick R c n).map (spot M σ d u h i).coeHom =
      (shine R n (lightSpot σ c d u h i)).coeHom := by
  rw [spot,_root_.ite_eq_right z]
  exact pick_lace ..

theorem spotsGang : Gang (spot M σ d u h) where
  idem i := by
    by_cases a : h.time i = 0
    · rw [spot_off _ σ _ _ _ _ a]; exact .one
    change (spot M σ d u h i).coeHom ≫ (spot M σ d u h i).coeHom = (spot M σ d u h i).coeHom
    apply pick_ext R c
    intro n; rw [Functor.map_comp,spot_on _ σ _ _ _ _ a]
    exact shine_idem R n (lightSpot σ c d u h i)
  commute i j := by
    by_cases a : h.time i = 0
    · rw [spot_off _ σ _ _ _ _ a]; exact Commute.one_left _
    by_cases b : h.time j = 0
    · rw [spot_off _ σ _ _ _ _ b]; exact Commute.one_right _
    by_cases e : i = j
    · subst j; exact Commute.refl _
    change (spot M σ d u h j).coeHom ≫ (spot M σ d u h i).coeHom =
      (spot M σ d u h i).coeHom ≫ (spot M σ d u h j).coeHom
    apply pick_ext R c
    intro n
    rw [Functor.map_comp,Functor.map_comp,
      spot_on _ σ _ _ _ _ a,spot_on _ σ _ _ _ _ b]
    exact (shine_commute R n (lightSpot σ c d u h i) (lightSpot σ c d u h j) e).eq
  fin := (d.1.union u.1).subset (by
    intro i z
    by_contra e
    exact z (spot_off _ σ _ _ _ _ (h.idle (fun j => e (.inl j)) (fun j => e (.inr j)))))

/-- Prescribed projector. -/
abbrev stitch := (spotsGang M σ d u h).total

theorem stitch_idem :
    (stitch M σ d u h).coeHom ≫ (stitch M σ d u h).coeHom = (stitch M σ d u h).coeHom :=
  (spotsGang M σ d u h).total_idem

end

theorem stitch_self (u : (Lo R z).Good U) :
    stitch M σ ((route R z p).good u) u (.self U) = 1 :=
  (spotsGang M σ ((route R z p).good u) u (.self U)).closed (· = 1) rfl (by rintro _ _ rfl rfl; exact one_mul _)
    (fun i => spot_off _ σ _ _ _ _ (Tight.self_time ..))

variable {s t w : Set (Axis z)}

section
variable (d : (Hi R z p).On s D) (u : (Lo R z).On s U) (h : Tight D U)

include d u

omit [R.World] in
theorem time_outside {i} (a : i ∉ s) : h.time i = 0 :=
  h.idle (fun e => a (d.span e)) (fun e => a (u.span e))

omit [R.World] in
theorem key_needs (c) {i} (a : h.time i ≠ 0) :
    needs R.ref U (h.key σ c i) ⊆ s :=
  Set.union_subset u.span (Set.singleton_subset_iff.mpr
    (by_contra fun t => a (time_outside d u h t)))

theorem spot_over (i) : (spot M σ d.good u.good h i).coeHom.over (richer M s) := by
  by_cases a : h.time i = 0
  · rw [spot_off _ σ _ _ _ _ a]; exact ((stock M).here u).raw_over.id
  apply rich_over
  intro n; rw [spot_on _ σ _ _ _ _ a]
  exact Proj.Hom.overMono ((M.palettePlus n).mono (key_needs σ d u h c a))
    (M.hosts (lightSpot σ c d.good u.good h i) n)

def atSpot (i : Axis z) : End ((stock M).here u) :=
  RawOver.liftHom _ (spot_over M σ d u h i)

theorem atGang : Gang (atSpot M σ d u h) where
  idem i := Proj.Hom.raw_ext ((spotsGang M σ d.good u.good h).idem i)
  commute i j := Proj.Hom.raw_ext ((spotsGang M σ d.good u.good h).commute i j)
  fin := (spotsGang M σ d.good u.good h).fin.subset fun _ z a => z (Proj.Hom.raw_ext a)

theorem atStitch :
    (atGang M σ d u h).total.coeHom.raw = (stitch M σ d.good u.good h).coeHom :=
  (atGang M σ d u h).closed₂ (spotsGang M σ _ _ _)
    (fun a b => a.coeHom.raw = b.coeHom) rfl (fun _ _ _ _ ha hb => congrArg₂ (· ≫ ·) hb ha) (fun _ => rfl)

theorem stitch_over : (stitch M σ d.good u.good h).coeHom.over (richer M s) := by
  rw [← atStitch M σ d u h]
  exact Proj.Hom.raw_over _

end

/-! ### Disjoint products -/

section Box

variable (x : Forked s t w) (d : (Hi R z p).On s D) (e : (Hi R z p).On t E)
  (u : (Lo R z).On s U) (v : (Lo R z).On t V) (h : Tight D U) (k : Tight E V)

private theorem weld_test
    (a : End ((stock M).here u)) (b : End ((stock M).here v))
    (g : End ((stock M).here (u.boxplus v x)))
    (test : ∀ n,
      (weld R c n (loFirm u.good) (loFirm v.good) (u.disjoint v x)
        ((pick R c n).map g.coeHom.raw)).coeHom.matrix =
      mkron ((pick R c n).map a.coeHom.raw).matrix ((pick R c n).map b.coeHom.raw).matrix) :
    (stock M).hereMul x u v (u.boxplus v x) le_rfl ≫ g.coeHom = ((richer M).kron x).map a.coeHom b.coeHom ≫
      (stock M).hereMul x u v (u.boxplus v x) le_rfl := by
  apply Proj.Hom.raw_ext
  apply pick_ext R c
  intro n
  rw [Proj.Hom.raw_comp,Proj.Hom.raw_comp,Functor.map_comp,Functor.map_comp]
  symm
  exact ((R.framem (c.val ^ n)).peel_eq
    ((loFirm u.good).home R) ((loFirm v.good).home R)
    (big_disjoint R (u.disjoint v x)) ((loFirm (u.boxplus v x).good).home R)
    (big_box _ _ _).symm
    ((pick R c n).map g.coeHom.raw)
    ((pick R c n).map (((richer M).kron x).map a.coeHom b.coeHom).raw)).mp
      (Proj.Hom.ext_matrix (test n))

private theorem weld_on (i) (nz : h.time i ≠ 0) {l} (a : Ready R.ref U l)
    (eq : h.key σ c i = l) (n) :
    (pick R c n).map (atSpot M σ d u h i).coeHom.raw = (shine R n a).coeHom := by
  subst l; exact spot_on M σ d.good u.good h i nz n

private theorem weld_off (i) (z : h.time i = 0) (n) :
    (pick R c n).map (atSpot M σ d u h i).coeHom.raw = 𝟙 _ := by
  change (pick R c n).map (spot M σ d.good u.good h i).coeHom = _
  rw [spot_off _ σ _ _ _ _ z]
  exact (pick R c n).map_id _

private theorem at_off (i) (z : h.time i = 0) :
    (atSpot M σ d u h i).coeHom = 𝟙 _ :=
  Proj.Hom.raw_ext (spot_off M σ d.good u.good _ _ z)

private theorem box_spot (i) :
    (stock M).hereMul x u v (u.boxplus v x) le_rfl ≫
      (atSpot M σ (d.boxplus e x) (u.boxplus v x) (Tight.box R.ref h k) i).coeHom =
    ((richer M).kron x).map (atSpot M σ d u h i).coeHom (atSpot M σ e v k i).coeHom ≫
      (stock M).hereMul x u v (u.boxplus v x) le_rfl := by
  by_cases a : h.time i ≠ 0
  · have dis := x.disjoint.mono (key_needs σ d u h c a) v.span
    have j : i ∉ t := Set.disjoint_left.mp x.disjoint (key_needs σ d u h c a (.inr rfl))
    have wd := lightSpot σ c d.good u.good h i
    have we := wd.box_right (loFirm v.good) dis
    have b := time_outside e v k j
    have tf : (Tight.box R.ref h k).time i ≠ 0 := by simpa [Tight.time_box h k,b] using a
    have eq : (Tight.box R.ref h k).key σ c i = h.key σ c i := by
      rw [Tight.key,Tight.key,Tight.time_box h k,b,add_zero,
        Twist.boxplus_width_of_notMem_right (fun h => j (e.span h))]
    apply weld_test
    intro n
    rw [weld_on _ σ _ _ _ _ tf we eq, weld_on _ σ _ _ _ _ a wd rfl, weld_off _ σ _ _ _ _ b]
    exact weld_right R n wd (loFirm v.good) dis
  replace a := not_ne_iff.mp a
  by_cases b : k.time i ≠ 0
  · have dis := x.disjoint.symm.mono (key_needs σ e v k c b) u.span
    have j : i ∉ s := Set.disjoint_left.mp x.disjoint.symm (key_needs σ e v k c b (.inr rfl))
    have wd := lightSpot σ c e.good v.good k i
    have we := wd.box_left (loFirm u.good) dis.symm
    have tf : (Tight.box R.ref h k).time i ≠ 0 := by simpa [Tight.time_box h k,a] using b
    have eq : (Tight.box R.ref h k).key σ c i = k.key σ c i := by
      rw [Tight.key,Tight.key,Tight.time_box h k,a,zero_add,
        Twist.boxplus_width_of_notMem_left (fun h => j (d.span h))]
    apply weld_test
    intro n
    rw [weld_on _ σ _ _ _ _ tf we eq, weld_on _ σ _ _ _ _ b wd rfl, weld_off _ σ _ _ _ _ a]
    exact weld_left R n wd (loFirm u.good) dis
  replace b := not_ne_iff.mp b
  have tf : (Tight.box R.ref h k).time i = 0 := by simp [Tight.time_box h k,a,b]
  rw [at_off _ σ _ _ _ _ tf, at_off _ σ _ _ _ _ a, at_off _ σ _ _ _ _ b,
    Kronecker.map_id, Category.id_comp,Category.comp_id]

private theorem box_stitch_at :
    (stock M).boxEnd x u v (atGang M σ d u h).total.coeHom (atGang M σ e v k).total.coeHom =
      (atGang M σ (d.boxplus e x) (u.boxplus v x) (Tight.box R.ref h k)).total.coeHom := by
  let m := (stock M).hereMul x u v (u.boxplus v x) le_rfl
  apply (cancel_epi m).mp
  rw [Scalar.hereMul_boxEnd]
  symm
  refine (atGang M σ d u h).closed₃ (atGang M σ e v k)
    (atGang M σ (d.boxplus e x) (u.boxplus v x) (Tight.box R.ref h k))
    (fun a b g => m ≫ g.coeHom = ((richer M).kron x).map a.coeHom b.coeHom ≫ m)
    ?_ ?_ (box_spot M σ x d e u v h k)
  · change m ≫ 𝟙 _ = ((richer M).kron x).map (𝟙 _) (𝟙 _) ≫ m
    rw [Kronecker.map_id,Category.id_comp,Category.comp_id]
  · intro a b g a' b' g' ha hb
    change _ ≫ g'.coeHom ≫ g.coeHom =
      ((richer M).kron x).map (a'.coeHom ≫ a.coeHom) (b'.coeHom ≫ b.coeHom) ≫ m
    rw [← Category.assoc,hb,Category.assoc,ha,Kronecker.map_comp,Category.assoc]

theorem box_stitch
    (a : (stock M).here u ⟶ (stock M).here u) (b : (stock M).here v ⟶ (stock M).here v)
    (ha : a.raw = (stitch M σ d.good u.good h).coeHom)
    (hb : b.raw = (stitch M σ e.good v.good k).coeHom) :
    ((stock M).boxEnd x u v a b).raw =
      (stitch M σ (d.boxplus e x).good (u.boxplus v x).good (Tight.box R.ref h k)).coeHom := by
  rw [Proj.Hom.raw_ext (ha.trans (atStitch M σ d u h).symm),
    Proj.Hom.raw_ext (hb.trans (atStitch M σ e v k).symm),box_stitch_at,atStitch]

end Box

def stitchFamily {ι : Type} {b : Budget ι} {Ω D U}
    (d : (Hi R z p).Fits b Ω D) (u : (Lo R z).Fits b Ω U) (h : ∀ i, Tight (D i) (U i)) :
    (stock M).obj u ⟶ (stock M).obj u where
  raw i := stitch M σ (d.good i) (u.good i) (h i)
  over i := stitch_over M σ (d.on i) (u.on i) (h i)
  good := VP.good_any _

end BSD.P3.Track

end OAI.NumberTheory.BirchSwinnertonDyer
