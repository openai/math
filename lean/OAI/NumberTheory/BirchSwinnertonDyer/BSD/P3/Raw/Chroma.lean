module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Prism
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Estimates
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rx.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.Level

/-!
# Changing root

Effect on root-place projectors. Across an edge whose hues carry
the new zone into the old zone, the image of the complementary
projector has zero new-zone component. Prove by beaming in the old
zone's complement at *both* ends of the move. At the source we
have beam detection; at the target the increase of the old axis
is iso on the new component by guard CRT.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section
open _root_.CategoryTheory CategoryTheory Limits
namespace BSD.P3.Raw
open P2 P4 Cabin SharedCat
open Rx

variable {C : Context} {D E : Sheet C} {a a' : Spokes} {v : Place ℚ}
    {U V : Zones v} {i : ℝ}

lemma cost_apart {p : Profile} {A B : Pole} (hp : 0 ≤ p)
    {b : ℝ} (hb : ∀ x, 0 < p x → x.t ≤ b)
    (h : ∀ x : TimeAxis, ∀ w : AbsPlace, 0 < p x → B (.inl w) ≠ 0 →
      A (.inl (x.g • w)) = 0) :
    ∃ g : Cut Pole, Guards (ofSeam p) (ofX A) g.val ∧ apart g.val B := by
  obtain ⟨F,hp',ha⟩ := ((ofSeam p).eventually_atLevel.and (ofX A).eventually_atLevel).exists
  refine ⟨⟨leastGuard F (ofSeam p) (ofX A),leastGuard_nonneg _ _ _⟩,
    (finiteCosts_pin hp hb).guards hp' ha,?_⟩
  rw [Pole.apart_def]
  rintro (w|z)
  · by_cases hz : B (.inl w) = 0
    · exact Or.inr hz
    left
    change leastGuard _ _ _ _ = _
    rw [← (leastGuard_level ..).down_res]
    apply leastGuard_zero
    apply cost_zero_pin
    intro x hx
    have e := h (F.liftTime x) w hx hz
    have he : F.res (F.liftTime x).g = x.g := congrArg TimeType.g (F.resTime_liftTime x)
    have ha' : A.AtLevel F := ha.x
    rw [← ha'.down_res,AbsPlace.res_smul,he] at e
    rw [e]
    exact lt_irrefl _
  · exact Or.inl (leastGuard_pin ..)

/-- Paint compatibility between the root zone V and axis i zone U. -/
def Carries (a : Spokes) (i : ℝ) (V U : Zones v) : Prop :=
  if i = a.root then V ≤ U
  else ∀ g, a.wind i g ≠ 0 → ∀ w ∈ V, g • w ∈ U

lemma part_support {w : Label} {s} (h : (part v V s).val w ≠ 0) :
    ∃ z ∈ V, w = z.lab := by
  induction w using PlaceOver.lab_cases v with
  | onLab z =>
    refine ⟨z,?_,rfl⟩
    by_contra hn
    exact h (by simp [part,Pole.sector_lab,hn])
  | off w hw => exact (h (by simp [part,Pole.sector_off _ _ hw])).elim

lemma cost_carries (ha : Valid C a) (hi : i ≠ a.root)
    (h : Carries a i V U) (t s : ℝ) :
    ∃ g : Cut Pole,
      costPin (back a i).val (part v V t).val g.val ∧
      apart g.val (part v Uᶜ s).val := by
  rw [Carries,ite_eq_right hi] at h
  obtain ⟨b,hb⟩ := (a.spoke i).compact.transpose
  refine cost_apart ((Profile.transpose_nonneg _).mpr (a.spoke i).profile_nonneg)
    (fun x hx => (le_abs_self _).trans (hb x hx.ne')) (A := (part v V t).val)
    (B := (part v Uᶜ s).val) ?_
    |>.imp fun g hg => ⟨cost_back _ (part_isPin _ _ _) hg.1,hg.2⟩
  intro x w hx hn
  rw [Profile.transpose_apply] at hx
  rw [(ha.spoke i).apply] at hx
  have hg : a.wind i x.g⁻¹ ≠ 0 := by
    intro e
    change 0 < _ * a.wind i x.g⁻¹ _ at hx
    simp [e] at hx
  obtain ⟨z,hz,e⟩ := part_support hn
  cases Sum.inl.inj e
  by_contra h'
  obtain ⟨z',hz',e⟩ := part_support h'
  have e' : x.g • z = z' := Subtype.ext (Sum.inl.inj e)
  subst z'
  have hu := h _ hg _ hz'
  rw [inv_smul_smul] at hu
  exact hz hu

lemma Beam.iso_carries {b : Cabin C} {s} (p : Beam D E i Uᶜ s)
    (h : b.Covers D a) (hi : i ∈ a.face) (c : Carries a i V U)
    (M : FAb) (k l) :
    IsIso (b.res M (b.zoom_spread p.le a v V k l)) := by
  obtain rfl|ne := eq_or_ne i a.root
  · rw [Carries,ite_eq_left rfl] at c
    exact p.iso_zoom_root h M k l (disjoint_compl_right.mono_left c)
  · obtain ⟨g,hg,sep⟩ := cost_carries h.valid ne c (l-k) s
    exact p.iso_zoom h (h.face hi) (h.fits.neutral_leaf M ⟨hi,ne⟩ hg sep)

namespace Pass
open Wide.Band

variable {D' E' : Sheet C} (h : Pass D E a a') (M : FAb)

abbrev slip (v : Place ℚ) (k l : ℝ) :=
  ((D.shift E a a' M).localMap v).app (h.fits M v k) (h.fits M v l)

@[reassoc] lemma slip_shine (h' : Pass D' E' a a')
    (d : D ≤ D') (e : E ≤ E') (v : Place ℚ) (k l : ℝ) :
    h.slip M v k l ≫ Sheet.shine e h.trg M v _ _ =
      Sheet.shine d h.src M v k l ≫ h'.slip M v k l := by
  have w := (h.shift_shift ⟨e,le_rfl,h.trg,h.trg⟩ M).trans
    (Pass.shift_shift ⟨d,le_rfl,h.src,h.src⟩ h' M).symm
  rw [Hom.app_app, Hom.app_app]
  exact Hom.congr_app (congrArg (fun f => Wide.Hom.localMap f v) w) _ _

lemma slip_carries (c : Carries a' a.root V U) (k l : ℝ) :
    D.shade a M v U k l ≫ h.slip M v k l ≫ E.shade a' M v V _ _ =
      h.slip M v k l ≫ E.shade a' M v V _ _ := by
  have hi := h.src.live a.root_mem
  obtain ⟨F,p⟩ := exists_beam D hi Uᶜ (le_max_right (l-k) 0)
  obtain ⟨G,q⟩ := exists_beam E hi Uᶜ (le_max_right (l-k) 0)
  have h' : Pass F G a a' := by
    refine ⟨fun i => ?_,h.star,h.src,h.trg⟩
    obtain rfl|ne := eq_or_ne i a.root
    · rw [p.center,q.center]; exact add_le_add (h.sheet _) le_rfl
    · rw [p.off i ne,q.off i ne]; exact h.sheet i
  have hi' := h.star.1 a.root_mem
  obtain ⟨b,hb⟩ := (Cabin.eventually_covers E h.trg).exists
  apply hb.look_ext M v V
  · rw [Category.assoc,Category.assoc,hb.shade_look]
    have hb' := q.covers hb (hb.face hi')
    let t := a.shiftFee a' v
    have := q.iso_carries hb hi' c M (t.edge k) (t.edge l)
    rw [← cancel_mono (b.res M (b.zoom_spread q.le a' v V (t.edge k) (t.edge l))),
      Category.assoc,Category.assoc,
      ← hb.shine_look hb',h.slip_shine_assoc M h' p.le q.le,← Category.assoc,
      (D.detects_shade ..).light h.src p (le_max_left ..)]
    exact q.le
  · simp [hb.shade_look_compl]

include h

@[reassoc]
lemma eye_carries (c : Carries a' a.root V U) :
    D.eye a M v U ≫ (D.shift E a a' M).localMap v ≫ E.eye a' M v V =
      (D.shift E a a' M).localMap v ≫ E.eye a' M v V := by
  have y := (h.fits M v).comp (E.eye_fits a' M v V)
  rw [one_mul] at y
  have x := (D.eye_fits a M v U).comp y
  rw [mul_one] at x
  apply Hom.ext_fits x y
  intro k l
  have w := h.slip_carries M c k l
  rw [Hom.app_app,Hom.app_app] at w
  exact w

@[reassoc]
lemma eye_moves (c : Carries a' a.root V U) (cc : Carries a' a.root Vᶜ Uᶜ) :
    D.eye a M v U ≫ (D.shift E a a' M).localMap v =
      (D.shift E a a' M).localMap v ≫ E.eye a' M v V := by
  rw [← Category.comp_id (D.eye .. ≫ _),← E.eye_add_compl h.trg M v V,
    Preadditive.comp_add,Category.assoc,h.eye_carries M c]
  refine add_eq_left.mpr ?_
  rw [Category.assoc,← h.eye_carries M cc,D.eye_mul_assoc h.src,inf_compl_eq_bot,
    D.eye_bot h.src,zero_comp]

@[reassoc]
lemma eye_same (r : a.root = a'.root) (v : Place ℚ) (U : Zones v) :
    D.eye a M v U ≫ (D.shift E a a' M).localMap v =
      (D.shift E a a' M).localMap v ≫ E.eye a' M v U :=
  h.eye_moves M (by simp [Carries,r]) (by simp [Carries,r])

end Pass
end BSD.P3.Raw

end

/-!
# Finite color palettes

Labels factor through finite palettes (respecting unramifiedness), and
root zones for a finite palette are cells, the orbits of the kernel.
-/

@[expose] public noncomputable section
open Filter Topology

namespace BSD.P3.Raw
open P2

abbrev Glass := OpenNormalSubgroup G
abbrev Glass.Color (F : Glass) := G ⧸ F.toSubgroup

variable {F F' : Glass} {n : Node} {a : Spokes} {x y : Paint}

/-- A palette is admissible. -/
def Suitable (n : Node) (F : Glass) : Prop := n.ker ≤ F.toSubgroup

lemma Suitable.hue (h : Suitable n F) : n.Hue F.quotient :=
  ⟨fun T => (isOpen_discrete T).preimage F.quotient.continuous,fun e => F.quotient_eq.mpr (h e)⟩

lemma suitable_laur (v) (F : Glass) : Suitable (Node.laur v) F := bot_le

lemma glass_mono (h : F ≤ F') {x y : G} (e : F.quotient x = F.quotient y) :
    F'.quotient x = F'.quotient y :=
  F'.quotient_eq.mpr (h (F.quotient_eq.mp e))

/-- Factoring through the label quotient at a palette. -/
def Glass.Seen (F : Glass) (n : Node) (s : Finset ℝ) {X : Type*} (f : Paint → X) : Prop :=
  ∀ {x y : Paint} (d : G), d ∈ n.dec →
    (∀ i ∈ s, F.quotient (x i * d) = F.quotient (y i)) → f x = f y

lemma Node.Label.seen {s} {X : Type*} {f : Paint → X} (hf : n.Label s f) :
    ∃ F : Glass, Suitable n F ∧ F.Seen n s f := by
  let : TopologicalSpace X := ⊥
  have : DiscreteTopology X := ⟨rfl⟩
  obtain ⟨E,he⟩ := (OpenNormalSubgroup.eventually_tuple hf.lc.continuous).exists
  let F : Glass := {
    toSubgroup := n.ker ⊔ E.toSubgroup
    isOpen' := Subgroup.isOpen_of_mem_nhds _ (mem_of_superset
      (E.isOpen'.mem_nhds E.one_mem) (show E.toSubgroup ≤ n.ker ⊔ E.toSubgroup from le_sup_right))
  }
  refine ⟨F,le_sup_left,?_⟩
  intro x y d hd w
  have hex (i) : ∃ g, E.quotient g = E.quotient (y i) ∧
      (i ∈ s → n.Agree (x i * d) g) := by
    by_cases hi : i ∈ s
    · have h : _ ∈ n.ker ⊔ E.toSubgroup := F.quotient_eq.mp (w i hi)
      obtain ⟨r,hr,t,ht,e⟩ := Subgroup.mem_sup_of_normal_left.mp h
      refine ⟨x i * d * r,E.quotient_eq.mpr ?_,fun _ => ?_⟩
      · rw [mul_inv_rev,mul_assoc,← e,inv_mul_cancel_left]; exact ht
      · rwa [Node.Agree,inv_mul_cancel_left]
    · exact ⟨_,rfl,fun h => (hi h).elim⟩
  choose g hg hw using hex
  exact (hf.eq_of ⟨d,hd,hw⟩).trans (he _ _ hg)

/-- All active leaf colors are fixed on the star. -/
def Pure (F : Glass) (a : Spokes) : Prop :=
  ∀ i, a.Leaf i → ∀ g k, a.wind i g ≠ 0 → a.wind i k ≠ 0 →
    F.quotient g = F.quotient k

lemma Pure.mono (h : Pure F a) (e : F ≤ F') : Pure F' a :=
  fun i hi g k hg hk => glass_mono e (h i hi g k hg hk)

lemma Pure.leaf (h : Pure F a) (hx : Good a x) (hy : Good a y)
    {i} (hi : i ∈ a.face) :
    F.quotient (x i * (x a.root)⁻¹) = F.quotient (y i * (y a.root)⁻¹) := by
  obtain rfl|ne := eq_or_ne i a.root
  · simp
  · exact h i ⟨hi,ne⟩ _ _ (hx i ⟨hi,ne⟩) (hy i ⟨hi,ne⟩)

lemma Pure.pair (h : Pure F a) (hx : Good a x) (hy : Good a y)
    {i j} (hi : i ∈ a.face) (hj : j ∈ a.face) :
    F.quotient (x i * (x j)⁻¹) = F.quotient (y i * (y j)⁻¹) := by
  simpa only [← map_inv,← map_mul,mul_inv_rev,inv_inv,← mul_assoc,inv_mul_cancel_right]
    using congrArg₂ (fun r s => r * s⁻¹) (h.leaf hx hy hi) (h.leaf hx hy hj)

variable {v : Place ℚ}

abbrev sky (v : Place ℚ) (g : G) : PlaceOver v := g • PlaceOver.origin v

lemma sky_surjective (v) : Function.Surjective (sky v) :=
  MulAction.exists_smul_eq G _

namespace Glass

def Cell (F : Glass) (v : Place ℚ) :=
  MulAction.orbitRel.Quotient F.toSubgroup (PlaceOver v)

def cell (F : Glass) (w : PlaceOver v) : F.Cell v := Quotient.mk (MulAction.orbitRel F.toSubgroup _) w

lemma cell_eq (F : Glass) {w z : PlaceOver v} :
    F.cell w = F.cell z ↔ ∃ g : F.toSubgroup, (g : G) • z = w :=
  Quotient.eq

lemma cell_surjective (F : Glass) (v : Place ℚ) :
    Function.Surjective (F.cell (v := v)) :=
  Quotient.mk_surjective

lemma to_mem {g : G} (h : F.quotient g = 1) : g ∈ F := by
  simpa using F.quotient_eq.mp (show F.quotient 1 = F.quotient g by rw [map_one,h])

lemma of_mem {g : G} (h : g ∈ F) : F.quotient g = 1 := by
  rw [← map_one F.quotient,eq_comm,F.quotient_eq]; simpa

lemma cell_smul {w z : PlaceOver v} {g h : G} (e : F.quotient g = F.quotient h)
    (eq : F.cell w = F.cell z) :
    F.cell (g • w) = F.cell (h • z) := by
  obtain ⟨k,rfl⟩ := F.cell_eq.mp eq
  refine F.cell_eq.mpr ⟨⟨g * k * h⁻¹,to_mem ?_⟩, ?_⟩
  · rw [map_mul,map_mul,map_inv,of_mem k.property,e,mul_one,mul_inv_cancel]
  · simp [mul_smul]

lemma lc (F : Glass) (v : Place ℚ) : IsLocallyConstant (F.cell (v := v)) := by
  have c : Continuous (sky v) := continuous_id'.smul continuous_const
  have q := c.isClosedMap.isQuotientMap c (sky_surjective v)
  have h : IsLocallyConstant (fun g => F.cell (sky v g)) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro g
    filter_upwards [F.quotient.continuous.continuousAt (x := g)
      ((isOpen_discrete {F.quotient g}).mem_nhds rfl)] with k hk
    exact cell_smul hk rfl
  intro T
  exact q.isOpen_preimage.mp (h T)

instance finite (F : Glass) (v : Place ℚ) : Finite (F.Cell v) :=
  Set.finite_univ_iff.mp (by
    rw [← (F.cell_surjective v).range_eq]
    exact (F.lc v).range_finite)

noncomputable instance (F : Glass) (v : Place ℚ) : Fintype (F.Cell v) :=
  Fintype.ofFinite _

def zone (F : Glass) (c : F.Cell v) : Zones v :=
  ⟨F.cell ⁻¹' {c},isOpen_compl_iff.mp (F.lc v ({c}ᶜ)),F.lc v _⟩

lemma mem_zone (c : F.Cell v) (w) : w ∈ F.zone c ↔ F.cell w = c := Iff.rfl

lemma disjoint {c d : F.Cell v} (ne : c ≠ d) :
    Disjoint (F.zone c) (F.zone d) :=
  le_compl_iff_disjoint_right.mp fun _ hx hy =>
    ne ((mem_zone _ _).mp hx |>.symm.trans ((mem_zone _ _).mp hy))

lemma sup_zone (F : Glass) (v : Place ℚ) :
    Finset.univ.sup (F.zone (v := v)) = ⊤ := by
  apply top_unique
  intro w _
  exact (Finset.le_sup (f := F.zone) (Finset.mem_univ (F.cell w))) (show w ∈ _ from rfl)

lemma zone_mono (h : F ≤ F') (w : PlaceOver v) :
    F.zone (F.cell w) ≤ F'.zone (F'.cell w) := by
  intro z hz
  obtain ⟨g,e⟩ := F.cell_eq.mp hz
  exact F'.cell_eq.mpr ⟨⟨_,h g.property⟩,e⟩

abbrev printAt (F : Glass) (v : Place ℚ) (i : ℝ) (x : Paint) :=
  F.cell (sky v (x i))

abbrev tile (F : Glass) (v : Place ℚ) (a : Spokes) (x : Paint) :=
  F.zone (F.printAt v a.root x)

end Glass

lemma Pure.carries (hp : Pure F a) (hx : Good a x) (v : Place ℚ)
    {i} (hi : i ∈ a.face) :
    Carries a i (F.tile v a x) (F.zone (F.printAt v i x)) := by
  obtain rfl|ne := eq_or_ne i a.root
  · rw [Carries,ite_eq_left rfl]
  rw [Carries,ite_eq_right ne]
  intro g hg w hw
  have e := hp i ⟨hi,ne⟩ _ _ hg (hx i ⟨hi,ne⟩)
  rw [Glass.mem_zone]
  rw [Glass.cell_smul e (show F.cell w = F.cell (sky v (x a.root)) from hw)]
  simp [sky,Glass.printAt,mul_smul]

variable {X : Type*} {f : Paint → X}

lemma Pure.equal (hp : Pure F a) (hf : F.Seen n a.face f)
    (hx : Good a x) (hy : Good a y) {d : G} (hd : d ∈ n.dec)
    (hr : F.quotient (x a.root * d) = F.quotient (y a.root)) :
    f x = f y := by
  apply hf d hd
  intro i hi
  calc
    _ = F.quotient (x i * (x a.root)⁻¹) * F.quotient (x a.root * d) := by
      rw [← map_mul,mul_assoc,inv_mul_cancel_left]
    _ = _ := by rw [hp.leaf hx hy hi,hr,← map_mul,inv_mul_cancel_right]

lemma Pure.global (hp : Pure F a) {S} (hf : F.Seen (.glob S) a.face f)
    (hx : Good a x) (hy : Good a y) :
    f x = f y :=
  hp.equal hf hx hy (d := (x a.root)⁻¹ * y a.root) trivial (by rw [mul_inv_cancel_left])

lemma Pure.atCell (hp : Pure F a) (hf : F.Seen n a.face f)
    (hx : Good a x) (hy : Good a y) (e : n ≤ .laur v)
    (hr : F.printAt v a.root x = F.printAt v a.root y) :
    f x = f y := by
  obtain ⟨k,hk⟩ := F.cell_eq.mp hr
  apply hp.equal hf hx hy (d := (x a.root)⁻¹ * (k * y a.root))
  · apply Node.dec_antitone e
    apply PlaceOver.smul_origin_eq_iff.mp
    unfold sky at hk
    rw [mul_smul,mul_smul,hk,inv_smul_smul]
  · rw [mul_inv_cancel_left,map_mul,Glass.of_mem k.property,one_mul]

lemma reaches_print (F : Glass) (hx : Good a x) (c : F.Cell v) :
    ∃ y : Paint, Good a y ∧ F.printAt v a.root y = c := by
  obtain ⟨w,rfl⟩ := F.cell_surjective v c
  obtain ⟨g,rfl⟩ := sky_surjective v w
  refine ⟨fun i => x i * ((x a.root)⁻¹ * g),?_, ?_⟩
  · intro i hi
    simpa only [mul_inv_rev,← mul_assoc,mul_inv_cancel_right] using hx i hi
  · simp [Glass.printAt]

open Classical in
lemma seen_zone (U : Zones v) :
    ∃ F : Glass, ∀ {w z : PlaceOver v}, F.cell w = F.cell z → (w ∈ U ↔ z ∈ U) := by
  let f := fun g => decide (sky v g ∈ U)
  have c : Continuous (sky v) := continuous_id'.smul continuous_const
  have cl := U.isClopen.preimage c
  have hf : IsLocallyConstant f := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro g
    by_cases h : sky v g ∈ U
    · filter_upwards [cl.isOpen.mem_nhds h] with k hk
      simp [f,h,show sky v k ∈ U from hk]
    · filter_upwards [cl.compl.isOpen.mem_nhds h] with k hk
      simp [f,h,show sky v k ∉ U from hk]
  obtain ⟨F,r,hr⟩ := (OpenNormalSubgroup.eventually_factor hf.continuous).exists
  change Glass at F
  refine ⟨F,?_⟩
  intro w z e
  obtain ⟨g,rfl⟩ := F.cell_eq.mp e
  obtain ⟨k,rfl⟩ := sky_surjective v z
  have : f (g * k) = f k := by rw [hr,hr,map_mul,Glass.of_mem g.property,one_mul]
  simpa [f,sky,mul_smul] using this

end BSD.P3.Raw

end
end OAI.NumberTheory.BirchSwinnertonDyer
