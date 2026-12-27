module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Boundary.Attach
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Boundary.Plaque
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Boundary.Valid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cut.Ratio
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Boundary.Maps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Ops
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Map.ClosedKer

/-!
# Multiplication by a ratio on the kernel of restriction

Throughout we use log forms **as graded** (differential zero).
Assume attaching a regular divisor to the boundary satisfies
the local kernel description (`Single`); this will
follow from the general theory of deletion.
Then multiplication by a ratio with this divisor as denominator
is well-defined on the kernel, landing in log forms for the
enlarged boundary (`Single.divide`).
Here we work for either view at once, and check identities
by tracking representatives on stalks.
-/

@[expose] public section
noncomputable section

/-!
## Through a plaque equation
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Plate

open CategoryTheory Filter Topology
open BSD.Common

variable {R : Type} [CommRing R]
variable {X Y : QP R}

namespace Boundary.Plaque

variable {D : Boundary X} (p : D.Plaque) (i : D.I)
variable (s : (D.cut i).L.Section)

lemma param_extend_ratio :
    ∃ a : p.c.S, ∀ x ∈ D.Inner,
      (D.cut i).ratio s x * p.eqn i x = p.c.value a x := by
  have h := (D.cut i).extend_ratio p.c (p.param i) (by
    intro S _ q hz
    have hx := p.c.contains_map_pt q rfl
    have := (p.zero_param hx i).mp hz
    rwa [p.c.coord_of_contains hx, p.c.lift_map_pt] at this) s
  obtain ⟨a,ha⟩ := h
  exact ⟨a, fun x hx => ha x (hx i)⟩

variable {v : View R}

/-- Division rule for fields in the restriction kernel.
Here `df` will be the differential of the equation. -/
lemma ratio_eq_kernel {x : v.site X} (hx : v.atPt x ∈ p.c.region)
    {α β γ df : X.Raw}
    (e : X.Match (D.punct v x) α (p.eqn i • β + df * γ)) :
    ∃ a : p.c.S, X.Match (D.punct v x)
      ((D.cut i).ratio s • α)
      (p.c.value a • (β + ((p.eqn i)⁻¹ • df) * γ)) := by
  obtain ⟨a,h⟩ := p.param_extend_ratio i s
  refine ⟨a, ?_⟩
  filter_upwards [e.eventual, D.punct_inner v x, (p.clears hx i).nz] with y he hy hn
  simp only [Pi.smul_apply', he, Pi.add_apply, Pi.mul_apply, Pi.inv_apply]
  rw [← h _ hy, mul_smul, smul_add (p.eqn i y), ← smul_mul_assoc, smul_inv_smul₀ hn]

end Boundary.Plaque

namespace Cut

variable {d e : Cut X.space} {s : d.L.Section} {t u : e.L.Section}
  {v : View R} {D : Boundary X} {x : v.site X} {α β : X.Raw}

/-- Ratio taking values in a kernel: pull to another cut kills it. -/
lemma Switch.raw_zero (h : d.Switch s t u)
    (i : Y ⟶ X) (hi : ∀ y : Y.space.All, d.Zero (i.hom.allApp y).pt) (α : X.Raw) :
    i.raw (e.ratio t • α) = 0 := by
  rw [QP.Hom.raw_smul, show e.ratio t ∘ i.hom.allApp = 0 from
    funext fun y => h.ratio_zero _ (hi y), zero_smul]

lemma Switch.raw_match (h : d.Switch s t u)
    (hd : ∀ y ∈ D.Inner, d.Good y.pt)
    (he : ∀ y ∈ D.Inner, e.Good y.pt) :
    X.Match (D.punct v x) (d.ratio s • (e.ratio t • α)) (e.ratio u • α) := by
  rw [← mul_smul]
  refine QP.Match.smul .rfl ?_
  filter_upwards [D.punct_inner v x] with y hy using h.ratio_mul y (hd _ hy) (he _ hy)

lemma ratio_section_match (hd : ∀ y ∈ D.Inner, d.Good y.pt) :
    X.Match (D.punct v x) (d.ratio d.s • α) α := by
  filter_upwards [D.punct_inner v x] with y hy
  rw [Pi.smul_apply', ratio_section (hd _ hy), one_smul]

end Cut

namespace Boundary.Attach

variable {B : Boundary X} {c : Cut X.space}
         {v : View R} {x : v.site X}
         (h : Attach c B)

lemma valid_ratio_of_kernel (s : c.L.Section)
    (p : h.big.Plaque) (hp : v.atPt x ∈ p.c.region)
    {α β γ : X.Raw} (hb : B.Valid v β x) (hg : B.Valid v γ x)
    (e : X.Match (B.punct v x) α
      (p.eqn h.tip • β + X.df (p.eqn h.tip) * γ)) :
    h.big.Valid v (c.ratio s • α) x := by
  obtain ⟨a, eq⟩ := p.ratio_eq_kernel h.tip s hp
    (e.filter_mono (h.maps.punct_le v x))
  refine Valid.congr ?_ eq
  exact ((hb.reaches (h.maps.reaches _)).add
    ((Valid.dLog (p.clears hp h.tip)).mul
      (hg.reaches (h.maps.reaches _)))).smul (.of_algAt (p.c.algAt hp a))

lemma valid_ratio_miss (s : c.L.Section)
    (hx : x ∉ Set.range (v.map h.ι))
    {α : X.Raw} (ha : B.Valid v α x) :
    h.big.Valid v (c.ratio s • α) x := by
  obtain ⟨p,hp⟩ := h.big.exists_plaque (v.atPt x)
  have miss : h.tip ∉ p.active := by
    intro hm
    apply hx
    rw [v.mem_range_map]
    exact ⟨⟨_,⟨(v.atPt x).pt,fun _ => hp.through ⟨h.tip,hm⟩⟩⟩, rfl⟩
  apply h.valid_ratio_of_kernel s p hp.mem ha Valid.zero
  rw [mul_zero,add_zero]
  have m := (p.c.region_mem hp.mem).filter_mono
    ((B.punct_le_nh v x).trans (v.nh_le x))
  filter_upwards [m] with y hy
  rw [Pi.smul_apply',p.eqn_one hy miss,one_smul]

end Boundary.Attach
end BSD.Plate

/-!
## Multiplication by a ratio on the kernel of restriction
-/

namespace BSD.Plate

namespace GAGA

open BSD.Common CategoryTheory Topology Filter Boundary
open scoped BSD.Common.Analytic

variable {R : Type} [CommRing R] {X : QP R}
variable (B : Boundary X) (v : View R)

abbrev graded := (B.forms v).asGraded

variable {B}

abbrev incl {C : Boundary X} (e : C.MapsTo B (𝟙 X)) : (graded B v).Hom (graded C v) :=
  (C.formsIncl B v e).asGraded

variable {c : Cut X.space}

variable (B) in
structure Shows (x : v.site X) (z : (graded B v).stalk x) (α : X.Raw) : Prop where
  valid : B.Valid v α x
  germ : B.germ v x α = z

section

variable {v} {x : v.site X} {y z : (graded B v).stalk x} {α β : X.Raw}

variable (B v x) in
lemma shows (z : (graded B v).stalk x) : ∃ α, Shows B v x z α := by
  obtain ⟨α,a,e⟩ := B.exists_germ v z
  exact ⟨α,a,e⟩

namespace Shows

lemma zero : Shows B v x 0 0 := ⟨.zero,B.germ_zero ..⟩

lemma add (a : Shows B v x y α) (b : Shows B v x z β) : Shows B v x (y+z) (α+β) :=
  ⟨a.valid.add b.valid, by rw [a.valid.germ_add b.valid, a.germ, b.germ]⟩

lemma smul (a : Shows B v x y α) (r : v.K) : Shows B v x (r • y) (v.val X r • α) :=
  ⟨a.valid.smul (.val _), by rw [a.valid.germ_smul, a.germ]⟩

lemma part (a : Shows B v x y α) (i : ℤ) :
    Shows B v x (((graded B v).stalk x).part i y) (X.part i α) :=
  ⟨a.valid.part _, by rw [← a.valid.part_germ, a.germ]; rfl⟩

lemma iff (a : Shows B v x y α) (b : Shows B v x z β) :
    y = z ↔ X.Match (B.punct v x) α β := by
  rw [← a.germ, ← b.germ]
  exact a.valid.germ_eq b.valid

lemma eq (a : Shows B v x y α) (b : Shows B v x z α) : y = z :=
  (a.iff b).mpr .rfl

lemma incl {C : Boundary X} (a : Shows B v x y α) (e : C.MapsTo B (𝟙 X)) :
    Shows C v x (incl v e x y) α :=
  let g := C.actsIncl B v e
  ⟨g.valid a.valid, (g.germ a.valid).symm.trans (congrArg _ a.germ)⟩

end Shows
end

variable (h : Attach c B)

-- Argument order v h
abbrev attachMap : CMap (v.site h.base) (v.site X) := v.map h.ι

lemma closed : IsClosedEmbedding (attachMap v h) := v.isClosedEmbedding_map _

abbrev restrict : (graded B v).Map (attachMap v h) (graded h.trace v) :=
  (h.trace.formsPull B v h.ι h.mapsTrace).asGraded

lemma linear_restrict : (restrict v h).Linear v.K :=
  (h.trace.formsPull_linear B v _ h.mapsTrace).asGraded

abbrev sub := (restrict v h).closedKer (closed v h)
abbrev ker := (sub v h).sheaf
abbrev inc := (sub v h).ι

instance : (sub v h).Linear v.K :=
  (linear_restrict v h).linear_closedKer _

/-- Local description of the restriction kernel. -/
structure Single : Prop where
  surj : (restrict v h).Surjective
  generated (y) (p : h.big.Plaque)
    (hp : p.Based (v.atPt (attachMap v h y)))
    {α} (ha : B.Valid v α (attachMap v h y))
    (e : restrict v h y (B.germ v (attachMap v h y) α) = 0) :
    ∃ β γ, B.Valid v β (attachMap v h y) ∧ B.Valid v γ (attachMap v h y) ∧
      X.Match (B.punct v (attachMap v h y)) α (p.eqn h.tip • β + X.df (p.eqn h.tip) * γ)

lemma inc_zero (y z) : restrict v h y (inc v h (attachMap v h y) z) = 0 :=
  ((restrict v h).mem_closedKer_at (closed v h) ..).mp z.property

namespace Single

section

variable {v h} {x : v.site X} {z : (ker v h).stalk x}

lemma valid (q : Single v h) (s : c.L.Section) {α} (a : Shows B v x (inc v h x z) α) :
    h.big.Valid v (c.ratio s • α) x := by
  by_cases hx : x ∈ Set.range (attachMap v h)
  · obtain ⟨y,rfl⟩ := hx
    obtain ⟨p,hp⟩ := h.big.exists_plaque (v.atPt (attachMap v h y))
    obtain ⟨β,γ,b,g,e⟩ := q.generated y p hp a.valid (by rw [a.germ]; exact inc_zero ..)
    exact h.valid_ratio_of_kernel s p hp.mem b g e
  · exact h.valid_ratio_miss s hx a.valid

end

def Relation (s : c.L.Section) (x) (z : (ker v h).stalk x) (w : (graded h.big v).stalk x) : Prop :=
  ∃ α, Shows B v x (inc v h x z) α ∧ Shows h.big v x w (c.ratio s • α)

variable {v h} (q : Single v h) (s : c.L.Section)

include q in
lemma graph (x) :
    DG.Hom.Graph _ _ 0 (Relation v h s x) where
  total z := by
    obtain ⟨_,a⟩ := shows _ _ _ (inc v h x z)
    exact ⟨_, _, a, q.valid s a, rfl⟩
  unique := by
    rintro z _ _ ⟨_,a,b⟩ ⟨_,a',b'⟩
    exact (b.iff b').mpr ((((a.iff a').mp rfl).filter_mono
      (h.maps.punct_le v x)).smul .rfl)
  add := by
    rintro _ _ _ _ ⟨_,a,b⟩ ⟨_,a',b'⟩
    exact ⟨_, a.add a', by rw [smul_add]; exact b.add b'⟩
  part := by
    rintro _ _ ⟨α,a,b⟩ i
    have e : X.part i (c.ratio s • α) = c.ratio s • X.part i α := by
      funext t
      exact (Blade.part i).map_smul (c.ratio s t) _
    exact ⟨_, a.part i, by rw [add_zero, ← e]; exact b.part i⟩
  d := by
    intro z w _
    rw [tw_zero_apply]
    exact ⟨0, .zero, by rw [smul_zero]; exact .zero⟩

include q in
private lemma germ {x z α} (a : Shows B v x (inc v h x z) α) :
    h.big.germ v x (c.ratio s • α) = (q.graph s x).hom z :=
  ((q.graph s x).eq ⟨_,a,q.valid s a,rfl⟩).symm

/-- Multiply by a ratio on the restriction kernel. -/
def divide : (ker v h).Hom (graded h.big v) where
  at_ x := (q.graph s x).hom
  good' := by
    intro x z hz
    obtain ⟨α,a,e⟩ := (B.forms_good v).mp hz
    apply (h.big.forms_good v).mpr
    refine ⟨c.ratio s • α, q.valid s (z := z x) ⟨a,e.self_of_nhds⟩, ?_⟩
    filter_upwards [a.eventually,e] with y ay ey
    exact q.germ s ⟨ay,ey⟩

lemma shows_divide {x z α} (a : Shows B v x (inc v h x z) α) :
    Shows h.big v x (q.divide s x z) (c.ratio s • α) :=
  ⟨q.valid s a, q.germ s a⟩

lemma linear_divide : (q.divide s).Linear v.K := by
  intro x
  apply (q.graph s x).semilinear
  rintro z w ⟨_,a,b⟩ r
  exact ⟨_, a.smul r, by rw [smul_comm]; exact b.smul r⟩

lemma divide_add (t : c.L.Section) :
    q.divide (s+t) = q.divide s + q.divide t := by
  ext x z
  obtain ⟨_,a⟩ := shows _ _ _ (inc v h x z)
  apply (q.shows_divide (s+t) a).eq
  rw [c.ratio_add, add_smul]
  exact (q.shows_divide s a).add (q.shows_divide t a)

lemma divide_smul (r : R) (k : v.K)
    (e : ∀ x, (v.atPt x).r r = v.val X k (v.atPt x)) :
    q.divide (r • s) = k • q.divide s := by
  ext x z
  obtain ⟨_,a⟩ := shows _ _ _ (inc v h x z)
  apply ((q.shows_divide (r • s) a).iff ((q.shows_divide s a).smul k)).mpr
  rw [c.ratio_smul, mul_smul]
  apply QP.Match.smul .rfl
  refine Filter.EventuallyEq.filter_mono ?_ (h.big.punct_le_nh v x)
  apply v.eventually_nh.mpr
  exact Eventually.of_forall e

lemma divide_unit :
    q.divide c.s = (incl v h.maps).comp (inc v h) := by
  ext x z
  obtain ⟨_,a⟩ := shows _ _ _ (inc v h x z)
  exact ((q.shows_divide c.s a).iff (a.incl h.maps)).mpr
    (Cut.ratio_section_match (fun y hy => ((h.big_good _).mp hy).1))

end Single

lemma Shows.restrict {y z α} (a : Shows B v (attachMap v h y) z α) :
    Shows h.trace v y (restrict v h y z) (h.ι.raw α) :=
  let g := h.trace.actsPull B v h.ι h.mapsTrace
  ⟨g.valid a.valid, (g.germ a.valid).symm.trans (congrArg _ a.germ)⟩

section Natural

variable {C : Boundary X} (i : Attach c C) (e : C.MapsTo B (𝟙 X))

lemma natural_zero (y z) :
    restrict v i y (incl v e _ (inc v h (attachMap v i y) z)) = 0 := by
  obtain ⟨_,a⟩ := shows _ _ _ (inc v h (attachMap v h y) z)
  refine (((a.incl e).restrict v i).eq
    ((a.restrict v h).incl (i.maps_trace h e))).trans ?_
  rw [inc_zero,map_zero]

lemma natural (q : Single v h) (p : Single v i) (s : c.L.Section) (x z w)
    (hw : inc v i x w = incl v e x (inc v h x z)) :
    p.divide s x w = incl v (i.maps_big h e) x (q.divide s x z) := by
  obtain ⟨α,a⟩ := shows _ _ _ (inc v h x z)
  have b : Shows C v x (inc v i x w) α := hw.symm ▸ a.incl e
  exact (p.shows_divide s b).eq ((q.shows_divide s a).incl _)

end Natural

section Switch

variable {d : Cut X.space} (i : Attach d h.big)
  (q : Single v h) {s : d.L.Section} {t u : c.L.Section} (e : d.Switch s t u)

include e

lemma switch_zero (y z) :
    restrict v i y (q.divide t (attachMap v i y) z) = 0 := by
  obtain ⟨α,a⟩ := shows _ _ _ (inc v h (attachMap v i y) z)
  apply ((q.shows_divide t a).restrict v i).eq
  rw [e.raw_zero i.ι (fun y => i.zero y.pt)]
  exact .zero

lemma switch (p : Single v i) (x z w)
    (hw : inc v i x w = q.divide t x z) :
    p.divide s x w = incl v i.maps x (q.divide u x z) := by
  obtain ⟨α,a⟩ := shows _ _ _ (inc v h x z)
  have b : Shows h.big v x (inc v i x w) (c.ratio t • α) := hw.symm ▸ q.shows_divide t a
  apply ((p.shows_divide s b).iff ((q.shows_divide u a).incl i.maps)).mpr
  exact e.raw_match (fun y hy => ((i.big_good _).mp hy).1)
    (fun y hy => ((h.big_good _).mp (((i.big_good _).mp hy).2)).1)

end Switch

end GAGA
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
