module

public import OAI.NumberTheory.BSD.C04.Assembly.Cell
public import OAI.NumberTheory.BSD.Central.Arith.Ext
import OAI.NumberTheory.BSD.C03.Strong.Place
import OAI.NumberTheory.BSD.Cat.ScaleDefs
import OAI.NumberTheory.BSD.C03.Strong.Equivalence
import OAI.NumberTheory.BSD.C03.Strong.Sat
import OAI.NumberTheory.BSD.C03.Place.Spec
import OAI.NumberTheory.BSD.Cat.Neutral.Semistable
import OAI.NumberTheory.BSD.C03.Strict
import OAI.NumberTheory.BSD.Cat.CutPi
import OAI.NumberTheory.BSD.C03.Place.Cylinder
import OAI.NumberTheory.BSD.C03.Strong.Link
import OAI.NumberTheory.BSD.Cat.LinkCut

/-!
## Assembly and arithmetic maps

Length, fee and overlap of term evaluations under scaling.
-/

noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR OrderDual
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen

namespace OAI.NumberTheory.BSD

open AC

namespace AC.Map

variable {A A' : AC} {F : Map A A'}
  {B : A.Bundle} {B' : A'.Bundle} {r : ℝ}

lemma PlaceLink.dualOverlap [A.Tensor] [A'.Tensor] {v : A.Place} {w : A'.Place}
    (p : F.PlaceLink v w) (deg : F.Degree r 0) (d : ℝ) (l : F.Link B B')
    {X Y : B.DCut} {X' Y' : B'.DCut}
    (hx : l.fiber.relCut (ofDual X) (ofDual X'))
    (hy : l.fiber.relCut (ofDual Y) (ofDual Y')) :
    w.dualOverlap d B' X' Y' = r * v.dualOverlap d B X Y := by
  have hw := (p.spec d l hx).sup (p.spec d l hy)
  rw [Place.dualOverlap, Place.dualOverlap, deg.degree (l.red p.bare d),
    deg.dlen _ hw, p.n_eq]
  simp only [zero_mul, add_zero, ← mul_sub, mul_div_assoc]

end AC.Map

namespace C04.Assembly

variable {S S' : ArithSys} {P : Params} {ι : Type}

structure Scales (S S' : ArithSys) (F : AC.Map S.A S'.A) (r : ℝ) : Prop where
  scales : F.G.Scales r
  degree : F.Degree r 0
  place (s : Sector) : F.PlaceLink (S.sector s) (S'.sector s)

namespace Cell

structure Link (F : AC.Map S.A S'.A) (c : Cell P S ι) (c' : Cell P S' ι) where
  base : F.Link c.B c'.B
  rel (z) : base.fiber.relCut (c.cut z) (c'.cut z)

namespace Link

variable {F : AC.Map S.A S'.A} {c : Cell P S ι} {c' : Cell P S' ι}

variable (l : Link F c c') {r : ℝ} (k : Scales S S' F r)
include l

lemma eval_rel (t : TapeTerm (TapeSym ι P.pr)) :
    l.base.fiber.relCut (ofDual (t.eval c.gen)) (ofDual (t.eval c'.gen)) := by
  induction t with
  | gen z => exact l.rel z
  | bot => exact l.base.fiber.rel_top
  | sup t u ht hu => exact ht.inf hu
  | inf t u ht hu => exact ht.sup hu

lemma eval_good (t : TapeTerm (TapeSym ι P.pr)) (h : c.B.DGood (t.eval c.gen)) :
    c'.B.DGood (t.eval c'.gen) := by
  rw [← c'.B.good_ofDual, ← (l.eval_rel t).eq]
  exact l.base.good h.good

include k

lemma rank : c'.B.rank = r * c.B.rank :=
  l.base.fiber.vol_of_scales k.scales

lemma eval_len (t : TapeTerm (TapeSym ι P.pr)) :
    len (t.eval c'.gen) = r * len (t.eval c.gen) := by
  rw [DCut.len_def, DCut.len_def, ← (l.eval_rel t).eq,
    l.base.fiber.vol_of_scales k.scales, l.base.fiber.len_cut_of_scales k.scales,
    mul_sub]

lemma eval_overlap (t u : TapeTerm (TapeSym ι P.pr)) (s : Sector) (d : ℝ) :
    S'.tapeOverlap _ s d (t.eval c'.gen) (u.eval c'.gen) =
      r * S.tapeOverlap _ s d (t.eval c.gen) (u.eval c.gen) :=
  (k.place s).dualOverlap k.degree d l.base (l.eval_rel t) (l.eval_rel u)

lemma eval_fee (t : TapeTerm (TapeSym ι P.pr)) (h : c.B.DGood (t.eval c.gen)) :
    c'.B.fee (t.eval c'.gen) = r * c.B.fee (t.eval c.gen) := by
  rw [Bundle.fee, Bundle.fee, ← (l.eval_rel t).eq,
    l.base.price_degree k.degree h.good, l.base.mass_degree k.degree]
  simp only [zero_mul, add_zero, mul_sub]

lemma eval_cost_le (t : TapeTerm (TapeSym ι P.pr)) {m : ℝ}
    (h : c.B.cost (t.eval c.gen) ≤ ↑m) :
    c'.B.cost (t.eval c'.gen) ≤ ↑(r * m) := by
  rw [Bundle.cost_le_coe] at h ⊢
  refine ⟨l.eval_good t h.1, ?_⟩
  rw [l.eval_fee k t h.1]
  exact mul_le_mul_of_nonneg_left h.2 k.scales.nonneg

omit k
variable {d : Cell P S ι} {d' : Cell P S' ι} (m : Link F d d')
  {f : c.B ⟶ᵦ d.B} {f' : c'.B ⟶ᵦ d'.B}
  (hf : l.base.relHom m.base f f') {x y : State ι}
include hf

lemma projects (h : c.Projects d x y f) : c'.Projects d' x y f' :=
  fun z hz hx hy => (hf.fiber.map (l.rel z)).le (m.rel z) (h z hz hx hy)

lemma projects_iff [F.G.Faithful] :
    c'.Projects d' x y f' ↔ c.Projects d x y f :=
  ⟨fun h z hz hx hy => ((hf.fiber.map (l.rel z)).le_iff (m.rel z)).mp (h z hz hx hy),
    l.projects m hf⟩

end Link
end Cell
end C04.Assembly
end OAI.NumberTheory.BSD

/-! ### Descent (e.g., along trimming)

The extension is an equivalence on coherent categories; on generics
we only need to lift *rational* cuts.
-/

namespace OAI.NumberTheory.BSD.C04.Assembly

open AC

variable {P : Params} {S S' : ArithSys} {ι : Type} [Finite ι]
  (e : S.Ext S')

private lemma scales_ext : Scales S S' e.F.toMap 1 :=
  ⟨AddFun.scales_one _, e.F.degree, fun s => e.spot s.v⟩

variable [e.F.C.Full] [e.F.C.EssSurj]

namespace Cell

variable {c : Cell P S ι} {c' : Cell P S' ι} {x : State ι}

private lemma Link.valid (l : Link e.F.toMap c c') (h : c'.Valid .selected x) :
    c.Valid .selected x := by
  have k := scales_ext e
  have hr : c'.B.rank = c.B.rank := by simpa only [one_mul] using l.rank k
  have b : OneBary c'.B.cost (S'.tapeOverlap _) c'.gen c.B.cost (S.tapeOverlap _) c.gen :=
    { total_eq := DCut.len_top.trans (hr.symm.trans DCut.len_top.symm)
      rank := fun t => by rw [l.eval_len k, one_mul]
      overlap := fun t u s d _ => by rw [l.eval_overlap k, one_mul]
      cost := by
        intro t
        have ht' := h.eval_dgood t
        have ht : c.B.DGood (t.eval c.gen) :=
          (l.base.good_iff_of_full (l.eval_rel t)).mp ht'
        rw [ht.cost_eq, ht'.cost_eq, l.eval_fee k t ht, one_mul] }
  exact ⟨l.base.reflect_neutral k.degree zero_lt_one h.neutral, hr.symm.trans h.rank,
    fun hx => b.laws (h.laws hx), fun hx => b.selected (h.cheap hx)⟩

private lemma lift (h : c'.Valid .selected x) :
    ∃ c : Cell P S ι, Nonempty (Link e.F.toMap c c') := by
  obtain ⟨B, ⟨l⟩⟩ := e.F.exists_bundle c'.B
  choose u hu _ using fun z => l.exists_good (h.dgood z).good
  exact ⟨⟨B, fun z => toDual (u z)⟩, ⟨⟨l, hu⟩⟩⟩

end Cell

include e in
public theorem Sheet.Perfect.lift {D : Sheet P S' ι} (h : D.Perfect) :
    ∃ L : Sheet P S ι, L.Perfect := by
  choose c hc using fun x => Cell.lift e (h.valid x)
  let l (x) := Classical.choice (hc x)
  choose run hr using fun (x y) (a : Edge P.pr x y) =>
    (l x).base.exists_relHom (l y).base (D.run a)
  refine ⟨⟨c, fun {x y} => run x y⟩, ?_⟩
  exact {
    valid := fun x => (l x).valid e (h.valid x)
    refl := fun x => Bundle.Hom.ext <|
      ((hr x x _).obj.eq_iff (l x).base.rel_id.obj).mp (congrArg _ (h.refl x))
    trans := fun a b => Bundle.Hom.ext <|
      (((hr _ _ b).comp (hr _ _ a)).obj.eq_iff (hr _ _ _).obj).mp (congrArg _ (h.trans a b))
    range := fun {x y} a =>
      ((hr x y a).fiber.range.eq_iff ((l y).rel _)).mp (h.range a)
    projects := fun {x y} a =>
      ((l x).projects_iff (l y) (hr x y a)).mp (h.projects a)
  }

end OAI.NumberTheory.BSD.C04.Assembly

end

/-!
### Direct sums of cells

Validity via averaging the tests.
-/

noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR OrderDual
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen

namespace OAI.NumberTheory.BSD

open AC

namespace AC

variable {A : AC} {I : Type} [Fintype I]

lemma Place.dualOverlap_pi [A.Tensor] (v : A.Place) (d : ℝ) (B : I → A.Bundle)
    (X Y : ∀ i, (B i).Cut) :
    v.dualOverlap d (Bundle.pi B) (toDual (Cut.pi X)) (toDual (Cut.pi Y)) =
      ∑ i, v.dualOverlap d (B i) (toDual (X i)) (toDual (Y i)) := by
  let e := (v.red d).piIso (fun i => (B i).obj)
  simp only [Place.dualOverlap, ofDual_toDual]
  rw [v.spec_pi, v.spec_pi]
  erw [A.degree_iso e, A.degree_pi, ← Hom.comap_sup_map,
    Hom.map_comap_of_surjective e.bijective.2, A.dlen_iso_comap, ← Cut.pi_sup, A.dlen_pi,
    ← Finset.sum_sub_distrib, Finset.sum_div]

lemma Bundle.cost_le_pi (B : I → A.Bundle) (X : ∀ i, (B i).Cut) (r : I → ℝ)
    (h : ∀ i, (B i).cost (toDual (X i)) ≤ ↑(r i)) :
    (Bundle.pi B).cost (toDual (Cut.pi X)) ≤ ↑(∑ i, r i) := by
  simp only [Bundle.cost_le_coe, Bundle.dgood_toDual, Bundle.fee_toDual] at h ⊢
  have hg := fun i => (h i).1
  refine ⟨(Bundle.good_pi B).mpr hg, ?_⟩
  rw [Bundle.mass_pi, Bundle.price_pi B hg, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun i _ => (h i).2

end AC

namespace C04.Assembly.Cell

variable {S : ArithSys} {P : Params} {ι I : Type} [Fintype I]
  (c : I → Cell P S ι)

def pi : Cell P S ι where
  B := Bundle.pi (fun i => (c i).B)
  gen z := toDual (Cut.pi fun i => (c i).cut z)

lemma cut_pi (z) : (pi c).cut z = Cut.pi fun i => (c i).cut z := rfl

lemma rank_pi : (pi c).B.rank = ∑ i, (c i).B.rank :=
  Bundle.rank_pi _

private lemma eval_primal (t : TapeTerm (TapeSym ι P.pr)) :
    ofDual (t.eval (pi c).gen) = Cut.pi fun i => ofDual (t.eval (c i).gen) := by
  induction t with
  | gen z => exact cut_pi c z
  | bot => exact Cut.pi_top.symm
  | sup t u ht hu =>
    rw [TapeTerm.eval, ofDual_sup, ht, hu]
    exact (Cut.pi_inf _ _).symm
  | inf t u ht hu =>
    rw [TapeTerm.eval, ofDual_inf, ht, hu]
    exact (Cut.pi_sup _ _).symm

private lemma eval_pi (t : TapeTerm (TapeSym ι P.pr)) :
    t.eval (pi c).gen = toDual (Cut.pi fun i => ofDual (t.eval (c i).gen)) :=
  congrArg toDual (eval_primal c t)

private lemma eval_len (t : TapeTerm (TapeSym ι P.pr)) :
    len (t.eval (pi c).gen) = ∑ i, len (t.eval (c i).gen) := by
  simp only [DCut.len_def, Finset.sum_sub_distrib]
  rw [eval_primal]
  erw [Cut.len_pi]
  exact congrArg (· - _) (rank_pi c)

private lemma eval_overlap (t u : TapeTerm (TapeSym ι P.pr)) (s : Sector) (d : ℝ) :
    S.tapeOverlap _ s d (t.eval (pi c).gen) (u.eval (pi c).gen) =
      ∑ i, S.tapeOverlap _ s d (t.eval (c i).gen) (u.eval (c i).gen) := by
  rw [eval_pi, eval_pi]
  exact (S.sector s).dualOverlap_pi d _ _ _

lemma total_eq_rank (c : Cell P S ι) : total c.B.DCut = c.B.rank :=
  DCut.len_top

variable {c} {S' : ArithSys} {c' : I → Cell P S' ι}
  {F : AC.Map S.A S'.A} {r : ℝ} (k : Scales S S' F r)
  (l : ∀ i, Link F (c i) (c' i))
  (hr : ∑ _i : I, r = 1)

include k l hr

private lemma bary_pi :
    Bary (fun _ => r) (fun i => (c i).B.cost) (fun i => S.tapeOverlap (c i).B)
      (fun i => (c i).gen) (pi c').B.cost (S'.tapeOverlap _) (pi c').gen where
  nn _ := k.scales.nonneg
  sum := hr
  total_eq := by
    simp only [total_eq_rank]
    rw [rank_pi]
    exact Finset.sum_congr rfl fun i _ => (l i).rank k
  rank t := by
    rw [eval_len]
    exact Finset.sum_congr rfl fun i _ => (l i).eval_len k t
  overlap t u s d _ := by
    rw [eval_overlap]
    exact Finset.sum_congr rfl fun i _ => (l i).eval_overlap k t u s d
  cost t z h := by
    rw [eval_pi]
    exact Bundle.cost_le_pi _ _ _ fun i => (l i).eval_cost_le k t (h i)

lemma valid_pi [Finite ι] {x : State ι}
    (h : ∀ i, (c i).Valid .averaged x)
    (hn : ∀ i, (c' i).B.Neutral) :
    (pi c').Valid .averaged x where
  neutral := Bundle.Neutral.pi hn
  rank := by
    rw [rank_pi]
    simp_rw [fun i => (l i).rank k, fun i => (h i).rank]
    rw [← Finset.sum_mul, hr, one_mul]
  laws hx := (bary_pi k l hr).laws fun i => (h i).laws hx
  cheap hx := (bary_pi k l hr).cheap fun i => (h i).cheap hx

end C04.Assembly.Cell
end OAI.NumberTheory.BSD

end

/-!
### Rank scaling of index tapes

Shrink each index tape by a common factor for averaging.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.C04.Assembly

open ShaFiniteness Stage Obj HeckeWeil.AR OrderDual AC
open scoped HeckeWeil.AR.DualLen

variable {P : Params} {S : ArithSys} {ι : Type}

private lemma scale_exists (P : Params) (S : ArithSys) (ι : Type) {r : ℝ} (hr : 0 < r) :
    ∃ F : AC.Map S.A S.A, Scales S S F r ∧
      ∀ c : Cell P S ι, ∃ d : Cell P S ι, Nonempty (Cell.Link F c d) ∧
        (c.B.Neutral → d.B.Neutral) := by
  let k := S.A.scaler r hr
  let D := k.U
  have hn : D.Neutral := k.neutral_U
  have h0 : D.mass = 0 := by simpa using hn.1
  have e : D.rank = r := k.rank_U
  refine ⟨D.tensRight, ⟨e ▸ D.tensRight_scales,
    by simpa only [h0, e] using D.tensRight_degree,
    fun s => (S.sector s).placeLink_tensRight D⟩, ?_⟩
  intro c
  let l := D.tensRightLink c.B
  refine ⟨⟨c.B ⊗ᵦ D, fun z => toDual (l.fiber.cut (c.cut z))⟩,
    ⟨⟨l, fun z => l.fiber.rel_cut _⟩⟩, fun h => h.tens hn⟩

variable (P S ι) [Finite ι]

structure SmallTape (b : State ι) (r : ℝ) where
  cell : TIndex ι P.pr → Cell P S ι
  run {i j} : j ≤ i → ((cell i).B ⟶ᵦ (cell j).B)
  rank (i) (hi : 0 ≤ i) : (cell i).B.rank = r * (b - i.deg).rank
  valid {I : Type} [Fintype I] (t : I → TIndex ι P.pr) (x : State ι)
    (h : ∑ _i : I, r = 1) (hn : ∀ a, 0 ≤ t a) (hd : ∀ a, b - (t a).deg = x) :
    (Cell.pi fun a => cell (t a)).Valid .averaged x
  refl (i) : run (le_refl i) = (cell i).B.id
  trans {i j k} (h : j ≤ i) (g : k ≤ j) : run g ∘ᵦ run h = run (g.trans h)
  range {i j} (hj : 0 ≤ j) (h : j ≤ i) :
    (run h).fiber.range = (cell j).cut (.inc (i-j))
  projects {i j} (hj : 0 ≤ j) (h : j ≤ i) :
    (cell i).Projects (cell j) (b - i.deg) (b - j.deg) (run h)

variable {P S ι} {b : State ι}

lemma IndexTape.small (T : IndexTape P S ι b) {r : ℝ} (hr : 0 < r) :
    Nonempty (SmallTape P S ι b r) := by
  obtain ⟨F,k,H⟩ := scale_exists P S ι hr
  choose d hl hn using fun i => H (T.cell i)
  let l (i) := Classical.choice (hl i)
  exact ⟨{
    cell := d
    run := fun {i j} h => (l i).base.map (l j).base (T.run h)
    rank := fun i hi => by rw [(l i).rank k, (T.valid i hi).rank]
    valid := by
      intro I _ t x h hp hd
      have v (a) : (T.cell (t a)).Valid .averaged x :=
        hd a ▸ T.valid (t a) (hp a)
      exact Cell.valid_pi k (fun a => l (t a)) h v (fun a => hn _ (v a).neutral)
    refl := fun i => by rw [T.refl, Map.Link.map_id]
    trans := fun h g => by rw [← Map.Link.map_comp, T.trans]
    range := fun {i j} hj h =>
      ((l i).base.rel_map _ _).fiber.range.congr_eq ((l j).rel _) (T.range hj h)
    projects := fun {i j} hj h =>
      (l i).projects (l j) ((l i).base.rel_map _ _) (T.projects hj h)
  }⟩

end OAI.NumberTheory.BSD.C04.Assembly

end

/-! ### Arrows from the partial matching -/

noncomputable section

namespace OAI.NumberTheory.BSD.C04.Assembly

open ShaFiniteness Stage Obj HeckeWeil.AR AC

section Stage

variable {I : Type} [Fintype I] {C : Stage} {X Y : I → C.Obj}

private lemma rk_le_sum_rows (A : C.Obj) (f : A ⟶ₒ C.pi Y) :
    f.rk ≤ ∑ i, (eval Y i ∘ₒ f).rk := by
  simp only [Hom.rk]
  rw [← Cut.len_pi]
  exact len_mono (by rintro _ ⟨x,-,rfl⟩ i; exact ⟨x,trivial,rfl⟩)

private lemma range_pi_of_local (R : I → I → Prop)
    (unique : ∀ ⦃i j j'⦄, R i j → R i j' → j = j')
    (f : ∀ j, C.pi X ⟶ₒ Y j)
    (locality : ∀ j (x y : C.pi X), (∀ i, R i j → x i = y i) → f j x = f j y) :
    (Hom.pi f).range = Cut.pi fun j => (f j).range := by
  classical
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x,-,rfl⟩ j; exact ⟨x,trivial,rfl⟩
  intro y hy
  have : ∀ j, ∃ x, f j x = y j := fun j => by obtain ⟨u,-,e⟩ := hy j; exact ⟨u,e⟩
  choose z hz using this
  let x : C.pi X := fun i => if h : ∃ j, R i j then z h.choose i else 0
  refine ⟨x, trivial, funext fun j => (locality j x (z j) ?_).trans (hz j)⟩
  intro i h
  dsimp only [x]
  have e : ∃ j, R i j := ⟨j,h⟩
  rw [dite_eq_left e, unique e.choose_spec h]

end Stage

variable {P : Params} {S : ArithSys} {ι : Type} [Finite ι]
  {b : State ι} {R : Request ι P.pr} {n : ℕ} (s : Schedule b R n)

namespace Average

section
omit [Finite ι]

private def ratio := (Fintype.card ↥s.F : ℝ)⁻¹

private lemma card_pos : (0 : ℝ) < Fintype.card ↥s.F := by
  rw [Fintype.card_coe]
  exact_mod_cast Finset.card_pos.mpr s.pos

private lemma pos : 0 < ratio s := inv_pos.mpr (card_pos s)

private lemma mul_ratio : (Fintype.card ↥s.F : ℝ) * ratio s = 1 :=
  mul_inv_cancel₀ (card_pos s).ne'

end

variable (T : SmallTape P S ι b (ratio s))
  {x y z : State ι} (e : Edge P.pr x y) (d : Edge P.pr y z)

private abbrev C (x : State ι) (g : ↥s.F) : Cell P S ι := T.cell (s.idx x g)

private abbrev B (x : State ι) (g : ↥s.F) := (C s T x g).B

private def row (e : Edge P.pr x y) (g : ↥s.F) : Bundle.pi (B s T x) ⟶ᵦ B s T y g := by
  classical
  exact if h : ∃ f, s.Hit e f g then
    T.run h.choose_spec.le ∘ᵦ Bundle.eval _ h.choose
  else 0

private lemma row_hit {f g : ↥s.F} (h : s.Hit e f g) :
    row s T e g = T.run h.le ∘ᵦ Bundle.eval (B s T x) f := by
  have a : ∃ f, s.Hit e f g := ⟨_, h⟩
  have hc := h.col_unique a.choose_spec
  subst f
  exact dite_eq_left a

private lemma row_miss {g : ↥s.F} (h : ¬ ∃ f, s.Hit e f g) :
    row s T e g = 0 := dite_eq_right h

private def run (e : Edge P.pr x y) : Bundle.pi (B s T x) ⟶ᵦ Bundle.pi (B s T y) :=
  Bundle.Hom.pi (row s T e)

private lemma eval_run (g : ↥s.F) :
    Bundle.eval (B s T y) g ∘ᵦ run s T e = row s T e g :=
  Bundle.eval_pi _ _

private lemma run_id (x : State ι) :
    run s T (.id x) = (Bundle.pi (B s T x)).id := by
  apply Bundle.pi_ext
  intro g
  rw [eval_run, row_hit s T _ (s.hit_id g x), T.refl]
  rfl

private lemma row_chain {g h : ↥s.F} (a : s.Hit d g h) :
    row s T d h ∘ᵦ run s T e = row s T (e.trans d) h := by
  rw [row_hit s T d a, Bundle.Hom.comp_assoc, eval_run]
  by_cases hb : ∃ f, s.Hit e f g
  · obtain ⟨f,b⟩ := hb
    rw [row_hit s T e b, row_hit s T _ (a.chain_iff.mpr b),
      ← Bundle.Hom.comp_assoc, T.trans]
  rw [row_miss s T e hb, Bundle.Hom.comp_zero, row_miss]
  exact fun ⟨f,b⟩ => hb ⟨_, a.chain_iff.mp b⟩

private lemma run_range :
    (run s T e).fiber.range = Cut.pi fun g => (row s T e g).fiber.range := by
  apply range_pi_of_local (s.Hit e) (fun _ _ _ => Schedule.Hit.row_unique)
  intro g u v huv
  by_cases hb : ∃ f, s.Hit e f g
  · obtain ⟨f,b⟩ := hb
    rw [row_hit s T e b]
    exact congrArg (T.run b.le).fiber (huv f b)
  rw [row_miss s T e hb]
  rfl

private lemma row_range (he : (y, e.inc) ∈ R) {f g : ↥s.F} (h : s.Hit e f g) :
    (row s T e g).fiber.range = (C s T y g).cut (.inc e.inc) := by
  have hf : Function.Surjective (eval (fun j => (B s T x j).fiber) f) :=
    Function.surjective_eval (β := fun j => (B s T x j).fiber) f
  rw [row_hit s T e h, Bundle.Hom.comp_fiber, Bundle.eval_fiber, Hom.range_comp,
    Hom.range_eq_top.mpr hf, Hom.map_top,
    T.range (s.idx_nn _ _ he _ g.property), h.idx,
    add_sub_cancel_left]

private lemma projects (he : (y, e.inc) ∈ R) :
    (Cell.pi (C s T x)).Projects (Cell.pi (C s T y)) x y (run s T e) := by
  intro z hz hx hy
  rw [Cell.cut_pi, Cell.cut_pi]
  apply Hom.map_le.mpr
  intro u hu g
  change (row s T e g).fiber u ∈ (C s T y g).cut z
  by_cases hb : ∃ f, s.Hit e f g
  · obtain ⟨f,a⟩ := hb
    rw [row_hit s T e a]
    have hp := T.projects (s.idx_nn _ _ he _ g.property) a.le
    rw [s.idx_state _ _ f.property, s.idx_state _ _ g.property] at hp
    exact Hom.map_le.mp (hp z hz hx hy) (hu f)
  rw [row_miss s T e hb]
  exact Cut.zero_mem _

private lemma error (he : (y, e.inc) ∈ R) (u : ℝ) (v : ↥s.F → ℝ)
    (hu : u ≤ ∑ g, v g) (hv : ∀ g, v g ≤ (B s T y g).rank)
    (hh : ∀ f g, s.Hit e f g → v g ≤ 0) :
    ((n : ℝ)+1) * u ≤ y.rank := by
  refine (mul_le_mul_of_nonneg_left hu (by positivity)).trans ?_
  have hr (g : ↥s.F) : (B s T y g).rank = ratio s * y.rank :=
    (T.rank _ (s.idx_nn _ _ he _ g.property)).trans (by rw [s.idx_state _ _ g.property])
  obtain ⟨g,hg⟩ := s.pos
  refine (s.sum_error e he v _ ((vol_nonneg _).trans_eq (hr ⟨g,hg⟩))
    (fun g => (hv g).trans_eq (hr g)) hh).trans_eq ?_
  rw [← mul_assoc, mul_ratio, one_mul]

private lemma range_bound (he : (y, e.inc) ∈ R) :
    ((n : ℝ)+1) * d1 (run s T e).fiber.range
      ((Cell.pi (C s T y)).cut (.inc e.inc)) ≤ y.rank := by
  rw [run_range, Cell.cut_pi]
  erw [Cut.d1_pi]
  apply error s T e he _ _ le_rfl
  · intro g
    rw [d1_eq_sub]
    exact (sub_le_self _ (len_nonneg _)).trans
      ((len_mono le_top).trans_eq (Obj.len_top _))
  · intro f g h
    rw [row_range s T e he h, d1_self]

private lemma comp_bound (hd : (z, d.inc) ∈ R) :
    ((n : ℝ)+1) * ((run s T d).fiber ∘ₒ (run s T e).fiber -
      (run s T (e.trans d)).fiber).rk ≤ z.rank := by
  let f := run s T d ∘ᵦ run s T e - run s T (e.trans d)
  apply error s T d hd _ _ (rk_le_sum_rows _ f.fiber)
  · intro h; exact Hom.rk_le_tgt _
  intro g h a
  have : Bundle.eval (B s T z) h ∘ᵦ f = 0 := by
    unfold f
    rw [Bundle.Hom.comp_sub, ← Bundle.Hom.comp_assoc,
      eval_run, eval_run, row_chain s T e d a, sub_self]
  change (Bundle.eval (B s T z) h ∘ᵦ f).fiber.rk ≤ 0
  rw [this, Bundle.Hom.zero_fiber, Hom.rk_zero]

private lemma valid (x : State ι) (hx : (x, 0) ∈ R) :
    (Cell.pi (C s T x)).Valid .averaged x := by
  refine T.valid _ x ?_ (fun g => s.idx_nn _ _ hx _ g.property)
    (fun g => s.idx_state _ _ g.property)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_ratio]

end Average

open Average in
public theorem IndexTape.average (s : Schedule b R n) (T₀ : IndexTape P S ι b) :
    ∃ D : Sheet P S ι, D.Meets R n := by
  obtain ⟨T⟩ := T₀.small (pos s)
  exact ⟨{
    cell := fun x => Cell.pi (C s T x)
    run := Average.run s T
  }, {
    valid := Average.valid s T
    refl := run_id s T
    comp := comp_bound s T
    range := range_bound s T
    projects := Average.projects s T
  }⟩

end OAI.NumberTheory.BSD.C04.Assembly

end
