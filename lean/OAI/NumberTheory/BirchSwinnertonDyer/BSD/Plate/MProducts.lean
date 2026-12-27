module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.MTensor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Pull
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.BetaAccess

/-!
# Products on M classes

We define the products and give their Betti formulas. See the
[cup product laws](MCup.lean) for associativity.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open CategoryTheory

variable {X Y Z U : M.Obj} {S T : QP ℚ}
variable {A : Type} [AddCommGroup A] {s : M.Scale A} {i j : A}

namespace M

lemma Deg.comp₀ {f : M X Y} {g : M Y Z} (hf : f.Deg s i) (hg : g.Pure 0 0) :
    (f ≫ᵐ g).Deg s i := (hf.comp (hg.toDeg s.zero)).rez (add_zero _)

lemma Deg.pre₀ {f : M X Y} {g : M Y Z} (hg : g.Deg s i) (hf : f.Pure 0 0) :
    (f ≫ᵐ g).Deg s i := ((hf.toDeg s.zero).comp hg).rez (zero_add _)

lemma pull_wr (f : M X Y) (Z) (y z) :
    (f ▷ᵐ Z).pull (Y.bqCross Z y z) = X.bqCross Z (f.pull y) z :=
  Inside.beta_right ..

/-- Contracting against a class. -/
def against (x : M X point) (Y) : M (X.tensor Y) Y :=
  x ▷ᵐ Y ≫ᵐ (Dia.pr₂ _ Y).m

lemma Deg.against {x : M X point} (hx : x.Deg s i) (Y) :
    (x.against Y).Deg s i :=
  (hx.wr _).comp₀ (Dia.pr₂ _ Y).pure_m

lemma pull_against (x : M X point) (Y) (y) :
    (x.against Y).pull y = X.bqCross Y x.eval y := by
  rw [against,pull_comp,pull_m,Dia.pr₂_bq,pull_wr]
  rfl

lemma wr_against (f : M X Y) (x : M Y point) (Z) :
    f ▷ᵐ Z ≫ᵐ x.against Z = (f ≫ᵐ x).against Z := by
  simp [against,comp_wr]

def againstL (Y) : M X point →ₗ[ℚ] M (X.tensor Y) Y :=
  (Dia.pr₂ _ Y).m.post _ ∘ₗ wrL Y

@[simp] lemma againstL_apply (Y) (x : M X point) : againstL Y x = x.against Y := rfl

@[simp] lemma zero_against (Y) :
    (0 : M X point).against Y = 0 :=
  map_zero (againstL Y)

@[simp] lemma add_against (x x' : M X point) (Y) :
    (x+x').against Y = x.against Y + x'.against Y :=
  map_add (againstL Y) x x'

@[simp] lemma neg_against (x : M X point) (Y) :
    (-x).against Y = -(x.against Y) :=
  map_neg (againstL Y) x

@[simp] lemma sub_against (x x' : M X point) (Y) :
    (x-x').against Y = x.against Y - x'.against Y :=
  map_sub (againstL Y) x x'

@[simp] lemma smul_against (r : ℚ) (x : M X point) (Y) :
    (r • x).against Y = r • (x.against Y) :=
  map_smul (againstL Y) r x

@[simp] lemma zsmul_against (r : ℤ) (x : M X point) (Y) :
    (r • x).against Y = r • (x.against Y) :=
  map_zsmul (againstL Y) r x

lemma sum_against {ι : Type*} (s : Finset ι) (x : ι → M X point) (Y) :
    (∑ i ∈ s, x i).against Y = ∑ i ∈ s, (x i).against Y :=
  map_sum (againstL Y) x s

lemma top_against (S : QP ℚ) (Y) :
    (top S).against Y = (Dia.pr₂ S Y).m := by
  simpa [top,against] using
    congrArg Dia.Hom.m (Dia.tensor_pr₂ S.toTrivial Y.id)

/-- External product of classes. -/
def cross (x : M X point) (y : M Y point) : M (X.tensor Y) point :=
  x.against Y ≫ᵐ y

lemma against_comp (x : M X point) (y : M Y point) :
    x.against Y ≫ᵐ y = x.cross y := rfl

lemma Deg.cross {x : M X point} {y : M Y point} (hx : x.Deg s i) (hy : y.Deg s j) :
    (x.cross y).Deg s (i+j) :=
  (hx.against Y).comp hy

lemma eval_cross (x : M X point) (y : M Y point) :
    (x.cross y).eval = X.bqCross Y x.eval y.eval := by
  rw [cross,eval_comp,pull_against]

lemma wr_cross (f : M X Y) (x : M Y point) (z : M Z point) :
    f ▷ᵐ Z ≫ᵐ x.cross z = (f ≫ᵐ x).cross z :=
  after (wr_against f x Z) z

def crossL : M X point →ₗ[ℚ] M Y point →ₗ[ℚ] M (X.tensor Y) point where
  toFun x := (x.against Y).pre point
  map_add' _ _ := LinearMap.ext fun _ => by simp
  map_smul' _ _ := LinearMap.ext fun _ => by simp

@[simp] lemma crossL_apply (x : M X point) (y : M Y point) :
    crossL x y = x.cross y := rfl

@[simp] lemma zero_cross (y : M Y point) :
    (0 : M X point).cross y = 0 :=
  map_zero (crossL.flip y)

@[simp] lemma add_cross (x x' : M X point) (y : M Y point) :
    (x+x').cross y = x.cross y + x'.cross y :=
  map_add (crossL.flip y) x x'

@[simp] lemma neg_cross (x : M X point) (y : M Y point) :
    (-x).cross y = -(x.cross y) :=
  map_neg (crossL.flip y) x

@[simp] lemma sub_cross (x x' : M X point) (y : M Y point) :
    (x-x').cross y = x.cross y - x'.cross y :=
  map_sub (crossL.flip y) x x'

@[simp] lemma smul_cross (r : ℚ) (x : M X point) (y : M Y point) :
    (r • x).cross y = r • (x.cross y) :=
  map_smul (crossL.flip y) r x

@[simp] lemma zsmul_cross (r : ℤ) (x : M X point) (y : M Y point) :
    (r • x).cross y = r • (x.cross y) :=
  map_zsmul (crossL.flip y) r x

lemma sum_cross {ι : Type*} (s : Finset ι) (x : ι → M X point) (y : M Y point) :
    (∑ i ∈ s, x i).cross y = ∑ i ∈ s, (x i).cross y :=
  map_sum (crossL.flip y) x s

@[simp] lemma cross_zero (x : M X point) :
    x.cross (0 : M Y point) = 0 :=
  map_zero (crossL x)

@[simp] lemma cross_add (x : M X point) (y y' : M Y point) :
    x.cross (y+y') = x.cross y + x.cross y' :=
  map_add (crossL x) y y'

@[simp] lemma cross_neg (x : M X point) (y : M Y point) :
    x.cross (-y) = -(x.cross y) :=
  map_neg (crossL x) y

@[simp] lemma cross_sub (x : M X point) (y y' : M Y point) :
    x.cross (y-y') = x.cross y - x.cross y' :=
  map_sub (crossL x) y y'

@[simp] lemma cross_smul (x : M X point) (r : ℚ) (y : M Y point) :
    x.cross (r • y) = r • (x.cross y) :=
  map_smul (crossL x) r y

@[simp] lemma cross_zsmul (x : M X point) (r : ℤ) (y : M Y point) :
    x.cross (r • y) = r • (x.cross y) :=
  map_zsmul (crossL x) r y

lemma cross_sum (x : M X point) {ι : Type*} (s : Finset ι) (y : ι → M Y point) :
    x.cross (∑ i ∈ s, y i) = ∑ i ∈ s, x.cross (y i) :=
  map_sum (crossL x) y s

lemma top_cross (S : QP ℚ) (y : M Y point) :
    (top S).cross y = (Dia.pr₂ S Y).m ≫ᵐ y := by
  rw [cross,top_against]

end M

namespace Dia.Land

open M (point)

/-- Action of a class, via graph. -/
def act (a : X.Land S) : M (of S) point →ₗ[ℚ] M X X :=
  a.graph.m.pre _ ∘ₗ M.againstL X

lemma act_eq (a : X.Land S) (x) : a.act x = a.graph.m ≫ᵐ x.against X := rfl

lemma pull_act (a : X.Land S) (x z) :
    (a.act x).pull z = a.graph.BQ ((of S).bqCross X x.eval z) := by
  rw [act_eq,M.pull_comp,M.pull_m,M.pull_against]

@[simp] lemma act_top (a : X.Land S) : a.act (M.top S) = M.id X := by
  rw [act_eq,M.top_against,← Hom.m_post,graph_pr₂]
  rfl

lemma post_act (a : X.Land S) (u : S ⟶ T) (y) :
    (a.post u).act y = a.act (M.of u ≫ᵐ y) := by
  rw [act_eq,act_eq,graph_post, Hom.m_post,M.assoc,Hom.m_tensorRight,M.wr_against]
  rfl

end Dia.Land


namespace M

lemma Deg.act {x : M (Dia.of S) point} (hx : x.Deg s i) (a : X.Land S) :
    (a.act x).Deg s i :=
  (hx.against _).pre₀ a.graph.pure_m

/-- Left multiplication operator as a linear function of the class. -/
def multL (S : QP ℚ) : M (Dia.of S) point →ₗ[ℚ] M (Dia.of S) (Dia.of S) :=
  (Dia.Land.self S).act

/-- Left multiplication operator. -/
def mult (x : M (Dia.of S) point) : M (Dia.of S) (Dia.of S) :=
  multL S x

@[simp] lemma multL_apply (x : M (Dia.of S) point) : multL S x = x.mult := rfl
@[simp] lemma act_self (x : M (Dia.of S) point) : (Dia.Land.self S).act x = x.mult := rfl

lemma Deg.mult {x : M (Dia.of S) point} (hx : x.Deg s i) :
    x.mult.Deg s i :=
  hx.act _

lemma mult_eq (x : M (Dia.of S) point) :
    x.mult = (Dia.Land.self S).graph.m ≫ᵐ x.against _ := rfl

lemma pull_mult (x : M (Dia.of S) point) (y) :
    x.mult.pull y = S.bqCup x.eval y := by
  rw [mult_eq,pull_comp,pull_m,pull_against,S.self_graph_bqCross]

@[simp] lemma mult_top (S : QP ℚ) : (top S).mult = id _ := Dia.Land.act_top _

@[simp] lemma mult_zero :
    (0 : M (Dia.of S) point).mult = 0 :=
  map_zero (multL S)

@[simp] lemma mult_add (x x' : M (Dia.of S) point) :
    (x+x').mult = x.mult + x'.mult :=
  map_add (multL S) x x'

@[simp] lemma mult_neg (x : M (Dia.of S) point) :
    (-x).mult = -(x.mult) :=
  map_neg (multL S) x

@[simp] lemma mult_sub (x x' : M (Dia.of S) point) :
    (x-x').mult = x.mult - x'.mult :=
  map_sub (multL S) x x'

@[simp] lemma mult_smul (r : ℚ) (x : M (Dia.of S) point) :
    (r • x).mult = r • (x.mult) :=
  map_smul (multL S) r x

@[simp] lemma mult_zsmul (r : ℤ) (x : M (Dia.of S) point) :
    (r • x).mult = r • (x.mult) :=
  map_zsmul (multL S) r x

lemma mult_sum {ι : Type*} (s : Finset ι) (x : ι → M (Dia.of S) point) :
    (∑ i ∈ s, x i).mult = ∑ i ∈ s, (x i).mult :=
  map_sum (multL S) x s

/-- Internal cup. -/
def cup (x y : M (Dia.of S) point) : M (Dia.of S) point :=
  x.mult ≫ᵐ y

lemma mult_comp (x y : M (Dia.of S) point) : x.mult ≫ᵐ y = x.cup y := rfl

lemma cup_eq (x y : M (Dia.of S) point) :
    x.cup y = (Dia.Land.self S).graph.m ≫ᵐ x.cross y := by
  rw [cup,mult_eq,cross,assoc]

lemma Deg.cup {x y : M (Dia.of S) point} (hx : x.Deg s i) (hy : y.Deg s j) :
    (x.cup y).Deg s (i+j) :=
  hx.mult.comp hy

lemma eval_cup (x y : M (Dia.of S) point) :
    (x.cup y).eval = S.bqCup x.eval y.eval := by
  rw [cup,eval_comp,pull_mult]

@[simp] lemma top_cup (x : M (Dia.of S) point) : (top S).cup x = x := by
  rw [cup,mult_top,id_comp]

def cupL : M (Dia.of S) point →ₗ[ℚ] M (Dia.of S) point →ₗ[ℚ] M (Dia.of S) point where
  toFun x := x.mult.pre _
  map_add' _ _ := LinearMap.ext fun _ => by simp
  map_smul' _ _ := LinearMap.ext fun _ => by simp

@[simp] lemma cupL_apply (x y : M (Dia.of S) point) : cupL x y = x.cup y := rfl

@[simp] lemma zero_cup (y : M (Dia.of S) point) :
    (0 : M (Dia.of S) point).cup y = 0 :=
  map_zero (cupL.flip y)

@[simp] lemma add_cup (x x' : M (Dia.of S) point) (y : M (Dia.of S) point) :
    (x+x').cup y = x.cup y + x'.cup y :=
  map_add (cupL.flip y) x x'

@[simp] lemma neg_cup (x : M (Dia.of S) point) (y : M (Dia.of S) point) :
    (-x).cup y = -(x.cup y) :=
  map_neg (cupL.flip y) x

@[simp] lemma sub_cup (x x' : M (Dia.of S) point) (y : M (Dia.of S) point) :
    (x-x').cup y = x.cup y - x'.cup y :=
  map_sub (cupL.flip y) x x'

@[simp] lemma smul_cup (r : ℚ) (x : M (Dia.of S) point) (y : M (Dia.of S) point) :
    (r • x).cup y = r • (x.cup y) :=
  map_smul (cupL.flip y) r x

@[simp] lemma zsmul_cup (r : ℤ) (x : M (Dia.of S) point) (y : M (Dia.of S) point) :
    (r • x).cup y = r • (x.cup y) :=
  map_zsmul (cupL.flip y) r x

lemma sum_cup {ι : Type*} (s : Finset ι) (x : ι → M (Dia.of S) point) (y : M (Dia.of S) point) :
    (∑ i ∈ s, x i).cup y = ∑ i ∈ s, (x i).cup y :=
  map_sum (cupL.flip y) x s

@[simp] lemma cup_zero (x : M (Dia.of S) point) :
    x.cup (0 : M (Dia.of S) point) = 0 :=
  map_zero (cupL x)

@[simp] lemma cup_add (x : M (Dia.of S) point) (y y' : M (Dia.of S) point) :
    x.cup (y+y') = x.cup y + x.cup y' :=
  map_add (cupL x) y y'

@[simp] lemma cup_neg (x : M (Dia.of S) point) (y : M (Dia.of S) point) :
    x.cup (-y) = -(x.cup y) :=
  map_neg (cupL x) y

@[simp] lemma cup_sub (x : M (Dia.of S) point) (y y' : M (Dia.of S) point) :
    x.cup (y-y') = x.cup y - x.cup y' :=
  map_sub (cupL x) y y'

@[simp] lemma cup_smul (x : M (Dia.of S) point) (r : ℚ) (y : M (Dia.of S) point) :
    x.cup (r • y) = r • (x.cup y) :=
  map_smul (cupL x) r y

@[simp] lemma cup_zsmul (x : M (Dia.of S) point) (r : ℤ) (y : M (Dia.of S) point) :
    x.cup (r • y) = r • (x.cup y) :=
  map_zsmul (cupL x) r y

lemma cup_sum (x : M (Dia.of S) point) {ι : Type*} (s : Finset ι) (y : ι → M (Dia.of S) point) :
    x.cup (∑ i ∈ s, y i) = ∑ i ∈ s, x.cup (y i) :=
  map_sum (cupL x) y s

end M
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
