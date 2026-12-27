module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Edges.Opp.Dup
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Edges.Opp.Zip

/-!
# Product of two seams, independent axes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory MonoidalCategory Filter Topology
namespace BSD.P2.Edges.Opp

open H hiding Cut
open SharedCat


variable {A : Arith} {U V W X : Glass A} {m s : Scale}

/-- Termwise pairing of two bases or slot prescriptions. -/
def pairPlus (a : Series U) (b : Series W) : Series (U ⧓ W) :=
  fun n => a n ⊞ₑ b n

lemma Cheap.pair {a : Series U} {b : Series W} (h : Cheap m a) (g : Cheap s b)
    (u : m.Goes (fun n => cod (a n)) 1) (v : s.Goes (fun n => cod (b n)) 1) :
    Cheap (m*s) (pairPlus a b) := by
  refine ⟨fun n => (h.rat n).plus (g.rat n),?_⟩
  simp only [pairPlus,cost_plus (h.rat _) (g.rat _)]
  simpa using (h.cheap.mul v).add (u.mul g.cheap)

namespace Frame

variable (S : Seam m U V) (T : Seam s W X)

/-- Product of seams with product normalization. -/
def pair : Seam (m*s) (U ⧓ W) (V ⧓ X) where
  d n := zip (S.d n ⊠ T.d n)
  free n := ((S.free n).rect (T.free n)).zip
  small := by
    obtain ⟨_,h⟩ := S.small
    obtain ⟨_,g⟩ := T.small
    simp only [size_zip,size_rect]
    exact ⟨_,h.mul g⟩

variable {S T}
theorem pair_rect {n : ℕ} {x : Cut U} {y : Cut V} {a : Cut W} {b : Cut X}
    (h : x ⊠ y ≤ S.d n) (g : a ⊠ b ≤ T.d n) :
    (x ⊠ a) ⊠ y ⊠ b ≤ (S.pair T).d n := by
  rw [← zip_rect]
  exact (zip_le ..).mpr (rect_mono h g)

private theorem dirDist_bound (d a x : Cut U) (e b y : Cut W) :
    dirDist (d ⊠ e ⊓ (x ⊞ₑ y)) (a ⊞ₑ b) ≤ dirDist (d ⊓ x) a * size e + size d * dirDist (e ⊓ y) b := by
  rw [rect_inf_plus]
  apply (dirDist_sup_le ..).trans
  rw [dirDist_rect_plus, dirDist_rect_plus]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (dirDist_le_size ..) (dirDist_nonneg ..))
    (mul_le_mul_of_nonneg_right (dirDist_le_size ..) (dirDist_nonneg ..))


variable [Gigs A]

/-- Crossing implications along two seams. -/
lemma pair_le {x a y b} (h : res S x ≤ res S a) (g : res T y ≤ res T b) :
    res (S.pair T) (fun n => zip (x n ⊞ₑ y n)) ≤
      res (S.pair T) (fun n => zip (a n ⊞ₑ b n)) := by
  apply dirDist_nonpos.mp
  have z := ((S.dr x a).mul T.goes).add (S.goes.mul (T.dr y b))
  rw [dirDist_of_le h,dirDist_of_le g,zero_mul,mul_zero,zero_add] at z
  refine ((S.pair T).dr _ _).le z (Eventually.of_forall fun n => ?_)
  dsimp only [pair]
  rw [← zip_inf,dirDist_zip]
  exact dirDist_bound ..

lemma pair_eq {x a y b} (h : res S x = res S a) (g : res T y = res T b) :
    res (S.pair T) (fun n => zip (x n ⊞ₑ y n)) =
      res (S.pair T) (fun n => zip (a n ⊞ₑ b n)) :=
  le_antisymm (pair_le h.le g.le) (pair_le h.ge g.ge)

lemma pair_cod (S : Seam m U V) (T : Seam s W X) (x y) :
    cod (res (S.pair T) (fun n => zip (x n ⊞ₑ y n))) =
      cod (res S x) * cod (res T y) := by
  apply ((S.pair T).cod_res _).eq
  simp only [pair,dirDist_zip,dirDist_rect_plus]
  exact (S.cod_res x).mul (T.cod_res y)

lemma LFill.pair {a b} (h : S.LFill a) (g : T.LFill b) :
    (S.pair T).LFill (pairPlus a b) := by
  constructor
  · simpa only [pairPlus,cod_plus,one_mul] using h.scale.mul g.scale
  · rw [dim_pair,← h.fill,← g.fill]
    simpa only [zip_plus,bot_plus_bot,Lc,cap,pairPlus] using
      S.pair_cod T (fun n => ⊥ ⊞ₑ a n) (fun n => ⊥ ⊞ₑ b n)

section
variable {S : Seam m U U} {T : Seam s W W} {r : Series U} {k : Series W}

theorem Compatible.pair {x : Cut U} {y : Cut W}
    (hx : S.Compatible r x) (hy : T.Compatible k y) :
    (S.pair T).Compatible (pairPlus r k) (x ⊞ₑ y) := by
  simpa only [zip_plus,Compatible,Lc,Rc,cap,pairPlus] using pair_eq hx hy

theorem Twin.pair (h : S.Twin r) (g : T.Twin k) :
    (S.pair T).Twin (pairPlus r k) where
  left := h.left.pair g.left
  bot := by simpa using h.bot.pair g.bot
  cheap := h.cheap.pair g.cheap h.left.scale g.left.scale

end
end Frame

variable {U' W' : Glass A} {S : Seam m U V} {T : Seam s W X}
  {S' : Seam m U' V} {T' : Seam s W' X}
  {f : Drop U U'} {g : Drop W W'}

lemma zip_across (f : Drop U U') (g : Drop W W') (x) :
    zip (pre (across f V ⧓ₑ across g X) x) =
      pre (across (f ⧓ₑ g) (V ⧓ X)) (zip x) := by
  simp only [across,zip_pre_pair,pair_refl]

private lemma pre_split {f : Drop U U'} {g : Drop W W'} {d e x y}
    (h : pre f x = d ⊔ pre f ⊥) (i : pre g y = e ⊔ pre g ⊥) :
    pre (f ⧓ₑ g) (x ⊠ y) = d ⊠ e ⊔ pre (f ⧓ₑ g) ⊥ := by
  rw [pre_pair_rect,pre_pair_bot,rect_sup_plus,rect_sup_plus,h,i,
    sup_assoc,sup_assoc,sup_idem,sup_idem]

lemma Onto.pair (h : Onto S S' (across f V)) (i : Onto T T' (across g X)) :
    Onto (S.pair T) (S'.pair T') (across (f ⧓ₑ g) (V ⧓ X)) := by
  intro n
  dsimp only [Frame.pair]
  rw [← zip_across,pre_split (h n) (i n),zip_sup,zip_across,zip_bot]

namespace Dup
variable [Gigs A] {r : Series V} {k : Series X} (D : Dup S S' r f) (E : Dup T T' k g)
include D E
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Edges.Opp.Frame

lemma pair : Dup (S.pair T) (S'.pair T') (pairPlus r k) (f ⧓ₑ g) where
  fill := D.fill.pair E.fill
  cheap := D.cheap.pair E.cheap D.fill.scale E.fill.scale
  onto := D.onto.pair E.onto
  kernel := by
    simpa only [zip_plus,Lc,cap,pairPlus,pre_pair_bot,bot_plus_bot] using
      pair_eq D.kernel E.kernel

/-- Crossing duplicated representatives. -/
lemma pair_plus_eq {x y p q}
    (h : D.chart x = res S' p) (i : E.chart y = res T' q) :
    (D.pair E).chart (x ⊞ₑ y) = res (S'.pair T') (fun n => zip (p n ⊞ₑ q n)) := by
  rw [← pre_eq_pre (D.pair E).onto.drop,(D.pair E).pre_chart,(D.pair E).onto.pre_res]
  rw [← pre_eq_pre D.onto.drop,D.pre_chart,D.onto.pre_res] at h
  rw [← pre_eq_pre E.onto.drop,E.pre_chart,E.onto.pre_res] at i
  simpa only [← zip_across,pre_pair_plus,zip_plus,Lc,cap,pairPlus] using pair_eq h i

lemma pair_rect_eq {x y p q}
    (h : D.chart x = res S' p) (i : E.chart y = res T' q) :
    (D.pair E).chart (x ⊠ y) = res (S'.pair T') (fun n => zip (p n ⊠ q n)) := by
  simp only [rect,lc,rc,zip_inf,res_inf,Lens.inf]
  exact congrArg₂ _ (D.pair_plus_eq E h (E.full.trans (res_bot _).symm))
    (D.pair_plus_eq E (D.full.trans (res_bot _).symm) i)

/-- For a duplicated rectangle. Cut each duplicated-factor representative
to lie inside the prescribed series before tensoring. -/
lemma pair_rect_le {x y p q}
    (h : D.chart x ≤ res S' p) (i : E.chart y ≤ res T' q) :
    (D.pair E).chart (x ⊠ y) ≤ res (S'.pair T') (fun n => zip (p n ⊠ q n)) := by
  obtain ⟨a,ea,ha⟩ := D.represent h
  obtain ⟨b,eb,hb⟩ := E.represent i
  rw [D.pair_rect_eq E ea eb]
  exact (S'.pair T').mono (Eventually.of_forall fun n =>
    (zip_le ..).mpr (rect_mono (ha n) (hb n)))

end Dup

end BSD.P2.Edges.Opp

end OAI.NumberTheory.BirchSwinnertonDyer
