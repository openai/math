module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period.Encode
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period.Coat
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period.Isogeny

/-! The integral stroke and rational extension; the page-valued map. -/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period

open NumberTheory.Langlands

open CategoryTheory Tower
open scoped TensorProduct

variable {p : ℕ} [Fact p.Prime] {T S X Y : Spc}

structure Calm (p : ℕ) [Fact p.Prime] (X : Spc) : Prop extends Fit p X where
  land {M : Ab} {n : ℕ} : (∀ x : M, p^n • x = 0) → Stop X M

variable [PeriodRings] [PeriodRingModel]

abbrev Realizer.mix (r : Realizer p) (d n) : r.ink d n →+ r.ink d n →+ r.ink d n :=
  (Glass.product p (r.Obj d)).app n

structure Stroke (r : Realizer p) (d : ℕ) (A : Coeff T) where
  layer (n : ℕ) : Coat A (r.ink d n)
  tick (n : ℕ) : (layer (n+1)).Square (layer n) (𝟙 T) A.id
    (r.wash (le_refl d) (Nat.le_succ n) 1)

structure Ready (p : ℕ) [Fact p.Prime] (A : Coeff T) (u : X ⟶ T) : Prop extends Calm p X where
  loose (i) : Isogeny p (letGo A u i)

variable {r : Realizer p} {d e : ℕ} {A : Coeff T} {D : Coeff S}

namespace Stroke

variable (s : Stroke r d A) (t : Stroke r e D)

def Cup (m : A.Pair A A) : Prop :=
  ∀ n, (s.layer n).Multiplicative m (r.mix d n)

def Change (g : S ⟶ T) (a : (A.pull g).Hom D) (l : e ≤ d) (σ : Gp p) : Prop :=
  ∀ n, (s.layer n).Square (t.layer n) g a (r.wash l le_rfl σ)

lemma ink_stop (h : Calm p X) (r : Realizer p) (d n) : Stop X (r.ink d n) :=
  h.land ((Glass.tall p (r.Obj d)).killed n)

variable {u : X ⟶ T} {v : Y ⟶ S} (h : Ready p A u) (k : Ready p D v)

def drip (i n) : Tip A u i →+ Hc etale X i (r.ink d n) :=
  (ride (ink_stop h.toCalm r d n) i).comp ((s.layer n).coat u i)

def rain (i) : Tip A u i →+ (r.stack d X i).lim := AddMonoidHom.mk'
  (fun x => ⟨fun n => s.drip h i n x, fun n => by
    have q := s.tick n
    rw [r.wash_step] at q
    change _ = ride (ink_stop h.toCalm _ _ _) i ((s.layer n).coat u i x)
    rw [(s.layer (n+1)).coat_tick (s.layer n) q i x,ride_stash (ink_stop h.toCalm _ _ _)]
    rfl⟩)
  (fun x y => lim.ext' fun n => map_add (s.drip h i n) x y)

lemma rain_val (i x n) :
    (s.rain h i x).val n =
      ride (ink_stop h.toCalm r d n) i ((s.layer n).coat u i x) := rfl

lemma rain_cup {m} (hm : s.Cup m) {i j k} (e : i+j=k) (x y) :
    s.rain h k (ht (tamePair properSite m) u e x y) =
      (r.blend d X e).lim (s.rain h i x) (s.rain h j y) := by
  refine lim.ext' fun n => ?_
  rw [rain_val, (s.layer n).coat_cup _ (hm n)]
  exact ride_knit (ink_stop h.toCalm r d n) (ink_stop h.toCalm r d n) _ _ _ _ _

set_option backward.isDefEq.respectTransparency.types false in
lemma rain_change {g a l σ} (q : s.Change t g a l σ)
    (f : Y ⟶ X) (w : f ≫ u = v ≫ g) (i x) :
    t.rain k i (hx g (slash g a) f w i x) =
      (r.turn l σ f i).lim (s.rain h i x) := by
  refine lim.ext' fun n => ?_
  rw [rain_val,(s.layer n).coat_arrow (t.layer n) (q n),
    ride_stash (ink_stop k.toCalm _ _ _), ride_pull (ink_stop h.toCalm _ _ _),
    r.turn_val, rain_val]

def stroke (i) : Tip A u i →+ Page p d X i :=
  (r.encode d h.toFit i).comp (s.rain h i)

omit [PeriodRingModel] in
lemma div (i) : Divided p (Page p d X i) := by
  intro k
  have nz : ((p^k : ℕ) : ℚ_[p]) ≠ 0 := by exact_mod_cast pow_ne_zero k (Fact.out : p.Prime).ne_zero
  rw [show (fun x : Page p d X i => p^k • x) = fun x => ((p^k : ℕ) : ℚ_[p]) • x
    from funext fun x => (Nat.cast_smul_eq_nsmul ..).symm]
  exact ⟨smul_right_injective _ nz,fun x => ⟨_ ,smul_inv_smul₀ nz x⟩⟩

def extend (i) : Hat A u i →+ Page p d X i :=
  (h.loose i).extend (div i) (s.stroke h i)

lemma extend_tip (i x) :
    s.extend h i (letGo A u i x) = r.encode d h.toFit i (s.rain h i x) :=
  (h.loose i).extend_map (div i) (s.stroke h i) x

lemma extend_change {g a l σ} (q : s.Change t g a l σ)
    (f : Y ⟶ X) (w : f ≫ u = v ≫ g) (i x) :
    t.extend k i (hx g a f w i x) =
      printMap l σ f i (s.extend h i x) := by
  refine (h.loose i).ext (div i) ((t.extend k i).comp (hx g a f w i))
    ((printMap l σ f i).toAddMonoidHom.comp (s.extend h i)) (fun y => ?_) x
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,
      letGo_slash,extend_tip,extend_tip,rain_change s t h k q]
  exact r.encode_turn h.toFit k.toFit l σ f i _

lemma extend_cup {m} (q : s.Cup m) {i j k} (e : i+j=k) (x y) :
    s.extend h k (ht m u e x y) =
      printCup p d X e (s.extend h i x) (s.extend h j y) := by
  obtain ⟨l,a,ha⟩ := (h.loose i).surj x
  obtain ⟨n,b,hb⟩ := (h.loose j).surj y
  have z :
      s.extend h k (ht m u e (letGo A u i a) (letGo A u j b)) =
      printCup p d X e (s.extend h i (letGo A u i a)) (s.extend h j (letGo A u j b)) := by
    have e₀ := hm_ht u (loose_pair properSite m) e a b
    change letGo A u k _ = ht m u e (letGo A u i a) (letGo A u j b) at e₀
    rw [← e₀,extend_tip,extend_tip,extend_tip,rain_cup s h q]
    exact r.encode_mul ..
  rw [ha,hb] at z
  simp only [map_nsmul, AddMonoidHom.smul_apply, LinearMap.smul_apply] at z
  exact cancel p _ (cancel p _ z)

/-- Page-valued map on unbounded classes. -/
def paint (i) : Vat A u i →+ Page p d X i := (s.extend h i).comp (hn A u i)

lemma paint_change {g a l σ} (q : s.Change t g a l σ)
    (f : Y ⟶ X) (w : f ≫ u = v ≫ g) (i x) :
    t.paint k i ((a.app v).H i ((A.res f w).H i x)) =
      printMap l σ f i (s.paint h i x) := by
  rw [paint,AddMonoidHom.comp_apply,← hx_hn]
  exact s.extend_change t h k q f w i _

lemma paint_cup {m} (q : s.Cup m) {i j k} (e : i+j=k) (x y) :
    s.paint h k ((m.app u).H e x y) =
      printCup p d X e (s.paint h i x) (s.paint h j y) := by
  rw [paint,AddMonoidHom.comp_apply,hn_cup]
  exact s.extend_cup h q e _ _

/-- Evaluation via a model. -/
lemma model {v : Y ⟶ T} (hy : properSite.Chart v) (f : X ⟶ Y) (w : f ≫ v = u)
    (i) (x : Vat A v i) (c : (co p X i).lim) (b : r.B)
    (q : ∀ n, ∃ y : Tickets Y i (r.ink d n),
      hm (s.layer n).key v i y =
        hn _ v i (((s.layer n).red.app v).H i x) ∧
      ride (ink_stop h.toCalm r d n) i ((cache Y _).pullH properSite f i y) =
        echo etale X i (r.dyeMap d n b) (c.val n)) :
    s.paint h i ((A.res f w).H i x) =
      J.mk p d (r.ι b) ⊗ₜ (co p X i).of c := by
  obtain ⟨z,hz⟩ := (letGo_iso (A:=A) hy i).2 (hn A v i x)
  have hx : hn A u i ((A.res f w).H i x) =
      letGo A u i (hr _ f w i z) := by
    rw [← hr_hn, ← hz]
    exact hr_hm _ f w i z
  rw [paint,AddMonoidHom.comp_apply,hx,extend_tip,← r.encode_dye d h.toFit]
  congr 1
  refine lim.ext' fun n => ?_
  obtain ⟨y,cy,dy⟩ := q n
  have : (s.layer n).coat v i z = y :=
    (s.layer n).coat_of v hy (by rw [cy,hz,hm_hn])
  rw [rain_val,(s.layer n).coat_pull,this,dy,r.dye_val]

lemma base (x : A.Ob.X 0) (hx : A.Ob.d 0 x = 0) (b : r.B)
    (q : ∀ n, item (s.layer n).key (ULift.up (r.q d n b)) = (s.layer n).red.atX.f 0 x) :
    s.paint h 0 ((A.ρ u).H 0 (A.Ob.cls x hx)) =
      J.mk p d (r.ι b) ⊗ₜ (E p X).one := by
  refine s.model h (properSite.id T) u rfl _ _ (RAdic.intOne etale p X) b ?_
  intro n
  let y : r.ink d n := ULift.up (r.q d n b)
  refine ⟨(plain T _).enter properSite y, ?_, ?_⟩
  · change _ = hn _ _ _ (((s.layer n).red.atX.H 0) _)
    refine (hm_hn (𝟙 T) (s.layer n).key 0 ((cache T _).Ob.cls y rfl)).trans ?_
    congr 1
    erw [Cx.Hom.H_cls,Cx.Hom.H_cls]
    exact Cx.cls_congr _ (q n)
  · change ride _ _ ((plain T _).pullH properSite u 0 _) =
      echo _ _ _ _ (start _ _ 1)
    erw [Psh.pullH_enter,echo_start,r.dye_one]
    exact ride_enter _ y

end Stroke
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period
