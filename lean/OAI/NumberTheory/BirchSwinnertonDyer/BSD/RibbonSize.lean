module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesControl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Place.Nontrivial
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Height

/-!
# Size for Wide poles, and polynomial boosting

`PoleCtrl` is the exponentially-linear version of `SmallPole`. As
with `ExpLin` versus `Moderate`, we can pass from the second to the first
at a cost of increasing the argument by a polynomial. To organize this
for finitely many data at once we use a filter `boost`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD

open Filter

/-- Height of a rational place for the Wide APIs. -/
abbrev Place.sizeR (v : Place ℚ) : ℝ := v.size

namespace Bound

variable {I : Type*} {u v : I → ℝ}

/-- The filter of sufficiently large polynomial boosts. -/
def boost (u : I → ℝ) : Filter (I → ℝ) where
  sets := {s | ∃ v, Poly u v ∧ ∀ w, Lin w v → Poly u w → w ∈ s}
  univ_sets := ⟨u, .refl _, fun _ _ _ => trivial⟩
  sets_of_superset := by
    rintro _ _ ⟨v, hv, h⟩ g
    exact ⟨v, hv, fun _ e m => g (h _ e m)⟩
  inter_sets := by
    rintro _ _ ⟨v, hv, h⟩ ⟨v', hv', h'⟩
    refine ⟨_, hv.abs.max hv'.abs, fun w e m => ⟨h w (e.of_le' ?_) m, h' w (e.of_le' ?_) m⟩⟩
    · exact fun _ => le_max_left ..
    · exact fun _ => le_max_right ..

instance (u : I → ℝ) : (boost u).NeBot := by
  constructor
  intro e
  have : ∅ ∈ boost u := by rw [e]; simp
  obtain ⟨_, h, g⟩ := this
  exact g _ (.refl _) h

lemma Poly.boost (h : Poly u v) : ∀ᶠ w in boost u, Lin w v :=
  ⟨v, h, fun _ e _ => e⟩

lemma Moderate.boost (h : Moderate u v) : ∀ᶠ w in boost u, ExpLin w v :=
  h.ell.boost

lemma boost_poly (u : I → ℝ) : ∀ᶠ w in boost u, Poly u w :=
  ⟨_, .refl _, fun _ _ h => h⟩

lemma boost_lin (u : I → ℝ) : ∀ᶠ w in boost u, Lin w u :=
  (Poly.refl u).boost


lemma boost_comp {J : Type*} (u : I → ℝ) (r : J → I) :
    Tendsto (fun w => w ∘ r) (boost u) (boost (u ∘ r)) := by
  rintro s ⟨v, ⟨P,hP⟩, h⟩
  have p := (Poly.refl u).abs.growth P
  change ∀ᶠ w in boost u, w ∘ r ∈ s
  filter_upwards [p.boost, boost_poly u] with w hw pw
  exact h _ ((hw.comp r).of_le' hP) (pw.comp r)

end Bound

namespace P4.Wide

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {I J : Type} {u : I → ℝ}

/-- Linear-budget control on Wide poles. -/
def PoleCtrl (u : I → ℝ) (a : I → Pole (Place ℚ)) : Prop :=
  ExpLin u (fun i => height Place.sizeR (a i))

variable {a b c : I → Pole (Place ℚ)}

lemma SmallPole.boost (ha : SmallPole Place.sizeR u a) : ∀ᶠ w in boost u, PoleCtrl w a :=
  ha.moderate.boost

namespace PoleCtrl

lemma expLin (ha : PoleCtrl u a) : ExpLin u (fun i => height Place.sizeR (a i)) := ha

lemma smallPole (ha : PoleCtrl u a) : SmallPole Place.sizeR u a := ha.expLin.moderate


-- The following closure lemmas are patterned on `SmallPole` in Wide.Height.
variable {u' : I → ℝ}

theorem const (u : I → ℝ) (a) : PoleCtrl u (fun _ => a) := ExpLin.const ..

theorem zero (u : I → ℝ) : PoleCtrl u (fun _ => 0) := const ..

theorem mono (ha : PoleCtrl u a) (e : Lin u' u) : PoleCtrl u' a := ha.expLin.mono e

theorem comp (ha : PoleCtrl u a) (r : J → I) :
    PoleCtrl (fun j => u (r j)) (fun j => a (r j)) := ha.expLin.comp _

theorem degree (ha : PoleCtrl u a) : ExpLin u (fun i => deg (a i)) :=
  ha.expLin.of_le' fun _ => abs_deg_le_height ..

theorem eval (ha : PoleCtrl u a) (v : I → Place ℚ) : ExpLin u (fun i => a i (v i)) :=
  ha.expLin.of_le' fun _ => abs_le_height ..

theorem congr (ha : PoleCtrl u a) (e : ∀ i, a i = b i) : PoleCtrl u b := funext e ▸ ha

theorem triangle (ha : PoleCtrl u a) (hb : PoleCtrl u b)
    (e : ∀ i v, |c i v| ≤ |a i v| + |b i v|) : PoleCtrl u c :=
  (ha.expLin.add hb.expLin).of_le' fun _ =>
    (abs_of_nonneg (height_nonneg ..)).le.trans (height_triangle _ _ _ (e _))

theorem sandwich (ha : PoleCtrl u a) (hb : PoleCtrl u b)
    (hac : ∀ i, a i ≤ c i) (hcb : ∀ i, c i ≤ b i) : PoleCtrl u c :=
  ha.triangle hb fun i v => abs_le'.mpr ⟨((hcb i v).trans (le_abs_self _)).trans (by simp),
    ((neg_le_neg (hac i v)).trans (neg_le_abs _)).trans (by simp)⟩

theorem neg (ha : PoleCtrl u a) : PoleCtrl u (fun i => -a i) :=
  ha.expLin.congr fun _ => (height_neg ..).symm

theorem add (ha : PoleCtrl u a) (hb : PoleCtrl u b) : PoleCtrl u (fun i => a i + b i) :=
  ha.triangle hb fun _ _ => abs_add_le ..

theorem sub (ha : PoleCtrl u a) (hb : PoleCtrl u b) : PoleCtrl u (fun i => a i - b i) :=
  ha.triangle hb fun _ _ => abs_sub ..

theorem piece (ha : PoleCtrl u a) (hb : PoleCtrl u b)
    (e : ∀ i v, c i v = a i v ∨ c i v = b i v) : PoleCtrl u c :=
  ha.triangle hb fun i v => by rcases e i v with h|h <;> rw [h] <;> simp

theorem sup (ha : PoleCtrl u a) (hb : PoleCtrl u b) : PoleCtrl u (fun i => a i ⊔ b i) :=
  ha.piece hb fun _ _ => max_choice ..

theorem inf (ha : PoleCtrl u a) (hb : PoleCtrl u b) : PoleCtrl u (fun i => a i ⊓ b i) :=
  ha.piece hb fun _ _ => min_choice ..

variable {v : I → Place ℚ} {x : I → ℝ}

theorem single (hv : ExpLin u (fun i => Place.sizeR (v i))) (hx : ExpLin u x) :
    PoleCtrl u (fun i => Finsupp.single (v i) (x i)) :=
  (((ExpLin.const _ 1).add hv.abs).add hx.abs).of_le' fun _ =>
    (abs_of_nonneg (height_nonneg ..)).le.trans (height_single ..)

theorem update (ha : PoleCtrl u a) (hv : ExpLin u (fun i => Place.sizeR (v i))) (hx : ExpLin u x) :
    PoleCtrl u (fun i => (a i).update (v i) (x i)) :=
  ha.piece (single hv hx) fun i w => by
    by_cases e : w = v i
    · right; simp [e, update_self_apply]
    · left; exact update_of_ne _ _ e

theorem ite (ha : PoleCtrl u a) (p : I → Prop) [DecidablePred p] (hb : PoleCtrl u b) :
    PoleCtrl u (fun i => if p i then a i else b i) :=
  ha.piece hb fun _ _ => by split <;> simp

end PoleCtrl

lemma size_le_height {a : Pole (Place ℚ)} {v} (hv : a v ≠ 0) :
    Place.sizeR v ≤ height Place.sizeR a :=
  (le_abs_self _).trans <|
    (abs_le_placeHeight _ (Finsupp.mem_support_iff.mpr hv)).trans (placeHeight_le_height ..)

lemma height_bound {a : Pole (Place ℚ)} {B : ℝ} (hd : ∀ v, |a v| ≤ B)
    (hs : ∀ v, a v ≠ 0 → Place.sizeR v ≤ B) :
    height Place.sizeR a ≤ B * (1 + B) + B * B := by
  have hB := (abs_nonneg _).trans (hd (.infinite ()))
  have sub : a.support ⊆ Place.small B := fun _ hv =>
    Place.mem_small.mpr (hs _ (Finsupp.mem_support_iff.mp hv))
  have card : (a.support.card : ℝ) ≤ B :=
    (Nat.cast_le.mpr ((Finset.card_le_card sub).trans (Place.card_small_le _))).trans
      (Nat.floor_le hB)
  have part (f : Place ℚ → ℝ) (D : ℝ) (hD : 0 ≤ D) (h : ∀ v ∈ a.support, f v ≤ D) :
      ∑ v ∈ a.support, f v ≤ B * D := by
    refine (Finset.sum_le_card_nsmul _ _ _ h).trans ?_
    rw [nsmul_eq_mul]
    gcongr
  refine add_le_add (part _ _ (by positivity) ?_) (part _ _ hB (fun v _ => hd v))
  intro v hv
  simpa [Place.sizeR] using hs v (Finsupp.mem_support_iff.mp hv)

lemma PoleCtrl.of_bound {B : I → ℝ} (hB : ExpLin u B)
    (hd : ∀ i v, |a i v| ≤ B i) (hs : ∀ i v, a i v ≠ 0 → Place.sizeR v ≤ B i) :
    PoleCtrl u a :=
  ((hB.mul ((ExpLin.const _ 1).add hB)).add (hB.mul hB)).of_le' fun i =>
    (abs_of_nonneg (height_nonneg ..)).le.trans (height_bound (hd i) (hs i))

lemma PoleCtrl.smul (ha : PoleCtrl u a) {x : I → ℝ} (hx : ExpLin u x) :
    PoleCtrl u (fun i => x i • a i) := by
  apply PoleCtrl.of_bound ((hx.abs.mul ha.expLin).max ha.expLin)
  · intro i v
    simp only [Finsupp.smul_apply, smul_eq_mul, abs_mul]
    apply le_max_of_le_left
    exact mul_le_mul_of_nonneg_left (abs_le_height ..) (abs_nonneg _)
  · intro i v hv
    apply le_max_of_le_right
    exact size_le_height (fun h => hv (by simp [h]))

lemma PoleCtrl.size (ha : PoleCtrl u a) {v : I → Place ℚ} (hv : ∀ i, a i (v i) ≠ 0) :
    ExpLin u (fun i => (v i).sizeR) :=
  ha.expLin.of_le' fun i => by simpa [Place.sizeR] using size_le_height (hv i)

lemma PoleCtrl.mk
    (hd : ExpLin (fun i : Σ i, {v // a i v ≠ 0} => u i.1) (fun i => a i.1 i.2))
    (hs : ExpLin (fun i : Σ i, {v // a i v ≠ 0} => u i.1) (fun i => i.2.1.sizeR)) :
    PoleCtrl u a := by
  obtain ⟨C, _, h⟩ := (hd.abs.max hs).bound
  apply PoleCtrl.of_bound ((((Lin.const u 1).add (Lin.refl _).abs).const_mul C).exp)
  · intro i v
    by_cases e : a i v = 0
    · simpa [e] using (Real.exp_pos _).le
    exact (le_max_left ..).trans ((le_abs_self _).trans (h ⟨i,v,e⟩))
  · exact fun i v e => (le_max_right ..).trans ((le_abs_self _).trans (h ⟨i,v,e⟩))

lemma SmallPole.of_boost (h : ∀ᶠ w in Bound.boost u, PoleCtrl w a) :
    SmallPole Place.sizeR u a := by
  obtain ⟨_,p,s⟩ := ((boost_poly u).and h).exists
  exact s.smallPole.mono p

lemma SmallPole.of_eval
    (hd : Moderate (fun i : Σ i, {v // a i v ≠ 0} => u i.1) (fun i => a i.1 i.2))
    (hs : Moderate (fun i : Σ i, {v // a i v ≠ 0} => u i.1) (fun i => i.2.1.sizeR)) :
    SmallPole Place.sizeR u a := by
  apply of_boost
  filter_upwards [(boost_comp u Sigma.fst).eventually (hd.boost.and hs.boost)]
    with w hw
  exact .mk hw.1 hw.2

end P4.Wide
end BSD

namespace BSD.P4.Wide

open P2

lemma boundedBy_uniform (a : Pole (Place ℚ)) :
    (P2.Pole.uniform a).BoundedBy (height Place.sizeR a) := by
  constructor
  · rintro (x|z)
    · simpa using abs_le_height Place.sizeR a x.base
    · simpa using height_nonneg Place.sizeR a
  · rintro (x|z)
    · simpa using size_le_height (a := a) (v := x.base)
    · simp

variable {I : Type} {u : I → ℝ} {a : I → Pole (Place ℚ)}

lemma PoleCtrl.uniform (ha : PoleCtrl u a) :
    Controlled u (fun i => P2.Pole.uniform (a i)) := by
  obtain ⟨F⟩ : Nonempty Level := inferInstance
  exact ⟨⟨F, fun _ => P2.Pole.atLevel_uniform ..⟩, _, ha.expLin, fun _ => boundedBy_uniform _⟩

lemma PoleCtrl.of_uniform (h : Controlled u (fun i => P2.Pole.uniform (a i))) :
    PoleCtrl u a := by
  obtain ⟨_,hB,h⟩ := h.pole_bound
  refine of_bound hB ?_ ?_
  · intro i v
    obtain ⟨x,rfl⟩ := AbsPlace.surjective_base v
    simpa using (h i).depth (.inl x)
  · intro i v
    obtain ⟨x,rfl⟩ := AbsPlace.surjective_base v
    simpa using (h i).size (x := .inl x)

lemma controlled_uniform : Controlled u (fun i => P2.Pole.uniform (a i)) ↔ PoleCtrl u a :=
  ⟨.of_uniform, PoleCtrl.uniform⟩

end BSD.P4.Wide

end OAI.NumberTheory.BirchSwinnertonDyer
