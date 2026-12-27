module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time.Flicker
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Bump
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CartSq
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightBasic

/-!
# Propagation of sunlit estimates

After a sky projection, high monochrome quality (absolute steps)
and high two-axis quality (dark tiles) propagate first along any
quotient which is epi on high sections; and they then apply at
**every** sampled twist. The argument uses preservation of the
estimates under finite sums and composition.

This also serves to break up the construction of Sunlit: given
the palette property, to get Sunlit just check each quality at high
twists for some source projecting onto the needed sections.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open P2 _root_.CategoryTheory CategoryTheory Limits Filter SharedCat BSD.Bound P3.Vol

variable {C : Context} {W : WX C} {J : Type}

/-- Good families of arrows in an additive category (stable under
composition with any fixed arrows). -/
structure Quality (P : Type*) [Category* P] [Preadditive P] (J : Type) where
  good {A B : P} : (J → (A ⟶ B)) → Prop
  zero {A B : P} : good (0 : J → (A ⟶ B))
  add {A B} {f g : J → (A ⟶ B)} : good f → good g → good (f+g)
  pre {A B D} {f : J → (B ⟶ D)} (a : A ⟶ B) : good f → good (fun j => a ≫ f j)
  post {A B D} {f : J → (A ⟶ B)} (a : B ⟶ D) : good f → good (fun j => f j ≫ a)

namespace Quality

variable {P : Type*} [Category* P] [Preadditive P] {R S T : P}
    (Q : Quality P J)

lemma sum {ι : Type*} {f : ι → J → (R ⟶ S)} (s : Finset ι)
    (h : ∀ i ∈ s, Q.good (f i)) :
    Q.good (fun j => ∑ i ∈ s, f i j) := by
  have := Finset.sum_induction f Q.good (fun _ _ => Q.add) Q.zero h
  rwa [← show _ = (fun j => ∑ i ∈ s, f i j) from funext (fun j => Finset.sum_apply j s f)]

lemma cancel (g : S ⟶ R) [IsSplitEpi g] {f : J → (R ⟶ T)}
    (h : Q.good (fun j => g ≫ f j)) : Q.good f := by
  obtain ⟨⟨s,e⟩⟩ := (inferInstance : IsSplitEpi g).exists_splitEpi
  simpa only [← Category.assoc,e,Category.id_comp] using Q.pre s h

attribute [local instance] Abelian.hasFiniteBiproducts

private lemma detect [HasFiniteBiproducts P]
    {A : Obj P} {ι : Type} [Fintype ι] {B : ι → Obj P} {S : ι → P}
    (r : RepBy A R) (s : ∀ i, RepBy (B i) (S i))
    (g : ∀ i, A ⟶ B i) [Mono (biproduct.lift g)] (f : J → (A ⟶ A))
    (h : ∀ i, Q.good (fun j => r.send (s i) (f j ≫ g i))) :
    Q.good (fun j => r.send r (f j)) := by
  obtain ⟨⟨⟨q,e⟩⟩⟩ := Obj.splitMono r.represented
    (Obj.repr_biproduct (fun i => (s i).represented)) (biproduct.lift g)
  let k i := biproduct.ι B i ≫ q
  have split : ∑ i, g i ≫ k i = 𝟙 A := by
    rw [← biproduct.lift_desc,show biproduct.desc k = q by apply biproduct.hom_ext'; simp [k]]
    exact e
  have t j : r.send r (f j) = ∑ i, r.send (s i) (f j ≫ g i) ≫ (s i).send r (k i) := by
    simp only [← RepBy.send_comp,← RepBy.send_sum,Category.assoc,← Preadditive.comp_sum,
      split,Category.comp_id]
  simp_rw [t]
  exact Q.sum _ (fun i _ => Q.post _ (h i))

variable {X Y : Scene W P} {d : W.T} {f : J → (X ⟶ X)}

/-- The quality holds on high snapshots. -/
def High (f : J → (X ⟶ X)) : Prop :=
  ∀ᶠ d in W.rays.high, ∃ R, ∃ r : Snap X d R, Q.good (fun j => r.photo r (f j))

variable {Q}

lemma atSnap [HasFiniteBiproducts P] (w : W.rays.IsWeak X) (r : Snap X d R)
    (h : ∀ c, ∀ᶠ z in atTop, ∃ R, ∃ s : Snap X (d + W.rays.bump c z) R,
      Q.good (fun j => s.photo s (f j))) :
    Q.good (fun j => r.photo r (f j)) := by
  obtain ⟨z,hz,k⟩ := ((eventually_ge_atTop 0).and (eventually_all.mpr h)).exists
  choose S s good using k
  have := Fintype.ofFinite (Chart W.I)
  have : Mono (biproduct.lift fun i => (Γ X).map (W.rays.bumpLeg d ⟨z,hz⟩ i)) :=
    w.pullbacks.mono_bump d ⟨z,hz⟩ Function.surjective_id
  refine Q.detect r s (fun i => (Γ X).map (W.rays.bumpLeg d ⟨z,hz⟩ i))
    (fun j => (Γmap (f j)).app d) (fun i => ?_)
  simp only [← NatTrans.naturality, r.send_comp (s i)]
  exact Q.pre _ (good i)

lemma High.atSnap [HasFiniteBiproducts P] (h : Q.High f) (w : W.rays.IsWeak X)
    (r : Snap X d R) : Q.good (fun j => r.photo r (f j)) :=
  Quality.atSnap w r ((W.rays.eventually_high).mp h d)

def Onto (a : X ⟶ Y) : Prop :=
  ∀ᶠ d in W.rays.high, Epi ((Γmap a).app d)

lemma High.onto (h : Q.High f) (pm : IsPMat W.rays Y)
    {a : X ⟶ Y} (e : Onto a)
    {g : J → (Y ⟶ Y)} (n : ∀ j, f j ≫ a = a ≫ g j) :
    Q.High g := by
  filter_upwards [h,pm.repr_high,e] with d ⟨R,r,k⟩ rep epi
  obtain ⟨S,⟨s⟩⟩ := RepBy.exists_repBy rep
  change Snap Y d S at s
  have : IsSplitEpi (r.photo s a) := by unfold Snap.photo; infer_instance
  refine ⟨S,s,Q.cancel (r.photo s a) ?_⟩
  simp only [← r.photo_comp,← n]
  simp only [r.photo_comp r]
  exact Q.post _ k

end Quality

variable {R S T : W.arch.Cat}
variable {X Y : Daylit W} {d : W.T} {x y : W.I}

abbrev Zones (W : WX C) := W.α → Zone

structure Clear (f : Zones W → (R ⟶ S)) : Prop where
  spot {i} {U V : Zones W} (e : U i = V i) :
    (W.arch.eval i).map (f U) = (W.arch.eval i).map (f V)
  joint : Weight (fun z : W.α × Zone => W.b.u z.1) (fun _ => 0)
    (fun z => (W.arch.eval z.1).map (f (fun _ => z.2)))

def monoQuality (W : WX C) : Quality W.arch.Cat (Zones W) where
  good := Clear
  zero := ⟨fun _ => rfl, by simp only [Pi.zero_apply,Functor.map_zero]; exact ScaledWeight.zero⟩
  add h k := by
    refine ⟨fun e => ?_, ?_⟩
    · simp only [Pi.add_apply, Functor.map_add,h.spot e,k.spot e]
    · simp only [Pi.add_apply,Functor.map_add]
      exact h.joint.add k.joint
  pre a h := by
    refine ⟨fun e => ?_, ?_⟩
    · simp only [Functor.map_comp,h.spot e]
    · simp only [Functor.map_comp]
      exact (((W.arch.weight_eval a).reindex Prod.fst).comp h.joint).of_le (by simp)
  post a h := by
    refine ⟨fun e => ?_, ?_⟩
    · simp only [Functor.map_comp,h.spot e]
    · simp only [Functor.map_comp]
      exact (h.joint.comp ((W.arch.weight_eval a).reindex Prod.fst)).of_le (by simp)

def FadesOut (f : Tile → (R ⟶ S)) : Prop :=
  ∃ P : Growth, ∀ i a, Ban.arrowRank ((W.arch.eval i).map (f a)) ≤
    Pane.shade P (W.b.u i) a.g a.r

private lemma sum_shade (P Q : Growth) (u : ℝ) (g r) :
    Pane.shade P u g r + Pane.shade Q u g r ≤ Pane.shade (P+Q+Growth.const 1) u g r := by
  simp only [Pane.shade, Growth.add_apply, Growth.const_apply, Real.exp_sub,
    ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Real.exp_nonneg _)
  let v := |u| + ell g.loss
  have h : Real.exp (P v) ≤ Real.exp (P v + Q v) :=
    Real.exp_le_exp.mpr (le_add_of_nonneg_right (Q.nonneg _))
  have k : Real.exp (Q v) ≤ Real.exp (P v + Q v) :=
    Real.exp_le_exp.mpr (le_add_of_nonneg_left (P.nonneg _))
  refine (add_le_add h k).trans ?_
  rw [← mul_two,Real.exp_add (_+_)]
  exact mul_le_mul_of_nonneg_left (by norm_num; linarith [Real.add_one_le_exp 1]) (Real.exp_nonneg _)

def darkQuality (W : WX C) : Quality W.arch.Cat Tile where
  good := FadesOut
  zero := ⟨Growth.id, fun i a => by
    rw [Pi.zero_apply,Functor.map_zero,Ban.arrowRank_zero (finite_eval ..)]
    exact Real.exp_nonneg _⟩
  add := by
    rintro R S f g ⟨P,h⟩ ⟨Q,k⟩
    exact ⟨_, fun i a => by
      rw [Pi.add_apply,Functor.map_add]
      exact (Ban.arrowRank_add (finite_eval ..) ..).trans ((add_le_add (h ..) (k ..)).trans (sum_shade ..))⟩
  pre b h := h.imp fun _ l i a => by
    rw [Functor.map_comp]
    exact (Ban.arrowRank_comp_le_right (finite_eval ..) (finite_eval ..) ..).trans (l ..)
  post b h := h.imp fun _ l i a => by
    rw [Functor.map_comp]
    exact (Ban.arrowRank_comp_le_left (finite_eval ..) ..).trans (l ..)

def Monochrome (X : Daylit W) (x : W.I) :=
  (monoQuality W).High (paint X x)

def Overcast (X : Daylit W) (x y : W.I) :=
  (darkQuality W).High (fun a => flame X x y a a.brightᶜ)

lemma Monochrome.onto (h : Monochrome X x) (c : MarkCRT X) (c' : MarkCRT Y)
    (m : Marked X x) (m' : Marked Y x) (pm : IsPMat W.rays Y)
    {a : X ⟶ Y} (epi : Quality.Onto a) : Monochrome Y x :=
  Quality.High.onto h pm epi fun _ => c.natural c' m m' _ _

lemma Overcast.onto (h : Overcast X x y) (g : Gleam W X x y)
    (g' : Gleam W Y x y) (pm : IsPMat W.rays Y)
    {a : X ⟶ Y} (epi : Quality.Onto a) : Overcast Y x y := by
  refine Quality.High.onto h pm epi fun t => ?_
  rw [flame, flame, Preadditive.sum_comp,Preadditive.comp_sum]
  refine Finset.sum_congr rfl (fun _ _ => ?_)
  rw [magnify,magnify,Category.assoc,
    g.pal.crt.natural g'.pal.crt g.xmark g'.xmark,
    g.pal.crt.natural_assoc g'.pal.crt g.ymark g'.ymark]

lemma MarkCRT.cells (c : MarkCRT X) (m : Marked X x) (n : Marked X y)
    (r : Snap X d R) (i : W.α) (a : Tile) (s : Set a.Cell) :
    ((c.pane m n r i).cells a s).coeHom =
      (W.arch.eval i).map (r.photo r (flame X x y a s)) := by
  rw [Pane.cells,End.coeHom_sum,flame,r.photo_sum,Functor.map_sum]
  refine Finset.sum_congr rfl (fun _ _ => ?_)
  rw [magnify, r.photo_comp r,Functor.map_comp]
  rfl

lemma Palette.sunlit (pal : Palette W X) (pm : IsPMat W.rays X) (light : W.b.Light)
    (mono : ∀ x, Marked X x → Monochrome X x)
    (dark : ∀ e : Crossing W, QSlot.Killed X e.cut → Marked X e.x → Overcast X e.x e.y) :
    Sunlit X := by
  have clear {x} (m : Marked X x) {d R} (r : Snap X d R) :
      Clear (fun U => r.photo r (paint X x U)) :=
    Quality.High.atSnap (mono x m) pm.toIsWeak r
  have spot {x} (m : Marked X x) {d R} (r : Sample X d R) (i) (U) :
      r.see i (paint X x U) = (pal.crt.dial m r i).p (U i) :=
    (clear m r).spot rfl
  refine ⟨light,pm,pal.crt,pal.transfer,spot,
    fun m _ _ r => ⟨(clear m r).joint⟩, ?_, ?_⟩
  · intro e k m n d R r i U V miss
    classical
    let u j := if j = i then U else ⊥
    have z := (pal.gleam e k m).miss e k u (fun _ => V) (by
      intro j x hx y hy h
      unfold u at hx
      split at hx
      · subst j; exact miss x y h hx hy
      · exact hx)
    have g := congrArg (r.see i) z
    rw [magnify,r.see_comp,spot m,spot n,show u i = U by simp [u],r.see_zero] at g
    exact g
  · intro e k m n d R r
    obtain ⟨P,h⟩ := Quality.High.atSnap (dark e k m) pm.toIsWeak r
    refine ⟨⟨(clear m r).joint⟩,⟨(clear n r).joint⟩,
      fun i f => ⟨_,Ban.costRank (finite_eval ..) _⟩,
      P,fun i g t => (Ban.costRank (finite_eval ..) _).growth.mono ?_⟩
    rw [Pane.dark]
    exact (congrArg Ban.arrowRank (pal.crt.cells m n r i _ _)).trans_le (h i (g.two t))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time
