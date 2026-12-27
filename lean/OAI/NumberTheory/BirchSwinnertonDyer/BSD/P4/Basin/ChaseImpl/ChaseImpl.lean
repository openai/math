module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Project
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Estimate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore.Squad
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Padding

/-! # Propagating estimates along the fixed rope -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory BSD.Bound



open Rope Shore P3.Stars

namespace Basin.ChaseImpl

variable {S : Set Window} {d D L U z : ℝ} {k : ℕ}

section
variable {x y : Test P₀}
variable (b : ∀ {x y}, Step P₀ x y → ℝ)
variable (g : ∀ {x y} (e : Step P₀ x y), e.lo ≤ b e ∧ b e ≤ e.hi)
include g

private lemma cost_aux (p : Word (Step P₀) x y) (h : p.All (fun e => -0.1 ≤ e.lo)) :
    |p.weight (fun e => |b e|)| ≤ p.weight Step.hi + 2 * p.weight Step.slow := by
  induction p with
  | nil => simp
  | snoc p e ih =>
    have le : |b e| ≤ e.hi + 2 * e.slow := by
      apply abs_le.mpr
      constructor <;> linarith only [e.lo_add_slow_nonneg h.2,(g e).1,(g e).2,
        Nat.cast_nonneg (α:=ℝ) e.slow]
    simp only [Word.weight,Nat.cast_add]
    refine (abs_add_le ..).trans ?_
    rw [abs_abs]
    exact (add_le_add (ih h.1) le).trans_eq (by ring)

lemma cost {l N} {p : Word (Step P₀) x y}
    (h : GoodWord S l N k d D p) :
    |p.weight (fun e => |b e|)| ≤ D + 2 * k :=
  (cost_aux b g p h.stable_lo).trans (add_le_add h.hi
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h.slow) (by norm_num)))

end


variable (B : Basin) (Y : Primary) {I : Type} {u v : I → ℝ} {x y : I → Test P₀}


private lemma control (g : S.Finite) {N : I → ℕ}
    (n : Poly u (fun i => N i)) (c : ∀ i, (x i).Windows S)
    (p : ∀ i, (x i).face ⊆ Finset.range (N i)) :
    Slice.Test.Control u v x :=
  .of_colored g c n (fun i => by simpa using Finset.card_le_card (p i))

private def rud {x y} (e : Step P₀ x y) :=
  Pond.ropeStep (W:=B.oars) B.rudder rfl e

private lemma rud_simple {x y} {e : Step P₀ x y} (h : e.Simple) :
    (rud B e).Simple := by
  cases e with
  | arr => exact Pond.Step.simple_arr _
  | cut => exact h
  | inv _ g =>
    rw [rud,Pond.ropeStep,Pond.Step.simple_inv,g.face]
    exact h
  | direct => exact Pond.Step.simple_remove ..
  | branch => exact Pond.Step.simple_remove ..

private lemma rud_fee {x y} (e : Step P₀ x y) :
    ∀ z ∈ (rud B e).feeTag, B.rudder = z := by
  cases e <;> simp [rud,Pond.ropeStep,Pond.Step.feeTag]


lemma step
    (s : Sounder u v) (w : Place ℚ)
    (h : ∀ m ∈ S, Spoke.height (fun _ => m) < Real.exp z)
    (cx : Slice.Test.Control u v x) (cy : Slice.Test.Control u v y)
    (m : ∀ i, (y i).Windows S)
    (e : ∀ i, Step P₀ (x i) (y i)) (hs : ∀ i, (e i).Simple)
    {q : I → ℝ} (mq : Lin v q) (hq : ∀ i, z ≤ q i) :
    EW u v (fun _ => w) q (fun i => q i + |(e i).hi|)
      (fun i => (e i).lo) (fun i => (e i).hi)
      (fun i => (B.rope Y).step (e i)) := by
  let R := B.toStars (short P₀)
  let f i := (rud B (e i)).rename R
  have hp : Paddle.Priced v (fun i => (f i).feeTag) := by
    refine .of_control (.const _ B.rudder) (fun i => ?_)
    simpa only [f,Pond.Step.rename_feeTag] using rud_fee B (e i)
  have my (i) := Slice.Test.ColoredBy.rename (S:=S) (a:=y i) (m i) R
  have k (i) : ((x i).rename R).val.CanSwitch ((y i).rename R).val
      (q i) (q i + |(e i).hi|) := by
    refine (f i).switch (le_trans ?_ (Real.exp_le_exp.mpr
      ((hq i).trans (le_add_of_nonneg_right (abs_nonneg _))))) ?_

    · by_cases g : ((x i).rename R).center = ((y i).rename R).center
      · rw [(f i).ridge_same g]
        exact (Real.exp_pos _).le
      rw [(f i).ridge_move g]
      exact (h _ (my i _ ⟨(f i).retained,g⟩)).le
    · dsimp only [f]
      rw [Pond.Step.rename_hi]
      exact add_le_add le_rfl (le_abs_self _)
  have hz' := Context.pond_ew s Y f (cx.rename (fun _ => R)) (cy.rename (fun _ => R))
    (fun i => (rud_simple B (hs i)).rename R) (w:=fun _ => w)
    hp mq (mq.add (Step.lin_range e cy).2.1.abs)
    (ExpLin.const v w.sizeR) (fun i => .inl (k i))
  simp only [f,Pond.Step.rename_lo,Pond.Step.rename_hi] at hz'
  exact hz'.congr fun i => (((B.pond Y).rename R).rope_step B.rudder rfl (e i) |>.trans
    ((B.pond Y).rename_step _ _)).symm


/-- Numeric bounds and feasibility grouped for chasing a fine grid. -/
structure Mark (S : Set Window) (k : ℕ) (d D z L U : ℝ) : Prop where
  finite : S.Finite
  high : ∀ m ∈ S, Spoke.height (fun _ => m) < Real.exp z
  low : L ≤ d
  le : L ≤ U
  run : D + 2 * k ≤ U

variable {q r : ℝ}

lemma word
    (s : Sounder u v) (w : Place ℚ)
    (m : Mark S k d D z L U) (j : max q z + U ≤ r)
    {l N : I → ℕ} (ml : Poly u (fun i => l i)) (mN : Poly u (fun i => N i))
    (tx : Tame u (fun i => (B.rope Y).obj (x i)))
    (ty : Tame u (fun i => (B.rope Y).obj (y i)))
    {p : ∀ i, Word (Step P₀) (x i) (y i)}
    (g : ∀ i, GoodWord S (l i) (N i) k d D (p i)) :
    EW u v (fun _ => w) (fun _ => q) (fun _ => r) (fun _ => L) (fun _ => U)
      (fun i => (p i).eval (B.rope Y).val) := by
  have c i := (cost Step.hi (fun e => ⟨e.lo_le_hi,le_rfl⟩) (g i)).trans m.run
  have ma : Lin v (fun i => (p i).weight (fun e => |e.lo|)) :=
    (Lin.const ..).of_le' fun i => cost Step.lo (fun e => ⟨le_rfl,e.lo_le_hi⟩) (g i)
  have mb : Lin v (fun i => (p i).weight (fun e => |e.hi|)) :=
    (Lin.const ..).of_le' c
  have mn : Poly u (fun i => (p i).length) :=
    ml.of_le' fun i => by rw [Nat.abs_cast]; exact_mod_cast (g i).length
  refine EW.pre (q:=fun _ => max q z) ?_ s.slow tx (.const ..) (.const ..) (.const ..)
    (fun _ => le_max_left ..)
  refine EW.post ?_ s.slow ty ((Poly.const u (max q z)).add (s.poly mb))
    (.const ..) (.const ..) (fun i => (add_le_add le_rfl (le_of_abs_le (c i))).trans j)
  have hi : D ≤ U := (le_add_of_nonneg_right (by positivity)).trans m.run
  refine EW.widen ?_ (.const _ m.le) (fun i => m.low.trans (g i).lo)
    (fun i => (g i).hi.trans hi)
  refine EW.word _ Step.lo Step.hi p (fun _ => rfl) s.slow mn ma mb (s.exp mn)
    (tx.deck_of_poly (.const ..) (.const ..)) ?_
  intro J t a b e u' he mu h
  have ww i := (g _).windows.edge (he i)
  have vv i := (g _).vertices.edge (he i)
  exact step B Y (s.comp t) w m.high
    (control m.finite (mN.comp t) (fun i => (ww i).1) (fun i => (vv i).1))
    (control m.finite (mN.comp t) (fun i => (ww i).2) (fun i => (vv i).2))
    (fun i => (ww i).2) e (fun i => (g _).simple.edge (he i))
    ((Lin.const ..).add mu)
    (fun i => (le_max_right ..).trans (le_add_of_nonneg_right (h i)))



variable {n a b : I → ℤ} {s t c : ℕ}

lemma fine
    (Snd : Sounder u v) (w : Place ℚ)
    (m : Mark S k d D z L U) (j : max q z + U ≤ r)
    (mn : Poly u (fun i => n i)) (ma : Poly u (fun i => a i)) (mb : Poly u (fun i => b i))
    {p : ∀ i, Grid P₀ s (a i) t (b i)}
    (h : ∀ i, Grid.Fine S c (n i) k d D (p i))
    (x : ∀ i, Center (a i)) (y : ∀ i, Center (b i)) :
    EW u v (fun _ => w) (fun _ => q) (fun _ => r) (fun _ => L) (fun _ => U)
      (fun i => (B.rope Y).run (p i) (x i) (y i)) := by
  let ra := TierRig.fixed Snd D₀ s ma
  let rb := TierRig.fixed Snd D₀ t mb
  have tx : Tame u (fun i => (B.rope Y).cell s _ (x i)) := ra.spur_tame B Y x
  have ty : Tame u (fun i => (B.rope Y).cell t _ (y i)) := rb.spur_tame B Y y
  have mN : Poly u (fun i => ((n i).toNat+2 : ℕ)) :=
    by simpa using (rig_num mn).add (.const _ 2)
  have ml : Poly u (fun i => (((n i).toNat+2)^c : ℕ)) :=
    by simpa using mN.pow c
  refine EW.expr _ _ (.const _ m.le)
    (tx.deck_of_poly (.const ..) (.const ..)) (ty.deck_of_poly (.const ..) (.const ..)) ?_ ?_

  · refine (ml.mul (.const _ (Real.log 2))).exp.of_le' fun i => ?_
    rw [Nat.abs_cast,Real.exp_nat_mul,Real.exp_log (by norm_num)]
    exact_mod_cast (h i (x i) (y i)).card
  · intro J e _ hm
    exact word B Y (Snd.comp e) w m j (ml.comp e) (mN.comp e)
      ((ra.comp e).spur_tame B Y (fun i => x (e i)))
      ((rb.comp e).spur_tame B Y (fun i => y (e i)))
      (fun i => (h _ _ _).all _ (hm i))



section
variable {B Y} {X Z : I → Shore B.R}

structure Source (u v : I → ℝ) (f : ∀ i x, X i ⟶ (B.rope Y).cell s (a i) x) : Prop where
  lane : Poly u (fun i => a i)
  tame : Tame u X
  ew (w : Place ℚ) (q : ℝ) :
    EW (fun x : Spots a => u x.1) (v ∘ Sigma.fst) (fun _ => w)
      (fun _ => q) (fun _ => q) 0 0 (fun x => f x.1 x.2)

structure Target (u v : I → ℝ) (f : ∀ i y, (B.rope Y).cell t (b i) y ⟶ Z i) : Prop where
  lane : Poly u (fun i => b i)
  tame : Tame u Z
  ew (w : Place ℚ) (q : ℝ) :
    EW (fun y : Spots b => u y.1) (v ∘ Sigma.fst) (fun _ => w)
      (fun _ => q) (fun _ => q) 0 0 (fun y => f y.1 y.2)

lemma aggregate
    (Snd : Sounder u v) (w : Place ℚ)
    (m : Mark S k d D z L U) (j : max q z + U ≤ r)
    (mn : Poly u (fun i => n i))
    {p : ∀ i, Grid P₀ s (a i) t (b i)}
    (h : ∀ i, Grid.Fine S c (n i) k d D (p i))
    {f : ∀ i x, X i ⟶ (B.rope Y).cell s (a i) x}
    {g : ∀ i y, (B.rope Y).cell t (b i) y ⟶ Z i}
    (hf : Source u v f) (hg : Target u v g) :
    EW u v (fun _ => w) (fun _ => q) (fun _ => r) (fun _ => L) (fun _ => U)
      (fun i => ∑ x, ∑ y, f i x ≫ (B.rope Y).run (p i) x y ≫ g i y) := by
  have dx := hf.tame.deck_of_poly (.const _ q) (w:=fun _ => w) (.const ..)
  have dy := hg.tame.deck_of_poly (.const _ r) (w:=fun _ => w) (.const ..)
  have ca : Moderate u (fun i => Fintype.card (Center (a i))) := by
    simpa only [Center.card] using (rig_num hf.lane).moderate
  have cb : Moderate u (fun i => Fintype.card (Center (b i))) := by
    simpa only [Center.card] using (rig_num hg.lane).moderate
  let J := Spots (fun x : Spots a => b x.1)
  let e (i : J) := i.1.1
  refine EW.sum (.const _ m.le) dx dy ca ?_
  refine EW.sum (.const _ m.le) (dx.reindex _) (dy.reindex _) (cb.comp _) ?_
  have fg := fine B Y (Snd.comp e) w m j (mn.comp e) (hf.lane.comp e) (hg.lane.comp e)
    (p:=fun i => p (e i)) (fun i => h (e i)) (fun i => i.1.2) (fun i => i.2)
  exact ((hf.ew w q).reindex (fun i : J => i.1)).zero_comp
    (fg.comp_zero ((hg.ew w r).reindex (fun i => ⟨e i,i.2⟩)) (Snd.comp e).slow) (Snd.comp e).slow

end


lemma lane_source (Snd : Sounder u v) (ma : Poly u (fun i => a i)) :
    Source u v (fun i => (B.lines Y).take (a i)) :=
  let r := LaneRig.fixed Snd D₀ ma
  let ra := r.comp (fun x : Spots a => x.1)
  ⟨ma,r.hub_tame B Y, fun _ _ =>
    (ra.take B Y (fun i => i.2)).ew (ra.bill _) (.const ..) (.const ..)⟩

lemma lane_target (Snd : Sounder u v) (ma : Poly u (fun i => a i)) :
    Target u v (fun i => (B.lines Y).give (a i)) :=
  let r := LaneRig.fixed Snd D₀ ma
  let ra := r.comp (fun x : Spots a => x.1)
  ⟨ma,r.hub_tame B Y, fun _ _ =>
    (ra.give B Y (fun i => i.2)).ew (.zero _) (.const ..) (.const ..)⟩

lemma pier_source (Snd : Sounder u v) (s : ℕ) (ma : Poly u (fun i => a i)) :
    Source u v (a:=a) (fun _ => B.pierπ Y s) :=
  let r := TierRig.fixed Snd D₀ s ma
  let ra := r.comp (fun x : Spots a => x.1)
  ⟨ma,r.harbor_tame B Y, fun _ _ =>
    (ra.π B Y (fun i => i.2)).ew (.zero _) (.const ..) (.const ..)⟩

lemma pier_target (Snd : Sounder u v) (s : ℕ) (ma : Poly u (fun i => a i)) :
    Target u v (b:=a) (fun _ => B.pierι Y s) :=
  let r := TierRig.fixed Snd D₀ s ma
  let ra := r.comp (fun x : Spots a => x.1)
  ⟨ma,r.harbor_tame B Y, fun _ _ =>
    (ra.ι B Y (fun i => i.2)).ew (.zero _) (.const ..) (.const ..)⟩


/-! Packaged for the five grids. (Here `Clear`, `Pursues` are defeq the
public predicates `PierHigh`, `Chases`.) -/

def Clear (k : ℕ) (z : ℝ) : Prop :=
  ∃ S c, Set.Finite S ∧ (program P₀).FineAt k S c ∧
    ∀ w ∈ S, Spoke.height (fun _ => w) < Real.exp z

def Pursues (z a b : ℝ) {X Y : ℤ → Shore B.R} (f : ∀ i, X i ⟶ Y i) : Prop :=
  ∀ q r, max q z + b ≤ r → ∀ w : Place ℚ,
    EW (↑) (ell ∘ (↑)) (fun _ => w) (fun _ => q) (fun _ => r)
      (fun _ => a) (fun _ => b) f


private lemma snd : Sounder (fun n : ℤ => (n : ℝ)) (ell ∘ (↑)) := .log _

private lemma mn : Poly (↑) (fun n : ℤ => (n : ℝ)) := .refl _

private lemma old : Poly (↑) (fun n : ℤ => ((n-1 : ℤ) : ℝ)) := by
  simpa using mn.sub (.const _ 1)

private lemma offset (t : P3.Paired.Tag) :
    Poly (↑) (fun n : ℤ => ((t.dst n : ℤ) : ℝ)) := by
  have m : Poly (↑) (fun n : ℤ => ((n+1 : ℤ) : ℝ)) := by simpa using mn.add (.const _ 1)
  cases t with
  | p => exact mn
  | b => unfold P3.Paired.Tag.dst; simpa using m.add (.const _ 1)
  | a | c => exact m

theorem delta (h : Clear 0 z) (t : P3.Paired.Tag) :
    Pursues B z 9 (7*T₀) (B.delta Y t) := by
  obtain ⟨S,c,f,g,k⟩ := h
  have m : Mark S 1 (P₀.lo-0.1) (6*P₀.T+0.1) z 9 (7*T₀) := by
    rw [P₀.lo_eq,P₀.T_eq]
    exact ⟨f,k,by norm_num,by linarith [T₀_large],by linarith [T₀_large]⟩
  intro q r j w
  exact (aggregate snd w m j mn (g.delta t)
    (lane_source B Y snd mn) (lane_target B Y snd (offset t))).congr
      (fun i => (B.delta_eq Y t i).symm)

theorem read (h : Clear 0 z) :
    Pursues B z (-1) (4*T₀) (B.readOld Y) ∧ Pursues B z (-1) (4*T₀) (B.readNew Y) := by
  obtain ⟨S,c,f,g,k⟩ := h
  have m : Mark S 1 (-0.1) (3*P₀.T+0.1) z (-1) (4*T₀) := by
    rw [P₀.T_eq]
    exact ⟨f,k,by norm_num,by linarith [T₀_large],by linarith [T₀_large]⟩
  exact ⟨fun _ _ j w => aggregate snd w m j mn g.readOld
    (pier_source B Y snd 1 mn) (lane_target B Y snd old),
    fun _ _ j w => aggregate snd w m j mn g.readNew
      (pier_source B Y snd 1 mn) (lane_target B Y snd mn)⟩

theorem spot (h : Clear k z) :
    Pursues B z 9 (((k:ℝ)+2)*(7*T₀)) (B.spotOld Y k) ∧
    Pursues B z 9 (((k:ℝ)+2)*(7*T₀)) (B.spotNew Y k) := by
  obtain ⟨S,c,f,g,l⟩ := h
  have m : Mark S (k+2) 9 (((k:ℝ)+2)*(6*P₀.T+0.1)) z 9 (((k:ℝ)+2)*(7*T₀)) := by
    rw [P₀.T_eq]
    refine ⟨f,l,le_rfl,?_,?_⟩
    · nlinarith [T₀_large,Nat.cast_nonneg (α:=ℝ) k]
    · push_cast
      nlinarith [T₀_large,Nat.cast_nonneg (α:=ℝ) k]

  exact ⟨fun _ _ j w => aggregate snd w m j mn g.spotOld
    (lane_source B Y snd old) (pier_target B Y snd k mn),
    fun _ _ j w => aggregate snd w m j mn g.spotNew
      (lane_source B Y snd mn) (pier_target B Y snd k mn)⟩

end Basin.ChaseImpl
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
