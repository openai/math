module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing.Eye.Eye
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull

/-!
# Testing the star reading by lifted sections

Version of the jet test that doesn't form a separate reading on a leg
at the limit. Instead the column itself is approximated in jet width.
To identify what the singer reads on a column, it is enough to match up
to any width by sections which have exactly the desired leg reading.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category Filter

namespace BSD.P4.Landing.Eye
open P2 Sound Shore Depth Log Wide Splice Subobject

variable {R : Realization} {p : Nat.Primes}
variable {X : Shore R} (m : X.Mobile p) (r : ℝ)

abbrev notch (X : Shore R) (p : Nat.Primes) (r d : ℝ) :=
  ((X.X r).band (.finite p)).B 0 d

abbrev notchShot (X : Shore R) (p : Nat.Primes) (r d : ℝ) :
    Shot X p r (notch X p r d) where
  app n := (((X.test p n).X r).band (.finite p)).jetπ 0 d
  naturality _ _ f := by
    have h := X.rinse_fits p r f (.finite p)
    refine (Band.Hom.mapJ_π _ (h.refl 0) (h.refl d)).trans (congrArg (_ ≫ ·) ?_)
    exact Band.pushNat_app ((powerEval R p).map f)
      ((X.toTide.canPush _ r).band (.finite p)) ((X.toTide.canPush _ r).band (.finite p)) 0 d

private lemma narrow {C : Type*} [Category* C] [Abelian C]
    [HasLimitsOfSize.{0,0} C] [HasColimitsOfSize.{0,0} C]
    (X : Band C) {d : ℝ} (hd : 0 ≤ d)
    {A B : C} (f : A ⟶ X.J 0) (h : f ≫ X.jetπ 0 d = 0)
    (g : X.L ⟶ B) :
    ((X.depth d).push g).Factors (f ≫ X.jetι 0 ≫ g) := by
  rw [← image_le_iff,← assoc,image_comp,X.depth_eq_image,← X.jetInc_ι hd,
    image_comp,image_comp]
  refine push_mono _ (push_mono _ ?_)
  exact (image_le_kernel_iff.mpr h).trans
    ((ShortComplex.exact_iff_image_eq_kernel _).mp (X.jet_exact hd)).ge

variable {m r} {W : R.sat.RAb}

lemma narrowP {s : ℝ} (hs : 0 ≤ s)
    (w : W ⟶ (source m r : R.sat.RAb))
    (h : ∀ n, w ≫ point m r n ≫ (notchShot X p r (depth p 0 s)).app n = 0) :
    imageSubobject w ≤ ((m.slot 0).U r s).pull (source m r).arrow := by
  rw [← push_le_iff_le_pull,← image_comp,image_le_iff,m.slot_factors]
  intro n
  rw [assoc,← point_shutter, shutter_app,← assoc w]
  exact narrow _ (by simpa using depth_mono p 0 hs) _ (by rw [assoc]; exact h n) _

variable (p) in
abbrev Pose.copy (J : Pose X r) (d : ℝ) :=
  (X.X r).read (.finite p) d J.high (J.jet p)

variable (m) in
lemma Pose.model_notch (J : Pose X r) (d : ℝ) (n : ℕᵒᵖ) :
    J.model m ≫ point m r n ≫ (notchShot X p r d).app n =
      sampleπ p J.target n ≫ (sampleAt R p n).map (J.copy p d) := by
  rw [← assoc, J.model_point, assoc]
  exact congrArg (_ ≫ ·) (((X.test p n).X r).jetRead_π _ J.high (J.jet p) d)

variable (Q : X.QPilot) {s t : ℝ} (k : s ≤ t)

def Match
    (w : W ⟶ (source m r : R.sat.RAb))
    (z : W ⟶ berg p (X.step s t)) (d : ℝ) : Prop :=
  ∃ (J : Pose X r) (l : W ⟶ (power R p).obj J.target),
    l ≫ glaze p (pinRead Q k r J.high) = z ∧
    ∀ n, w ≫ point m r n ≫ (notchShot X p r d).app n =
      l ≫ sampleπ p J.target n ≫ (sampleAt R p n).map (J.copy p d)

/-- Section lifts to any width, with exactly the desired output at each
lift, determine the reading. -/
lemma choral (hs : 0 ≤ s)
    (w : W ⟶ (source m r : R.sat.RAb))
    (z : W ⟶ berg p (X.step s t))
    (h : ∀ d, Match Q k w z d) :
    w ≫ (singer Q k m 0).app r = z := by
  rw [← sub_eq_zero]
  apply Ripple.scale_separation _ ((keel R p).complete _).separated
  intro i
  obtain ⟨u,wash,pos⟩ := ((singer_wash Q k m 0 hs r i).and (eventually_ge_atTop 0)).exists
  obtain ⟨J,l,e,b⟩ := h (depth p 0 u)
  rw [← e, ← J.model_app m, ← assoc, ← Preadditive.sub_comp,image_comp]
  refine wash.mono (narrowP pos _ (fun n => ?_)) le_rfl
  rw [Preadditive.sub_comp,b,assoc,J.model_notch]
  exact sub_self _

variable (X r) in
lemma findPose {P : Caps → Prop} (h : ∀ᶠ t in comap deg atTop, P t) :
    ∃ J : Pose X r, P J.a := by
  obtain ⟨s,hs,e⟩ := h
  obtain ⟨d,b⟩ := mem_atTop_sets.mp hs
  obtain ⟨J,l⟩ := Pose.exists_wide X r d
  exact ⟨J,e (b _ l)⟩

variable {Q k} {J : Pose X r} {A L M D : Raw R.A} {d : ℝ}

/-- Matching the fugue via the shifted lift: the lift is killed
arithmetically by leg restriction. -/
lemma mute {q τ : ℕ} {mult : M ⟶ J.target} {res : J.target ⟶ L}
    {step : L.rational ⟶ (X.step s t).rational}
    (high : pinRead Q k r J.high = res.rational ≫ step)
    (van : mult ≫ res = 0)
    (g : (powerEval R p).flip.obj (notch X p r d) ⟶ (powerEval R p).flip.obj M)
    (y : ∀ n, ℕ → ((flash X p r).obj n ⟶ (flash X p r).obj n))
    (turn : ∀ n j, y n j ≫ (shutter X p r).app n =
      (shutter X p r).app n ≫ (m.roll.x j).app n)
    (play : ∀ n,
      fugue p (y n) q τ ≫ (notchShot X p r d).app n =
        (notchShot X p r d).app n ≫ g.app n ≫
          (sampleAt R p n).map (mult ≫ J.copy p d)) :
    Match (m:=m) (r:=r) Q k (fugue p (ux (m.slot 0) r 0) q τ) 0 d := by
  refine ⟨J,snap m (notchShot X p r d ≫ g) ≫ (power R p).map mult,?_,fun n => ?_⟩
  · rw [high,glaze_pre,assoc,← Functor.map_comp_assoc,van,
      Functor.map_zero,zero_comp,comp_zero]
  rw [fugue_natural_assoc _ _ (fun j => ux_point m r n j _ (turn n j)),play]
  erw [assoc,← assoc ((power R p).map mult),sample_natural,assoc (sampleπ ..),
    snap_π_assoc,NatTrans.comp_app,assoc,Functor.map_comp]

lemma glaze_signal
    {v : ℕ} {j : bell p A ⟶ bell p M}
    {a : M.rational ⟶ D.rational} {b : A.finite p ⟶ D.finite p}
    (e : peal p j ≫ a.toFinite p = v • b) :
    powerFi p j ≫ glaze p a = v • ((shell p A).i ≫ bridgeF p b) := by
  rw [glaze,← assoc,← clang_shell,assoc,← bridgeF_peal,← bridge_finite,
    ← bridgeF_comp, e, bridgeF_nsmul, Preadditive.comp_nsmul]

abbrev trance (g : (powerEval R p).flip.obj A ⟶ (powerEval R p).flip.obj M) :
    (power R p).obj A ⟶ (power R p).obj M :=
  limMap g

lemma trance_π (g : (powerEval R p).flip.obj A ⟶ (powerEval R p).flip.obj M)
    (n : ℕᵒᵖ) :
    trance g ≫ sampleπ p M n = sampleπ p A n ≫ g.app n :=
  limMap_π ..

/-- Match a cleared activation through its leg column. -/
lemma match_clear
    (u : W ⟶ (power R p).obj A)
    (w : W ⟶ (source m r : R.sat.RAb))
    {res : J.target ⟶ L} {inc : M ⟶ L}
    {a : M.rational ⟶ D.rational}
    {step : L.rational ⟶ D.rational}
    {face : D.rational ⟶ (X.step s t).rational}
    {b : A.finite p ⟶ D.finite p}
    {v : ℕ} {j : bell p A ⟶ bell p M}
    (high : pinRead Q k r J.high = res.rational ≫ step ≫ face)
    (low : inc.rational ≫ step = a)
    (e : peal p j ≫ a.toFinite p = v • b)
    (g : (powerEval R p).flip.obj A ⟶ (powerEval R p).flip.obj J.target)
    (leg : ∀ n, g.app n ≫ (sampleAt R p n).map res =
      rawFiMap p n j ≫ (sampleAt R p n).map inc)
    (pin : ∀ n,
      v • (w ≫ point m r n ≫ (notchShot X p r d).app n) =
        u ≫ sampleπ p A n ≫ g.app n ≫ (sampleAt R p n).map (J.copy p d)) :
    Match Q k (v • w)
      (v • (u ≫ (shell p A).i ≫ bridgeF p b ≫ bridge p face)) d := by
  refine ⟨J,u ≫ trance g,?_,fun n => ?_⟩
  · have h : trance g ≫ (power R p).map res = powerFi p j ≫ (power R p).map inc := by
      refine sample_ext p fun n => ?_
      rw [assoc,assoc,sample_natural,sample_natural,← assoc,← assoc (powerFi ..),
        trance_π,powerFi_π,assoc]
      erw [assoc,leg]
    rw [assoc,high,glaze_pre,← assoc (trance ..),h,assoc (powerFi ..),
      ← glaze_pre,← assoc inc.rational,low,glaze_comp,← assoc (powerFi ..),
      glaze_signal e,Preadditive.nsmul_comp,Preadditive.comp_nsmul,assoc]
  · erw [Preadditive.nsmul_comp,pin,assoc,← assoc (trance ..),trance_π,assoc]

end BSD.P4.Landing.Eye

end OAI.NumberTheory.BirchSwinnertonDyer
