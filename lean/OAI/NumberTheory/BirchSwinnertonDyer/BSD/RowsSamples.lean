module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore.Launch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.MixedDetect
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Read.Pair

/-!
# Sampling an integral Betti column
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore

open _root_.CategoryTheory CategoryTheory P2 Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Wide Depth

variable {R : Realization}

open MixedCat

/-- A sequence of increasingly long prefix lifts of an integral column.
The log-cutoff `q` and log(1 + pole size) stay polynomial
in the log of the prefix length. -/
structure Samples (X : Shore R) (lo : ℝ) {U : Raw R.A}
    (y : X.port.B.Local U) (hy : y.Depth ((0:ℤ):ℝ)) where
  q : ℕ → ℝ
  a : ℕ → Caps
  high (n) : (X.X (q n)).High (a n)
  origin (n) : ((0:ℤ):ℝ) = -a n arch
  e (n) : U ⟶ (X.X (q n)).E (a n)
  exact (n) :
    e n ≫ (X.X (q n)).read arch ((n:ℤ):ℝ) (high n) (origin n).le ≫
      X.port.betaBand (q n) (0:ℤ) (n:ℤ) =
      y.app hy ((n:ℤ):ℝ)
  le (n) : lo ≤ q n
  nonneg (n) : 0 ≤ a n
  cutoff : Poly (fun n : ℕ => ell n) q
  pole : SmallPole Place.sizeR (fun n : ℕ => ell n) a
  price : R.W.tameA.GoodMap (fun n : ℕ => ell n) e


open XTide DSeq
variable {U : Raw R.A}


lemma samples (X : Shore R) (lo : ℝ)
    (y : X.port.B.Local U) (hy : y.Depth ((0:ℤ):ℝ))
    (f : (heart R).obj U ⟶ X.B) (hf : f.mat = (X.basis.coords.col y).mat) :
    Nonempty (X.Samples lo y hy) := by
  let u (n : ℕ) := ell n
  let d (n : ℕ) : ℤ := n
  have md : Moderate u fun n => d n := by
    change Poly _ _
    simp only [d,Int.cast_natCast]
    exact .refl _
  let q n := max lo (u n)
  have mq : Poly u q := .max (.const ..) (.refl _)
  have len : Poly u fun n => max (d n:ℝ) 0 / Real.exp (q n) := by
    refine (Poly.const u 1).of_le' fun n => ?_
    dsimp [d]
    rw [abs_of_nonneg (by positivity),div_le_iff₀ (Real.exp_pos _),one_mul]
    apply le_trans _ (Real.exp_le_exp.mpr (le_max_right lo _))
    simp [u,exp_ell]
  let J n := Jetty.wide (other_ne arch) 0 (d n) (X.X (q n)).ceil
  have h : Room (fun _ => X) q fun n => (J n).base := fun _ => Jetty.wide_deg ..
  have g : Shore.Tame u (fun _ => X) := fun _ _ _ _ => X.tame (fun _ => ()) (.const ..)
  have mj : CheapSlip u J := Jetty.price _ (.const ..) md ((g.frame mq).obj.here.ceil)


  let c := X.basis.coords.col y
  have mc : DSeq.Tame R.W.tameA u (fun _ => c) := by
    obtain ⟨_,r⟩ := f.good
    rw [hf] at r
    have t := RWt.const r u
    refine ⟨t.source,t.target,t.entries,.of_drop (.const _ 0) fun _ _ _ e => ?_⟩
    have a := (X.basis.coords.col_allows.mpr hy) e le_rfl
    rw [sub_nonpos]
    exact_mod_cast a
  let e n := c ≫ X.rowboat (J n) (h n)
  have me := mc.comp (Shore.Tame.rowboat g mq mj len h)

  refine ⟨⟨q, _,fun n => (J n).high (h n),fun n => (J n).start,fun n => e n () (),
    fun n => ?_,fun _ => le_max_left ..,fun n => ?_,mq,mj.pole,
    me.get _ _ (.const _ (0:ℤ)) (.const _ (0:ℤ))⟩⟩
  · have em : coreMap (e n () ()) = e n := by ext ⟨⟩ ⟨⟩; rfl
    have k := (J n).launch_proj (X.frame (q n)) (h n) X.basis.coords _ _
      (X.sprout_proj _ (J n).start.le (d n))
    suffices z : ∀ {A B : Raw R.A} (f g : A ⟶ B), coreMap f = coreMap g → f = g by
      apply z
      erw [← coreMap_comp,em,← X.basis.coords.col_proj,← X.sprout_proj _ (J n).start.le]
      exact (Category.assoc ..).trans (congrArg (c ≫ ·) k)
    exact fun _ _ h => congrArg (fun p => p () ()) h
  · intro x
    by_cases t : x = arch
    · subst x
      exact le_of_eq (by simpa using (neg_eq_iff_eq_neg.mpr (J n).start))
    refine le_trans ?_ ((J n).bump.le x)
    exact le_trans (anchor.away t).ge ((raiseTo_bump ..).le x)


namespace Samples

variable {X : Shore R} {lo : ℝ} {y : X.port.B.Local U} {hy : y.Depth ((0:ℤ):ℝ)}
    (s : Samples X lo y hy)

abbrev emit (n : ℕ) : (cirrus R).obj ((heart R).obj U) ⟶ X.skyB :=
  (low R).map (R.W.extend.map (s.e n)) ≫ X.opn (s.high n)

lemma through {f : (heart R).obj U ⟶ X.B} (hf : f.mat = (X.basis.coords.col y).mat)
    (n : ℕ) : Through n (s.emit n) ((cirrus R).map f) := by
  let v := coreMap (s.e n) ≫ X.sprout (s.high n)
  let c := X.basis.coords.col y
  let B := X.port.B.LA
  have hv : v.Allows 0 0 := ((coreMap_drop _).allows (by simp)).comp
    (X.sprout_allows _ (s.origin n).le)
  have hc : c.Allows 0 0 := X.basis.coords.col_allows.mpr hy
  have vc : v ≫ X.basis.coords.proj 0 n = c ≫ X.basis.coords.proj 0 n := by
    rw [Category.assoc,X.sprout_proj _ (s.origin n).le,coreMap_comp,
        s.exact,X.basis.coords.col_proj hy]
  have vlo : v ≫ B.mask (B.lt n) = c ≫ B.mask (B.lt n) := by
    rw [← (col_allows_iff _).mp hv, ← (col_allows_iff _).mp hc,Category.assoc v,Category.assoc c,
      mask_comp]
    simpa only [Category.assoc,Band.Coords.proj_incl] using! vc =≫ X.basis.coords.incl 0 n

  have r : ((heart R).map (s.e n) ≫
        (X.sea _).expand arch (s.high n) ≫ X.beta _) ≫ X.B.mask (X.B.lt n)
      = f ≫ X.B.mask (X.B.lt n) := by
    apply MatSystem.hom_ext
    rw [MatSystem.mat_comp f,hf]
    exact congrArg DSeq.Hom.mat vlo
  rw [through_iff]
  have k := congrArg ((cirrus R).map) r
  rw [Functor.map_comp,Functor.map_comp,Functor.map_comp,Functor.map_comp,cirrus_mask] at k
  exact k

lemma bill : Bill (fun n : ℕ => ell n) 1 s.emit := by
  have g : Shore.Tame (fun n : ℕ => ell n) (fun _ => X) :=
    fun _ _ _ _ => X.tame (fun _ => ()) (.const ..)
  exact (low_A_bill s.price).comp (Tame.opn g s.cutoff s.pole s.high <| by
    simp_rw [fun n => neg_eq_iff_eq_neg.mp (s.origin n).symm]
    exact .const ..)


end Samples

section limits
open Filter Topology Read P3.Vol
variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]


variable [Linear ℝ C] [CostLinear ℝ C] {I : Type} {A : C} {B D : MixedCat C}

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Flow.const (f : B ⟶ D) (u : I → ℝ) :
    Flow _ _ u (fun _ => f) :=
  let ⟨_,h⟩ := f.good
  ⟨_,.const ..,(h.reindex (fun _ => ())).mono (.const ..)⟩

omit [Linear ℝ C] [CostLinear ℝ C] in
lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Flow.col
    {u : I → ℝ} {f : I → ((core A).mixed ⟶ B)} (h : Flow _ _ u f) :
    ColWt (weightSys C) u fun n x => f n x () := by
  obtain ⟨_,_,h⟩ := h
  refine (((h.toPWt (fun _ _ => le_rfl)).entries.reindex
    (fun p : Σ _ : I, B.seq.ι => ⟨p.1,(),p.2⟩)).of_le (by
      simp only [Pi.zero_apply,zero_add]
      exact fun _ => Depth.Label.phi_nonpos ..)).mono ?_
  simp only [Entry.param,Entry.dx,Entry.dy]
  change Poly _ (fun p : Σ _ : I, B.seq.ι => _ + ell (0:ℤ) + _)
  simp only [Int.cast_zero,ell_zero,add_zero]
  exact .refl _


lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Flow.tendsto_col
    {f : ℕ → ((core A).mixed ⟶ B)} (h : Flow _ _ (fun n : ℕ => ell n) f)
    {g} (hx : ∀ n : ℕ, MixedCat.Through n (f n) g)
    (r : B ⟶ D) (i) :
    Tendsto (fun n => (f n ≫ r) i ()) atTop (𝓝 ((g ≫ r) i ())) := by
  obtain ⟨_,d⟩ := r.good
  let x : ℕ → Col A B.seq := fun n j => (f n - g) j ()
  apply tendsto_sub_nhds_zero_iff.mp
  exact (d.decays i).tendsto (x := x)
    ((h.sub (.const g _)).reindex Prod.snd).col
    (fun n _ => hx n ()) (fun n => by
      simpa only [Preadditive.sub_comp] using! (f n - g).hasSum r i ())

lemma Samples.tendsto_emit {X : Shore R} {lo : ℝ} {y : X.port.B.Local U}
    {hy : y.Depth ((0:ℤ):ℝ)} (s : Samples X lo y hy)
    {f : (heart R).obj U ⟶ X.B} (hf : f.mat = (X.basis.coords.col y).mat)
    {Z : Cloud R} (r : X.skyB ⟶ Z) (i) :
    Tendsto (fun n => (s.emit n ≫ r) i ()) atTop (𝓝 (((cirrus R).map f ≫ r) i ())) :=
  Flow.tendsto_col s.bill.flow (s.through hf) r i

end limits
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore
