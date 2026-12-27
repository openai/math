module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer.Button
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Shrink
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Zone
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Skinny.GaussPaid
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.SpinControl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.StepTame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Jewel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Over

/-!
# Renewing and turning

* Resetting leaves at the prime two. A fixed button; also sharp
  at the giant since there the bare restriction is the literal
  identity.
* Unclocked part of a turn. Projection onto a Gaussian colour,
  across the wide system and through its LA realizations. Sharp
  price on admissible giant bands, using paid_gauss.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer

open P4 OpenPort Invariant _root_.CategoryTheory CategoryTheory BSD.Bound Depth P3.Vol Log

variable {I : Type} {C : Context}

lemma two_mem (d : Port) : Place.two ∈ places d :=
  d.guarded.two_mem_opens

lemma giant_ne_two (d : Port) : d.giant.val ≠ 2 := by
  intro e
  have h := d.giant_large
  rw [e] at h
  norm_num at h
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2), d.one_le]

lemma spare_huge (d : Port) : (huge d).spare = Place.two :=
  Place.spare_of_ne fun e => giant_ne_two d (congrArg Place.size e)

lemma size_huge (d : I → Port) :
    ExpLin (reach d) (fun i => (huge (d i)).sizeR) :=
  (sea d (.refl _)).place (fun i => base (d i))

structure Renew (x y : Braid C) : Prop where
  reset : Ribbon.Reset x.X y.X Place.two

namespace Renew
variable {d : Port} {x y : Braid C} (h : Renew x y)
include h

lemma symm : Renew y x := ⟨h.reset.symm⟩

lemma prim (Y : Primary) : Renew (x.prim Y) (y.prim Y) := ⟨h.reset.tag _⟩

lemma betti (A : Coeff) : Renew (x.betti A) (y.betti A) := ⟨h.reset.tag _⟩

lemma bare : Renew x.bare y.bare := ⟨h.reset.tag _⟩

lemma fits (v) : (x.strand y v).Fits (x.X.resetShift y.X Place.two v) :=
  h.reset.fits x.valid y.valid v

lemma away {v} (hv : v ≠ Place.two) : (x.strand y v).Fits 1 := by
  simpa only [Ribbon.resetShift_away _ _ hv] using h.fits v

lemma sector (v) :
    (x.strand y v).Sector .basic |x.X.resetFee Place.two y.X.width| := by
  refine (h.fits _).sector fun a => ?_
  by_cases e : v = Place.two
  · subst v
    rw [Ribbon.resetShift_apply]
    simpa using le_abs_self (x.X.resetFee Place.two y.X.width)
  · rw [Ribbon.resetShift_away _ _ e]
    simp

lemma sweet (d : Port) : Sweet d (x.wire y) :=
  ⟨.of_sector (Ribbon.reset_tame x.ctrl y.ctrl (fun _ => h.reset))
    (fun v => ⟨_, _, h.sector v⟩),
   fun _ j => (h.away (ne_of_mem_of_not_mem (two_mem d) j).symm).refl _⟩

lemma link : x.linked y := h.reset.link x.valid y.valid

lemma coincide (d : Port) : Ribbon.Coincide C x.X y.X (huge d) :=
  Ribbon.Reset.coincide ((spare_huge d).symm ▸ h.reset) x.valid y.valid

variable (d)

lemma tint (Y : Primary) : Tinge ((h.prim Y).sweet d).linker :=
  ⟨((h.prim Y).sweet d).pm_spot (((h.reset.tag _).over (x.valid.tag _) (y.valid.tag _)).mono
      (C.inBlock_mono (Set.union_subset x.valid.subset y.valid.subset))),
   dropBack_ink y.valid x.valid d.S h.reset.symm Y⟩

@[reducible] def button : Button d x y where
  coeff {Y} _ := ((h.prim Y).sweet d).linker
  tint {Y} _ := h.tint d Y
  square {Y} _ :=
    ((((h.prim Y).sweet d).fused (apex d)).comp (y.curve Y).fused).eq
      ((x.curve Y).fused.comp (((h.betti Y.obj).sweet d).fused (apex d)))
      (Ribbon.bettiOut_naturality (h.prim Y).link (h.betti Y.obj).link)

lemma col (v : places d) (A : Coeff) (i : A.ι) :
    x.col v A i ≫ (h.button d).tread v A =
      (h.bare.sweet d).linker.spot v ≫ y.col v A i :=
  ((((x.copy d A).cs i).fused v).compose (((h.betti A).sweet d).fused v)).eq
    (((h.bare.sweet d).fused v).compose (((y.copy d A).cs i).fused v))
    (congrArg (fun m => m.localMap v) (Ribbon.bettiCol_res (h.betti A).link h.bare.link
      (congrArg _ h.reset.star) i))

lemma scalar (v : places d) :
    ((h.button d).scalar 1).spot v = (h.bare.sweet d).linker.spot v := by
  change x.col v regular _ ≫ (h.button d).tread v regular ≫ y.row v regular _ = _
  rw [← Category.assoc, h.col, Category.assoc, Braid.col_row, ite_eq_left rfl, Category.comp_id]

lemma diagonal : (h.button d).Diagonal :=
  ⟨fun v A i => by rw [h.scalar]; exact h.col d v A i⟩

lemma reads (k l : ℤ) :
    Reads (k:=k) (l:=l) (k':=k) (l':=l) (((h.button d).scalar 1).spot (base d))
      ((frost _).map (Ribbon.bandRes C x.bare.X y.bare.X ⟨huge d, k, l⟩)) := by
  rw [Ribbon.StrictLink.bandRes_eq _ (h.bare.coincide d).tight, h.scalar]
  exact ((h.bare.sweet d).fused (base d)).reads _ _

lemma retracts : Retracts (h.sweet d).linker (h.symm.sweet d).linker := by
  intro v
  refine (((h.sweet d).fused v).comp ((h.symm.sweet d).fused v)).eq .id ?_
  rw [h.link.band_comp h.symm.link, Ribbon.res_self x.valid]
  rfl

lemma rollback {Y : Primary} (r : Entry d.S Y) :
    RollsBack ((h.diagonal d).prism r) ((h.symm.diagonal d).prism r) :=
  Button.rollback (h.diagonal d) (h.symm.diagonal d) (fun {Y} _ => (h.prim Y).retracts d) r

end Renew

variable {d : I → Port} {x y : I → Braid C}

lemma Renew.throb (f : Firm d x) (g : Firm d y) (h : ∀ i, Renew (x i) (y i)) :
    Throb 0 0 (fun i => ((h i).sweet (d i)).linker) :=
  .sweet f.clear g.clear _ (Ribbon.reset_tame f g (fun i => (h i).reset))
    ((f.resetFee g (fun i => (h i).reset)).abs.comp Sigma.fst)
    (fun t => (h t.1).sector _)

lemma Renew.static (f : Firm d x) (g : Firm d y) (h : ∀ i, Renew (x i) (y i))
    (n : I → ℝ) {Y : Primary} (r : ∀ i, Entry (d i).S Y) :
    Static n (fun i => ((h i).diagonal (d i)).prism (r i)) := by
  refine Button.fixed f g (fun i => (h i).diagonal (d i)) ?_ ?_ r
  · exact fun {A} _ => .fixed (throb (f.prim A) (g.prim A) (fun i => (h i).prim A))
  · refine ⟨?_⟩
    intro J e _ z s
    apply Money.raw (fun j => (h (e j)).reads (d _) (s.lo j) (s.hi j))
    exact .coincide (fun j => (h (e j)).bare.coincide (d _))

section

variable {P : Probe} [P.Saturated] {W : Lat P} {A B : Ocean W} {v : Place ℚ} {f : wetL A v ⟶ wetL B v}

lemma Fused.neg {m : A.band v ⟶ B.band v} (h : Fused f m) : Fused (-f) (-m) := by
  obtain ⟨g, e, rfl⟩ := h
  refine ⟨-g, ?_, (spill W).map_neg.symm⟩
  rw [MatSystem.mat_neg, e, Wide.Band.Hom.laurent_neg]
  rfl

lemma Fused.weight {m : A.wide ⟶ B.wide} (h : Fused f (m.localMap v)) (n : ℤ) :
    Fused (n • f) ((n • m).localMap v) := by
  induction n using Int.induction_on with
  | zero => rw [zero_smul ℤ f, zero_smul]; exact .zero
  | succ n ih => rw [add_smul _ _ f, add_smul, one_smul ℤ f, one_smul]; exact ih.add h
  | pred n ih => rw [sub_eq_add_neg, add_smul _ _ f, add_smul, neg_one_smul ℤ f, neg_one_smul]; exact ih.add h.neg

end

open P3.Stars

@[reducible] def Braid.arc (x y : Braid C) : Spoke :=
  x.X.star.connector y.X.star

/-- Unclocked part of a turn. -/
structure Turn (d : Port) (x y : Braid C) where
  le : x.X.star ≤ y.X.star
  flat : x.X.base = y.X.base
  fleck (v : places d) (A : Coeff) : wetL (x.betti A).pool v.val ⟶ wetL (y.betti A).pool v.val
  fused (v A) : Fused (fleck v A) ((x.betti A).strand (y.betti A) v.val)

namespace Turn

section
variable {d : Port} {x y : Braid C} (h : Turn d x y)
include h

lemma link (A : Coeff) : (x.betti A).linked (y.betti A) :=
  Ribbon.betti_link x.valid y.valid h.le h.flat.le A

lemma entry (v : places d) (A : Coeff) (i j : A.ι) :
    Fused (x.col v A i ≫ h.fleck v A ≫ y.row v A j) ((x.leap y A i j).localMap v.val) :=
  (((x.copy d A).cs i).fused v).compose ((h.fused v A).compose (((y.copy d A).rs j).fused v))

@[reducible] def color (v : places d) (χ : ℤˣ) :
    wetL x.bare.pool v.val ⟶ wetL y.bare.pool v.val :=
  x.col v regular (eye 1) ≫ h.fleck v regular ≫ y.row v regular (eye χ)

lemma leap (A : Coeff) (i j : A.ι) :
    x.leap y A i j = ∑ χ, A.signature χ j i • x.leap y regular (eye 1) (eye χ) := by
  refine (Ribbon.bettiConnection_writes (h.link A) i j).detect
    (.sum x.bare.valid y.bare.valid h.le
      (fun χ _ => (Ribbon.bettiConnection_writes (h.link regular) _ _).zsmul_int _)) ?_
  intro ℓ t g _
  simp only [Finset.sum_apply, Pi.smul_apply, eye_signature, ite_smul, one_smul, zero_smul,
    smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, _root_.ite_true]

lemma split (v : places d) (A : Coeff) (i j : A.ι) :
    x.col v A i ≫ h.fleck v A ≫ y.row v A j = ∑ χ, A.signature χ j i • h.color v χ := by
  refine (h.entry v A i j).eq
    (.sum _ (fun χ => (h.entry v regular _ _).weight (A.signature χ j i))) ?_
  rw [← Wide.Hom.localMap_sum, h.leap A i j]

/-- A turn followed by a scalar clock. -/
structure Spin (f : Button d x y) where
  zing (v : places d) : wetL y.bare.pool v.val ⟶ wetL y.bare.pool v.val
  row (v : places d) (A : Coeff) (j : A.ι) :
    f.tread v A ≫ y.row v A j = h.fleck v A ≫ y.row v A j ≫ zing v

variable {h} {f : Button d x y} (s : h.Spin f)

lemma Spin.scalar (v : places d) (χ : ℤˣ) :
    (f.scalar χ).spot v = h.color v χ ≫ s.zing v := by
  change _ ≫ f.tread v regular ≫ y.row v regular _ = (_ ≫ _ ≫ _) ≫ _
  rw [s.row, Category.assoc, Category.assoc]

include s in
lemma Spin.turning : f.Turning := by
  refine ⟨fun v A i j => ?_⟩
  rw [s.row, ← Category.assoc (h.fleck _ _), ← Category.assoc, h.split]
  rw [Preadditive.sum_comp]
  exact Finset.sum_congr rfl (fun χ _ => by rw [Preadditive.zsmul_comp, s.scalar])
end

section
variable {d : Port} {x y : Braid C} (h : Turn d x y)
include h

lemma speed : (x.arc y).lo ≤ (x.arc y).hi :=
  (y.valid.arithmetic.connector h.le).lo_le_hi

abbrev fee (d : Port) (x y : Braid C) : ℝ :=
  (x.arc y).overhead (huge d) + (x.arc y).cost (.template regular) (huge d)

lemma allows (i j : regular.ι) {k l : ℝ}
    (r : ∀ t ∈ Set.Icc (x.arc y).lo (x.arc y).hi, Real.exp t * -k + fee d x y ≤ -l) :
    (x.thread y regular d i j).Allows k l := by
  apply (Ribbon.bettiConnection_fits (h.link regular)
    (Ribbon.betti_fits x.valid y.valid h.le h.flat.le regular) i j _).allows
  rw [Wide.Toll.edge, Spoke.primaryFee_apply, le_neg]
  apply (add_le_add (Spoke.shiftFee_le ..) le_rfl).trans
  rw [add_assoc, ← max_add_add_right]
  exact max_le (r _ ⟨le_rfl, h.speed⟩) (r _ ⟨h.speed, le_rfl⟩)
end

abbrev early (x y : I → Braid C) (i) := ((x i).arc (y i)).lo
abbrev late (x y : I → Braid C) (i) := ((x i).arc (y i)).hi
abbrev price (d : I → Port) (x y : I → Braid C) (i) := fee (d i) (x i) (y i)

lemma ctrl (h : ∀ i, Turn (d i) (x i) (y i)) (hy : Firm d y) :
    Spoke.Ctrl (reach d) (fun i => (x i).arc (y i)) :=
  hy.toGeo.connector (fun i => (h i).le)

lemma price_bound (h : ∀ i, Turn (d i) (x i) (y i)) (hy : Firm d y) :
    ExpLin (reach d) (price d x y) :=
  ((ctrl h hy).overhead (size_huge d)).add (((ctrl h hy).cost _).eval _)

abbrev Slender (d : I → Port) (x : I → Braid C) :=
  Ribbon.Skinny C (reach d) (fun i => (x i).bare.X)

private lemma paid (h : ∀ i, Turn (d i) (x i) (y i))
    (hx : Slender d x) (hy : Slender d y) (short : ∀ i, (y i).X.ShortAt (d i).giant)
    (i j : regular.ι) :
    PaidBand .subq (reach d) (fun k => (x k).thread (y k) regular (d k) i j) :=
  hx.paid_gauss hy (fun k => (d k).giant) (size_huge d)
    (fun _ => giant_ne_two _) short (fun k => (h k).flat)
    (fun _ s => regular.signature s j i) (fun _ => .const ..)
    (fun k => Ribbon.bettiConnection_writes ((h k).link regular) i j)

lemma money (h : ∀ i, Turn (d i) (x i) (y i))
    (hx : Slender d x) (hy : Slender d y) (short : ∀ i, (y i).X.ShortAt (d i).giant)
    (z : I → ℂ) {s t : Strip d}
    (r : Room (early x y) (late x y) (price d x y) s t) (χ : ℤˣ) :
    Money z 1 s t (fun i => (h i).color (base _) χ) := by
  exact .raw (fun k => ((h k).entry (base _) regular (eye 1) (eye χ)).reads _ _)
    ((paid h hx hy short (eye 1) (eye χ)).app s.lo.bound s.hi.bound t.lo.bound t.hi.bound
      (fun k => (h k).allows _ _ (fun _ e => (r k _ e).1))
      (fun k => (h k).allows _ _ (fun _ e => (r k _ e).2))).affordable

/-- Sharp price. Retain both endpoints for the *actual* spoke support. -/
lemma Spin.silver {h : ∀ i, Turn (d i) (x i) (y i)} {f : ∀ i, Button (d i) (x i) (y i)}
    (s : ∀ i, (h i).Spin (f i)) (n : I → ℝ) (hy : Firm d y)
    (short : ∀ i, (y i).X.ShortAt (d i).giant)
    (pay : ∀ {J : Type} (e : J → I), Lin (reach (d ∘ e)) (n ∘ e) →
      Slender (d ∘ e) (x ∘ e) ∧ Slender (d ∘ e) (y ∘ e) ∧
      ∀ (z : J → ℂ), Sky (d ∘ e) z → ∀ t : Strip (d ∘ e),
        Money z (fun j => boost (early x y (e j)) (late x y (e j)) (z j)) t t
          (fun j => (s (e j)).zing (base _)))
    (χ : ℤˣ) :
    Silver n (early x y) (late x y) (fun i => ((f i).scalar χ).spot (base _)) := by
  refine ⟨(ctrl h hy).lo, (ctrl h hy).hi, fun i => (h i).speed, _, price_bound h hy, ?_⟩
  intro J e hn z hz u t r
  obtain ⟨xx, yy, w⟩ := pay e hn
  have m := (money (fun j => h (e j)) xx yy (fun j => short (e j)) z r χ).comp (w z hz t)
  rw [one_mul] at m
  exact m.congr (fun j => ((s (e j)).scalar _ χ).symm)

end Turn

lemma Silver.widen {P : Probe} [P.Saturated] {W : Lat P} {A B : I → Ocean W}
    {f : ∀ i, Surf (d i) (A i) (B i)} {n a b b' : I → ℝ}
    (h : Silver n a b f) (hi : Lin (reach d) b') (le : b ≤ b') : Silver n a b' f := by
  obtain ⟨c, hc, w⟩ := h.fee
  refine ⟨h.lo, hi, h.le.trans le, c, hc, ?_⟩
  intro J e hn z hz u t r
  refine (w e hn hz (s:=u) (t:=t) (fun i x hx =>
    r i x ⟨hx.1, hx.2.trans (le (e i))⟩)).weaken ?_
  intro i
  rw [norm_boost, norm_boost, Real.exp_le_exp, neg_le_neg_iff]
  exact typeShift_le (h.le _) fun _ hx => le_typeShift ⟨hx.1, hx.2.trans (le _)⟩ _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer
