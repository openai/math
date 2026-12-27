module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.IsGeom.Real
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.SpecialAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Diagonal.Ruler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GeoFull
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.RadicalArith
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Prism.Focus
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Diagonal.LiteralSplit

/-!
## Recipes for individual probes by interpolation

Match through one pattern, vanishing through another, when total
requested mass is below the width. Adapted variant at one disk place,
by interpolation over the reduced curve.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

public section
open Filter

namespace BSD.P2.Pencil

lemma IsGeom.sound {P : Pencil} (h : P.IsGeom) :
    ∀ᶠ v in outside, P.Sound v := by
  have := h.radical.isArith
  exact h.isFull.sound

end BSD.P2.Pencil

namespace BSD.P2.Diagonal
open Pencil Pattern

variable {P : Pencil}

/-- Clear denominators in a pattern of mass < b to give integer
prescriptions for a section of weight n!, where multiplicities in
its divisor are to be read in units b/(n! deg). -/
private lemma clear (C : ℕ) (D : Pattern P) (hD : 0 ≤ D) {b : ℚ} (hb : mass D < b) :
    ∀ᶠ n : ℕ in atTop, ∃ d : P.Point →₀ ℕ, d.support ⊆ D.support ∧
      d.sum (fun _ k => k) + C ≤ n.factorial * P.deg ∧
      ∀ x, b / (n.factorial * (P.deg : ℚ)) * d x = D x := by
  have hb0 := lt_of_le_of_lt (mass_nonneg hD) hb
  have hd : (0 : ℚ) < P.deg := by exact_mod_cast P.deg_pos
  have hfrac := (div_lt_one hb0).mpr hb
  have he : ∀ᶠ n : ℕ in atTop,
      (C : ℚ) ≤ (1 - mass D / b)*(n.factorial * (P.deg : ℚ)) := by
    have ht : Tendsto (fun n : ℕ => (n.factorial : ℚ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono Nat.self_le_factorial tendsto_id)
    exact ((ht.atTop_mul_const hd).const_mul_atTop (sub_pos.mpr hfrac)).eventually
      (eventually_ge_atTop _)
  filter_upwards [he, (eventually_all_finset D.support).mpr
    (fun x _ => Factorial.eventually_floor (q := D x / b * P.deg)
      (mul_nonneg (div_nonneg (hD x) hb0.le) hd.le))] with n hn h
  let d := D.mapRange (fun y => ⌊y / b * P.deg * n.factorial⌋₊) (by simp)
  have cast (x) : (d x : ℚ) = D x / b * P.deg * n.factorial := by
    by_cases hx : D x = 0
    · simp [d,hx]
    exact h x (Finsupp.mem_support_iff.mpr hx)
  refine ⟨d, Finsupp.support_mapRange, ?_, ?_⟩
  · have sum : ((d.sum (fun _ k => k) : ℕ) : ℚ) =
        mass D / b * (n.factorial * (P.deg : ℚ)) := by
      rw [mass_def, Finsupp.sum_mapRange_index (fun _ => rfl)]
      rw [Finsupp.sum, Nat.cast_sum, Finsupp.sum, Finset.sum_div, Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ => (cast x).trans (by ring)
    have : ((d.sum (fun _ k => k) : ℕ) : ℚ) + C ≤ n.factorial * (P.deg : ℚ) := by
      rw [sum]; linarith
    exact_mod_cast this
  · intro x
    rw [cast]
    have hn' := Nat.factorial_pos n
    field_simp

private lemma extends_pattern {v : AbsPlace} {T : Finset P.Point} {D : Pattern P}
    {d : P.Point →₀ ℕ} {s : P.USec} {k : ℕ} {a : ℚ}
    (hT : D.support ⊆ T) (hs : P.Prescribed v k T d s) (ha : 0 ≤ a)
    (hd : ∀ x, a * d x = D x) :
    D ≤ ink s a ∧
    P.SeparateRed v D.support (ink s a - D).support := by
  have eq x (hx : x ∈ T) : ink s a x = D x := by
    rw [ink_apply, hs.eq x hx, hd]
  have away x (hx : x ∉ T) : D x = 0 :=
    Finsupp.notMem_support_iff.mp (mt (@hT x) hx)
  constructor
  · intro x
    by_cases hx : x ∈ T
    · exact (eq x hx).ge
    rw [away x hx]
    exact ink_nonneg ha x
  intro x hx y hy
  rw [Finsupp.mem_support_iff, Finsupp.sub_apply, sub_ne_zero] at hy
  have hn : y ∉ T := fun h => hy (eq y h)
  rw [away y hn, ← Finsupp.mem_support_iff] at hy
  exact ⟨ne_of_mem_of_not_mem (hT hx) hn, hs.avoid x (hT hx) y (mem_zeros_of_ink hy) hn⟩

lemma interpolate (h : P.IsGeom) {v} (hv : P.Sound v)
    {D E : Pattern P} (hD : 0 ≤ D) (hE : 0 ≤ E)
    {a : ℚ} (ha : mass D + mass E < a)
    (hsep : P.SeparateRed v D.support E.support) :
    ∃ U V p, Duplex a p U V 0 ∧ p (.inl v) = 0 ∧ mass U < a ∧
      D ≤ U ∧ E ≤ V ∧ P.SeparateRed v D.support (U-D).support := by
  classical
  obtain ⟨b,hb,hb'⟩ := exists_between (show mass D < a - mass E by linarith)
  have hc : mass E < a-b := by linarith
  have hb0 := lt_of_le_of_lt (mass_nonneg hD) hb
  have hc0 := lt_of_le_of_lt (mass_nonneg hE) hc
  have ha0 : 0 < a := by linarith
  let C := P.interpCost
  have H : P.Interpolates v C := hv.interp
  obtain ⟨n,⟨d,sd,ld,hd⟩,e,se,le,he⟩ :=
    ((clear C D hD hb).and (clear C E hE hc)).exists
  obtain ⟨s,t,hs,ht,st⟩ := H.pair hv.metric.symm _
    (D.support ∪ E.support) d e (sd.trans Finset.subset_union_left)
    (se.trans Finset.subset_union_right) ld le
    (fun x hx y hy => hsep x (sd hx) y (se hy))
  obtain ⟨r,rfl,rfl⟩ := h.prism (Nat.factorial_pos _) hs.pure ht.pure (fun x => by
    by_contra! bad
    exact (st x ((hs.pure.mem_zeros hs.ne _).mpr bad.1)
      x ((ht.pure.mem_zeros ht.ne _).mpr bad.2)).1 rfl)
  obtain ⟨m,g,z⟩ := r.rates hv.nonarch hv.bezout hs.toPrimitive ht.toPrimitive st
  have hn := Nat.factorial_pos n
  have := P.deg_pos
  have hd' : 0 < n.factorial * (P.deg : ℚ) := by positivity
  have hb' := div_pos hb0 hd'
  have hc' := div_pos hc0 hd'
  have q := g.split hb'.le hc'.le (add_pos hb' hc')
  rw [r.deg,Nat.cast_mul, ← add_div, add_sub_cancel, div_mul_cancel₀ _ hd'.ne'] at q
  obtain ⟨hx, hy⟩ := extends_pattern Finset.subset_union_left hs hb'.le hd
  refine ⟨_,_,_,q, by simp [Prism.changeFee,z], ?_, hx,
    (extends_pattern Finset.subset_union_right ht hc'.le he).1, hy⟩
  rw [mass_ink hs.pure hs.ne,div_mul_cancel₀ _ hd'.ne']
  linarith

variable {a : ℚ} {D E : Pattern P}

lemma step_adapted (h : P.IsGeom) {v} (hv : P.Sound v)
    (hD : 0 ≤ D) (hE : 0 ≤ E) (hlt : mass D + mass E < a)
    (hd : P.SeparateRed v D.support E.support) :
    ∃ p, Plan a p D E 0 ∧ p (.inl v) = 0 := by
  obtain ⟨_,_,_,q,z,_,u,v,_⟩ := interpolate h hv hD hE hlt hd
  exact ⟨_, q.plan.mono u v le_rfl,z⟩

lemma step_any (h : P.IsGeom) (hD : 0 ≤ D) (hE : 0 ≤ E) (hlt : mass D + mass E < a)
    (hd : Disjoint D.support E.support) :
    ∃ p, Plan a p D E 0 := by
  obtain ⟨v,hv,k⟩ := (h.sound.and (outside.contacts D.support E.support)).exists
  obtain ⟨p,hp,_⟩ := step_adapted h hv hD hE hlt (fun x hx y hy =>
    ⟨by rintro rfl; exact Finset.disjoint_left.mp hd hx hy, k x hx y hy⟩)
  exact ⟨p,hp⟩

namespace Card

lemma adapted (h : P.IsGeom) {v} (hv : P.Sound v) (x : P.Point) (t : ℚ) :
    ∃ u : Card P a, u.x = x ∧ u.t = t ∧ u.fee (.inl v) = 0 := by
  rcases le_or_gt t 0 with ht|ht
  · obtain ⟨u,hx,ht,hf⟩ := small (a := a) x ht
    exact ⟨u,hx,ht,by simp [hf]⟩
  rcases le_or_gt a t with ha|ha
  · obtain ⟨u,hx,ht,hf⟩ := large x ha
    exact ⟨u,hx,ht,by simp [hf]⟩
  have hs : 0 ≤ Finsupp.single x t := Finsupp.single_nonneg.mpr ht.le
  obtain ⟨U,V,q,m,z,hm,hu,-,hd⟩ :=
    interpolate (a := a) h hv hs (le_refl 0) (by simpa using ha)
      (by intro x hx y hy; simp at hy)
  obtain ⟨p,hp,z'⟩ := step_adapted (a := a) h hv hs (sub_nonneg.mpr hu)
    (by simpa using hm) hd
  have e : U x = t := by
    by_contra ne
    exact (hd x (by simpa using ht.ne') x (by simpa [sub_eq_zero])).1 rfl
  rw [← e, ← Finsupp.erase_eq_sub_single] at hp
  obtain ⟨u,hx,ht,hf,_⟩ := m.finish (x := x) (p := p) rfl
    (by rwa [sup_eq_left.mpr (Duplex.erase_nonneg m.left)])
  exact ⟨u,hx,ht.trans e, by simp [hf,z,z']⟩

lemma exists_at (h : P.IsGeom) (a : ℚ) (x : P.Point) (t : ℚ) :
    ∃ u : Card P a, u.x = x ∧ u.t = t := by
  obtain ⟨_,hv⟩ := h.sound.exists
  obtain ⟨u,hx,ht,_⟩ := adapted (a:=a) h hv x t
  exact ⟨u,hx,ht⟩

end Card

lemma Duplex.isolate {c} (s : Duplex a c D E 0)
    (h : P.IsGeom) (hlt : mass D < a) (x : P.Point) :
    ∃ k : Card P a, k.x = x ∧ k.t = D x ∧ k.comp = D.erase x ⊔ E := by
  have e : 0 ≤ Finsupp.single x (D x) := Finsupp.single_nonneg.mpr (s.left x)
  obtain ⟨p,hp⟩ := step_any h e (erase_nonneg (x := x) s.left)
    (a := a) (by rwa [← map_add,Finsupp.single_add_erase])
    (Finset.disjoint_left.mpr fun y hy => by
      obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hy)
      simp)
  obtain ⟨u,hx,ht,-,hc⟩ := s.finish (x := x) (p := p) rfl
    (by rwa [sup_eq_left.mpr (erase_nonneg s.left)])
  exact ⟨u,hx,ht,hc⟩

lemma duplex_infy (h : P.IsGeom) {b : ℚ} (hb : 0 < b) (hba : b ≤ a) :
    ∃ E, Duplex a 0 (infy P (a-b)) E 0 := by
  have hd : (0 : ℚ) < P.deg := by exact_mod_cast P.deg_pos
  have hp := div_pos hb hd
  have hn := div_nonneg (sub_nonneg.mpr hba) hd.le
  have s := ((Prism.rates_native h.isFull).split hp.le hn (by linarith)).symm
  rw [Prism.changeFee,smul_zero,
    show (Prism.native h.isFull).Q = P from rfl,
    ← add_div,add_sub_cancel,div_mul_cancel₀ _ hd.ne'] at s
  exact ⟨_,s⟩

end BSD.P2.Diagonal

end

/-!
## Transfer from ordinary sections

The total vanishing rule is direct. The splitting rule comes from
transferring gated convolution inequalities, and allows also
splitting while respecting another coordinate provided we have
joint laws. (On the joined wire we make no such requirement
between its two halves.)
-/

public section

namespace BSD.P2.Diagonal

open _root_.CategoryTheory CategoryTheory SharedCat SharedCat.FM Filter

variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]
variable {W : Wire C}

section Splitting

variable {ι : Type} [Fintype ι] {P : ι → Pencil} {a : ι → ℚ}
variable (X : ∀ i, Ruler (P i) (a i) W)
variable {u : Factorial} {r : ℝ}
variable (h : ∀ p, W.Displays P p (fun i => (X i).jet p) u a r)

include h

private lemma splittable_gate [DecidableEq ι] (i : ι) (S) (g : Expr P)
    (hs : ∀ p f, W.emb p f ∈ S ↔
      f ∈ (g.eval (W.mark P p (fun k => (X k).jet p))).level 0)
    (hg : ∀ q : Pole, q.IsPin → ∀ᶠ F in atTop, Stable i
      ((g.eval ((paint u F).mark P a q)).level 0)) :
    (X i).Splittable S := by
  have ha k : 0 < a k := (X k).pos
  have ha' k : (P k).IsArith := (X k).arith
  apply Ruler.splittable
  intro T offer t s ht hs' hts p f hf hz need
  have m := offer.toOk
  obtain ⟨q,hq,he⟩ := exists_pin_width (p + T.full)
  let J := fun k => (X k).jet (p + T.full)
  have hj := (bridge_part (h _) ha hq he (offer.part u hq g (hg q hq))).join ht hs' hts
  have e : p ≤ p + T.full := le_add_of_nonneg_right m.full.nonneg
  simp only [Term.eval, Score.level_inf, Score.level_shift, sub_neg_eq_add,zero_add] at hj
  rw [toll_wire J (X i).len m.full.pin m.full.nonneg,
    add_sub_cancel_right,W.clipCut_of_le e,
    target_wire J (i:=i) ((X i).full _) m.need le_rfl,one_smul,
    target_wire J (i:=i) ((X i).full _) m.keep le_rfl,one_smul,
    target_wire J (i:=i) ((X i).full _) m.left (by linarith : t ≤ 1),
    target_wire J (i:=i) ((X i).full _) m.right (by linarith : s ≤ 1),
    credit_wire J (X i).len m.extra.pin m.extra.nonneg (Rat.cast_nonneg.mpr hs')
      (by exact_mod_cast show s ≤ 1 by linarith),
    W.clipCut_of_le (sub_le_self _ (smul_nonneg (by positivity) m.extra.nonneg))] at hj
  obtain ⟨f,rfl⟩ := (W.mem_span ..).mp hf
  rw [← W.emb_incl e] at hz need ⊢
  have hf' : (ap (W.incl e)) f ∈ W.cut e := (mem_imageSubobject ..).mpr ⟨_,rfl⟩
  have hv := FM.mem_of_le hj (mem_inf.mpr
    ⟨hf',mem_inf.mpr ⟨((X i).emb_mem_van ..).mp need,(hs ..).mp hz⟩⟩)
  simp only [FM.mem_sup, mem_inf] at hv
  obtain ⟨x,⟨_,hx⟩,y,⟨⟨keep,hz⟩,hy,rebate⟩,hxy⟩ := hv
  rw [Ruler.van_sup]
  refine ⟨W.emb _ y, ?_, (hs ..).mpr hz, ?_, ((X i).emb_mem_van ..).mpr hy,
    ((X i).emb_mem_van ..).mpr keep⟩
  · obtain ⟨_,rfl⟩ := (mem_imageSubobject ..).mp rebate
    rw [W.emb_incl, SplitSpec.net, ← add_sub_assoc]
    exact W.emb_mem_span _
  · rw [← hxy,map_add,add_sub_cancel_right]
    exact ((X i).emb_mem_van ..).mpr hx

lemma splittable_other {i j} (hne : i ≠ j) (x) (s) :
    (X i).Splittable ((X j).deep x s) := by
  classical
  refine splittable_gate X h _ _ (.shift (.atom (.jet j x)) (-s)) (by simp) ?_
  have : (P j).IsArith := (X j).arith
  intro q hq
  filter_upwards [eventual_valid hq, (P j).eventually_goodPoint x] with F hq hx
  simp only [Term.eval, Score.level_shift, Canvas.mark]
  exact stable_jet hq hne.symm hx _

end Splitting

namespace Ruler

variable {P : Pencil} {a : ℚ} (X : Ruler P a W)

lemma total {D} (h : a ≤ Pattern.mass D) : X.van D = ⊥ := by
  have := X.arith
  refine bot_unique (fun f hf => ?_)
  obtain ⟨p,f,rfl⟩ := W.exists_emb f
  rw [X.emb_mem_van,total_wire (X.displays p) (fun _ => X.pos) (i:=()) (X.full p) h,
    FM.mem_bot] at hf
  simp [hf]

lemma continuous_level (p x) : Continuous (X.jet p x).level := by
  have := X.arith
  exact continuous_jet (X.displays p) (fun _ => X.pos) (i:=()) x

lemma split_all : X.Splittable ⊤ := by
  refine splittable_gate (fun _ : Unit => X) X.displays () ⊤ (.const 0) (by simp) ?_
  intro q _
  filter_upwards with F
  simp [stable_top]

end Ruler
end BSD.P2.Diagonal

end

/-!
# Probes

Use the card splitting recipe to construct a projection onto prescribed jets.
Such projections are unique when one fixes their complementary depths.
We record also the consequent factorization and commutation rules.
Finally the zero-cost narrowing operation.
-/

public noncomputable section

namespace BSD.P2.Diagonal.Ruler
open _root_.CategoryTheory CategoryTheory SharedCat SharedCat.FM

variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]
variable {P : Pencil} {a : ℚ} {W : Wire C} (X : Ruler P a W)

variable {p : Pole} {D : Pattern P} {f g : W.Union}

variable (k : Card P a)

lemma separated :
    Disjoint (X.deep k.x k.t) (X.van k.comp) := by
  rw [disjoint_iff]
  simpa only [van_sup, van_zero, van_single, top_inf_eq] using X.total k.total

variable {X} in
private lemma split {S} (h : X.Splittable S)
    (hf : f ∈ W.span p) (hs : f ∈ S) :
    ∃ g ∈ W.span (p+k.fee), g ∈ S ∧ f-g ∈ X.deep k.x k.t ∧ g ∈ X.van k.comp := by
  simpa using h k.plan hf hs (by simp)

lemma isCompl :
    IsCompl (X.deep k.x k.t) (X.van k.comp) := by
  refine ⟨X.separated k, codisjoint_iff.mpr (top_unique fun f _ => ?_)⟩
  obtain ⟨p,f,rfl⟩ := W.exists_emb f
  obtain ⟨g,-,-,h,hg⟩ := split k X.split_all (W.emb_mem_span (i := p) f) trivial
  exact Submodule.mem_sup.mpr ⟨_,h,_,hg,sub_add_cancel ..⟩

/-- The probe operator. -/
def probe : W.Operator :=
  Submodule.projection _ _ (X.isCompl k).symm

lemma probe_van (f) : X.probe k f ∈ X.van k.comp :=
  Submodule.projection_apply_mem (X.isCompl k).symm f

lemma sub_probe (f) : f - X.probe k f ∈ X.deep k.x k.t :=
  Submodule.sub_projection_mem (X.isCompl k).symm f

lemma probe_zero : X.probe k f = 0 ↔ f ∈ X.deep k.x k.t :=
  Submodule.projection_apply_eq_zero_iff (X.isCompl k).symm

lemma probe_self : X.probe k f = f ↔ f ∈ X.van k.comp := by
  exact ⟨fun h => h ▸ X.probe_van k f,
    fun hf => Submodule.projection_apply_left (X.isCompl k).symm ⟨f,hf⟩⟩

lemma probe_eq (h : f-g ∈ X.deep k.x k.t) (hg : g ∈ X.van k.comp) :
    X.probe k f = g := by
  rw [← probe_zero, map_sub, sub_eq_zero] at h
  exact h.trans ((X.probe_self k).mpr hg)

lemma cost : Sheet.Cost (X.probe k) k.fee := by
  intro p f hf
  obtain ⟨g,hg,-,hv,hc⟩ := split k X.split_all hf trivial
  rwa [X.probe_eq k hv hc]

variable {X} in
lemma Splittable.probe_mem {S} (h : X.Splittable S) (hf : f ∈ S) :
    X.probe k f ∈ S := by
  obtain ⟨_,_,rfl⟩ := W.exists_emb f
  obtain ⟨g,-,hg,hv,hc⟩ := split k h (W.emb_mem_span _) hf
  rwa [X.probe_eq k hv hc]

variable {k} {j : Card P a}

lemma factor_apply (hx : k.x = j.x) (ht : k.t ≤ j.t) (f) :
    X.probe k (X.probe j f) = X.probe k f := by
  symm
  rw [← sub_eq_zero, ← map_sub, probe_zero,hx]
  exact X.deep_anti _ (Rat.cast_le.mpr ht) (X.sub_probe j f)

lemma probe_factor (hx : k.x = j.x) (ht : k.t ≤ j.t) :
    X.probe k * X.probe j = X.probe k :=
  LinearMap.ext (X.factor_apply hx ht)

lemma same (hx : k.x = j.x) (ht : k.t = j.t) (hc : k.comp = j.comp) :
    X.probe k = X.probe j :=
  LinearMap.ext fun f => X.probe_eq k (by rw [hx,ht]; exact X.sub_probe j f)
    (by rw [hc]; exact X.probe_van j f)

@[simp] lemma idem (k) : X.probe k * X.probe k = X.probe k := X.probe_factor rfl le_rfl

@[simp] lemma idem_apply (k f) : X.probe k (X.probe k f) = X.probe k f :=
  X.factor_apply rfl le_rfl _

lemma deep_bot (x) : X.deep x a = ⊥ := by
  rw [← van_single]
  exact X.total (by simp)

lemma level_zero (p x) : (X.jet p x).level a = ⊥ := by
  apply bot_unique
  rw [FM.le_iff]
  intro f
  rw [← X.emb_mem_deep, X.deep_bot]
  simp
  exact (map_eq_zero_iff _ (W.emb_injective p)).mp

lemma nonpos (ht : k.t ≤ 0) : X.probe k = 0 :=
  LinearMap.ext fun f => (X.probe_zero k).mpr
    (by rw [X.deep_nonpos _ (by exact_mod_cast ht)]; trivial)

lemma full_width (ht : a ≤ k.t) : X.probe k = 1 := by
  refine LinearMap.ext fun f => (sub_eq_zero.mp ?_).symm
  have := X.deep_anti _ (Rat.cast_le.mpr ht) (X.sub_probe k f)
  rw [X.deep_bot] at this; exact this

/-- Preserving all (rational) jets. -/
@[expose] def Preserves (E : W.Operator) : Prop :=
  ∀ x (t : ℚ) ⦃f⦄, f ∈ X.deep x t → E f ∈ X.deep x t

section Comm
variable {X} {E : W.Operator}

lemma Preserves.van (h : X.Preserves E) (hf : f ∈ X.van D) : E f ∈ X.van D :=
  (X.mem_van ..).mpr fun x => h _ _ ((X.mem_van ..).mp hf x)

lemma Preserves.comm (h : X.Preserves E) (k) : Commute (X.probe k) E :=
  LinearMap.ext fun f =>
    X.probe_eq k (by simpa using h _ _ (X.sub_probe k f)) (h.van (X.probe_van k f))

lemma preserves_of_comm (h : ∀ k, Commute (X.probe k) E) : X.Preserves E := by
  intro x t f
  obtain ⟨k,rfl,rfl⟩ := Card.exists_at X.land a x t
  rw [← probe_zero, ← probe_zero]
  intro hf
  have he : X.probe k (E f) = E (X.probe k f) := LinearMap.congr_fun (h k).eq f
  rw [he,hf,map_zero]

lemma Preserves.one : X.Preserves 1 := fun _ _ _ => id

lemma Preserves.mul {F} (h : X.Preserves E) (h' : X.Preserves F) :
    X.Preserves (E * F) := fun x t _ hf => h x t (h' x t hf)

lemma Preserves.cross {ι : Type*} {s : Finset ι} {f : ι → W.Operator}
    (h : ∀ i ∈ s, X.Preserves (f i)) : X.Preserves (cross s f) :=
  Diagonal.cross.ind X.Preserves Preserves.one (fun _ _ => Preserves.mul) h

/-- Two coordinates commute when their probes do. -/
@[expose] def Comm {Q b} (X : Ruler P a W) (Y : Ruler Q b W) : Prop :=
  ∀ k j, Commute (X.probe k) (Y.probe j)

lemma Comm.symm {Q b} {Y : Ruler Q b W} (h : X.Comm Y) : Y.Comm X :=
  fun _ _ => (h _ _).symm

lemma Comm.preserves {Q b} {Y : Ruler Q b W} (h : X.Comm Y) (j) :
    X.Preserves (Y.probe j) := preserves_of_comm (fun k => h k j)


end Comm

/-! ### Narrowing

We think of `X.thin b` as the subwire of width b.
-/

open CategoryTheory.Limits

@[expose] def thin (b : ℚ) : Submodule (R C) W.Union := X.van (infy P (a-b))

@[expose] def slice (b : ℚ) (p : Pole) := band (X.jet p) (infy P (a-b))

@[simp] lemma emb_mem_thin (b p f) :
    W.emb p f ∈ X.thin b ↔ f ∈ X.slice b p := X.emb_mem_van ..

lemma mem_put_slice (b p f) :
    f ∈ W.put (X.slice b p) ↔ f ∈ W.span p ∧ f ∈ X.thin b := X.mem_put_band ..

lemma thin_zero : X.thin 0 = ⊥ := X.total (by simp)

lemma thin_full : X.thin a = ⊤ := by
  have e : infy P 0 = 0 := by ext; simp [infy_apply]
  simp [thin,e]

lemma thin_mono : Monotone X.thin := by
  intro b d h
  apply X.van_anti
  intro x
  simp only [infy_apply]
  gcongr

variable {X} in
lemma Preserves.thin {R} (h : X.Preserves R) {b : ℚ} (hf : f ∈ X.thin b) :
    R f ∈ X.thin b := h.van hf

/-- **Zero-cost narrowing.** For some choice of probes at the
baseline infinity depths, subtracting their sum lands in the thin
subsystem *without increasing the canvas*. -/
lemma zeroCost {b : ℚ} (hb : 0 < b) (hba : b ≤ a) :
    ∃ k : (infy P (a-b)).support → Card P a,
      (∀ i, (k i).x = i) ∧
      (∀ i, (k i).t = infy P (a-b) i) ∧
      ∀ p : Pole, ∀ f ∈ W.span p, f - ∑ i, X.probe (k i) f ∈ W.put (X.slice b p) := by
  classical
  obtain ⟨E,s⟩ := duplex_infy X.land hb hba
  set D := infy P (a-b)
  have hlt : Pattern.mass D < a := (mass_infy ..).trans_lt (by linarith)
  choose k hx ht hc using fun i : D.support => s.isolate X.land hlt i
  refine ⟨k,hx,ht,fun p f hf => ?_⟩
  let G := ∑ i, X.probe (k i) f
  have done (i) : X.probe (k i) f ∈ X.van (D.erase i.val) ⊓ X.van E := by
    rw [← van_sup, ← hc]
    exact X.probe_van _ _
  have e : G ∈ X.van E := sum_mem fun i _ => (done i).2
  have d : f-G ∈ X.van D := by
    rw [mem_van]
    suffices ∀ i : D.support, f-G ∈ X.deep i (D i) by
      intro x
      rcases eq_or_ne (D x) 0 with eq | ne
      · simp [eq]
      · exact this ⟨x,Finsupp.mem_support_iff.mpr ne⟩
    intro i
    rw [show G = X.probe (k i) f + ∑ j ∈ Finset.univ.erase i, X.probe (k j) f
        from (Finset.add_sum_erase _ (fun j => X.probe (k j) f) (Finset.mem_univ i)).symm,
      ← sub_sub]
    refine sub_mem (by rw [← ht, ← hx]; exact X.sub_probe _ _)
      (sum_mem fun j hj => ?_)
    have ne : i.val ≠ j.val :=
      mt Subtype.ext (Finset.mem_erase.mp hj).1.symm
    simpa [ne] using (X.mem_van ..).mp (done j).1 i
  rw [mem_put_slice]
  refine ⟨sub_mem hf ?_,d⟩
  obtain ⟨g,hg,-,hd,he⟩ := X.split_all s.plan hf trivial (by simp)
  have eq : G-g ∈ X.van (D ⊔ E) := by
    rw [van_sup]
    exact ⟨by simpa using sub_mem hd d, sub_mem e he⟩
  rw [X.total s.mass_sup.ge, Submodule.mem_bot, sub_eq_zero] at eq
  simpa only [add_zero, ← eq] using hg

end BSD.P2.Diagonal.Ruler

end
end OAI.NumberTheory.BirchSwinnertonDyer
