module

public import OAI.NumberTheory.BSD.C11.C.Product.API
public import OAI.NumberTheory.BSD.C11.C.Inputs.API
public import OAI.NumberTheory.BSD.AG.Rel.CurveRR
public import OAI.NumberTheory.BSD.AG.Rel.Relative
import OAI.NumberTheory.BSD.AG.Rel.FormCalc
import OAI.NumberTheory.BSD.C06.Lex.Inj
import OAI.NumberTheory.BSD.Cat.Exact
import OAI.NumberTheory.BSD.AG.Nary.Coherence
import OAI.NumberTheory.BSD.C11.C.GrLim.TensorAPI

/-!
# Product matching

Fills WordMatching. For lines of degrees a≥2 and b≥3 on M, products span
(in fact, additively generate) the sections of the sum. Hence the product
gauge's code at high twist is computed by pointwise tensor. Use on both
sides of the matching and compare ranks.

Also propagate MDS to one-row paths via tensor with spectators.
-/

noncomputable section
set_option autoImplicit false

-- Save synthesis time; not using complex modules.
attribute [-instance]
  IntermediateField.instSMulSubtypeMem IntermediateField.instMulActionSubtypeMem
  IntermediateField.instDistribMulActionSubtypeMem IntermediateField.instSMulWithZeroSubtypeMem
  IntermediateField.instMulActionWithZeroSubtypeMem IntermediateField.instModuleSubtypeMem
  IntermediateField.instAlgebraSubtypeMem Subsemiring.instModuleSubtypeMem

namespace OAI.NumberTheory.BSD.C11.AuxGeom

open AG
open scoped AuxFast
local notation "k" => Kalg

namespace CurveRR
variable [CurveRR] {L N : Line M.sp} {a b : ℤ}

/-- Subtract a product, leaving a section divisible by a given point. -/
private lemma peel (hL : Deg' L a) (ha : 1 < a) (hN : Deg' N b) (hb : 1 < b)
    (f : M.K → k) (x : M.K) :
    ∃ s ∈ Γ' L, ∃ t ∈ Γ' N, (f - s*t) x = 0 := by
  obtain ⟨s,hs,e⟩ := eval' hL ha x (f x)
  obtain ⟨t,ht,e'⟩ := eval' hN hb x 1
  exact ⟨s,hs,t,ht,by simp [e,e']⟩

private lemma splitPoint (hL : Deg' L a) (ha : 1 < a) (hN : Deg' N b) (hb : 1 < b)
    {f} (hf : f ∈ Γ' (L + N)) (x : M.K) :
    ∃ s ∈ Γ' L, ∃ t ∈ Γ' N, ∃ g ∈ Γ' (L - pointD x + N),
      f = pointS x * g + s*t := by
  obtain ⟨s,hs,t,ht,e⟩ := peel hL ha hN hb f x
  rw [sub_add_eq_add_sub]
  obtain ⟨g,hg,eg⟩ := divide' (Submodule.sub_mem _ hf (ΓOn.mul hs ht)) e
  exact ⟨s,hs,t,ht,g,hg,sub_eq_iff_eq_add.mp eg⟩

variable [Curve.ThetaAPI] [Curve.CubeAPI]

omit [CurveRR] [Curve.CubeAPI] in
private lemma pointS_mul {x : M.K} {f} (hf : f ∈ Γ' (L - pointD x)) :
    pointS x * f ∈ Γ' L := by
  simpa using ΓOn.mul (pointS_mem x) hf

theorem multiply' (hL : Deg' L a) (ha : 2 ≤ a) (hN : Deg' N b) (hb : 3 ≤ b)
    (Q : (M.K → k) → Prop) (hadd : ∀ ⦃f g⦄, Q f → Q g → Q (f + g))
    (hmul : ∀ s ∈ Γ' L, ∀ t ∈ Γ' N, Q (s*t))
    {f} (hf : f ∈ Γ' (L + N)) : Q f := by
  induction a, ha using Int.leInduction generalizing L Q f with
  | base =>
    obtain ⟨s,hs,t,ht,g,hg,rfl⟩ := splitPoint hL (by decide) hN (by omega) hf 0
    refine hadd ?_ (hmul _ hs _ ht)
    -- Degree one after subtracting the origin. Pick a generator and its zero.
    have hd : Deg' (L - pointD 0) 1 := hL.sub (Deg'.pt 0)
    have : Nontrivial (Γ' (L - pointD 0)) :=
      Module.nontrivial_of_finrank_pos (R := k) (by have := finrank' hd (by decide); omega)
    obtain ⟨⟨z,hz⟩,nz⟩ := exists_ne (0 : Γ' (L - pointD 0))
    obtain ⟨y, hy⟩ := exists_zero hd (by decide) hz
    -- Instead subtract origin from the other line. Use a product to match the value.
    obtain ⟨u,hu,v,hv,e⟩ := peel hL (by decide) (hN.sub (Deg'.pt 0)) (by omega) g y
    have huv : u*v ∈ Γ' (L - pointD 0 + N) := by
      rw [sub_add_eq_add_sub, add_sub_assoc]
      exact ΓOn.mul hu hv
    -- Divide out the degree-one section.
    obtain ⟨w,hw,ew⟩ := divide_by' hd hz (fun h => nz (Subtype.ext h))
      {y} (by simp) (by simpa) (Submodule.sub_mem _ hg huv) (by simpa)
    rw [add_sub_cancel_left] at hw
    rw [sub_eq_iff_eq_add.mp ew, mul_add, ← mul_assoc, mul_left_comm (pointS 0) u]
    exact hadd (hmul _ (pointS_mul hz) _ hw) (hmul _ hu _ (pointS_mul hv))
  | succ d hd ih =>
    obtain ⟨s,hs,t,ht,g,hg,rfl⟩ := splitPoint hL (by omega) hN (by omega) hf 0
    refine hadd ?_ (hmul _ hs _ ht)
    have h : Deg' (L - pointD 0) d := by
      simpa only [add_sub_cancel_right] using hL.sub (Deg'.pt 0)
    refine ih h (fun z => Q (pointS 0 * z)) ?_ ?_ hg
    · intro x y hx hy
      rw [mul_add]
      exact hadd hx hy
    · intro x hx y hy
      rw [← mul_assoc]
      exact hmul _ (pointS_mul hx) _ hy

theorem multiply (hL : Deg' L a) (ha : 2 ≤ a) (hN : Deg' N b) (hb : 3 ≤ b)
    (Q : (Tors → k) → Prop) (hadd : ∀ ⦃f g⦄, Q f → Q g → Q (f + g))
    (hmul : ∀ s ∈ Γ L, ∀ t ∈ Γ N, Q (s*t))
    {f} (hf : f ∈ Γ (L + N)) : Q f := by
  obtain ⟨_,hg,rfl⟩ := mem_Γ_iff.mp hf
  exact multiply' hL ha hN hb (fun f => Q (f ∘ M.pt)) (fun _ _ a b => hadd a b)
    (fun _ hs _ ht => hmul _ (Γ.restrict hs) _ (Γ.restrict ht)) hg

theorem multiply_many {J : Type} {L : J → Line M.sp} {d : J → ℤ}
    (h : ∀ j, Deg' (L j) (d j)) (hd : ∀ j, 3 ≤ d j) {s : Finset J} (hs : s.Nonempty)
    (Q : (Tors → k) → Prop) (hadd : ∀ ⦃f g⦄, Q f → Q g → Q (f + g))
    (hprod : ∀ v : J → Tors → k, (∀ j, v j ∈ Γ (L j)) → Q (∏ j ∈ s, v j))
    {f} (hf : f ∈ Γ (∑ j ∈ s, L j)) : Q f := by
  classical
  induction hs using Finset.Nonempty.cons_induction generalizing Q f with
  | singleton i =>
    rw [Finset.sum_singleton] at hf
    have h := hprod (fun j => if j = i then f else 0) (by
      intro j
      split
      · subst j; exact hf
      · exact Submodule.zero_mem _)
    simpa only [Finset.prod_singleton, ↓reduceIte] using h
  | cons i s hi hs ih =>
    rw [Finset.sum_cons] at hf
    have hb : 3 ≤ ∑ j ∈ s, d j := by
      obtain ⟨e,he⟩ := hs
      exact (hd e).trans (Finset.single_le_sum (fun j _ => le_trans (by decide) (hd j)) he)
    refine multiply (h i) (le_trans (by decide) (hd i))
      (.sum s (fun j _ => h j)) hb Q hadd ?_ hf
    intro x hx y hy
    refine ih (fun z => Q (x*z)) ?_ ?_ hy
    · intro a b ha hb
      rw [mul_add]
      exact hadd ha hb
    intro v hv
    let w := Function.update v i x
    have hw (j) : w j ∈ Γ (L j) := by
      by_cases e : j = i
      · subst j; simpa only [w, Function.update_self] using hx
      · simpa only [w, Function.update_of_ne e] using hv j
    have he : ∏ j ∈ s, w j = ∏ j ∈ s, v j :=
      Finset.prod_congr rfl fun j hj =>
        Function.update_of_ne (show j ≠ i by rintro rfl; contradiction) _ _
    have wi : w i = x := Function.update_self ..
    simpa only [Finset.prod_cons, he, wi] using hprod w hw

end CurveRR
end OAI.NumberTheory.BSD.C11.AuxGeom

namespace OAI.NumberTheory.BSD.C11.WordTensor

open AG AuxGeom ShaFiniteness Stage
open scoped AuxFast

variable {ι J : Type} [Fintype ι] [Fintype J]

private lemma mem_of_vec {R : Type} [Field R] {A : J → Type} [∀ j, Fintype (A j)]
    {N : Type} [AddCommGroup N] [Module R N]
    (f : ((∀ j, A j) → R) →ₗ[R] N) (S : Submodule R N)
    (h : ∀ v, f (AG.Tensor.vec v) ∈ S) (x : (∀ j, A j) → R) :
    f x ∈ S := by
  have hz : S.mkQ.comp f = 0 :=
    AG.Tensor.ext_vec fun v => (Submodule.Quotient.mk_eq_zero _).mpr (h v)
  exact (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.congr_fun hz x)

/-- Possibly-generalized test bundle over one row. For an inactive row we will
also use a taut line, with twist zero. -/
structure Packet (t : ι → Tors) (w : ι → ℤ) where
  U : VB (pow ι).sp
  read (r : Tors) : U ⟶ᵥ (taut (walk t w r)).vb

def Packet.Valid {t : ι → Tors} {w : ι → ℤ} (p : Packet t w) (H : Line M.sp) : Prop :=
  ∀ y x, (fun r => fib (p.read r) y x ()) ∈ Γ (fiber (testLine t w H) y)

@[implicit_reducible]
def Packet.test (t : ι → Tors) (w : ι → ℤ) (H : Line M.sp) : Packet t w :=
  ⟨testVB t w H, readVB t w H⟩

lemma Packet.test_valid [GaugeAPI] {H : Line M.sp} {d : ℤ} (h : Deg' H d) (hd : 0 < d)
    (t : ι → Tors) (w : ι → ℤ) :
    (Packet.test t w H).Valid H := by
  intro y x
  change (fun r => fib (readVB t w H r) y x ()) ∈ _
  simp only [fib_readVB _ _ _ h.rigid]
  exact (GaugeAPI.isSec_testLine h hd _ _).mem y x

variable {t : J × ι → Tors} {w : J × ι → ℤ}
  (p : ∀ j : J, Packet (atRow t j) (atRow w j))

abbrev PacketTensor : VB (pow (J × ι)).sp :=
  VB.prodTensor fun j => (p j).U.pull (rowMap j).hom

/-- Fiber equality used to recognize the tensor of readings via `Power.gauges_nat`. -/
def Multiplies {H : Line M.sp} (a : PacketTensor p ⟶ᵥ testVB t w H) : Prop :=
  ∀ r y (v : ∀ j, Fib (p j).U),
    fib ((readVB t w H r).comp a) y (AG.Tensor.vec v) () =
      ∏ j, fib ((p j).read r) (atRow y j) (v j) ()

private lemma tensor_reads (r : Tors) :
    ∃ f : PacketTensor p ⟶ᵥ (taut (walk t w r)).vb,
      ∀ y (v : ∀ j, Fib (p j).U), fib f y (AG.Tensor.vec v) () =
        ∏ j, fib ((p j).read r) (atRow y j) (v j) () := by
  rw [taut_rows]
  let L (j) := (taut (atRow (walk t w r) j)).pull (rowMap j).hom
  let b (j) : (p j).U.pull (rowMap j).hom ⟶ᵥ (L j).vb :=
    ((p j).read r).pull (rowMap j).hom
  refine ⟨(VB.prodTensorLine L).hom.comp (VB.Hom.prodTensor b), fun y v => ?_⟩
  unfold fib
  rw [VB.Hom.comp_fiber, LinearMap.comp_apply, VB.Hom.prodTensor_fiber_vec]
  rfl

variable [GaugeAPI]

lemma exists_multiplies {H : J → Line M.sp} (h : ∀ j, (p j).Valid (H j)) {d : ℤ}
    (hD : Deg' (∑ j, H j) d) (hd : 0 < d) :
    ∃ a : PacketTensor p ⟶ᵥ testVB t w (∑ j, H j), Multiplies p a := by
  choose f hf using tensor_reads p
  have hsec y x : (fun r => fib (f r) y x ()) ∈ Γ (fiber (testLine t w (∑ j, H j)) y) := by
    rw [fiber_testLine_rows]
    let z : Fib (PacketTensor p) →ₗ[Kalg] (Tors → Kalg) :=
      LinearMap.pi (fun r => (LinearMap.proj ()).comp (fib (f r) y))
    refine mem_of_vec z _ (fun v => ?_) x
    have e : z (AG.Tensor.vec v) =
        ∏ j, fun r => fib ((p j).read r) (atRow y j) (v j) () := by
      funext r; rw [Finset.prod_apply]; exact hf r y v
    rw [e]
    exact ΓOn.prod _ (fun j _ => h j _ _)
  obtain ⟨a,ha⟩ := GaugeAPI.lift_readVB hD hd f hsec
  exact ⟨a,fun r y v => by rw [ha]; exact hf r y v⟩

variable [Curve.CubeAPI] [Curve.ThetaAPI] [CurveRR] [Basic] [FibAPI] [Nonempty J]

/-- The tensor of row test bundles maps **onto** the word test bundle at high
degrees. Check on k fibers, identifying the target with the section space
of the total line, and applying the curve multiplication result. -/
lemma test_multiplies (t : J × ι → Tors) (w : J × ι → ℤ) {H : J → Line M.sp} {d : J → ℤ}
    (h : ∀ j, Deg' (H j) (d j)) (hd : ∀ j, 3 ≤ d j) :
    ∃ a : PacketTensor (t := t) (w := w) (fun j => Packet.test _ _ (H j)) ⟶ᵥ
        testVB t w (∑ j, H j),
      Multiplies _ a ∧ a.Surj := by
  let p (j) := Packet.test (atRow t j) (atRow w j) (H j)
  have hd' (j) : 0 < d j := lt_of_lt_of_le (by decide) (hd j)
  have hD : Deg' (∑ j, H j) (∑ j, d j) := .sum _ fun j _ => h j
  have pos : 0 < ∑ j, d j := Finset.sum_pos (fun j _ => hd' j) Finset.univ_nonempty
  obtain ⟨a,ha⟩ := exists_multiplies (t := t) (w := w) p
    (fun j => Packet.test_valid (h j) (hd' j) _ _) hD pos
  refine ⟨a,ha,FibAPI.surj fun y x => ?_⟩
  let B := testLine t w (∑ j, H j)
  have hB : IsSec B := GaugeAPI.isSec_testLine hD pos _ _
  let b (j) := testLine (atRow t j) (atRow w j) (H j)
  have hb (j) : IsSec (b j) := GaugeAPI.isSec_testLine (h j) (hd' j) _ _
  let L (j) := fiber (b j) (atRow y j)
  have hL (j) : Deg' (L j) (d j) := GaugeAPI.fiber_testLine_deg (h j) _ _ _
  have hx : secRow B y x ∈ Γ (∑ j, L j) := by
    rw [show ∑ j, L j = fiber B y from (fiber_testLine_rows t w H y).symm]
    exact hB.mem y x
  suffices ∃ z, secRow B y (fib a y z) = secRow B y x by
    obtain ⟨z,hz⟩ := this
    exact ⟨z,hB.inj y hz⟩
  refine CurveRR.multiply_many hL hd Finset.univ_nonempty
    (fun f => ∃ z, secRow B y (fib a y z) = f) ?_ ?_ hx
  · rintro _ _ ⟨z,rfl⟩ ⟨z',rfl⟩
    exact ⟨z+z', by rw [map_add, map_add]⟩
  intro v hv
  have pre (j) : ∃ u : Fib (p j).U, secRow (b j) (atRow y j) u = v j := by
    apply LinearMap.mem_range.mp
    rw [(hb j).range]
    exact hv j
  choose u hu using pre
  refine ⟨AG.Tensor.vec u, funext fun r => ?_⟩
  rw [Finset.prod_apply]
  have e := ha r y u
  rw [fib_comp_apply, fib_readVB _ _ _ hD.rigid] at e
  refine e.trans (Finset.prod_congr rfl fun j _ => ?_)
  rw [← hu j]
  exact fib_readVB _ _ _ (h j).rigid _ _ _ _

end OAI.NumberTheory.BSD.C11.WordTensor

namespace OAI.NumberTheory.BSD.C11.WordTensor

open AuxGeom ShaFiniteness Stage Function Filter AG
open scoped AuxFast

variable {ι J : Type} [Fintype ι] [Fintype J] {C : Stage} {W : C.Obj}

/-- Gauged evaluations, generalizing a row code. -/
def Packet.ev {t : ι → Tors} {w} (p : Packet t w) (G : Gauge W ι) (A : Finset Tors) :
    G.F.on p.U ⟶ₒ C.copies A W :=
  Obj.Hom.pi fun r => (G.gauge _).hom ∘ₒ G.F.hom (p.read r)

variable [C.Tensor] {G : Gauge W ι}
  {P : Gauge (Obj.tensor (fun _ : J => W)) (J × ι)}
  {t : J × ι → Tors} {w : J × ι → ℤ}
  {p : ∀ j : J, Packet (atRow t j) (atRow w j)}

lemma eval_range (x : G.Power P) (A : Finset Tors) {H : Line M.sp}
    {a : PacketTensor p ⟶ᵥ testVB t w H} (ha : Multiplies p a) :
    (pointTensor (Y := fun _ => W) (fun j => (p j).ev G A)).range =
      (P.ev t w H A).map (P.F.hom a).range := by
  let e := x.iso fun j => .ofVB (p j).U
  let μ := pointTensor (Y := fun _ => W) (fun j => (p j).ev G A)
  have sq : P.ev t w H A ∘ₒ P.F.hom a = μ ∘ₒ e.hom := by
    refine Obj.Hom.ext fun z => funext fun r => ?_
    have h := x.gauges_nat (walk t w r) (fun j => (p j).read r)
      ((readVB t w H r).comp a) (ha r)
    rw [LexMod.hom_comp] at h
    exact DFunLike.congr_fun h z
  rw [← Obj.Hom.range_comp, sq, Obj.Hom.range_comp,
    Obj.Hom.range_eq_top.mpr e.bijective.surjective]
  rfl

omit [C.Tensor] in
lemma spectator {t : ι → Tors} {w : ι → ℤ} (hw : w = 0)
    (G : Gauge W ι) (A : Finset Tors) :
    ∃ p : Packet t w, p.Valid 0 ∧ ∀ r, Surjective (Obj.eval _ r ∘ₒ p.ev G A) := by
  subst w
  have e (r : Tors) : taut t = taut (walk t 0 r) := by
    simp
  refine ⟨⟨(taut t).vb, fun r => lineCast _ _⟩, ?_, ?_⟩
  · intro y x
    rw [fiber_testLine, track_const, pair_const, add_zero]
    simp_rw [fib_lineCast (e _)]
    exact ΓOn.const _ _
  · intro r
    exact (G.gauge _).surjective.comp (G.lineCastIso (e r)).surjective

open HeckeWeil.AR in
omit [C.Tensor] in
lemma bij [C.Strict] {X Y : C.Obj} (f : X ⟶ₒ Y) (hv : X.vol = Y.vol)
    (h : f.range = ⊤) : Bijective f := by
  have h0 : len f.ker = 0 := by
    have g := f.len_map ⊤
    rw [Obj.Hom.map_top, h, gap, top_inf_eq] at g
    change Y.vol = X.vol - len f.ker at g
    rw [hv] at g
    exact (sub_eq_self.mp g.symm)
  exact ⟨Obj.Hom.ker_eq_bot.mp (eq_of_len_eq bot_le (by rw [h0]; simp)).symm,
    Obj.Hom.range_eq_top.mp h⟩

variable [GaugeAPI]

/-- Propagate high-degree interpolation to a direction supported on one row. -/
lemma high [C.Strict] (x : G.Power P) (hp : P.F.Exact) (i : J)
    (ha : G.HighMDS (atRow w i)) (hb : ∀ j ≠ i, atRow w j = 0) :
    P.HighMDS w := by
  classical
  filter_upwards [ha, eventually_gt_atTop (0 : ℤ)] with d h1 hd
  intro t H h A hA
  let L (j) := if j = i then H else 0
  have sumL : ∑ j, L j = H := by simp [L]
  have rows (j) :
      ∃ p : Packet (atRow t j) (atRow w j), p.Valid (L j) ∧
        (j = i → Surjective (p.ev G A)) ∧
        (j ≠ i → ∀ r, Surjective (Obj.eval _ r ∘ₒ p.ev G A)) := by
    unfold L; split
    next e =>
      subst j
      exact ⟨Packet.test _ _ H, Packet.test_valid h.deg' hd _ _,
        fun _ => (h1 _ _ h A hA).2, fun hne => (hne rfl).elim⟩
    next e =>
      obtain ⟨p,hp,hq⟩ := spectator (t := atRow t j) (hb j e) G A
      exact ⟨p,hp,fun he => (e he).elim,fun _ => hq⟩
  choose p valid active others using rows
  apply bij
  · rw [Gauge.vol_testVB hp h.deg' hd, ← hA]
    simp [Stage.copies, Obj.vol_pi, mul_comm]
  · obtain ⟨a,ha⟩ := exists_multiplies (t := t) (w := w) p valid
      (by rw [sumL]; exact h.deg') hd
    have surj := pointTensor_surjective (Y := fun _ => W) _ i (active i rfl) others
    rw [← Obj.Hom.range_eq_top, eval_range x A ha] at surj
    rw [← sumL]
    exact top_unique (surj ▸ Obj.Hom.map_le_range ..)

variable [Nonempty J] [Curve.CubeAPI]

section
variable [Curve.ThetaAPI] [CurveRR] [Basic] [FibAPI]

/-- The word code is the row codes' pointwise tensor. -/
lemma code_sum (x : G.Power P) (hp : P.F.Exact) (t : J × ι → Tors) (w : J × ι → ℤ)
    {H : J → Line M.sp} {d : J → ℤ} (h : ∀ j, Deg' (H j) (d j)) (hd : ∀ j, 3 ≤ d j)
    (A : Finset Tors) :
    P.code t w (∑ j, H j) A =
      pointCut (fun j => G.code (atRow t j) (atRow w j) (H j) A) := by
  obtain ⟨a,ha,sa⟩ := test_multiplies t w h hd
  have hr := eval_range x A ha
  rw [range_pointTensor, Obj.Hom.range_eq_top.mpr (hp.hom_surj sa)] at hr
  exact hr.symm

end

omit [GaugeAPI] in
lemma split_high (J : Type) [Fintype J] [Nonempty J] (b : ℤ) :
    ∀ᶠ D in atTop, ∀ L, Deg L D →
      ∃ (H : J → Line M.sp) (d : J → ℤ), (∀ j, Deg (H j) (d j)) ∧
        L = ∑ j, H j ∧
        D = ∑ j, d j ∧
        ∀ j, b ≤ d j := by
  classical
  let A : Line M.sp := b • θ .id
  let a := ∑ _ : J, b
  let S := ∑ _ : J, A
  have hA : Deg A b := .standard b
  have hS : Deg S a := .sum _ (fun _ _ => hA)
  obtain ⟨i⟩ := ‹Nonempty J›
  filter_upwards [eventually_ge_atTop a] with D hD
  intro L h
  refine ⟨fun j => A + if j = i then L - S else 0,
    fun j => b + if j = i then D - a else 0, fun j => ?_, ?_, ?_, fun j => ?_⟩
  · apply hA.add
    split
    · exact h.sub hS
    · exact .zero
  · rw [Finset.sum_add_distrib]
    simp [S]
  · rw [Finset.sum_add_distrib]
    simp [a]
  · dsimp only; split <;> omega

variable [Curve.ThetaAPI] [CurveRR] [Basic] [FibAPI]
  [C.Strict] {C₀ : ℕ → Stage} [∀ n, (C₀ n).Tensor] [∀ n, (C₀ n).Strict]
  {W₀ : ∀ n, (C₀ n).Obj}
  {k : C.Scalars Kalg} {k₀ : ∀ n, (C₀ n).Scalars Kalg} {u : Ultrafilter ℕ}
  {ℓ : Type} [Finite ℓ] {e : ℓ → W.End} {O : Offset ι ℓ}
  {g : GrLim W₀ W} {G₀ : ∀ n, Gauge (W₀ n) ι}
  {P₀ : ∀ n, Gauge (Obj.tensor (fun _ : J => W₀ n)) (J × ι)}
  {s : GrLim (fun n => Obj.tensor (fun _ : J => W₀ n)) (Obj.tensor (fun _ : J => W))}

lemma matches_power
    (hm : G.Matched k k₀ u g G₀ O e)
    (hw : P.Matched k k₀ u s P₀ (O.power J) (tensorProj J e))
    (x : G.Power P) (x₀ : ∀ n, (G₀ n).Power (P₀ n))
    (ht : g.Tensor J s)
    (rows : ∀ j, G.Matches g G₀ O e (atRow w j)) :
    P.Matches s P₀ (O.power J) (tensorProj J e) w := by
  -- Single high threshold for all row directions and all labels.
  obtain ⟨b,hb⟩ : ∃ b : ℤ, ∀ d ≥ b, 3 ≤ d ∧
      (∀ j l, 3 ≤ d + O.slope l (atRow w j)) ∧
      ∀ j t H, Deg H d → ∀ A, O.Large (atRow w j) d A →
        G.Agree g G₀ O e t (atRow w j) H A := by
    apply eventually_atTop.mp
    exact (eventually_ge_atTop 3).and ((eventually_all.mpr fun j => eventually_all.mpr
      fun l => (eventually_ge_atTop _).mono (fun _ h => sub_le_iff_le_add.mp h)).and
        (eventually_all.mpr rows))
  filter_upwards [split_high J b, (O.power J).eventually_positive w] with D split pos
  intro t L hL A hA
  obtain ⟨H,d,h,rfl,rfl,le⟩ := split _ hL
  have hd (j) := (hb _ (le j)).1
  have hq (j l) := (hb _ (le j)).2.1 j l
  have large (j) : O.Large (atRow w j) (d j) A := by
    constructor
    · exact lt_of_le_of_lt (Finset.single_le_sum
        (fun i _ => le_trans (by decide) (hd i)) (Finset.mem_univ j)) hA.1
    intro l
    have ha := hA.2 (fun _ => l)
    rw [Offset.power_slope, ← Finset.sum_add_distrib] at ha
    exact lt_of_le_of_lt (Finset.single_le_sum (f := fun i => d i + O.slope l (atRow w i))
      (fun i _ => le_trans (by decide) (hq i l)) (Finset.mem_univ j)) ha
  have agree (j) := (hb _ (le j)).2.2 j (atRow t j) _ (h j) A (large j)

  -- Grading the initial product gives at least the product of row gradings.
  have gr : pointCut (fun j => g.code G₀ (atRow t j) (atRow w j) (H j) A)
      ≤ s.code P₀ t w (∑ j, H j) A := by
    unfold GrLim.code
    simp_rw [fun n => code_sum (x₀ n) (hw.initial n).exact t w
      (fun j => (h j).deg') hd A]
    exact ht.pointCut_le _

  -- Compute final product for each label and compare. Conclude by lengths.
  refine hw.squeeze hL pos hA (fun l => hL.add (hw.valid l t w)) (fun l => ?_)
  rw [Offset.power_on, ← Finset.sum_add_distrib,
    code_sum x hw.good.exact t w (fun j =>
      ((h j).add (hm.valid (l j) _ _)).deg') (fun j => hq j (l j)) A,
    tensorProj, map_pointCut]
  refine le_trans (pointCut_mono fun j => ?_) gr
  rw [← agree j (l j)]
  exact hm.stable (l j) _

end OAI.NumberTheory.BSD.C11.WordTensor

namespace OAI.NumberTheory.BSD.C11

open AuxGeom AG

public theorem wordMatching [GaugeAPI] [PowerAPI] [Curve.CubeAPI] [Curve.ThetaAPI]
    [CurveRR] [Basic] [FibAPI] :
    WordMatching where
  word hl x x₀ hp hp₀ hs ht he := by
    have hm : Gauge.Matched _ _ _ _ _ _ _ _ :=
      { good := hp
        initial := hp₀
        grGood := hs
        valid := PowerAPI.valid hl.valid _
        diag := PowerAPI.diag hl.diag _
        centered := PowerAPI.centered hl.centered _
        stable := he
        acts := fun l => PowerAPI.acts x (fun j => hl.acts (l j)) }
    exact
      { hm with
        matches_dir := fun _ rows => WordTensor.matches_power hl.toMatched hm x x₀ ht
          (fun j => hl.matches_dir _ (rows j))
        high := fun _ j h => WordTensor.high x hp.exact j (hl.high _ h) }

end OAI.NumberTheory.BSD.C11
