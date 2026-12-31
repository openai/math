module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Bench
public import OAI.NumberTheory.Langlands.Law.Join
public import OAI.NumberTheory.Langlands.LawEnvelope
import OAI.NumberTheory.Langlands.Law.Joint
import OAI.NumberTheory.Langlands.Collage.Arrow
import OAI.NumberTheory.Langlands.ActionA.Orbit
import OAI.NumberTheory.Langlands.LawKernel
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.AFExact

/-!
# Admissible benches form a club

If the coefficient extension j : A ⟶ K is arrow-cofinal, K-benches
admissible over A form a club for P4. We can still join (restrict to
A, join, then take K-envelope). Use a joining of arrow diagrams:
* monic versus identity; forcing the source-component iso by purity;
* zero X→X versus zero X→Y when X,Y have equal length; forcing
  both components iso.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Admits

open scoped Ac
open Law ActionA Collage.Arrow

variable {A K C : Ac.{0}} [Tensor A] [Abel A] [Measured A] [TensorMeasured A]
  [Tensor K] [Abel K] [Measured K]

def pp {D : Ac.{0}} [Abel D] [Measured D]
    (F : AF C D) {X Y Z : C} (f : Mor X Y) (g : Mor Z Y) : ℝ :=
  (len _).sb ((F.map f).pull (F.map g).range)

omit [Abel A] [Measured A] [TensorMeasured A] in
theorem pull_pp {D : Ac.{0}} [Abel D] [Measured D] (T : ActionA D A)
    (F : AF C D) {X Y Z : C} (f : Mor X Y) (g : Mor Z Y) :
    (T.law.pull F).ppLen f g = pp F f g := by
  rw [pp, Length.pull_range, TLaw.ppLen, TLaw.pull_mass, TLaw.pull_rk, TLaw.pull_rk,
    T.law_mass, T.law_rk, T.law_rk, ← F.bipIso_desc, Length.rk_epic_seq _ (F.bipIso _ _).inv_epic]

variable {j : TFun A K} {P : Bench K}

theorem joint [TensorMeasured K] [EnvelopeAPI]
    (hj : j.ArrowCofinal) (join : JoinPrinciple A)
    (hp : Admits j P) {S : ActionA C K} (F G : ModFun S P.S) :
    ∃ (Q : Bench K), Admits j Q ∧ ∃ (a b : BExt P Q)
      (t : AT (F.toAF.seq a.toAF) (G.toAF.seq b.toAF)),
      ∀ X, len _ (F X) = len _ (G X) →
        (∀ u : K, ∀ {Y Z : C} (f : Mor (S X u) Y) (g : Mor Z Y),
          pp F.toAF f g ≤ pp G.toAF f g) →
        (t.app X).IsIso := by
  have hc := IsRealizable.compatible hp
  obtain ⟨J,good,coh⟩ := Collage.exists_good F G
  obtain ⟨R,h⟩ := join (good.restrict j) hc hc
  change TLaw J.cat A at R
  have hR : Compatible (J.action.restrict j) R := h.compatible
  obtain ⟨D,_,_,T,i,w,meas,c⟩ := hR.envelopeRestrict hj
  let Q : Bench K := ⟨D,T,c (coh P.coherent P.coherent),meas⟩
  have sa := scales_of_pull_law ((J.left.seq i).restrict j)
    ((congrArg (·.pull J.left.toAF) w.pull).trans h.left)
  have sb := scales_of_pull_law ((J.right.seq i).restrict j)
    ((congrArg (·.pull J.right.toAF) w.pull).trans h.right)
  let a : BExt P Q := ⟨J.left.seq i,sa⟩
  let b : BExt P Q := ⟨J.right.seq i,sb⟩
  refine ⟨Q,w.realizable,a,b,J.bridge.toAT.post i.toAF, ?_⟩
  intro X he hp
  apply iso_of_kernel
  · exact (a.scales.len_eq _).trans (he.trans (b.scales.len_eq _).symm)
  have hh : R.nullity (J.edge X) ≤ 0 := by
    apply (h.optimal X 0).mpr
    intro u _ Y Z f g
    rw [zero_mul, add_zero, pull_pp, pull_pp]
    exact hp (j u) f g
  erw [TLaw.nullity, ← w.mass, ← w.rk,
    ← (len D).ker_add_rk (i.map (J.edge X)), add_sub_cancel_right] at hh
  exact hh

variable (P : Bench K)
abbrev L (X : P.H) : ModFun (regular K) P.S := P.S.orbitLeft P.coherent X

def τ {X Y : P.H} (m : Mor X Y) : ModTrans (L P X) (L P Y) where
  toAT := P.S.leftAT m
  natural_move := by
    intro u v
    simpa using! P.S.assoc_nat m (aid u) (aid v)

def fold (X : P.H) : ModFun (act (regular K)) P.S :=
  (evalMod (ModTrans.id (ModFun.id _))).seq (L P X)

omit [Tensor K] [Measured K] in
/-- Monic-component ATs between exact functors reflect positivity. -/
theorem reflect {D : Ac.{0}} [Abel D] {F G : AF K D}
    (h : F.Exact) (k : G.Exact) (t : AT F G) (ht : ∀ u, (t.app u).Monic)
    {u v w : K} (f : Mor u v) (g : Mor w v) (x)
    (hx : t.app u x ∈ (G.map f).pull (G.map g).range) :
    x ∈ (F.map f).pull (F.map g).range := by
  rw [← k.sub_range, ← k.sub_pull, k.sub_eq_ker_proj] at hx
  rw [← h.sub_range, ← h.sub_pull, h.sub_eq_ker_proj]
  change F.map _ x = 0
  apply ht
  rw [← Mor.seq_apply,t.natural,Mor.seq_apply,Mor.map_zero]
  exact hx

def toFold {X Y : P.H} (m : Mor X Y) :
    AT (evalMod (τ P m)).toAF (fold P Y).toAF :=
  Collage.glue _ _ (τ P m).toAT (AT.id _) (fun u => by
    change (τ P m).app u ≫ₐ aid _ = (τ P m).app u ≫ₐ (L P Y).map (aid u)
    rw [(L P Y).map_aid])

theorem source_bound {X Y : P.H} {m : Mor X Y} (hm : m.Monic)
    {u : K} {v w : shape K} (f : Mor (src u) v) (g : Mor w v) :
    pp (evalMod (τ P m)).toAF f g ≤ pp (fold P X).toAF f g := by
  apply Length.sb_mono
  intro x hx
  exact reflect (P.meas.left_exact X) (P.meas.left_exact Y) (τ P m).toAT
    (fun u => (P.meas.right_exact u).map_monic hm)
    ((forget K).map f) ((forget K).map g) x
    (sends_pull_range (toFold P m) f g hx)

theorem retract {D : Ac.{0}} {X Y X' Y' Z : D}
    (f : Mor X Y) (f' : Mor X' Y') (i : IsoA X' X) (j : IsoA Y' Y)
    (h : f' ≫ₐ j.hom = i.hom ≫ₐ f)
    (e : IsoA X' Z) (r : Mor Y' Z) (hr : f' ≫ₐ r = e.hom) :
    ∃ s, f ≫ₐ s = aid X := by
  refine ⟨j.inv ≫ₐ r ≫ₐ e.inv ≫ₐ i.hom, i.hom_isIso.cancel_left.mp ?_⟩
  rw [← Mor.seq_assoc, ← h, Mor.seq_assoc, IsoA.hom_inv_seq,
    ← Mor.seq_assoc f', hr, IsoA.hom_inv_seq, Mor.seq_aid]

theorem split [TensorMeasured K] [EnvelopeAPI]
    (hj : j.ArrowCofinal) (join : JoinPrinciple A)
    (hp : Admits j P) {X Y : P.H} {m : Mor X Y} (hm : m.Monic) :
    ∃ Q, Admits j Q ∧ ∃ (b : BExt P Q) (r : Mor (b Y) (b X)), b.map m ≫ₐ r = aid _ := by
  obtain ⟨Q,hq,a,b,t,k⟩ := joint hj join hp (evalMod (τ P m)) (fold P X)
  let u := tUnit K
  let e := (k (src u) rfl (fun _ _ _ f g => source_bound P hm f g)).iso
  refine ⟨Q,hq,a,retract _ (a.map (P.S.map m (aid u)))
    (a.iso (P.S.unit X)) (a.iso (P.S.unit Y)) ?_ e (t.app (tgt u)) ?_⟩
  · simp only [u, AF.iso, ← a.map_seq, P.S.unit_nat]
  · apply (t.natural (arrow u)).trans
    change t.app (src u) ≫ₐ b.map ((L P X).map (aid u)) = t.app (src u)
    erw [(L P X).map_aid,b.map_aid,Mor.seq_aid]

def null {U : ActionA C K} (F G : ModFun (regular K) U) : ModTrans F G where
  toAT := 0
  natural_move x y := by
    change (U.right y).map 0 ≫ₐ (G.move x y).hom = _
    simp

def neutral (K : Ac.{0}) [Tensor K] : ModFun (act (regular K)) (regular K) :=
  evalMod (null (ModFun.id _) (ModFun.id _))

def flat (X : P.H) := (neutral K).seq (L P X)

def duo (X Y : P.H) := evalMod (null (L P X) (L P Y))

def flatDuo (X Y Z : P.H)
    (l : AT (L P Z).toAF (L P X).toAF)
    (r : AT (L P Z).toAF (L P Y).toAF) :
    AT (flat P Z).toAF (duo P X Y).toAF :=
  Collage.glue _ _ l r (fun u => by
    change (L P Z).map (0 : Mor u u) ≫ₐ r.app u = l.app u ≫ₐ 0
    rw [(L P Z).map_zero, Mor.zero_seq, Mor.seq_zero])

theorem flat_pp (X : P.H) {u v w} (f : Mor u v) (g : Mor w v) :
    pp (flat P X).toAF f g = len _ X * pp (neutral K).toAF f g := by
  unfold pp
  rw [← (P.meas.left_scales X).sb_mul, (P.meas.left_exact X).sub_pull,
      (P.meas.left_exact X).sub_range]
  rfl

theorem duo_src (X Y : P.H) {u : K} {v w} (f : Mor (src u) v) (g : Mor w v) :
    pp (flat P X).toAF f g ≤ pp (duo P X Y).toAF f g := by
  apply Length.sb_mono
  intro x hx
  rw [← Mor.aid_apply x]
  exact sends_pull_range (flatDuo P X Y X (AT.id _) 0) f g hx

theorem duo_tgt (X Y : P.H) (h : len _ X = len _ Y)
    {u : K} {v w} (f : Mor (tgt u) v) (g : Mor w v) :
    pp (flat P X).toAF f g ≤ pp (duo P X Y).toAF f g := by
  rw [flat_pp,h, ← flat_pp]
  apply Length.sb_mono
  intro x hx
  rw [← Mor.aid_apply x]
  exact sends_pull_range (flatDuo P X Y Y 0 (AT.id _)) f g hx

public theorem club [TensorMeasured K] [EnvelopeAPI]
    (hj : j.ArrowCofinal) (join : JoinPrinciple A) : Law.Club (Admits j) where
  split hp := split _ hj join hp
  iso {P} hp {X Y} h := by
    obtain ⟨Q,hq,a,b,t,k⟩ := joint hj join hp (flat P X) (duo P X Y)
    let u := tUnit K
    let l := (k (src u) rfl (fun _ _ _ f g => duo_src P X Y f g)).iso
    have e : len _ (P.S X u) = len _ (P.S Y u) := by rw [P.meas.len_mul,P.meas.len_mul,h]
    let r := (k (tgt u) e (fun _ _ _ f g => duo_tgt P X Y h f g)).iso
    exact ⟨Q,hq,b,⟨(b.iso (P.S.unit X)).symm.trans
      (l.symm.trans (r.trans (b.iso (P.S.unit Y))))⟩⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Admits
