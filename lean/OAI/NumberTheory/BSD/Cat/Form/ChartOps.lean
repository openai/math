module

public import OAI.NumberTheory.BSD.Cat.Form.ChartBase
import OAI.NumberTheory.BSD.Cat.Exact

/-!
# Graph rules: operations

Pairing of two arrows out of x: apply supermodularity to their graph
cylinders in the triple product. Copairing into x: apply to two sparse
graphs (insert zero). The degree of each cylinder is known using only
*root* reassociation and swap (these suffice for cycles of the three
summands; to reverse a graph cylinder we also use swap of an isolated
pair). Thus we get pairing and copairing at sum of prices, hence binary
direct sum. Composition follows using the image inequality for a direct
sum on a graph. Negatives follow from the addition kernel.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage Obj Function
open scoped ENNReal

namespace OAI.NumberTheory.BSD.Chart

variable {G : Stage} [G.Full] {P : Palette G}

section
variable (D : Chart P) (x y z : P.Expr)

/-- Reassociation for paired degrees, under elementwise correspondence. -/
lemma paired_assoc
    (L : (P.obj (P.pair x y) ×ₒ P.obj z).Cut)
    (R : (P.obj x ×ₒ P.obj (P.pair y z)).Cut)
    (h : ∀ a b c,
      ((P.pairIso x y).symm (a,b), c) ∈ L ↔ (a, (P.pairIso y z).symm (b,c)) ∈ R) :
    (D.paired (P.pair x y) z).extd L = (D.paired x (P.pair y z)).extd R := by
  simp only [paired, Degree.extd_pull, ← D.assoc]

  congr 1
  ext p
  obtain ⟨p,rfl⟩ := (P.assocIso x y z).surjective p
  obtain ⟨⟨q,c⟩,rfl⟩ := (P.pairIso _ _).symm.surjective p
  obtain ⟨⟨a,b⟩,rfl⟩ := (P.pairIso x y).symm.surjective q
  rw [Iso.apply_mem_cut, Iso.apply_mem_cut]
  simpa [Palette.assocIso] using h a b c

lemma cylinder12 (R : (P.obj x ×ₒ P.obj (P.pair y z)).Cut)
    (S : (P.obj x ×ₒ P.obj y).Cut) (W : (P.obj z).Cut)
    (h : ∀ a b c, (a,(P.pairIso y z).symm (b,c)) ∈ R ↔ (a,b) ∈ S ∧ c ∈ W) :
    (D.paired x (P.pair y z)).extd R = (D.paired x y).extd S + (D.d z).extd W := by
  rw [← D.paired_assoc _ _ _ (((P.pairIso x y).symm.cut S).prod W) R, D.paired_prod]
  · rfl
  · intro a b c
    rw [Cut.mem_prod, Iso.apply_mem_cut, h]

lemma cylinder13 (R : (P.obj x ×ₒ P.obj (P.pair y z)).Cut)
    (S : (P.obj x ×ₒ P.obj z).Cut) (V : (P.obj y).Cut)
    (h : ∀ a b c, (a,(P.pairIso y z).symm (b,c)) ∈ R ↔ (a,c) ∈ S ∧ b ∈ V) :
    (D.paired x (P.pair y z)).extd R = (D.paired x z).extd S + (D.d y).extd V := by
  rw [← D.paired_swap _ _ R, ← D.paired_swap _ _ S,
      D.paired_assoc y z x _ (V.prod ((P.pairIso z x).symm.cut ((prodComm ..).cut S))),
      D.paired_prod, add_comm]
  · rfl
  · intro b c a
    rw [Cut.mem_prod, Iso.apply_mem_cut]
    rw [Iso.mem_cut, Iso.mem_cut, prodComm_symm, prodComm_symm, prodComm_apply, prodComm_apply,
        h, and_comm]

lemma paired_top :
    (D.paired x y).extd ⊤ = (D.d x).extd ⊤ + (D.d y).extd ⊤ := by
  rw [← D.paired_prod, Cut.prod_top_top]

lemma graph_lift (f : P.obj x ⟶ₒ P.obj y) (g : P.obj x ⟶ₒ P.obj z) :
    (D.paired x y).extd f.graph + (D.paired x z).extd g.graph ≤
      (D.paired x (P.pair y z)).extd (P.lift y z f g).graph + (D.d x).extd ⊤ := by
  let F := ((P.obj x).id.prodMap (P.fst y z)).comap f.graph
  let H := ((P.obj x).id.prodMap (P.snd y z)).comap g.graph
  let i := (P.pairIso y z).symm
  have mF a b c : (a, i (b,c)) ∈ F ↔ f a = b := by
    change f a = (P.pairIso y z (i (b,c))).1 ↔ _
    simp [i]
  have mH a b c : (a, i (b,c)) ∈ H ↔ g a = c := by
    change g a = (P.pairIso y z (i (b,c))).2 ↔ _
    simp [i]
  have ei : F ⊓ H = (P.lift y z f g).graph := by
    ext ⟨a,p⟩
    obtain ⟨⟨b,c⟩,rfl⟩ := i.surjective p
    rw [Cut.mem_inf, mF, mH, Hom.mem_graph]
    change _ ↔ i (f a, g a) = i (b,c)
    rw [i.injective.eq_iff, Prod.mk.injEq]
  have es : F ⊔ H = ⊤ := by
    apply top_unique
    rintro ⟨a,p⟩ -
    obtain ⟨⟨b,c⟩,rfl⟩ := i.surjective p
    refine Cut.mem_sup.mpr ⟨(a, i (f a,c)), (mF ..).mpr rfl,
      (0, i (b - f a,0)), (mH ..).mpr (map_zero _), ?_⟩
    refine Prod.ext (add_zero _) ?_
    change i _ + i _ = i _
    rw [← map_add]
    exact congrArg i (Prod.ext (add_sub_cancel ..) (add_zero _))
  have dF := D.cylinder12 x y z F f.graph ⊤ (fun a b c => (mF a b c).trans (by rw [Hom.mem_graph]; simp))
  have dH := D.cylinder13 x y z H g.graph ⊤ (fun a b c => (mH a b c).trans (by rw [Hom.mem_graph]; simp))
  have h := (D.paired x (P.pair y z)).supermod_extd F H
  rw [ei, es, dF, dH, D.paired_top, D.extd_pair_top,
      add_add_add_comm, add_comm ((D.d z).extd ⊤) ((D.d y).extd ⊤),
      ← add_assoc _ ((D.d x).extd ⊤)] at h
  exact WithBot.le_of_add_le_add_right (by simp) h

lemma graph_desc (f : P.obj y ⟶ₒ P.obj x) (g : P.obj z ⟶ₒ P.obj x) :
    (D.paired y x).extd f.graph + (D.paired z x).extd g.graph ≤
      (D.paired (P.pair y z) x).extd (P.desc y z f g).graph := by
  let R := (prodComm ..).cut (P.desc y z f g).graph
  let F := R ⊓ ((P.snd y z).comp (snd ..)).ker
  let H := R ⊓ ((P.fst y z).comp (snd ..)).ker
  let i := (P.pairIso y z).symm
  have mR a b c : (a,i (b,c)) ∈ R ↔ f b + g c = a := by
    rw [Iso.mem_cut, prodComm_symm, prodComm_apply, Hom.mem_graph]
    simp [Palette.desc, i]
  have mF a b c : (a,i (b,c)) ∈ F ↔ f b = a ∧ c = 0 := by
    rw [Cut.mem_inf, mR, Hom.mem_ker, Hom.comp_apply, snd_apply]
    simp only [Palette.snd, Hom.comp_apply, Iso.hom_apply, i, Iso.apply_symm_apply, snd_apply]
    exact and_congr_left fun hc => by rw [hc, map_zero, add_zero]
  have mH a b c : (a,i (b,c)) ∈ H ↔ g c = a ∧ b = 0 := by
    rw [Cut.mem_inf, mR, Hom.mem_ker, Hom.comp_apply, snd_apply]
    simp only [Palette.fst, Hom.comp_apply, Iso.hom_apply, i, Iso.apply_symm_apply, fst_apply]
    exact and_congr_left fun hb => by rw [hb, map_zero, zero_add]
  have ei : F ⊓ H = ⊥ := by
    apply bot_unique
    rintro ⟨a,p⟩
    obtain ⟨⟨b,c⟩,rfl⟩ := i.surjective p
    rw [Cut.mem_inf, mF, mH, Cut.mem_bot]
    rintro ⟨⟨rfl,rfl⟩, _, rfl⟩
    exact Prod.ext (map_zero f) (map_zero i)
  have es : F ⊔ H = R := by
    refine le_antisymm (sup_le inf_le_left inf_le_left) ?_
    rintro ⟨a,p⟩
    obtain ⟨⟨b,c⟩,rfl⟩ := i.surjective p
    rw [mR]
    rintro rfl
    refine Cut.mem_sup.mpr ⟨(f b, i (b,0)), (mF ..).mpr ⟨rfl,rfl⟩,
      (g c, i (0,c)), (mH ..).mpr ⟨rfl,rfl⟩, Prod.ext rfl ?_⟩
    change i _ + i _ = i _
    rw [← map_add]
    exact congrArg i (Prod.ext (add_zero _) (zero_add _))
  have dF := D.cylinder12 x y z F ((prodComm ..).cut f.graph) ⊥ (by
    intro a b c
    rw [mF, Iso.mem_cut, prodComm_symm, prodComm_apply, Hom.mem_graph, Cut.mem_bot])
  have dH := D.cylinder13 x y z H ((prodComm ..).cut g.graph) ⊥ (by
    intro a b c
    rw [mH, Iso.mem_cut, prodComm_symm, prodComm_apply, Hom.mem_graph, Cut.mem_bot])
  have h := (D.paired x (P.pair y z)).supermod_extd F H
  rw [ei, es, dF, dH] at h
  simpa only [R, D.paired_swap, Degree.extd_bot, add_zero, zero_add] using h

end

/-! ### The price rules -/

variable {D : Chart P} {x y z x' y' : P.Expr} {k l : ℝ}

lemma Paid.lift {f : P.obj x ⟶ₒ P.obj y} {g : P.obj x ⟶ₒ P.obj z}
    (hf : D.Paid x y f k) (hg : D.Paid x z g l) :
    D.Paid x (P.pair y z) (P.lift y z f g) (k + l) := by
  apply WithBot.le_of_add_le_add_right (z := (D.d x).extd ⊤) (by simp)
  refine le_trans (add_le_add hf hg) ?_
  rw [add_add_add_comm, WithBot.coe_add, add_right_comm _ _ ((D.d x).extd ⊤)]
  exact add_le_add (D.graph_lift ..) le_rfl

lemma Paid.desc {f : P.obj x ⟶ₒ P.obj z} {g : P.obj y ⟶ₒ P.obj z}
    (hf : D.Paid x z f k) (hg : D.Paid y z g l) :
    D.Paid (P.pair x y) z (P.desc x y f g) (k + l) := by
  rw [Paid, D.extd_pair_top, WithBot.coe_add]
  refine le_trans (add_le_add hf hg) ?_
  rw [add_add_add_comm]
  exact add_le_add (D.graph_desc ..) le_rfl

lemma Paid.pairMap {f : P.obj x ⟶ₒ P.obj x'} {g : P.obj y ⟶ₒ P.obj y'}
    (hf : D.Paid x x' f k) (hg : D.Paid y y' g l) :
    D.Paid (P.pair x y) (P.pair x' y') (P.pairMap x y x' y' f g) (k + l) := by
  have e : P.pairMap x y x' y' f g =
      P.lift x' y' (P.desc x y f 0) (P.desc x y 0 g) := by
    ext
    simp [Palette.pairMap, Palette.lift, Palette.desc]
  rw [e]
  simpa only [add_zero, zero_add] using
    (hf.desc (D.integral_zero y x').paid).lift ((D.integral_zero x y').paid.desc hg)

/-- Image rule in strict product coordinates when restriction injective. -/
lemma paid_image_pairMap {f : P.obj x ⟶ₒ P.obj x'} {g : P.obj y ⟶ₒ P.obj y'}
    (h : D.Paid (P.pair x y) (P.pair x' y') (P.pairMap x y x' y' f g) k)
    (R : (P.obj x ×ₒ P.obj y).Cut) (hR : R ⊓ (f.prodMap g).ker = ⊥) :
    (D.paired x y).extd R ≤
      (D.paired x' y').extd ((f.prodMap g).map R) + k := by
  let i := (P.pairIso x y).symm
  let j := (P.pairIso x' y').symm
  let m := P.pairMap x y x' y' f g
  have e : m.comp i.hom = j.hom.comp (f.prodMap g) := by
    ext
    simp [m, Palette.pairMap, i, j]
  have emap : m.map (i.cut R) = j.cut ((f.prodMap g).map R) := by
    rw [Iso.cut_eq_map, ← Hom.comp_map, e, Hom.comp_map]
    rfl
  have ek : i.cut R ⊓ m.ker = ⊥ := by
    rw [Iso.cut_eq_map, ← Hom.map_inf_comap, ← Hom.ker_comp, e, Hom.ker_comp,
      Iso.ker_hom, Hom.comap_bot, hR, Hom.map_bot]
  have hz := h.map_extd (i.cut R)
  rw [ek, Degree.extd_bot, zero_add, emap] at hz
  exact hz

lemma Paid.comp {f : P.obj x ⟶ₒ P.obj y} {g : P.obj y ⟶ₒ P.obj z}
    (hg : D.Paid y z g k) (hf : D.Paid x y f l) :
    D.Paid x z (g.comp f) (k + l) := by
  let m := (P.obj x).id.prodMap g
  have em : m.map f.graph = (g.comp f).graph := by
    ext ⟨a,b⟩
    rw [Hom.mem_map, Hom.mem_graph, Hom.comp_apply]
    constructor
    · rintro ⟨⟨u,v⟩, huv, e⟩
      change f u = v at huv
      change (u,g v) = (a,b) at e
      subst v
      cases e
      rfl
    · intro h
      exact ⟨(a,f a), rfl, Prod.ext rfl h⟩
  have hi : f.graph ⊓ m.ker = ⊥ := by
    apply bot_unique
    rintro ⟨a,b⟩ ⟨hab,h⟩
    have ha : a = 0 := congrArg Prod.fst (Hom.mem_ker.mp h)
    subst a
    exact Prod.ext rfl ((Hom.mem_graph.mp hab).symm.trans (map_zero f))
  have h := paid_image_pairMap ((D.integral_id x).paid.pairMap hg) f.graph hi
  rw [em, zero_add] at h
  rw [Paid, WithBot.coe_add, ← add_assoc]
  exact le_trans hf (add_le_add h le_rfl)

lemma Integral.comp_paid {f : P.obj x ⟶ₒ P.obj y} {g : P.obj y ⟶ₒ P.obj z}
    (hg : D.Integral y z g) (hf : D.Paid x y f l) :
    D.Paid x z (g.comp f) l :=
  (hg.paid.comp hf).mono (zero_add l).le

lemma Paid.comp_integral {f : P.obj x ⟶ₒ P.obj y} {g : P.obj y ⟶ₒ P.obj z}
    (hg : D.Paid y z g k) (hf : D.Integral x y f) :
    D.Paid x z (g.comp f) k :=
  (hg.comp hf.paid).mono (add_zero k).le

lemma Integral.comp {f : P.obj x ⟶ₒ P.obj y} {g : P.obj y ⟶ₒ P.obj z}
    (hg : D.Integral y z g) (hf : D.Integral x y f) :
    D.Integral x z (g.comp f) :=
  (hg.comp_paid hf.paid).integral

lemma Integral.lift {f : P.obj x ⟶ₒ P.obj y} {g : P.obj x ⟶ₒ P.obj z}
    (hf : D.Integral x y f) (hg : D.Integral x z g) :
    D.Integral x (P.pair y z) (P.lift y z f g) :=
  ((hf.paid.lift hg.paid).mono (add_zero _).le).integral

lemma Integral.desc {f : P.obj x ⟶ₒ P.obj z} {g : P.obj y ⟶ₒ P.obj z}
    (hf : D.Integral x z f) (hg : D.Integral y z g) :
    D.Integral (P.pair x y) z (P.desc x y f g) :=
  ((hf.paid.desc hg.paid).mono (add_zero _).le).integral

lemma Integral.pairMap {f : P.obj x ⟶ₒ P.obj x'} {g : P.obj y ⟶ₒ P.obj y'}
    (hf : D.Integral x x' f) (hg : D.Integral y y' g) :
    D.Integral (P.pair x y) (P.pair x' y') (P.pairMap x y x' y' f g) :=
  ((hf.paid.pairMap hg.paid).mono (add_zero _).le).integral

section
variable (D : Chart P) (x y : P.Expr)

@[simp] lemma integral_fst : D.Integral (P.pair x y) x (P.fst x y) := by
  have e : P.fst x y = P.desc x y (P.obj x).id 0 := by
    ext
    simp [Palette.desc, Palette.fst]
  rw [e]
  exact (D.integral_id x).desc (D.integral_zero y x)

@[simp] lemma integral_snd : D.Integral (P.pair x y) y (P.snd x y) := by
  have e : P.snd x y = P.desc x y 0 (P.obj y).id := by
    ext
    simp [Palette.desc, Palette.snd]
  rw [e]
  exact (D.integral_zero x y).desc (D.integral_id y)

@[simp] lemma integral_inl : D.Integral x (P.pair x y) (P.inl x y) :=
  (D.integral_id x).lift (D.integral_zero x y)

@[simp] lemma integral_inr : D.Integral y (P.pair x y) (P.inr x y) :=
  (D.integral_zero y x).lift (D.integral_id y)

/-- Negation by estimating the kernel of addition. -/
lemma integral_neg_id : D.Integral x x (-(P.obj x).id) := by
  let f := P.desc x x (P.obj x).id (P.obj x).id
  have hf : D.Integral (P.pair x x) x f := (D.integral_id x).desc (D.integral_id x)
  have ek : f.ker = P.graph x x (-(P.obj x).id) := by
    ext p
    obtain ⟨⟨a,b⟩,rfl⟩ := (P.pairIso x x).symm.surjective p
    rw [Hom.mem_ker, Palette.graph, Iso.apply_mem_cut, Hom.mem_graph]
    simp [f, Palette.desc, neg_eq_iff_add_eq_zero]
  have er : f.range = ⊤ := Hom.range_eq_top.mpr fun a =>
    ⟨P.inl x x a, by simp [f, Palette.desc, Palette.inl]⟩
  have h := hf.le_ker_range
  rw [ek, er, D.extd_pair_top] at h
  exact (D.integral_iff_le ..).mpr (WithBot.le_of_add_le_add_right (by simp) h)

end

section
variable {f g : P.obj x ⟶ₒ P.obj y}

lemma Paid.neg (hf : D.Paid x y f k) : D.Paid x y (-f) k :=
  (D.integral_neg_id y).comp_paid hf

lemma Paid.add (hf : D.Paid x y f k) (hg : D.Paid x y g l) :
    D.Paid x y (f+g) (k+l) := by
  have e : f+g = (P.desc y y (P.obj y).id (P.obj y).id).comp (P.lift y y f g) := by
    ext
    simp [Palette.desc, Palette.lift]
  rw [e]
  exact ((D.integral_id y).desc (D.integral_id y)).comp_paid (hf.lift hg)

lemma Paid.sub (hf : D.Paid x y f k) (hg : D.Paid x y g l) :
    D.Paid x y (f-g) (k+l) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

lemma Paid.add_integral (hf : D.Paid x y f k) (hg : D.Integral x y g) :
    D.Paid x y (f+g) k :=
  (hf.add hg.paid).mono (add_zero _).le

lemma Integral.neg (hf : D.Integral x y f) : D.Integral x y (-f) :=
  hf.paid.neg.integral

lemma Integral.add (hf : D.Integral x y f) (hg : D.Integral x y g) :
    D.Integral x y (f+g) :=
  (hf.paid.add_integral hg).integral

lemma Integral.sub (hf : D.Integral x y f) (hg : D.Integral x y g) :
    D.Integral x y (f-g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

lemma Rational.neg (hf : D.Rational x y f) : D.Rational x y (-f) :=
  hf.paid.neg.rational

lemma Rational.add (hf : D.Rational x y f) (hg : D.Rational x y g) :
    D.Rational x y (f+g) :=
  (hf.paid.add hg.paid).rational

lemma Rational.sub (hf : D.Rational x y f) (hg : D.Rational x y g) :
    D.Rational x y (f-g) :=
  (hf.paid.sub hg.paid).rational

end

lemma Rational.comp {f : P.obj x ⟶ₒ P.obj y} {g : P.obj y ⟶ₒ P.obj z}
    (hg : D.Rational y z g) (hf : D.Rational x y f) :
    D.Rational x z (g.comp f) :=
  (hg.paid.comp hf.paid).rational

lemma Rational.lift {f : P.obj x ⟶ₒ P.obj y} {g : P.obj x ⟶ₒ P.obj z}
    (hf : D.Rational x y f) (hg : D.Rational x z g) :
    D.Rational x (P.pair y z) (P.lift y z f g) :=
  (hf.paid.lift hg.paid).rational

lemma Rational.desc {f : P.obj x ⟶ₒ P.obj z} {g : P.obj y ⟶ₒ P.obj z}
    (hf : D.Rational x z f) (hg : D.Rational y z g) :
    D.Rational (P.pair x y) z (P.desc x y f g) :=
  (hf.paid.desc hg.paid).rational

lemma Rational.pairMap {f : P.obj x ⟶ₒ P.obj x'} {g : P.obj y ⟶ₒ P.obj y'}
    (hf : D.Rational x x' f) (hg : D.Rational y y' g) :
    D.Rational (P.pair x y) (P.pair x' y') (P.pairMap x y x' y' f g) :=
  (hf.paid.pairMap hg.paid).rational

lemma rational_iff_paid {f : P.obj x ⟶ₒ P.obj y} :
    D.Rational x y f ↔ ∃ k, D.Paid x y f k :=
  ⟨fun h => ⟨_,h.paid⟩, fun ⟨_,h⟩ => h.rational⟩

section
variable (D : Chart P) (x y : P.Expr)

@[simp] lemma rational_id : D.Rational x x (P.obj x).id := (D.integral_id x).rational

@[simp] lemma rational_zero : D.Rational x y 0 := (D.integral_zero x y).rational

/-- Integral arrows form an additive subgroup. -/
def integralSubgroup : AddSubgroup (P.obj x ⟶ₒ P.obj y) where
  carrier := {f | D.Integral x y f}
  zero_mem' := D.integral_zero x y
  add_mem' := Integral.add
  neg_mem' := Integral.neg

/-- Rational arrows form an additive subgroup. -/
def rationalSubgroup : AddSubgroup (P.obj x ⟶ₒ P.obj y) where
  carrier := {f | D.Rational x y f}
  zero_mem' := D.rational_zero x y
  add_mem' := Rational.add
  neg_mem' := Rational.neg

@[simp] lemma mem_integralSubgroup (f) : f ∈ D.integralSubgroup x y ↔ D.Integral x y f :=
  Iff.rfl

@[simp] lemma mem_rationalSubgroup (f) : f ∈ D.rationalSubgroup x y ↔ D.Rational x y f :=
  Iff.rfl

end

section
variable {ι : Type*} {s : Finset ι} {f : ι → (P.obj x ⟶ₒ P.obj y)} {w : ι → ℝ}

lemma integral_sum (h : ∀ i ∈ s, D.Integral x y (f i)) :
    D.Integral x y (∑ i ∈ s, f i) :=
  (D.integralSubgroup x y).sum_mem h

lemma rational_sum (h : ∀ i ∈ s, D.Rational x y (f i)) :
    D.Rational x y (∑ i ∈ s, f i) :=
  (D.rationalSubgroup x y).sum_mem h

lemma paid_sum (h : ∀ i ∈ s, D.Paid x y (f i) (w i)) :
    D.Paid x y (∑ i ∈ s, f i) (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (h a (Finset.mem_insert_self ..)).add (ih (fun i hi =>
        h i (Finset.mem_insert_of_mem hi)))

end

section
variable {f : P.obj x ⟶ₒ P.obj y}

lemma Integral.zsmul (hf : D.Integral x y f) (n : ℤ) : D.Integral x y (n • f) :=
  (D.integralSubgroup x y).zsmul_mem hf n

lemma Integral.nsmul (hf : D.Integral x y f) (n : ℕ) : D.Integral x y (n • f) :=
  (D.integralSubgroup x y).nsmul_mem hf n

lemma Paid.zsmul (hf : D.Paid x y f k) (n : ℤ) : D.Paid x y (n • f) k := by
  have e : n • f = (n • (P.obj y).id).comp f := by
    ext a
    simpa using map_zsmul (evalAt a) n f
  rw [e]
  exact ((D.integral_id y).zsmul n).comp_paid hf

lemma Paid.nsmul (hf : D.Paid x y f k) (n : ℕ) : D.Paid x y (n • f) k := by
  simpa using hf.zsmul n

end

/-! ### Pole rules -/

lemma pole_le_pole {f : P.obj x ⟶ₒ P.obj y} {f' : P.obj x' ⟶ₒ P.obj y'}
    (h : ∀ k, D.Paid x' y' f' k → D.Paid x y f k) :
    D.pole x y f ≤ D.pole x' y' f' := by
  by_cases hf : D.Rational x' y' f'
  · simpa only [ENNReal.ofReal_toReal hf.pole_ne_top] using (h _ hf.paid).pole_le
  · rw [(D.pole_eq_top ..).mpr hf]; exact le_top

lemma pole_eq_pole {f : P.obj x ⟶ₒ P.obj y} {f' : P.obj x' ⟶ₒ P.obj y'}
    (h : ∀ k, D.Paid x y f k ↔ D.Paid x' y' f' k) :
    D.pole x y f = D.pole x' y' f' :=
  le_antisymm (pole_le_pole fun k => (h k).mpr) (pole_le_pole fun k => (h k).mp)

lemma pole_le_add {z' : P.Expr}
    {f : P.obj x ⟶ₒ P.obj x'} {g : P.obj y ⟶ₒ P.obj y'} {h : P.obj z ⟶ₒ P.obj z'}
    (H : ∀ k l, D.Paid x x' f k → D.Paid y y' g l → D.Paid z z' h (k+l)) :
    D.pole z z' h ≤ D.pole x x' f + D.pole y y' g := by
  by_cases hf : ¬D.Rational x x' f
  · rw [(D.pole_eq_top ..).mpr hf]; simp
  by_cases hg : ¬D.Rational y y' g
  · rw [(D.pole_eq_top ..).mpr hg]; simp
  rw [not_not] at hf hg
  have hh := (H _ _ hf.paid hg.paid).pole_le
  rwa [ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hf.pole_ne_top, ENNReal.ofReal_toReal hg.pole_ne_top] at hh

section
variable (D : Chart P) (x y z : P.Expr)

@[simp] lemma pole_id : D.pole x x (P.obj x).id = 0 := (D.integral_id x).pole_eq_zero

@[simp] lemma pole_zero : D.pole x y 0 = 0 := (D.integral_zero x y).pole_eq_zero

lemma paid_neg (f : P.obj x ⟶ₒ P.obj y) :
    D.Paid x y (-f) k ↔ D.Paid x y f k :=
  ⟨fun h => by simpa using h.neg, Paid.neg⟩

@[simp] lemma pole_neg (f : P.obj x ⟶ₒ P.obj y) : D.pole x y (-f) = D.pole x y f :=
  pole_eq_pole (fun _ => D.paid_neg x y f)

lemma pole_add_le (f g : P.obj x ⟶ₒ P.obj y) :
    D.pole x y (f+g) ≤ D.pole x y f + D.pole x y g :=
  pole_le_add (fun _ _ => Paid.add)

lemma pole_sub_le (f g : P.obj x ⟶ₒ P.obj y) :
    D.pole x y (f-g) ≤ D.pole x y f + D.pole x y g :=
  pole_le_add (fun _ _ => Paid.sub)

lemma pole_comp_le (g : P.obj y ⟶ₒ P.obj z) (f : P.obj x ⟶ₒ P.obj y) :
    D.pole x z (g.comp f) ≤ D.pole y z g + D.pole x y f :=
  pole_le_add (fun _ _ => Paid.comp)

lemma pole_lift_le (f : P.obj x ⟶ₒ P.obj y) (g : P.obj x ⟶ₒ P.obj z) :
    D.pole x (P.pair y z) (P.lift y z f g) ≤ D.pole x y f + D.pole x z g :=
  pole_le_add (fun _ _ => Paid.lift)

lemma pole_desc_le (f : P.obj x ⟶ₒ P.obj z) (g : P.obj y ⟶ₒ P.obj z) :
    D.pole (P.pair x y) z (P.desc x y f g) ≤ D.pole x z f + D.pole y z g :=
  pole_le_add (fun _ _ => Paid.desc)

lemma pole_sum_le {ι : Type*} (s : Finset ι) (f : ι → (P.obj x ⟶ₒ P.obj y)) :
    D.pole x y (∑ i ∈ s, f i) ≤ ∑ i ∈ s, D.pole x y (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (D.pole_add_le ..).trans (add_le_add le_rfl ih)

end

/-! ### Saturated monos and strict epis -/

section
variable {f : P.obj x ⟶ₒ P.obj y} {g : P.obj y ⟶ₒ P.obj z}

lemma Isom.trans {e : P.obj x ≅ₒ P.obj y} {e' : P.obj y ≅ₒ P.obj z}
    (he : D.Isom x y e) (he' : D.Isom y z e') : D.Isom x z (e.trans e') :=
  ⟨he'.hom.comp he.hom, by rw [Iso.symm_trans]; exact he.symm_hom.comp he'.symm_hom⟩

lemma SatMono.comp (hg : D.SatMono y z g) (hf : D.SatMono x y f) :
    D.SatMono x z (g.comp f) :=
  ⟨hg.integral.comp hf.integral, hg.injective.comp hf.injective,
   by rw [Hom.range_comp, hg.extd_map, ← hf.eq]⟩

lemma StrictEpi.comp (hg : D.StrictEpi y z g) (hf : D.StrictEpi x y f) :
    D.StrictEpi x z (g.comp f) :=
  ⟨hg.integral.comp hf.integral, hg.surjective.comp hf.surjective,
   by rw [Hom.ker_comp, hf.extd_comap, add_assoc, ← hg.eq, ← hf.eq]⟩

lemma SatMono.of_comp (h : D.SatMono x z (g.comp f)) (hg : D.Integral y z g)
    (hf : D.Integral x y f) : D.SatMono x y f := by
  refine hf.satMono (fun _ _ e => h.injective (congrArg g e)) ?_
  have he : f.range ⊓ g.ker = ⊥ := by
    rw [← f.map_comap, ← Hom.ker_comp, Hom.ker_eq_bot.mpr h.injective, Hom.map_bot]
  rw [h.eq, Hom.range_comp]
  simpa only [he, Degree.extd_bot, zero_add] using hg.le_ker_add f.range

lemma StrictEpi.of_comp (h : D.StrictEpi x z (g.comp f)) (hg : D.Integral y z g)
    (hf : D.Integral x y f) : D.StrictEpi y z g := by
  refine hg.strictEpi (fun c => ?_) ?_
  · obtain ⟨a,rfl⟩ := h.surjective c
    exact ⟨f a,rfl⟩
  have he : g.ker ⊔ f.range = ⊤ := by
    rw [← g.comap_map, ← Hom.range_comp, Hom.range_eq_top.mpr h.surjective, Hom.comap_top]
  have hh := hf.diamond ⊤ g.ker
  rw [top_inf_eq, ← Hom.ker_comp, Hom.map_top, he, h.eq, add_assoc, add_comm ((D.d z).extd ⊤)] at hh
  exact WithBot.le_of_add_le_add_left ((D.d x).extd_ne_bot.mpr h.integral.reg_ker) hh

end

section
variable {f : P.obj x ⟶ₒ P.obj y} {g : P.obj y ⟶ₒ P.obj x}

lemma Integral.satMono_of_split (hf : D.Integral x y f) (hg : D.Integral y x g)
    (hs : g.comp f = (P.obj x).id) : D.SatMono x y f :=
  SatMono.of_comp (by rw [hs]; exact D.satMono_id x) hg hf

lemma Integral.strictEpi_of_split (hg : D.Integral y x g) (hf : D.Integral x y f)
    (hs : g.comp f = (P.obj x).id) : D.StrictEpi y x g :=
  StrictEpi.of_comp (by rw [hs]; exact D.strictEpi_id x) hg hf

end

end OAI.NumberTheory.BSD.Chart
