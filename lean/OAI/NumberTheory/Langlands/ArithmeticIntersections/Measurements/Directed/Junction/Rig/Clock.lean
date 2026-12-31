module

public import OAI.NumberTheory.Langlands.Tensor.OnStamp
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Duel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Junction.Estimates
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Junction.Packing

/-!
# Synchronized junctions on a pricing clock

The passage from the packed finite estimate to the asymptotic clock
formulation in a kit. Uses availability of templates
and a source of bath observations (at the places being priced).
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Junction

open scoped Ac
open Real Filter Pricing

@[expose] public section

structure Rig where
  B : Ac.{0}
  [tensor : Tensor B]
  caps : Caps B

attribute [instance] Rig.tensor

namespace Rig

variable {R : Rig}

def see (C : Tensor.OnStamp (Tensor.stamp R.B)) (U : R.B) : C.cat := U

set_option backward.isDefEq.respectTransparency.types false in
structure Harness (R : Rig) (C : Tensor.OnStamp (Tensor.stamp R.B)) (k : Kit C.cat) where
  map {X Y : R.B} : Mor X Y → Mor (C := C.cat) X Y
  map_id (X : R.B) : map (aid X) = aid _
  map_add {X Y} (f g : Mor X Y) : map (f+g) = map f + map g
  map_seq {X Y Z} (f : Mor X Y) (g : Mor Y Z) : map (f ≫ₐ g) = map f ≫ₐ map g
  map_tensor {X Y Z W} (f : Mor X Y) (g : Mor Z W) : map (f ⊗ₐ g) = map f ⊗ₐ map g
  map_assoc (X Y Z) : map (tAssoc X Y Z).hom = (tAssoc _ _ _).hom
  map_braid (X Y) : map (tBraid X Y).hom = (tBraid _ _).hom
  rank_caps (X : R.B) : k.rank (see C X) = R.caps.rank X
  fits_caps (X : R.B) (s : ℝ) (hs : 0 ≤ s) :
    k.fits (see C X) s ↔ R.caps.tight X s
  free {X Y} (f : Mor X Y) : k.Free (map f)

variable {C : Tensor.OnStamp (Tensor.stamp R.B)} {k : Kit C.cat}

structure Harness.Reads (a : Harness R C k) (s : Scroll C.cat) : Prop where
  half {X Y : R.B} {q : Mor X Y} : R.caps.good q → ∀ c,
    k.rank (see C X) / 2 ≤ (s.law (.leaf (see C X) c) (.leaf (see C Y) c) (a.map q)).real {0}

end Rig
end

namespace Rig

variable {I : Type} {R : Rig}
variable {C : Tensor.OnStamp (Tensor.stamp R.B)} {k : Kit C.cat}
variable {t : Timer I} {o : Observation I C.cat}

namespace Harness

variable (a : Harness R C k) {X Y Z W : R.B}

def mapChannel :
    Channel W X Y →+ Channel (see C W) (see C X) (see C Y) :=
  AddMonoidHom.mk' (fun f => a.map f) (fun _ _ => a.map_add _ _)

lemma mapChannel_right (q : Mor X Y) (W : R.B) :
    a.mapChannel (W := W) (q ▷ₐ W) =
      (a.map q : Mor (see C X) (see C Y)) ▷ₐ see C W := by
  exact (a.map_tensor q (aid W)).trans (congrArg (a.map q ⊗ₐ ·) (a.map_id _))

lemma map_assoc_inv (X Y Z : R.B) :
    a.map (tAssoc X Y Z).inv = (tAssoc (see C X) (see C Y) (see C Z)).inv := by
  let e := tAssoc (see C X) (see C Y) (see C Z)
  have h : e.hom ≫ₐ a.map (tAssoc X Y Z).inv = aid _ := by
    erw [show e.hom = a.map (tAssoc X Y Z).hom from (a.map_assoc X Y Z).symm,
      ← a.map_seq, IsoA.hom_inv, a.map_id]
  exact e.hom_isIso.cancel_left.mp (h.trans e.hom_inv.symm)

lemma mapChannel_forward (f : Mor (X ⊗ₒ W) Z) (g : Mor Z (Y ⊗ₒ W)) :
    a.mapChannel (pair (W := W) false f g) = a.map f ≫ₐ a.map g :=
  a.map_seq f g

lemma mapChannel_reverse (f : Mor X (Z ⊗ₒ W)) (g : Mor (Z ⊗ₒ W) Y) :
    a.mapChannel (pair (W := W) true f g) =
      pair (W := see C W) (U := see C X) (M := see C Z) (V := see C Y) true
        (a.map f) (a.map g) := by
  change a.map (f ▷ₐ W ≫ₐ (tAssoc ..).hom ≫ₐ Z ◁ₐ (tBraid W W).hom ≫ₐ
    (tAssoc ..).inv ≫ₐ g ▷ₐ W) = _
  erw [a.map_seq, a.map_seq (tAssoc ..).hom, a.map_seq (Z ◁ₐ _),
    a.map_seq (tAssoc ..).inv, a.map_tensor f, a.map_tensor g, a.map_tensor (aid Z),
    a.map_assoc, a.map_assoc_inv, a.map_braid, a.map_id W, a.map_id Z]
  rfl

end Harness

abbrev shown (C : Tensor.OnStamp (Tensor.stamp R.B)) (W : I → R.B) : I → C.cat :=
  fun i => see C (W i)

theorem Harness.wire (a : Harness R C k) {W : I → R.B}
    (h : PortBounds t k (shown C W)) :
    ∃ u : ℝ, ∀ L, 0 < L → u ≤ L →
      ∀ᶠ i in t.fl, R.caps.Wire (W i) (L * t.n i) := by
  obtain ⟨r, hr⟩ := h.stable
  obtain ⟨s, hs⟩ := h.logs
  refine ⟨max r s, ?_⟩
  intro L hL h
  filter_upwards [hr, hs] with i hi hg
  change 0 < k.rank (see C (W i)) ∧ |log (k.rank (see C (W i)))| ≤ s * t.N i at hg
  rw [a.rank_caps] at hg
  obtain ⟨hr', hs'⟩ := max_le_iff.mp h
  refine ⟨hg.1, hg.2.trans (mul_le_mul_of_nonneg_right hs' (t.N_nonneg i)), ?_⟩
  exact (a.fits_caps _ _ (mul_nonneg hL.le (t.N_nonneg i))).mp
    (k.fits_mono hi (mul_le_mul_of_nonneg_right hr' (t.N_nonneg i)))

lemma Harness.tank (a : Harness R C k) {K : ℝ} (hK : 0 < K)
    {W : I → R.B} {e : I → ℝ}
    (h : ∀ᶠ i in t.fl,
      0 < R.caps.rank (W i) ∧ R.caps.tight (W i) (K * t.n i) ∧
      |log (R.caps.rank (W i)) - e i| ≤ K) :
    Healthy t k (shown C W) e := by
  refine ⟨size_iff_log.mpr ⟨K, ?_⟩, K, ?_⟩
  · filter_upwards [h] with i hi
    simpa only [shown, a.rank_caps] using And.intro hi.1 hi.2.2
  · filter_upwards [h] with i hi
    exact (a.fits_caps _ _ (mul_nonneg hK.le (t.N_nonneg i))).mpr hi.2.1

def energy (b : I → Bath R.B) : I → ℝ :=
  fun i => log (R.caps.rank (b i).U)

def initTank (C : Tensor.OnStamp (Tensor.stamp R.B)) (b : I → Bath R.B) : Tank I C.cat :=
  ⟨shown C (fun i => (b i).U), energy b⟩

def finalTank (C : Tensor.OnStamp (Tensor.stamp R.B)) (b : I → Bath R.B) : Tank I C.cat :=
  ⟨shown C (fun i => (b i).V), energy b⟩

lemma Harness.witness (a : Harness R C k) (hr : ∀ j, a.Reads (o.read j)) (ho : o.Law t k)
    {K : ℝ} (hK : 0 < K) (b : I → Bath R.B)
    (h : ∀ᶠ i in t.fl, (b i).Valid R.caps (K * t.n i)) :
    Duel.Witness t k o (initTank C b) (finalTank C b) (fun i => a.map (b i).q) where
  src := a.tank hK (W := fun i => (b i).U) (e := energy b) (
    h.mono fun i hi => ⟨hi.pos, hi.tightU, by simpa [energy] using hK.le⟩)
  tgt := a.tank hK (W := fun i => (b i).V) (e := energy b) (
    h.mono fun i hi =>
      ⟨hi.rank.symm ▸ hi.pos, hi.tightV, by simpa [energy, hi.rank] using hK.le⟩)
  balance := rfl
  free := .of_forall fun i => a.free _
  atom c := (ho.tendsto.eventually h).mono fun j hj => (hr j).half hj.good c

/-- Family of plans with bins fixed across the clock. -/
structure Schedule (W₁ W₂ : I → R.B) where
  B : Type
  [fin : Fintype B]
  atTime (i : I) : Plan B (W₁ i) (W₂ i)

attribute [instance] Schedule.fin

namespace Schedule

variable {W₁ W₂ : I → R.B} (p : Schedule W₁ W₂)

abbrev left (i) := (p.atTime i).b₁
abbrev right (i) := (p.atTime i).b

variable (C)

/-- Right stored in field a, left in field b. -/
def src : Duel.Duo I C.cat := ⟨initTank C p.right, initTank C p.left⟩
def tgt : Duel.Duo I C.cat := ⟨finalTank C p.right, finalTank C p.left⟩

def changeLeft (o : Bool) (b : p.B) : I → ℝ :=
  fun i => ((p.atTime i).r₁ o b).delta R.caps

/-- Set energy change by the left bath, then force on the right. -/
def mid (o : Bool) (b : p.B) : Duel.Duo I C.cat where
  a := ⟨shown C (fun i => ((p.atTime i).r o b).M), energy p.right - p.changeLeft o b⟩
  b := ⟨shown C (fun i => ((p.atTime i).r₁ o b).M), energy p.left + p.changeLeft o b⟩

variable {C}

abbrev label : Label I := ⟨fun i => (p.atTime i).Slack, fun _ => inferInstance⟩

variable (a : Harness R C k)

def xFirst (b : p.B) :
    Duel.XStep p.label (shown C W₂) (shown C W₁) (p.src C) (p.mid C false b) where
  emit i s := a.map (((p.atTime i).r false b).f s.1 s.2)
  take i s := a.map (((p.atTime i).r₁ false b).f s.1 s.2)

def ySecond (b : p.B) :
    Duel.YStep p.label (shown C W₂) (shown C W₁) (p.mid C false b) (p.tgt C) where
  take i s := a.map (((p.atTime i).r false b).g s.2 s.1)
  emit i s := a.map (((p.atTime i).r₁ false b).g s.2 s.1)

def yFirst (b : p.B) :
    Duel.YStep p.label (shown C W₂) (shown C W₁) (p.src C) (p.mid C true b) where
  take i s := a.map (((p.atTime i).r true b).f s.1 s.2)
  emit i s := a.map (((p.atTime i).r₁ true b).f s.1 s.2)

def xSecond (b : p.B) :
    Duel.XStep p.label (shown C W₂) (shown C W₁) (p.mid C true b) (p.tgt C) where
  emit i s := a.map (((p.atTime i).r true b).g s.2 s.1)
  take i s := a.map (((p.atTime i).r₁ true b).g s.2 s.1)

def bin : Bool × p.B →
    Duel.Bin p.label (shown C W₂) (shown C W₁) (p.src C) (p.tgt C)
  | (false, b) => .xy (p.mid C false b) (p.xFirst a b) (p.ySecond a b)
  | (true, b) => .yx (p.mid C true b) (p.xSecond a b) (p.yFirst a b)

def duel : Duel.Plan (shown C W₂) (shown C W₁) where
  bins := Bool × p.B
  S := p.label
  src := p.src C
  tgt := p.tgt C
  qa i := a.map (p.right i).q
  qb i := a.map (p.left i).q
  bin := p.bin a
  err i := a.mapChannel (p.atTime i).loss

private lemma cAxy (b : p.B) (i : I) (s z : (p.atTime i).Slack) :
    a.mapChannel (((p.atTime i).r false b).channel s z) =
      (p.bin a (false, b)).chanA i s z :=
  a.mapChannel_reverse
    (((p.atTime i).r false b).f s.1 s.2)
    (((p.atTime i).r false b).g z.2 z.1)

private lemma cBxy (b : p.B) (i : I) (s z : (p.atTime i).Slack) :
    a.mapChannel (((p.atTime i).r₁ false b).channel s z) =
      (p.bin a (false, b)).chanB i s z :=
  a.mapChannel_forward
    (((p.atTime i).r₁ false b).f s.1 s.2)
    (((p.atTime i).r₁ false b).g z.2 z.1)

private lemma cAyx (b : p.B) (i : I) (s z : (p.atTime i).Slack) :
    a.mapChannel (((p.atTime i).r true b).channel s z) =
      (p.bin a (true, b)).chanA i z s :=
  a.mapChannel_forward
    (((p.atTime i).r true b).f s.1 s.2)
    (((p.atTime i).r true b).g z.2 z.1)

private lemma cByx (b : p.B) (i : I) (s z : (p.atTime i).Slack) :
    a.mapChannel (((p.atTime i).r₁ true b).channel s z) =
      (p.bin a (true, b)).chanB i z s :=
  a.mapChannel_reverse
    (((p.atTime i).r₁ true b).f s.1 s.2)
    (((p.atTime i).r₁ true b).g z.2 z.1)

private lemma transport {A B A' B' G : Type} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup A'] [AddCommGroup B'] [AddCommGroup G]
    (l : A →+ A') (r : B →+ B') (f : B' → A' → G)
    (hf : ∀ y z x, f (y+z) x = f y x + f z x)
    (hg : ∀ y x z, f y (x+z) = f y x + f y z) :
    ∃ g : A →+ B →+ G, ∀ x y, g x y = f (r y) (l x) := by
  let g (x : A) : B →+ G :=
    AddMonoidHom.mk' (fun y => f (r y) (l x)) (by intros; rw [map_add, hf])
  have h (x z) : g (x+z) = g x + g z := by
    ext y
    change f (r y) (l (x+z)) = f (r y) (l x) + f (r y) (l z)
    rw [map_add, hg]
  exact ⟨AddMonoidHom.mk' g h, fun _ _ => rfl⟩

variable {n : ℕ} {ε T K : ℝ}

set_option backward.isDefEq.respectTransparency.types false in
lemma identity (i : I) (hi : (p.atTime i).Valid R.caps n ε T K) :
    (p.duel a).Identity i := by
  intro G _ f hf hg
  obtain ⟨g, hg⟩ := transport
    (a.mapChannel (X := (p.left i).U) (Y := (p.left i).V) (W := W₁ i))
    (a.mapChannel (X := (p.right i).U) (Y := (p.right i).V) (W := W₂ i)) f hf hg
  have h := hi.packed g
  simp only [hg, Harness.mapChannel_right] at h
  refine h.trans (congrArg (· + _) ?_)
  refine Eq.trans ?_ (Eq.refl
    (∑ᶠ b : Bool × p.B, ∑ᶠ s : (p.atTime i).Slack, ∑ᶠ z : (p.atTime i).Slack,
      f ((p.bin a b).chanA i s z) ((p.bin a b).chanB i s z)))
  simp only [finsum_eq_sum_of_fintype]
  apply Finset.sum_congr rfl
  rintro ⟨o, b⟩ _
  cases o
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      congrArg₂ f (cAxy p a b i _ _) (cBxy p a b i _ _)
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      congrArg₂ f (cAyx p a b i _ _) (cByx p a b i _ _)

section

variable (h : R.caps.Law) (hr : ∀ j, a.Reads (o.read j)) (ho : o.Law t k)
variable (hK : 0 < K) (hp : ∀ᶠ i in t.fl, (p.atTime i).Valid R.caps (t.n i) ε T K)

include h hr ho hK hp in
lemma witnessA : Duel.Witness t k o (p.src C).a (p.tgt C).a (p.duel a).qa :=
  a.witness hr ho hK p.right (hp.mono fun _ hi => hi.b h)

include hr ho hK hp in
lemma witnessB : Duel.Witness t k o (p.src C).b (p.tgt C).b (p.duel a).qb :=
  a.witness hr ho hK p.left (hp.mono fun _ hi => hi.b₁)

include a h hK hp in
lemma validA (c b) : (p.mid C c b).a.Valid t k := by
  apply a.tank hK (W := fun i => ((p.atTime i).r c b).M)
  filter_upwards [hp] with i hi
  have r := hi.r h c b
  refine ⟨r.pos, r.tight, ?_⟩
  change |_ - (energy p.right i - p.changeLeft c b i)| ≤ _
  rw [sub_sub_eq_add_sub, add_sub_right_comm, add_comm]
  exact hi.balanced_pack h c b

include a hK hp in
lemma validB (c b) : (p.mid C c b).b.Valid t k := by
  apply a.tank hK (W := fun i => ((p.atTime i).r₁ c b).M)
  filter_upwards [hp] with i hi
  have r := hi.r₁ c b
  refine ⟨r.pos, r.tight, ?_⟩
  change |_ - (energy p.left i + (_ - energy p.left i))| ≤ _
  rw [add_sub_cancel, sub_self, abs_zero]
  exact hK.le

include h hr ho hK hp

lemma movement (c b) :
    ∃ r, Duel.Movement t k (p.src C) (p.mid C c b) r ∧
      Duel.Movement t k (p.mid C c b) (p.tgt C) (-r) := by
  obtain ⟨r, d⟩ := exists_rate (t := t) (e := p.changeLeft c b)
    (hp.mono fun _ hi => (hi.r₁ c b).delta_le)
  have wa := p.witnessA a h hr ho hK hp
  have wb := p.witnessB a hr ho hK hp
  have ha := p.validA a h hK hp c b
  have hb := p.validB a hK hp c b
  have f : Duel.Movement t k (p.src C) (p.mid C c b) r := by
    refine ⟨wa.src, wb.src, ha, hb, ?_, ?_, ?_⟩
    · change Rate t (energy p.right - _ - energy p.right) _
      simpa using d.neg
    · change Rate t (energy p.left + _ - energy p.left) _
      simpa using d
    · change energy p.right + energy p.left =
        energy p.right - p.changeLeft c b + (energy p.left + p.changeLeft c b)
      abel
  exact ⟨r, f, ha, hb, wa.tgt, wb.tgt, f.rateA.symm, f.rateB.symm, f.balance.symm⟩

lemma validBin (i) : (p.bin a i).Valid t k := by
  rcases i with ⟨c, b⟩
  obtain ⟨r, f, g⟩ := p.movement a h hr ho hK hp c b
  cases c
  · change Duel.Bin.Valid t k (.xy _ (p.xFirst a b) (p.ySecond a b))
    refine ⟨r, ⟨f, .of_forall ?_⟩, g, .of_forall ?_⟩
    all_goals intro i s; exact ⟨a.free _, a.free _⟩
  · change Duel.Bin.Valid t k (.yx _ (p.xSecond a b) (p.yFirst a b))
    have f' : Duel.Movement t k (p.src C) (p.mid C true b) (- -r) := (neg_neg r).symm ▸ f
    refine ⟨-r, ⟨g, .of_forall ?_⟩, f', .of_forall ?_⟩
    all_goals intro i s; exact ⟨a.free _, a.free _⟩

end

theorem valid (h : R.caps.Law) (hr : ∀ j, a.Reads (o.read j)) (ho : o.Law t k)
    (hε : 0 < ε) (hK : 0 < K)
    (hp : ∀ᶠ i in t.fl, (p.atTime i).Valid R.caps (t.n i) (ε/2) (T+ε/2) K) :
    (p.duel a).Valid t k o ε T where
  slack := by
    refine ⟨ExpBound.of_plain ?_ (.of_forall fun _ => Nat.cast_nonneg _), hε.le⟩
    filter_upwards [hp] with i hi
    change (Nat.card (p.atTime i).Slack : ℝ) ≤ _
    rw [Nat.card_eq_fintype_card]
    exact hi.card_slack
  qa := p.witnessA a h hr ho hK hp
  qb := p.witnessB a hr ho hK hp
  valid := p.validBin a h hr ho hK hp
  identity := hp.mono fun i hi => p.identity a i hi
  through := by
    filter_upwards [hp] with i hi
    obtain ⟨Z, hz, f, g, e⟩ := hi.loss h
    refine ⟨see C Z, ?_, a.map f, a.map g, ?_⟩
    · change _ ≤ k.rank (see C (p.right i).U) * _
      rw [a.rank_caps, a.rank_caps]
      exact hz
    · change a.map (p.atTime i).loss = _
      rw [e]
      exact a.map_seq f g

end Schedule

/-- Passage to the pricing-clock form. -/
public theorem duels_of_templates (h : R.caps.Law) (hT : HasTemplates R.caps)
    (hs : ∃ a : Harness R C k, ∀ j, a.Reads (o.read j)) (ho : o.Law t k) :
    HasDuels t k o := by
  obtain ⟨a, hr⟩ := hs
  intro X Y hX hY ε T hε ht
  let W₁ : I → R.B := Y
  let W₂ : I → R.B := X
  obtain ⟨u, hu⟩ := a.wire (W := W₁) hY
  obtain ⟨v, hv⟩ := a.wire (W := W₂) hX
  let L := max (max u v) 1
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right ..)
  have hl : u ≤ L ∧ v ≤ L := max_le_iff.mp (le_max_left ..)
  obtain ⟨B, _, K, hK, hP⟩ := hT.booths.plans h L (ε/2) (T+ε/2) hL (half_pos hε)
    (add_pos ht (half_pos hε))
  let p : Schedule W₁ W₂ := {
    B := B
    atTime i := Classical.epsilon (fun g => g.Valid R.caps (t.n i) (ε/2) (T+ε/2) K)
  }
  refine ⟨p.duel a, p.valid a h hr ho hε hK ?_⟩
  filter_upwards [t.top.eventually hP, hu L hL hl.1, hv L hL hl.2] with i hi h₁ h₂
  exact Classical.epsilon_spec (hi (W₁ i) (W₂ i) h₁ h₂)

end Rig

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Junction
