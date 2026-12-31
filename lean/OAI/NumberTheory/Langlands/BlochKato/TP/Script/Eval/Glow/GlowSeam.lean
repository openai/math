module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.Glow
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.GlowSlot
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.Remove
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.Tensor
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.ED.Family

/-!
# Constraint calculus for mains and priors
-/

@[expose] public section

noncomputable section

/-!
## GlowFabric: Two-sided constraints
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

open ED ArithmeticIntersections FundamentalCurve
open scoped Ac
variable [Division] {B : Base} [B.Valid] {T : Tower B} [T.Valid]
  {d : Type} [Fintype d] {q : LieQuotient T.K} {w : ℝ} {χ : Chime T.K d}

namespace Glow
variable (g : Glow q χ w)

attribute [local instance] scriptScalar tensorScalar
variable [TorsionData] [TorsionLaws]

open ED.Torsion

abbrev Panel := ∀ p : g.Step × g.Step, Sb (g.square p)

structure Fabric (A : g.Panel) : Prop where
  left (j) : (g.ray.post (tRight (g.deck j).space)).Filtering (fun i => A (i,j))
  right (i) : (g.ray.post (tLeft (g.deck i).space)).Filtering (fun j => A (i,j))

variable [PencilExtension.{0}]

lemma radiant_post {F : AF B.R.G B.R.G} (hF : F.Exact) :
    (g.ray.post F).Radiant :=
  beam_radiant (F := B.R.gen.seq F) g.trip.pen g.trip.scalar.effective g.trip.upper
    (fun _ _ _ _ _ h => hF (gen_short _ h))

def rect (A C : ∀ i : g.Step, Sb (g.deck i).space) : g.Panel :=
  fun p => (A p.1).tensor (C p.2)

lemma fabric_rect {A C} (ha : g.ray.Filtering A) (hc : g.ray.Filtering C) :
    g.Fabric (g.rect A C) where
  left j :=
    { send := fun _ _ _ hw => sends_tensor (ha.send _ _ _ hw) (fun _ h => by simpa)
      test := fun hw => (ha.test hw).tensor_r (g.radiant.zero.test hw) _ }
  right i :=
    { send := fun _ _ _ hw => sends_tensor (fun _ h => by simpa) (hc.send _ _ _ hw)
      test := fun hw => (hc.test hw).tensor_l (g.radiant.zero.test hw) _ }

variable {g} [Division.Laws]

lemma Fabric.send {A} (h : g.Fabric A)
    (p r : g.Step × g.Step) (s)
    (hs : s ∈ gamma (blocks Subtype.val Subtype.val r - blocks Subtype.val Subtype.val p)) :
    (g.pair.go p r s).Sends (A p) (A r) := by
  obtain ⟨K,_,f,k,hf,hk,_,e⟩ := g.paired.expand p r hs
  rw [e]
  intro x hx
  rw [Mor.sum_apply]
  refine (A r).sum_mem fun i _ => ?_
  have h1 := (h.left p.2).send p.1 r.1 _ (hf i) hx
  have h2 := (h.right r.1).send p.2 r.2 _ (hk i) h1
  change (_ ◁ₐ g.ray.go _ _ _) ((g.ray.go _ _ _ ▷ₐ _) x) ∈ A r at h2
  simpa only [← Mor.seq_apply,tMap_seq_tMap,Mor.aid_seq,Mor.seq_aid] using h2

end Glow
end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

/-!
## GlowSeam: Filtering of the seam by rectangle tests
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

open ED ArithmeticIntersections FundamentalCurve
open scoped Ac
variable [Division] {B : Base} [B.Valid] {T : Tower B} [T.Valid]
  {d : Type} [Fintype d] {q : LieQuotient T.K} {w : ℝ} {χ : Chime T.K d}

namespace Glow
variable (g : Glow q χ w)

attribute [local instance] scriptScalar tensorScalar
variable [TorsionData] [TorsionLaws]

def seam (f : Profile T.K) : g.Panel :=
  fun p => (g.deck p.1).J (g.deck p.2) f


omit [TorsionLaws] in
private lemma chain {C : Ac} [Abel C] [Measured C] [LengthComplete C]
    {S : Type} {X : S → C} {u : S → Width d} {a : Ray u X} {I : Sort*}
    {A : I → ∀ s, Sb (X s)} (h : ∀ i, a.Filtering (A i)) :
    a.Filtering (fun s => ⨅ i, A i s) where
  send s t _ hw := by
    rw [Mor.sends_iff_push]
    exact le_iInf fun i => Mor.sends_iff_push.mp fun _ hx =>
      (h i).send _ _ _ hw (iInf_le (fun j => A j s) i hx)
  test {s t v} hw := by
    rw [detects_iff]
    refine le_iInf fun i => le_trans ?_ (detects_iff.mp ((h i).test hw))
    exact Mor.pull_mono _ (rep_mono (iInf_le _ _))

variable [Jet.SetupAPI] [SetupPricesAPI] [PennantAPI] [PencilExtension.{0}]

lemma fabric_seam (f) : g.Fabric (g.seam f) where
  left _ := by
    unfold seam Deck.J
    refine chain fun a => chain fun b => chain fun _ => ⟨?_,?_⟩
    · intro _ _ _ hw
      exact sends_boxPlus ((g.filtering_ker a).send _ _ _ hw) (fun _ h => by simpa)
    · intro _ _ _ hw
      exact ((g.filtering_ker a).test hw).boxPlus_r _
  right _ := by
    unfold seam Deck.J
    refine chain fun a => chain fun b => chain fun _ => ⟨?_,?_⟩
    · intro _ _ _ hw
      exact sends_boxPlus (fun _ h => by simpa) ((g.filtering_ker b).send _ _ _ hw)
    · intro _ _ _ hw
      exact ((g.filtering_ker b).test hw).boxPlus_l _

end Glow
end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

/-!
## FabricRank: Sup reflection from affine ranks
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

open ED ArithmeticIntersections FundamentalCurve
open scoped Ac
variable [Division] {B : Base} [B.Valid] {T : Tower B} [T.Valid]
  {d : Type} [Fintype d] {q : LieQuotient T.K} {w : ℝ} {χ : Chime T.K d}

namespace Glow

open CategoryTheory.Langlands

variable (g : Glow q χ w)


/-- Move forward by a marker. -/
def next (i : g.Step) (v : Vect d) : g.Step :=
  (g.ahead i (X := quad v) (by rw [g.shift_quad]; have := g.weight_nonneg v; positivity)).choose

lemma step (i : g.Step) (v) : (g.next i v).val - i.val = quad v :=
  (g.ahead i (X := quad v) (by rw [g.shift_quad]; have := g.weight_nonneg v; positivity)).choose_spec

lemma step_rot (i : g.Step) (v) : (g.next i v).val - i.val = twice (rot v) := by
  rw [g.step,twice_rot]

lemma grows (i : g.Step) (v) : (g.deck i).w ≤ (g.deck (g.next i v)).w := by
  rw [g.deck_change (g.step i v),g.shift_quad]
  linarith [g.weight_nonneg v]

/-- Monic bilinear rank on a wide quadrant. -/
def Bilinear (a b : ℝ) (U : g.Panel) : Prop :=
  ∃ r s c : ℝ, ∀ i j, a < (g.deck i).w → b < (g.deck j).w →
    rk (U (i,j)) = ((g.deck i).w - r) * ((g.deck j).w - s) - c

variable {g} {a b : ℝ} {U V : g.Panel}

lemma Bilinear.left (h : g.Bilinear a b U) {i j : g.Step}
    (hi : a < (g.deck i).w) (hj : b < (g.deck j).w) (v) :
    2 * rk (U (g.next i v,j)) = rk (U (i,j)) + rk (U (g.next (g.next i v) v,j)) := by
  obtain ⟨_,_,_,h⟩ := h
  have hi' := hi.trans_le (g.grows i v)
  rw [h _ _ hi' hj,h _ _ hi hj, h _ _ (hi'.trans_le (g.grows _ _)) hj,
    g.deck_change (g.step (g.next i v) v),g.deck_change (g.step i v)]
  ring

lemma Bilinear.right (h : g.Bilinear a b U) {i j : g.Step}
    (hi : a < (g.deck i).w) (hj : b < (g.deck j).w) (v) :
    2 * rk (U (i,g.next j v)) = rk (U (i,j)) + rk (U (i,g.next (g.next j v) v)) := by
  obtain ⟨_,_,_,h⟩ := h
  have hj' := hj.trans_le (g.grows j v)
  rw [h _ _ hi hj',h _ _ hi hj, h _ _ hi (hj'.trans_le (g.grows _ _)),
    g.deck_change (g.step (g.next j v) v),g.deck_change (g.step j v)]
  ring

variable [TorsionData] [TorsionLaws] [PencilExtension.{0}]

omit [PencilExtension] in
private lemma reflects {X : g.Step → B.R.G} {r : Ray Subtype.val X} {A}
    (h : r.Filtering A) {i : g.Step} {v}
    (he : 2 * rk (A (g.next i v)) = rk (A i) + rk (A (g.next (g.next i v) v))) :
    Reflects (r.tube i (g.next i v) (rowPair (rot v)))
      (r.tube (g.next i v) (g.next (g.next i v) v) (rowPair (rot v)))
      (A i) (A (g.next i v)) (A (g.next (g.next i v) v)) where
  left _ := h.send _ _ _ (by rw [g.step_rot]; exact rowPair_mem ..)
  right _ := h.send _ _ _ (by rw [g.step_rot]; exact rowPair_mem ..)
  euler := he
  detect := h.test (g.step_rot ..)

lemma detect_fabric [Division.Laws] (fu : g.Fabric U) (fv : g.Fabric V)
    (hu : g.Bilinear a b U) (hv : g.Bilinear a b V)
    (hs : g.Bilinear a b (U ⊔ V))
    {i j : g.Step} (hi : a < (g.deck i).w) (hj : b < (g.deck j).w)
    {v z} (x)
    (hx : ∀ k l, g.pair.go (i,j) (g.next i v, g.next j z)
      (crossFn (rowPair (rot v) k) (rowPair (rot z) l)) x ∈
        (U ⊔ V) (g.next i v,g.next j z)) :
    x ∈ (U ⊔ V) (i,j) := by
  have hi' := hi.trans_le (g.grows i v)
  refine ((row_pillar _).coupled (g.radiant_post (tRight_exact (g.deck j).space))
    (g.step_rot i v) (g.step_rot ..)).detect_sup
    (reflects (fu.left j) (hu.left hi hj v)) (reflects (fv.left j) (hv.left hi hj v))
    (hs.left hi hj v) x (fun k => ?_)
  refine ((row_pillar _).coupled (g.radiant_post (tLeft_exact (g.deck (g.next i v)).space))
    (g.step_rot j z) (g.step_rot ..)).detect_sup
    (reflects (fu.right _) (hu.right hi' hj z)) (reflects (fv.right _) (hv.right hi' hj z))
    (hs.right hi' hj z) _ (fun l => ?_)
  specialize hx k l
  rw [g.paired] at hx
  · change (_ ◁ₐ g.ray.go _ _ _) ((g.ray.go _ _ _ ▷ₐ _) x) ∈ _
    rw [← Mor.seq_apply,tMap_seq_tMap,Mor.seq_aid,Mor.aid_seq]
    exact hx
  · simp only [g.step_rot]; exact rowPair_mem ..
  · simp only [g.step_rot]; exact rowPair_mem ..

end Glow
end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

/-!
## GlowRemove: Stable price after adding priors
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

open ED ArithmeticIntersections FundamentalCurve
open scoped Ac
variable [Division] {B : Base} [B.Valid] {T : Tower B} [T.Valid]
  {d : Type} [Fintype d] {q : LieQuotient T.K} {w : ℝ} {χ : Chime T.K d}

namespace Glow
variable (g : Glow q χ w)

variable [TorsionData] [TorsionLaws] [Division.Laws] [PencilExtension.{0}]

open ED.Torsion

variable {g} {a b : ℝ} {U V : g.Panel}

lemma restrict_price
    (fu : g.Fabric U) (fv : g.Fabric V)
    (hu : g.Bilinear a b U) (hv : g.Bilinear a b V)
    (hs : g.Bilinear a b (U ⊔ V))
    {i j i' j' : g.Step} (hi : a < (g.deck i).w) (hj : b < (g.deck j).w)
    {v z} (hi' : i'.val - i.val = quad v) (hj' : j'.val - j.val = quad z)
    {L : ℝ}
    (master : ∀ (K : Type) [Finite K] (p : K → P → K0),
      (∀ k, p k ∈ unary 2) → (∀ k, Pattern.col k ∈ Set.range p) →
      rate (g.pair.mix v z p p (i,j) (i',j')) ⊤ (V (i',j')) ≤ L)
    {I J : Type} [Finite I] [Finite J] {p : I → P → K0} {t : J → P → K0}
    (hp : ∀ k, p k ∈ unary 2) (ht : ∀ k, t k ∈ unary 2) :
    rate (g.pair.mix v z p t (i,j) (i',j')) (U (i,j)) (U (i',j') ⊓ V (i',j')) +
      gap ⊤ (U (i,j) ⊔ V (i,j)) ≤ L := by
  have e (x y : g.Step) :
      blocks Subtype.val Subtype.val (g.next x v,g.next y z) -
        blocks Subtype.val Subtype.val (x,y) = (quad v).sum (quad z) := by
    simp only [blocks_sub,g.step]
  have : i' = g.next i v := Subtype.ext (sub_left_inj.mp (hi'.trans (g.step ..).symm))
  have : j' = g.next j z := Subtype.ext (sub_left_inj.mp (hj'.trans (g.step ..).symm))
  subst i' j'
  unfold rate gap
  have hle := Mor.sends_iff_push.mp (matrix_send (g.pair.mix v z p t (i,j) _) (fun k l =>
    fu.send (i,j) (g.next i v,g.next j z) _ (by rw [e]; exact mixFn_mem _ _ (hp _) (ht _))))
  rw [rep_inf, ← inf_assoc, inf_eq_left.mpr hle]
  refine le_trans (add_le_add
    (rate_mono _ (le_sup_left (b := V (i,j))) _) le_rfl) ?_
  refine remove g.pair v z (fun x => a < (g.deck x.1).w ∧ b < (g.deck x.2).w)
    (fun x => (g.next x.1 v,g.next x.2 z)) (U ⊔ V)
    (fun x h => ⟨⟨h.1.trans_le (g.grows x.1 v),h.2.trans_le (g.grows x.2 z)⟩, e ..⟩)
    ?_ (fun _ h => detect_fabric fu fv hu hv hs h.1 h.2) (s := (i,j)) ⟨hi,hj⟩ _
    le_sup_right master hp ht
  rintro ⟨x,y⟩ _ k hk
  rw [← e x y] at hk
  exact sends_sup (fu.send _ _ _ hk) (fv.send _ _ _ hk)

end Glow
end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval
