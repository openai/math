module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Law
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Ops

/-!
# Turning endpoint coordinates into tags and back

These are inequalities in both directions; one uses instant gates,
and the other instant gates plus matching erasure on tags. We allow
different cap sizes so the coding need not be exactly onto.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Strip

open Literal Filter OC
open Classical

@[expose] public section

variable {s : Scale} {I : Type}

structure Aligned (A B : Bundle s) (t : ℝ) : Prop where
  grade : A.grade = B.grade
  here : A.At t
  there : B.At t

lemma Aligned.symm {A B : Bundle s} {t : ℝ} (h : Aligned A B t) : Aligned B A t :=
  ⟨h.grade.symm,h.there,h.here⟩

/-- Reading coordinates of a wire `A` from residue `B` plus tag `I`. -/
structure Unpack (A B : Bundle s) (v : I → ℝ) where
  get (i : s.ι) : I → B.Row i → A.Row i
  price : ∀ᶠ i in s.U, ∀ j x, A.score i (get i j x) = B.score i x + v j

/-- Reading residue `B` and tag `I` from a coordinate on `A`. -/
structure Pack (A B : Bundle s) (v : I → ℝ) where
  get (i : s.ι) : A.Row i → I × B.Row i
  price : ∀ᶠ i in s.U, ∀ x, A.score i x = B.score i (get i x).2 + v (get i x).1

end

public theorem valid_bool {s : OC.Scale} {F N : Type} [CommRing F] {p : Budget s F}
    {A B : Bundle s} {T : Tag N} {f : Entries F Unit A B T}
    (g : A.grade = B.grade) (t : ∀ i j, A.time i ≤ B.time j)
    (b : ∀ j i y x, f () j i y x = 0 ∨ f () j i y x = 1) : Valid p A B T f :=
  .forward g t fun _ j => .of_bool g (b j)

namespace Switch

variable {s : Scale} {F N I J : Type} [CommRing F] {p : Budget s F}
variable {D : ProbeData.{1}} {r : Reader s F N D}
variable {A B X Y : Bundle s} {T U : Tag N}
variable {t u : ℝ} {v : I → ℝ} {w : J → ℝ}

private structure Gate (A B : Bundle s) (v : I → ℝ) where
  get (i : s.ι) : I → B.Row i → A.Row i
  live (i : s.ι) : I → B.Row i → Prop
  price : ∀ᶠ i in s.U, ∀ j x, live i j x → A.score i (get i j x) = B.score i x + v j

private def openGate (a : Unpack A X v) : Gate A X v where
  get := a.get
  live _ _ _ := True
  price := a.price.mono fun _ h j x _ => h j x

private def closeGate (a : Pack A X v) : Gate X A (-v) where
  get i _ x := (a.get i x).2
  live i j x := j = (a.get i x).1
  price := by
    filter_upwards [a.price] with i h
    rintro j x rfl
    simp [h]

variable [Finite I] [Finite J]

private structure Cheap (p : Budget s F) (r : Reader s F N D)
    (f : Entries F Unit A B T) : Prop where
  valid : Valid p A B T f
  cheap : r.read A B T f ≤ 1

variable (law : r.Law p)
include law

private theorem instant (h : Aligned A B t)
    {f : Entries F Unit A B (.single (0,t) v)}
    (bit : ∀ j i b a, f () j i b a = 0 ∨ f () j i b a = 1)
    (zero : ∀ᶠ i in s.U, ∀ j b a, f () j i b a ≠ 0 →
      A.score i a + B.score i b + v j = 0) :
    Cheap p r f := by
  have valid : Valid p A B _ f :=
    valid_bool h.grade (fun i j => le_of_eq ((h.here i).trans (h.there j).symm)) bit
  refine ⟨valid, Probe.le_iff_unit.mpr ?_⟩
  rw [Probe.price_unit_one, ← EReal.coe_zero]
  refine law.instant (0,t) v (f ()) (fun i => by rw [h.here i])
    (fun i => by rw [h.there i]) h.grade (fun j => Runs.allowed (valid.runs () j)) 0 ?_
  intro c hc j
  filter_upwards [zero] with i hi b a
  by_cases e : f () j i b a = 0
  · rw [e]; exact p.le_zero ..
  · rw [hi _ _ _ e,(bit j i b a).resolve_left e, sub_zero]
    exact p.le_mono (p.le_one _) hc.le

private abbrev left (t : ℝ) (g : Gate A X v) :
    Entries F Unit X A.opp (Tags.single ((0,t) : Book N) v) :=
  fun _ j i a x => if g.live i j x ∧ a = g.get i j x then 1 else 0

private abbrev right (t : ℝ) (g : Gate A X v) :
    Entries F Unit A.opp X (Tags.single ((0,t) : Book N) v) :=
  fun _ j i x a => left (N := N) t g () j i a x

private lemma gates (h : Aligned A X t) (g : Gate A X v) :
    Cheap p r (left t g) ∧ Cheap p r (right t g) := by
  have h' : Aligned A.opp X t := ⟨h.grade,h.here,h.there⟩
  constructor
  · refine instant law h'.symm (by intros; unfold left; split <;> simp) ?_
    filter_upwards [g.price] with i hi j a x hne
    obtain ⟨l,rfl⟩ : g.live i j x ∧ a = g.get i j x :=
      of_not_not (fun h => hne (ite_eq_right h))
    rw [Bundle.score_opp, hi _ _ l]
    ring
  · refine instant law h' (by intros; unfold right left; split <;> simp) ?_
    filter_upwards [g.price] with i hi j x a hne
    obtain ⟨l,rfl⟩ : g.live i j x ∧ a = g.get i j x :=
      of_not_not (fun h => hne (ite_eq_right h))
    rw [Bundle.score_opp, hi _ _ l]
    ring

/- Sequence wrappers. -/

private theorem after {f : Entries F Unit A B T} {g : Entries F Unit B.opp Y U}
    (hf : Valid p A B T f) (hg : Valid p B.opp Y U g)
    {m : Entries F Unit A Y (T ⊗ₜₛ U)}
    (eq : ∀ j, ∀ᶠ i in s.U, ∀ y a,
      m () j i y a = ∑ᶠ b, g () j.2 i y b * f () j.1 i b a) :
    Valid p A Y (T ⊗ₜₛ U) m ∧
      r.read A Y (T ⊗ₜₛ U) m ≤ r.read A B T f * r.read B.opp Y U g := by
  have e := hf.seq hg
  have eq' := fun (_ : Unit) j => (eq j).mono fun _ h y a => (h y a).symm
  exact ⟨e.congr eq', (law.congr e eq').symm.trans_le (law.seq hf hg)⟩

private theorem before {f : Entries F Unit X A.opp U} {g : Entries F Unit A B T}
    (hf : Valid p X A.opp U f) (hg : Valid p A B T g)
    {m : Entries F Unit X B (U ⊗ₜₛ T)}
    (eq : ∀ j, ∀ᶠ i in s.U, ∀ b x,
      m () j i b x = ∑ᶠ a, g () j.2 i b a * f () j.1 i a x) :
    Valid p X B (U ⊗ₜₛ T) m ∧
      r.read X B (U ⊗ₜₛ T) m ≤ r.read X A.opp U f * r.read A B T g := by
  obtain ⟨v,h⟩ := law.squeeze_route hg
    (show Route A.opp.opp A from Route.rescore A A.opp.opp.scores)
    (.refl _) (g := g)
    (fun _ _ => .of_forall (fun _ _ _ => rfl)) (by
      intro _ _
      refine .of_forall fun i b a _ => ?_
      rw [Bundle.score_opp, Bundle.score_opp, neg_neg]
      exact le_rfl)
  obtain ⟨a,b⟩ := after law hf v eq
  exact ⟨a,b.trans (mul_le_mul' le_rfl h)⟩

public abbrev tags (t u : ℝ) (v : I → ℝ) (w : J → ℝ) (T : Tag N) : Tag N :=
  (.single (0,t) v ⊗ₜₛ T) ⊗ₜₛ .single (0,u) w

private theorem both {f : Entries F Unit A B T} (hf : Valid p A B T f)
    (ha : Aligned A X t) (hb : Aligned B Y u) (g : Gate A X v) (h : Gate B Y w)
    {m : Entries F Unit X Y (tags t u v w T)}
    (eq : ∀ j, ∀ᶠ i in s.U, ∀ y x, m () j i y x =
      if g.live i j.1.1 x ∧ h.live i j.2 y then
        f () j.1.2 i (h.get i j.2 y) (g.get i j.1.1 x) else 0) :
    Valid p X Y (tags t u v w T) m ∧
      r.read X Y (tags t u v w T) m ≤ r.read A B T f := by
  let k : Entries F Unit X B (.single (0,t) v ⊗ₜₛ T) :=
    fun _ j i b x => if g.live i j.1 x then f () j.2 i b (g.get i j.1 x) else 0
  have hg := (gates law ha g).1
  have hh := (gates law hb h).2
  obtain ⟨kv,kp⟩ := before law hg.valid hf (m := k) (by
    intro j
    refine .of_forall fun i b x => ?_
    let := Fintype.ofFinite (A.Row i)
    by_cases l : g.live i j.1 x <;> simp [k,l,left,finsum_eq_sum_of_fintype])
  obtain ⟨mv,mp⟩ := after law kv hh.valid (m := m) (by
    intro j
    filter_upwards [eq j] with i hi y x
    rw [hi]
    let := Fintype.ofFinite (B.Row i)
    by_cases l : h.live i j.2 y <;> simp [k,l,right,left,finsum_eq_sum_of_fintype])
  refine ⟨mv,mp.trans ?_⟩
  exact (mul_le_mul' kp hh.cheap).trans ((mul_le_mul' (mul_le_mul' hg.cheap le_rfl)
    le_rfl).trans (by simp))

public theorem unpack {f : Entries F Unit A B T} (hf : Valid p A B T f)
    (ha : Aligned A X t) (hb : Aligned B Y u) (g : Unpack A X v) (h : Unpack B Y w)
    {m : Entries F Unit X Y (tags t u v w T)}
    (eq : ∀ j, ∀ᶠ i in s.U, ∀ y x,
      m () j i y x = f () j.1.2 i (h.get i j.2 y) (g.get i j.1.1 x)) :
    r.read X Y (tags t u v w T) m ≤ r.read A B T f :=
  (both law hf ha hb (openGate g) (openGate h) (by simpa [openGate] using eq)).2

section pack

variable {f : Entries F Unit A B T}
variable {m : Entries F Unit X Y (tags t u v w T)}

private abbrev doubled (t u : ℝ) (v : I → ℝ) (w : J → ℝ) (T : Tag N) :=
  tags t u (-v) (-w) (tags t u v w T)

private def erase {α : Type} : ((I × ((I × α) × J)) × J) → Option α
  | ((a,((b,j),c)),d) => if a = b ∧ c = d then some j else none

omit law in
private lemma erase_local :
    Directed.Erasure (doubled t u v w T).fmt T.fmt (fun _ => True) erase := by
  constructor
  · rintro ⟨⟨a,⟨⟨b,j⟩,c⟩⟩,d⟩ - dead
    by_cases h : a = b
    · use (0,u)
      rintro ⟨⟨a',⟨⟨b',j'⟩,c'⟩⟩,d'⟩ - loc
      simp [doubled,tags,Tags.pair,Tags.single] at loc
      simp [erase,h] at dead
      simp [erase]
      grind
    · use (0,t)
      rintro ⟨⟨a',⟨⟨b',j'⟩,c'⟩⟩,d'⟩ - loc
      simp [doubled,tags,Tags.pair,Tags.single] at loc
      simp [erase]
      grind
  · rintro ⟨⟨a,⟨⟨b,j⟩,c⟩⟩,d⟩ ⟨⟨a',⟨⟨b',j'⟩,c'⟩⟩,d'⟩ - - k k' e e' x loc
    simp [erase] at e e'
    rw [← e.2, ← e'.2]
    exact loc.1.2.1.2

set_option backward.isDefEq.respectTransparency.types false in
public theorem pack (hm : Valid p X Y (tags t u v w T) m)
    (ha : Aligned A X t) (hb : Aligned B Y u) (g : Pack A X v) (h : Pack B Y w)
    (eq : ∀ j, ∀ᶠ i in s.U, ∀ b a,
      f () j i b a = m () (((g.get i a).1, j), (h.get i b).1) i
        (h.get i b).2 (g.get i a).2) :
    r.read A B T f ≤ r.read X Y (tags t u v w T) m := by
  let e : Entries F Unit A B (doubled t u v w T) :=
    fun _ j i b a =>
      if j.1.1 = (g.get i a).1 ∧ j.2 = (h.get i b).1 then
        m () j.1.2 i (h.get i b).2 (g.get i a).2
      else 0
  obtain ⟨ev,ep⟩ := both law hm ha.symm hb.symm (closeGate g) (closeGate h)
    (m := e) (by simp [closeGate,e])
  refine (law.squeeze_tag ev erase _ erase_local ?_ ?_ ?_).2.trans ep
  · exact fun _ _ => .of_forall fun _ _ _ _ => trivial
  · rintro ⟨⟨a,⟨⟨b,j⟩,k⟩⟩,d⟩ j' _ h
    simp [erase] at h
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := h
    simp; linarith
  intro _ j
  filter_upwards [eq j] with i hi b a
  let x := (g.get i a).1
  let y := (h.get i b).1
  let := Fintype.ofFinite (doubled t u v w T).Val
  rw [hi, finsum_eq_sum_of_fintype,
    Finset.sum_eq_single_of_mem ((x,((x,j),y)),y) (Finset.mem_univ _)]
  · simp [x,y,erase,e]
  · rintro ⟨⟨x',⟨⟨z,j'⟩,l⟩⟩,y'⟩ - ne
    simp [erase,e]
    grind

end pack
end Switch

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Strip
