module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Induction
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Dress

/-!
# Running matrices under a price budget
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal


open OC Filter

variable {s : Scale}
variable {F : Type} [CommRing F] {p : Budget s F}
variable {N L : Type} {T U : Tag N}
variable {A B A' B' C : Bundle s}

open Classical

/-- Readers at which we impose the price requirement. The empty meter is useful for
arguments yielding running certificates independently of any reader. -/
abbrev Meter (s : Scale) (F N : Type) :=
  ∀ ⦃D : ProbeData.{1}⦄, Reader s F N D → Prop

structure Pass (p : Budget s F) (M : Meter s F N) (A B : Bundle s)
    (T : Tag N) (f : T.Val → Block F A B) (c : ℝ) : Prop where
  valid : Valid p A B T (fun _ : Unit => f)
  price : ∀ {D} {r : Reader s F N D}, r.Law p → M r → r.price A B T f ≤ ↑c

abbrev Hop (p : Budget s F) (M : Meter s F N) (A B : Bundle s)
    (f : Block F A B) (c : ℝ) : Prop :=
  Pass p M A B .one (fun _ => f) c

structure Free (p : Budget s F) (A B : Bundle s) (f : Block F A B) : Prop where
  hop : ∀ {N} {M : Meter s F N}, Hop p M A B f 0

variable {M : Meter s F N} {c d : ℝ}

namespace Pass

variable {f : T.Val → Block F A B}

theorem iso (h : Pass p M A B T f c)
    (i : Iso A' A) (j : Iso B' B) (e : U.Val ≃ T.Val)
    (fmt : ∀ x u v, T.fmt.eqAt x (e u) (e v) → U.fmt.eqAt x u v)
    (score : ∀ u, U.score u = T.score (e u))
    {g} (hg : ∀ u k b a, g u k b a = f (e u) k (j.row k b) (i.row k a)) :
    Pass p M A' B' U g c where
  valid := by
    refine ⟨by rw [i.grades, j.grades, h.valid.grade], fun _ u => ?_⟩
    exact ((h.valid.runs () (e u)).pull i.route j.route).congr (.of_forall fun k b a => (hg ..).symm)
  price l m := by
    apply le_trans _ (h.price l m)
    apply Probe.price_mono
    exact (l.squeeze_equiv h.valid i.route j.route e fmt
      (fun _ u => .of_forall (hg u)) (fun _ u => .of_forall fun k b a _ =>
        add_le_add (add_le_add (i.score k a).ge (j.score k b).ge) (score u).le)).2

theorem rewire (h : Pass p M A B T f c) (i : Iso A' A) (j : Iso B' B)
    {g} (hg : ∀ u k b a, g u k b a = f u k (j.row k b) (i.row k a)) :
    Pass p M A' B' T g c :=
  h.iso i j (.refl _) (fun _ _ _ => id) (fun _ => rfl) hg

theorem tensor (h : Pass p M A B T f c) {g} (h' : Pass p M A' B' U g d) :
    Pass p M (A ⊗ᵦ A') (B ⊗ᵦ B') (T ⊗ₜₛ U)
      (fun t k b a => f t.1 k b.1 a.1 * g t.2 k b.2 a.2) (c + d) where
  valid := h.valid.tensor h'.valid
  price l m := by
    rw [Reader.price,l.tensor h.valid h'.valid,Probe.price_unit_mul,EReal.coe_add]
    exact add_le_add (h.price l m) (h'.price l m)

theorem seq (h : Pass p M A B T f c) {g} (h' : Pass p M B.opp C U g d) :
    Pass p M A C (T ⊗ₜₛ U) (fun t k c a => ∑ᶠ b, g t.2 k c b * f t.1 k b a) (c + d) where
  valid := h.valid.seq h'.valid
  price l m := by
    refine (Probe.price_mono (l.seq h.valid h'.valid)).trans ?_
    rw [Probe.price_unit_mul,EReal.coe_add]
    exact add_le_add (h.price l m) (h'.price l m)

theorem left {f} (h : Pass p M A B (.one ⊗ₜₛ T) f c) :
    Pass p M A B T (fun t => f ((), t)) c :=
  h.iso (.refl _) (.refl _) ⟨_,Prod.snd,fun _ => rfl,fun _ => rfl⟩
    (fun _ _ _ h => h.2) (fun _ => (zero_add _).symm) (by intros; rfl)

theorem right {f} (h : Pass p M A B (T ⊗ₜₛ .one) f c) :
    Pass p M A B T (fun t => f (t,())) c :=
  h.iso (.refl _) (.refl _) ⟨_,Prod.fst,fun _ => rfl,fun _ => rfl⟩
    (fun _ _ _ h => h.1) (fun _ => (add_zero _).symm) (by intros; rfl)

end Pass

def Iso.oppOpp (A : Bundle s) : Iso A.opp.opp A :=
  ⟨.refl _,fun _ => rfl,fun _ => rfl,fun _ _ => .refl _,fun _ => .refl _,fun _ _ _ => rfl,
    fun _ _ => by simp⟩

namespace Free

variable {f : Block F A B}

theorem rewire (h : Free p A B f) (i : Iso A' A) (j : Iso B' B)
    {g} (hg : ∀ k b a, g k b a = f k (j.row k b) (i.row k a)) :
    Free p A' B' g :=
  ⟨h.hop.rewire i j fun _ => hg⟩

theorem tensor (h : Free p A B f) {g} (h' : Free p A' B' g) :
    Free p (A ⊗ᵦ A') (B ⊗ᵦ B') (fun k b a => f k b.1 a.1 * g k b.2 a.2) := by
  constructor
  intro N M
  simpa only [zero_add] using (h.hop (M := M) |>.tensor h'.hop).left

theorem seq (h : Free p A B f) {g} (h' : Free p B.opp C g) :
    Free p A C (fun k c a => ∑ᶠ b, g k c b * f k b a) := by
  constructor
  intro N M
  simpa only [zero_add] using (h.hop (M := M) |>.seq h'.hop).left

theorem seqOpp {f g} (h : Free p A B.opp f) (h' : Free p B C g) :
    Free p A C (fun k c a => ∑ᶠ b, g k c b * f k b a) :=
  h.seq (h'.rewire (.oppOpp _) (.refl _) (g := g) fun _ _ _ => rfl)

theorem instant {t} (ha : A.At t) (hb : B.At t) (hf : Allowed p A B f)
    (bound : ∀ ε > 0, ∀ᶠ k in s.U, ∀ b a, p.le k (f k b a) (ε - (A.score k a + B.score k b))) :
    Free p A B f := by
  constructor
  intro N M
  let x : Book N := (0,t)
  have : Pass p M A B (.single x (0 : Unit → ℝ)) (fun _ => f) 0 :=
    { valid := .forward hf.grade (fun i j => by rw [ha i, hb j]) fun _ _ => hf
      price := fun l _ => l.instant _ _ _ (fun i => by rw [ha i]) (fun i => by rw [hb i])
        hf.grade (fun _ => hf) _ fun ε h _ => by simpa using bound ε h }
  exact this.iso (U := .one) (.refl _) (.refl _) (.refl _) (by intros; trivial) (fun _ => rfl)
    fun _ _ _ _ => rfl

lemma at_delta {A : Bundle s} {t} (ha : A.At t) :
    Free p A.opp A (fun _ b a => if b = a then 1 else 0) := by
  apply instant (A := A.opp) ha ha (.of_bool rfl (by intros; split <;> simp))
  intro ε he
  refine .of_forall fun k b a => ?_
  by_cases h : b = a
  · subst b
    simpa using p.le_mono (p.le_one k) he.le
  rw [ite_eq_right h]; exact p.le_zero ..

theorem delta (A : Bundle s) : Free p A.opp A (fun _ b a => if b = a then 1 else 0) := by
  induction A using Bundle.fold with
  | one => exact at_delta (t := 0) (fun i => Empty.elim i)
  | leaf => exact at_delta fun _ => rfl
  | pair A B ih jh =>
    refine (ih.tensor jh).rewire (.oppPair ..) (.refl _) ?_
    rintro k ⟨b,b'⟩ ⟨a,a'⟩
    change _ = (if b = a then (1 : F) else 0) * (if b' = a' then (1 : F) else 0)
    by_cases h : b = a <;> simp [h]
  | iso A B e ih =>
    refine ih.rewire e.opp e fun k b a => ?_
    exact if_congr (e.row k).injective.eq_iff.symm (by simp) (by simp)

theorem opp_delta (A : Bundle s) : Free p A A.opp (fun _ b a => if b = a then 1 else 0) :=
  (delta A.opp).rewire (.symm (.oppOpp _)) (.refl _) fun _ _ _ => rfl

theorem valid (h : Free p A B f) :
    Valid (N := N) p A B .one (fun (_ : L) _ => f) :=
  (h.hop (M := fun _ _ => False)).valid.pull fun _ => ()

theorem runs (h : Free p A B f) : Runs p A B f :=
  (h.valid (N := Unit)).runs () ()

variable {D : ProbeData.{1}} {r : Reader s F N D}

theorem cheap (h : Free p A B f) (l : r.Law p) (L : Type) [Finite L] :
    r.read A B .one (fun (_ : L) _ => f) ≤ 1 := by
  rw [l.constant _ h.valid L, ← Probe.scalar_zero]
  have := (h.hop (M := fun _ _ => True)).price l trivial
  apply Probe.scalar_mono
  simpa

end Free
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal
