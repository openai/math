module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Knife
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Scroll

/-! # Additive finite support cocones -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category Preadditive

namespace BSD.P4.Rec

variable {C : Type*} [Category C] [Preadditive C]


variable {A B : C}

/-- The exhaustion property for inputs `test s x` of height below `s`.
We allow even a nonmonotone filtration; it suffices that tests from
a sufficiently high threshold serve to glue a functional from a family
consistent there.
-/
def Exhaust (test : ∀ {X : C}, ℝ → (X ⟶ A) → Prop) : Prop :=
  ∀ (c : ℝ) {W : C} (f : ℝ → (A ⟶ W)),
    (∀ ⦃s t⦄, c ≤ s → s ≤ t → ∀ ⦃X : C⦄ ⦃x⦄, test (X:=X) s x → x ≫ f t = x ≫ f s) →
    ∃! g, ∀ ⦃s⦄, c ≤ s → ∀ ⦃X : C⦄ ⦃x⦄, test (X:=X) s x → x ≫ g = x ≫ f s

namespace Exhaust

variable {test : ∀ {X : C}, ℝ → (X ⟶ A) → Prop}

omit [Preadditive C] in
lemma ext (h : Exhaust test) (c : ℝ) {W : C} {g k : A ⟶ W}
    (e : ∀ ⦃s⦄, c ≤ s → ∀ ⦃X : C⦄ ⦃x⦄, test (X:=X) s x → x ≫ g = x ≫ k) :
    g = k :=
  (h c (fun _ => k) (by intros; rfl)).unique e (by intros; rfl)

omit [Preadditive C] in
lemma full (all : ∀ ⦃X : C⦄ s x, test (X:=X) s x) : Exhaust test := by
  intro c W f h
  have e (s) (hs : c ≤ s) : f s = f c := by simpa using h le_rfl hs (all c (𝟙 _))
  refine ⟨f c, fun _ hs _ _ _ => by rw [e _ hs], ?_⟩
  intro g k
  simpa using k le_rfl (all c (𝟙 _))

lemma two {B D : C} (fst : A ⟶ B) (snd : A ⟶ D) (inl : B ⟶ A) (inr : D ⟶ A)
    (total : fst ≫ inl + snd ≫ inr = 𝟙 _)
    {l : ∀ {X : C}, ℝ → (X ⟶ B) → Prop} {r : ∀ {X : C}, ℝ → (X ⟶ D) → Prop}
    (hl : Exhaust l) (hr : Exhaust r)
    (left : ∀ ⦃X : C⦄ ⦃s x⦄, l (X:=X) s x → test s (x ≫ inl))
    (right : ∀ ⦃X : C⦄ ⦃s x⦄, r (X:=X) s x → test s (x ≫ inr))
    (split : ∀ ⦃X : C⦄ ⦃s x⦄, test (X:=X) s x → l s (x ≫ fst) ∧ r s (x ≫ snd)) :
    Exhaust test := by
  intro c W f h
  obtain ⟨b,hb,ub⟩ := hl c (fun s => inl ≫ f s) fun _ _ hs hst _ _ hx =>
    by rw [← assoc,h hs hst (left hx),assoc]
  obtain ⟨d,hd,ud⟩ := hr c (fun s => inr ≫ f s) fun _ _ hs hst _ _ hx =>
    by rw [← assoc,h hs hst (right hx),assoc]
  refine ⟨fst ≫ b + snd ≫ d, ?_, ?_⟩
  · intro s hs X x hx
    rw [comp_add, ← assoc, hb hs (split hx).1, ← assoc x snd, hd hs (split hx).2]
    simpa using x ≫= total =≫ f s
  · intro g k
    have lb : inl ≫ g = b :=
      ub _ (fun _ hs _ _ hx => by rw [← assoc,k hs (left hx), assoc])
    have rd : inr ≫ g = d :=
      ud _ (fun _ hs _ _ hx => by rw [← assoc,k hs (right hx), assoc])
    simpa [lb,rd] using total.symm =≫ g

end Exhaust

namespace Trim

variable {S : Trim A}

lemma Below.tail_post {X : C} {s} {x : X ⟶ A} (h : S.Below s x) (a) :
    S.Below s (x ≫ S.tail a) := by
  rw [Below, assoc,S.meet,(h.mono (le_max_right ..)).tail]

end Trim

namespace Deck.Optic.Repair

variable {r : Radii} {X K : CochainComplex C ℤ} {D : Deck r X K}
    {R : Stack C} {Cpt L : CochainComplex C ℤ} {P : D.Optic Cpt}
    (S : P.Repair L R.head) (T : D.Knife R)

variable {i : ℤ}

def warm (i) {W} (s : ℝ) (x : W ⟶ S.cx.X i) : Prop :=
  (D.s i).Below s (x ≫ S.toA i)

lemma exhaust (h : Exhaust (D.s i).Below) : Exhaust (S.warm i) := by
  refine Exhaust.two (S.sum i).fst (S.toA i) (S.sum i).inl ((D.high i).π ≫ (S.sum i).inr)
    ?_ (Exhaust.full (test := fun _ _ => True) (by intros; trivial)) h ?_ ?_ ?_
  · simp [toA]; exact (S.sum i).total
  · intro W s x _
    simp [warm,Trim.Below,toA]
  · intro W s x hx
    simpa [warm,toA,(D.high i).π_ι] using! hx.tail_post r.ν
  · exact fun _ _ _ hx => ⟨trivial,hx⟩

lemma into_warm {s} (hs : r.ν ≤ s) (i) : S.warm i s (S.into T s i) := by
  rw [warm, into_toA]; exact T.below_flow hs i

lemma into_ext (h : Exhaust (D.s i).Below) {W}
    {a b : S.cx.X i ⟶ W}
    (w : ∀ s, S.into T s i ≫ a = S.into T s i ≫ b) : a = b := by
  apply (S.exhaust h).ext r.ν
  intro s hs X x hx
  rw [← (S.factor T hs _).mpr hx]
  simp only [assoc,w]

lemma extend (h : Exhaust (D.s i).Below) {W}
    (a : ∀ s, (R.slot s).term i ⟶ W)
    (w : ∀ s t, s ≤ t → R.slide s t i ≫ a t = a s) :
    ∃ g, ∀ s, S.into T s i ≫ g = a s := by
  obtain ⟨g,hg,_⟩ := (S.exhaust h) r.ν (fun s => S.out T s i ≫ a s)
    fun s t hs hst X x hx => by
      rw [← (S.factor T hs _).mpr hx]
      simp [into_out_assoc,w _ _ hst]
  have e s (hs : r.ν ≤ s) : S.into T s i ≫ g = a s := by
    rw [hg hs (S.into_warm T hs i),retract_assoc]
  refine ⟨g,fun s => ?_⟩
  rw [← S.slide_into T (le_max_left s r.ν), assoc,e _ (le_max_right ..), w _ _ (le_max_left ..)]

@[instance_reducible]
def scroll (rx : Reactor R)
    (he : ∀ i, Exhaust (D.s i).Below)
    (hd : ∀ s i, rx.d s i = S.cut T s i) :
    Scroll rx where
  z := S.cx
  inc := S.into T
  inc_slide := S.slide_into T
  inc_d hs h i := by
    rw [cx_d,S.into_diff T hs h, Reactor.jump, hd, assoc]
  ext := S.into_ext T (he _)
  cocone := S.extend T (he _)

end Deck.Optic.Repair

namespace Trim

variable {J : Type*} [Category J] {F : J ⥤ C} {c : Cocone F}

/-- Exhaustion criterion via a colimit that captures bounded testers. -/
lemma exhaust (S : Trim c.pt) (hc : IsColimit c)
    (bounded : ∀ j, ∃ s, S.Below s (c.ι.app j))
    (factor : ∀ ⦃s X x⦄, S.Below s (x : X ⟶ _) → ∃ j z, z ≫ c.ι.app j = x) :
    Exhaust S.Below := by
  intro d W f h
  have this (j) : ∃ s ≥ d, S.Below s (c.ι.app j) := by
    obtain ⟨u,hu⟩ := bounded j
    exact ⟨_, le_max_left d u, hu.mono (le_max_right ..)⟩
  choose s le low using this
  let b : Cocone F :=
    Cocone.mk W {
      app := fun j => c.ι.app j ≫ f (s j)
      naturality := by
        intro i j m
        change _ = _ ≫ 𝟙 W
        erw [comp_id, ← h (le i) (le_max_left _ (s j)) (low i),
          ← h (le j) (le_max_right (s i) _) (low j),
          Cocone.w_assoc] }
  have get (j) : c.ι.app j ≫ hc.desc b = c.ι.app j ≫ f (s j) := hc.fac b j
  refine ⟨hc.desc b, ?_, fun g hg => hc.hom_ext (fun j =>
    (hg (le j) (low j)).trans (get j).symm)⟩
  intro u hu X x hx
  obtain ⟨j,z,rfl⟩ := factor hx
  erw [assoc,get,← h hu (le_max_left _ (s j)) hx, assoc,
      h (le j) (le_max_right u _) (low j)]

end Trim

namespace Scan

variable {X Y K L : C} {S : Scan X K} {T : Scan Y L}

lemma Strict.below {f : X ⟶ Y} {r : S.A ⟶ T.A} {g : K ⟶ L}
    (h : S.Strict T f r g) {W s} {x : W ⟶ S.A} (k : S.Below s x) :
    T.Below s (x ≫ r) := by
  rw [Trim.Below,assoc,h.tail,k.tail_assoc,zero_comp]

lemma duo_exhaust (x : BinSum X Y) (a : BinSum S.A T.A) (k : BinSum K L)
    (p : Exhaust S.Below) (q : Exhaust T.Below) :
    Exhaust (S.duo T x a k).Below :=
  Exhaust.two _ _ _ _ a.total p q
    (fun _ _ _ => (S.strict_inl T x a k).below)
    (fun _ _ _ => (S.strict_inr T x a k).below)
    (fun _ _ _ h => ⟨(S.strict_fst T x a k).below h, (S.strict_snd T x a k).below h⟩)

end Scan
end BSD.P4.Rec

end OAI.NumberTheory.BirchSwinnertonDyer
