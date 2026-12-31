module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello.Talk

/-!
# Prefix extension and flood steps
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello


variable {E : Point} {X : Sys E.R Area} {D : Deck} {c : Run X D}
  {I : Finset ℕ} {A B : Pack D} {S T : Stage D c.toll}
  {x y : Verse X D I} {u : ambient X I} {a b : Seat D c.toll}

lemma Seat.Flood.refill (f : a.Flood b) (fi : I ⊆ D.base)
    (h : u ∈ c.still a A I .wall) :
    ∃ v ∈ zeroOn X I (b.bed A I .wall), u - v ∈ c.still a A I .all := by
  obtain ⟨w,hw,e⟩ := c.lift_wall fi h
  have l : Loose X I (a.bed A I .all ⊔ b.bed A I .wall) := by
    unfold Seat.bed Pack.sheet
    erw [← A.oil.canvas_union]
    exact c.loose_sheet fi (grid_finite.union grid_finite) (grid_low.union grid_low)
  obtain ⟨v,e',hv⟩ := c.pair l (x:=w) (y:=0) (by
    rw [sub_zero]
    exact zeroOn_down f.bed hw)
  rw [sub_zero] at hv
  exact ⟨v,hv,sub_chain e (c.of_sheet (sub_flip e'))⟩

/-- Constraints solvable at the next state. -/
def Writable (S : Stage D c.toll) (R : Pack D → ambient X I → Prop) : Prop :=
  ∀ A x, Before S x A → (∀ B, B < A → R B (x B)) →
    ∃ u, Echo S x A u ∧ R A u

namespace Writable

variable {R : Pack D → ambient X I → Prop}

lemma extend (h : Writable S R) {s : Set (Pack D)} (lo : IsLowerSet s)
    (hx : ∀ A ∈ s, Echo S x A (x A) ∧ R A (x A)) :
    ∃ y, Talk S y ∧ (∀ A, R A (y A)) ∧ ∀ A ∈ s, y A = x A := by
  obtain ⟨y,hy,e⟩ := (Segments.whole lo (Set.subset_univ _)).induct (Set.finite_univ)
    (fun t => ∃ y, (∀ A ∈ t, Echo S y A (y A) ∧ R A (y A)) ∧
      ∀ A ∈ s, y A = x A) ⟨x,hx,by simp⟩ (by
      rintro t sub A n ⟨y,hy,g⟩
      obtain ⟨u,hu,ru⟩ := h A y (fun B lt => (hy B (n.pred trivial lt)).1)
        (fun B lt => (hy B (n.pred trivial lt)).2)
      let z := Function.update y A u
      have e : ∀ B ∈ t, y B = z B := fun B b =>
        (Function.update_of_ne (show B ≠ A from fun he => n.fresh (he ▸ b)) ..).symm
      refine ⟨z,?_,fun B b => (e B (sub b)).symm.trans (g B b)⟩
      rintro B (rfl|b)
      · rw [show z B = u from Function.update_self ..]
        exact ⟨hu.congr (fun C lt => e C (n.pred trivial lt)),ru⟩
      · rw [← e B b]
        exact ⟨(hy B b).1.congr (fun C lt => e C (n.old.low trivial lt.le b)),
          (hy B b).2⟩)
  exact ⟨y,fun A => (hy A trivial).1,fun A => (hy A trivial).2,e⟩

lemma start (h : Writable S R) (prev : ∀ B, B < A → R B 0)
    (pick : R A u) (hu : u ∈ zeroOn X I (S.spot I A .wall)) :
    ∃ x, Talk S x ∧ (∀ B, R B (x B)) ∧ (∀ B, B < A → x B = 0) ∧ x A = u := by
  let y : Verse X D I := Function.update 0 A u
  have a : y A = u := Function.update_self ..
  have e : ∀ B, B < A → y B = 0 := fun _ lt => Function.update_of_ne lt.ne ..
  obtain ⟨x,hx,r,g⟩ := h.extend (x:=y) (isLowerSet_Iic A) (by
    intro B le
    change B ≤ A at le
    have e' : Echo S y B 0 := Echo.zero.congr (fun C lt => (e C (lt.trans_le le)).symm)
    obtain lt|rfl := lt_or_eq_of_le le
    · rw [e B lt]
      exact ⟨e',prev B lt⟩
    · rw [a]
      exact ⟨e'.iff.mpr (by rw [sub_zero]; exact hu),pick⟩)
  exact ⟨x,hx,r,fun B lt => (g B lt.le).trans (e B lt),(g A Set.self_mem_Iic).trans a⟩

lemma free (fi : I ⊆ D.base) :
    Writable S (fun _ (_ : ambient X I) => True) :=
  fun _ _ h _ => (h.echo fi).imp (fun _ g => ⟨g,trivial⟩)

end Writable

lemma start_talk (fi : I ⊆ D.base)
    (hu : u ∈ zeroOn X I (S.spot I A .wall)) :
    ∃ x, Talk S x ∧ (∀ B, B < A → x B = 0) ∧ x A = u := by
  obtain ⟨x,g,_,h⟩ := (Writable.free fi).start (fun _ _ => trivial) trivial hu
  exact ⟨x,g,h⟩

lemma start_measured (fi : I ⊆ D.base)
    (hu : u ∈ c.mode S I A .wall) :
    ∃ x, Talk S x ∧ (∀ B, B < A → x B = 0) ∧
      u - x A ∈ c.mode S I A .all := by
  obtain ⟨v,hv,e⟩ := c.lift_wall fi hu
  obtain ⟨x,g,p,h⟩ := start_talk fi hv
  exact ⟨x,g,p,by rw [h]; exact e⟩

def Tide (S T : Stage D c.toll) : Prop :=
  ∀ A, (S.seat A).Flood (T.seat A)

namespace Tide

lemma le (f : Tide S T) : S ≤ T := fun A => (f A).1

lemma one (o : S.One T A) (f : (S.seat A).Flood (T.seat A)) : Tide S T := by
  intro B
  obtain rfl|ne := eq_or_ne B A
  · exact f
  rw [o.rest B ne]
  exact ⟨le_rfl,rfl⟩

lemma write (f : Tide S T) (fi : I ⊆ D.base) (hx : Talk S x) :
    Writable T (fun A v => x A - v ∈ c.mode S I A .all) := by
  intro A y before g
  obtain ⟨w,hw⟩ := before.echo fi
  have h : x A - w ∈ c.mode S I A .wall :=
    ((hx A).sub (hw.earlier (f A).1)).wall fi g
  obtain ⟨v,vwall,e⟩ := (f A).refill fi h
  exact ⟨w + v,hw.iff.mpr (by simpa), by dsimp only; rw [← sub_sub]; exact e⟩

lemma surj (f : Tide S T) (fi : I ⊆ D.base) (hx : Talk S x) :
    ∃ y, Talk T y ∧ Silent S (x - y) := by
  obtain ⟨y,t,g,_⟩ := (f.write fi hx).extend (x:=0) isLowerSet_empty (by simp)
  exact ⟨y,t,g⟩

lemma write_zero (f : Tide S T) (fi : I ⊆ D.base) :
    Writable T (fun A v => v ∈ c.mode S I A .all) := by
  simpa only [Pi.zero_apply, zero_sub, Submodule.neg_mem_iff] using f.write fi Talk.zero

lemma realize (f : Tide S T) (fi : I ⊆ D.base)
    (hu : u ∈ c.mode T I A .wall) (old : u ∈ c.mode S I A .all) :
    ∃ x, Talk T x ∧ Silent S x ∧ u - x A ∈ c.mode T I A .all := by
  obtain ⟨v,hv,e⟩ := c.lift_wall fi hu
  obtain ⟨x,g,s,_,h⟩ := (f.write_zero fi).start (fun _ _ => Submodule.zero_mem _)
    (sub_end (sub_flip (c.still_anti (f A).1 e)) old) hv
  exact ⟨x,g,s,h.symm ▸ e⟩

end Tide

namespace Stage.One

lemma mode_eq (o : S.One T A) (ne : B ≠ A) (t : Tag D) :
    c.mode T I B t = c.mode S I B t := by
  unfold Run.mode
  rw [o.rest B ne]

lemma silent_else (o : S.One T A) (s : Silent S x) (ne : B ≠ A) :
    x B ∈ c.mode T I B .all := by rw [o.mode_eq ne]; exact s _

lemma kernel_wall (o : S.One T A) (fi : I ⊆ D.base)
    (g : Talk T x) (s : Silent S x) :
    x A ∈ c.mode T I A .wall :=
  (g _).wall fi (fun _ lt => o.silent_else s lt.ne)

lemma silent (o : S.One T A) (s : Silent S x)
    (a : x A ∈ c.mode T I A .all) :
    Silent T x := by
  intro B
  obtain rfl|ne := eq_or_ne B A
  · exact a
  exact o.silent_else s ne

lemma echo_else (o : S.One T A) (ne : B ≠ A) (g : Talk S x) :
    Echo T x B (x B) :=
  (g B).earlier (o.rest B ne).ge

lemma before (o : S.One T A) (g : Talk S x) : Before T x A :=
  fun _ lt => o.echo_else lt.ne g

end Stage.One

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello
