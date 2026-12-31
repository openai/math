module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Target

/-!
# Functoriality of Board laws
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y.Board

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {V : Type} [AddCommGroup V] [Module ℚ V] {E : Point} {T T' X : Type}
  [AddCommGroup T] [Module E.R T] [AddCommGroup T'] [Module E.R T']
  [AddCommGroup X] [Module E.R X] (s : Board K V E T X)

omit [AddCommGroup T] [Module E.R T] in
theorem Ortho.wt {s : Board K V E T X} {ι : Type} [Fintype ι] {p : ι → V}
    (h : s.Ortho p) (i : ι) : s.wt (p i) = 1 := by
  classical
  simpa [apply_ite (Rat.cast : ℚ → ℝ), ite_pow] using h (fun j => if j = i then 1 else 0)

/-- Restrict output ambient group. Allow arbitrary linear map on source. -/
def clip (f : T' →ₗ[E.R] T) (A : Submodule E.R X) : Board K V E T' A where
  m := s.m
  uses := s.uses
  aux := s.aux
  wt := s.wt
  pair := s.pair
  fair := s.fair
  cover := s.cover
  W d := (s.W d).comap A.subtype
  ker e x y d := (s.ker e x y d).comap A.subtype
  small r t := s.small r (f t)
  low d r x := s.low d r x.val

structure Plant (f : T' →ₗ[E.R] T) (A : Submodule E.R X)
    (Z : s.Moves) (Z' : (s.clip f A).Moves) : Prop where
  ok (d) : s.W d ≤ A
  val {x p a v h} : s.uses x → s.wt p = 1 → 0 < a → 1 ≤ h →
    ∀ t, (Z' x p a v h t).val = Z x p a v h (f t)
  bad {x p a v h} : ¬(s.uses x ∧ s.wt p = 1 ∧ 0 < a ∧ 1 ≤ h) →
    Z' x p a v h = 0

omit [AddCommGroup V] [Module ℚ V] in
theorem plant (f : T' →ₗ[E.R] T) (A : Submodule E.R X)
    (ok : ∀ d, s.W d ≤ A) {c : ℕ} {Z : s.Moves} (laws : s.Plays c Z) :
    ∃ Z', s.Plant f A Z Z' := by
  classical
  refine ⟨fun x p a v h => if u : s.uses x ∧ s.wt p = 1 ∧ 0 < a ∧ 1 ≤ h then
    ((Z x p a v h).comp f).codRestrict A (fun t =>
      ok _ (laws.mem u.1 u.2.1 u.2.2.1 v u.2.2.2 (f t)))
    else 0, ok, ?_, ?_⟩
  · intro x p a v h hx hp ha hh t
    rw [dite_eq_left ⟨hx,hp,ha,hh⟩]
    rfl
  · intro x p a v h bad
    exact dite_eq_right bad

private theorem in_clip {A U W : Submodule E.R X}
    (h : W ≤ A) {x : A} (hx : x.val ∈ (U ⊔ W : Submodule E.R X)) :
    x ∈ (U.comap A.subtype ⊔ W.comap A.subtype : Submodule E.R A) := by
  obtain ⟨u,hu,v,hv,e⟩ := Submodule.mem_sup.mp hx
  have hm : u ∈ A := by rw [← add_sub_cancel_right u v,e]; exact A.sub_mem x.2 (h hv)
  exact Submodule.mem_sup.mpr ⟨⟨_,hm⟩,hu,⟨_,h hv⟩,hv,Subtype.ext e⟩

namespace Plant

variable {s} {f : T' →ₗ[E.R] T} {A : Submodule E.R X} {Z : s.Moves} {Z' : (s.clip f A).Moves}
variable (p₀ : s.Plant f A Z Z')
include p₀

omit [AddCommGroup V] [Module ℚ V] in
theorem plays {c} (laws : s.Plays c Z) : (s.clip f A).Plays c Z' := by
  obtain ⟨_,val,_⟩ := p₀
  refine ⟨?_, ?_, ?_⟩
  · intro x hx p hp a ha v h hh t
    change (Z' x p a v h t).val ∈ s.W _
    rw [val hx hp ha hh]
    exact laws.mem hx hp ha v hh _
  · intro x hx p hp a ha v h h' hh ge t
    change (Z' x p a v h' t).val - (Z' x p a v h t).val ∈ s.W _
    rw [val hx hp ha hh,val hx hp ha (hh.trans ge)]
    exact laws.compat hx hp ha v hh ge _
  · intro x hx p hp a ha v h hh R hR t ht H hH
    refine (laws.radius hx hp ha v hh hR (t := f t) ht hH).imp fun m hm => ?_
    change s.low _ _ (m • (Z' x p a v h t).val)
    rw [val hx hp ha hh]
    exact hm

theorem laws {k} (laws : s.Laws k Z) : (s.clip f A).Laws k Z' := by
  have cast (m : E.M) (t) : f (m • t) = m • f t := f.map_smul (E.of m) _
  have pl := p₀.plays laws.plays
  obtain ⟨ok,val,_⟩ := p₀
  refine ⟨pl, ?_, ?_⟩
  · intro ι _ p hp x hx v g hg h c a ha big B D hB hd hD t ht w hw hl
    refine (laws.independent ι (p := p) hp hx v hg ha big hB hd hD
      (t := fun i => f (t i)) ht (w := w.val) hw ?_).imp fun m hm i => ?_
    · have all i := @val x (p i) a v h hx (hp.wt i) ha ((k.peak _).depth_ge g)
      change s.low _ _ ((∑ i, Z' x (p i) a v h (t i)).val - w.val) at hl
      simp only [AddSubmonoidClass.coe_finsetSum, all] at hl
      exact hl
    · change s.small B (f _)
      rw [cast]
      exact hm i
  · intro ι _ x y hx hy ne e τ he p hp q hq b c n r hr hb hc hn a ha u hu uc
        P Q hP hQ wp wq S h k hk R hR t ht H hH D
    refine (laws.bridges ι hx hy ne he hp hq b c n hr hb hc hn ha hu uc
      hP hQ wp wq S h k hk hR (t := f t) ht hH).imp ?_
    rintro m ⟨g,hg,good⟩
    refine ⟨⟨_,ok _ hg⟩,hg,fun v hv => ?_⟩
    obtain ⟨z,hz,lo,goal⟩ := good v hv
    refine ⟨⟨_,ok _ hz⟩,hz,lo,in_clip (ok _) ?_⟩
    have all i := @val y (q i) a v (k v) hy (hq i) ha (hk v hv).2.1
    simp only [Submodule.coe_sub, Submodule.coe_smul_of_tower, AddSubmonoidClass.coe_finsetSum,
      all, val hx hp ha (hk v hv).1, cast]
    exact goal

end Plant

theorem clip_laws (f : T' →ₗ[E.R] T) (A : Submodule E.R X)
    (ok : ∀ d, s.W d ≤ A) {k : Knobs}
    (laws : ∃ Z, s.Laws k Z) :
    ∃ Z, (s.clip f A).Laws k Z := by
  obtain ⟨_,laws⟩ := laws
  obtain ⟨_,p⟩ := s.plant f A ok laws.plays
  exact ⟨_,p.laws laws⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Y.Board
