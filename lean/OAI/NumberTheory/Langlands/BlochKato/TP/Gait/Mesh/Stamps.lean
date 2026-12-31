module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Mesh.Coin
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Mesh.BuildUp

/-!
# Through every stamp

Residue criterion for payroll and incidence: all stamp congruences.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Mesh

open Studio Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {D : Cadre K} {dye : D.Pigment} {B : Braid D dye} {T : TanShift D.E}
  {m : ℕ} [NeZero m]

local notation "R" => rim B.bass T

variable {v} {z : (rim B.bass T).wire v} {f : T.Ω → D.M (.pair m)}

lemma Tab.pay (s : Slides B T m) {d e} (dv : d ≤ v) (ev : e ≤ v) (h : Tab B T m z f) :
    (R).Payroll m v d e z ↔
    ∀ᶠ ω in T.env, f ω ∈ D.X (.pair m) d ⊔ D.X (.pair m) e := by
  have bill (a : Coins (D := D) T d) (b : Coins (D := D) T e) :
      (∃ t ∈ (R).L v, z = (R).rise d v (mint B T a) + (R).rise e v (mint B T b) + m • t) ↔
      ∀ᶠ ω in T.env, tag T m a ω + tag T m b ω = f ω := by
    simp_rw [← sub_eq_iff_eq_add']
    rw [(h.sub ((s.rise dv a).add (s.rise ev b))).killed]
    exact eventually_congr (.of_forall fun _ => sub_eq_zero.trans eq_comm)
  constructor
  · rintro ⟨t,lt,_,⟨a,rfl⟩,_,⟨b,rfl⟩,p⟩
    refine ((bill a b).mp ⟨t,lt,p⟩).mono fun ω e =>
      Submodule.mem_sup.mpr ⟨_, ?_, _, ?_, e⟩
    all_goals exact Subtype.property _
  · intro k
    obtain ⟨x,_,t⟩ := h
    let π (d) : (D.tower d).Full →ₗ[D.E.R] D.M (.pair m) :=
      (D.X _ d).subtype.comp ((D.tower d).proj m)
    let S : Set ((D.tower v).Full × (D.tower d).Full × (D.tower e).Full) :=
      {p | π d p.2.1 + π e p.2.2 = π v p.1}
    have stab : D.E.Stable S := by
      intro g p hp
      change _ + _ = _ at hp ⊢
      simp only [Prod.smul_fst,Prod.smul_snd]
      rw [D.E.equivar_linearMap (π d) g, D.E.equivar_linearMap (π e) g,
         D.E.equivar_linearMap (π v) g, ← smul_add,hp]
    have a : ∀ᶠ ω in T.env, ∃ p, (T.rep x ω,p) ∈ S := by
      filter_upwards [k,t] with ω h t
      obtain ⟨_,h1,_,h2,E⟩ := Submodule.mem_sup.mp h
      obtain ⟨y,e1⟩ := (B.bass_ok d).onto m ⟨_,h1⟩
      obtain ⟨w,e2⟩ := (B.bass_ok e).onto m ⟨_,h2⟩
      exact ⟨(y,w),(congrArg₂ (· + ·) (congrArg Subtype.val e1) (congrArg Subtype.val e2)).trans
        (E.trans t.symm)⟩
    obtain ⟨p,P⟩ := T.solve _ (.of_forall fun _ => stab) x a
    obtain ⟨u,l,b⟩ := (bill (T.split p).1 (T.split p).2).mpr (by
      filter_upwards [t,P,T.rep_split p] with ω e h r
      rw [← r] at h
      exact Eq.trans h e)
    exact ⟨_,l,_,mint_L ..,_,mint_L ..,b⟩

private lemma compact_arrear {E : Point} {X : Type} [AddCommGroup X] [Module E.R X]
    {M N V : Submodule E.R X} (m : E.Stone M) (n : E.Stone N)
    (mv : M ≤ V) (nv : N ≤ V) :
    E.Compact (((M ⊔ N).comap V.subtype) : Set V) := by
  let f := (Submodule.inclusion mv).coprod (Submodule.inclusion nv)
  have e : (M ⊔ N).comap V.subtype = f.range := by
    ext x
    constructor
    · intro h
      obtain ⟨a,u,b,v,e⟩ := Submodule.mem_sup.mp h
      exact ⟨(⟨a,u⟩,⟨b,v⟩),Subtype.ext e⟩
    · rintro ⟨⟨a,b⟩,rfl⟩
      exact Submodule.mem_sup.mpr ⟨_,a.property,_,b.property,rfl⟩
  rw [e]
  exact (m.prod n).linear_range f

structure Ground (B : Braid D dye) (T : TanShift D.E) (m : ℕ) [NeZero m] : Prop extends
    Slides B T m where
  rect : (D.rect (.pair m)).Rect

lemma Tab.pay_all (g : Ground B T m) {ι : Type} (d e : ι → ℕ →₀ Pole K)
    (dv : ∀ i, d i ≤ v) (ev : ∀ i, e i ≤ v)
    (h : Tab B T m z f) :
    (∀ i, (R).Payroll m v (d i) (e i) z) ↔
    ∀ᶠ ω in T.env, ∀ i, f ω ∈ D.X (.pair m) (d i) ⊔ D.X (.pair m) (e i) := by
  simp_rw [h.pay g.toSlides (dv _) (ev _)]
  constructor
  swap
  · exact fun p i => p.mono fun _ b => b i
  intro P
  obtain ⟨x,_,p⟩ := h
  let V := D.X (.pair m) v
  let y : T.copy V := T.extend ((D.tower v).proj m) x
  have eqn : ∀ᶠ ω in T.env, V.subtype (T.rep y ω) = f ω := by
    filter_upwards [T.rep_extend ((D.tower v).proj m) x, p] with ω h t
    dsimp only [y]
    rw [h]
    exact t
  let A i := (D.X (.pair m) (d i) ⊔ D.X (.pair m) (e i)).comap V.subtype
  have c i : D.E.Compact (A i : Set V) :=
    compact_arrear (g.rect.stone _) (g.rect.stone _) (g.rect.mono (dv i)) (g.rect.mono (ev i))
  have for_one i : ∀ᶠ ω in T.env, T.rep y ω ∈ A i := by
    filter_upwards [eqn,P i] with ω e h
    rw [← e] at h
    exact h
  have all := buildup T (g.rect.stone v) (g.rect.finite v) A c y for_one
  filter_upwards [eqn,all] with ω e a
  rw [← e]
  exact a

lemma Tab.lands (g : Ground B T m) {s : Signal K}
    (test : Pole K → Pole K → Prop) (pos : ∀ p q, test p q → 0 ≤ p ∧ 0 ≤ q)
    {z : (R).wire s.v} (h : Tab B T m z f) :
    (R).Lands s m test z ↔
    ∀ᶠ ω in T.env, f ω ∈ Echo.kernel D (.pair m) s.x s.y test s.v := by
  let I := {p : Pole K × Pole K // test p.1 p.2}
  let d (i : I) := s.v - Finsupp.single s.x i.val.1
  let e (i : I) := s.v - Finsupp.single s.y i.val.2
  refine Iff.trans ?_ ((h.pay_all g d e ?_ ?_).trans ?_)
  · simp [Rim.Lands,I,d,e]
  · intro i
    exact sub_le_self _ (Finsupp.single_nonneg.mpr (pos _ _ i.property).1)
  · intro i
    exact sub_le_self _ (Finsupp.single_nonneg.mpr (pos _ _ i.property).2)
  · refine eventually_congr (h.mem.mono fun ω p => ?_)
    change _ ↔ f ω ∈ D.X (.pair m) s.v ⊓
      ⨅ x, ⨅ y, ⨅ (_ : test x y),
        D.X (.pair m) (s.v - Finsupp.single s.x x) ⊔ D.X (.pair m) (s.v - Finsupp.single s.y y)
    rw [Submodule.mem_inf, and_iff_right p]
    simp [I,d,e]

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Mesh
