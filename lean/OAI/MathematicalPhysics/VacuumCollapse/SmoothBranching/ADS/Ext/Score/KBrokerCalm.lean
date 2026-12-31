module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Score.Hall.Roll

/-!
# Paying for a roll

If, upon rolling a dial, effective terms are constrained by the
grammar to be independent of the dial, then they cannot occur at
degrees where the dial has nonzero rate.

For optical terms pass the independence constraint from a scalar
grammar to an optical one by tensoring. We can also use a cut
*inside* a packet: it suffices to know that the packet input
grammar constrains sheets that are free of all clocks through the
cut.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Score

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Set DSL Logic ZoomCalc

variable [Zoom] {t : Tune} {σ β ρ : Type}
variable {H : Hall σ β ρ} {L : Lines t σ β ρ} {G : Cuts t σ β ρ}
  {k : Inputs t σ β ρ} {τ : Dial σ} {D : Set (MI σ)} {v : ℕ → Cases β ρ}
  {s : Set t.Packet} {u : Set t.Note} {d : MI σ}

private theorem untwist {X : Type} {U : Set X} {F : ℕ → Series σ (X → KC)}
    (down : MI.Down D) (h : Twist τ D U F) (hd : d ∈ D) (hr : τ.rate d ≠ 0)
    (he : ∀ n, ∀ i ∈ D, EqOn (F n i) (F 0 i) U) :
    EqOn (F 0 d) 0 U := by
  obtain ⟨i, hi⟩ := exists_add_of_le (τ.le hr)
  rw [add_comm] at hi
  subst d
  have t := h hd
  obtain ⟨p, hp, -⟩ := t.bounded
  have c := PolyAt.const ⟨p, hp 0⟩
  have e := t.uniq (c.congr (fun n => (he n i (down.mem hd le_self_add)).symm) (fun _ _ => rfl))
  exact fun x hx => (mul_eq_zero.mp (e hx)).resolve_left hr

/-- Vanishing of effective outputs at this cut. -/
structure EmptyAt [Finite σ] (sc : Score t) (m : Ink t σ) (Ω : Avg.Port) (u : Set t.Note)
    (d : MI σ) : Prop where
  h : sc.h m u d = 0
  e : sc.e m u d = 0
  ham : EqOn (sc.ham m u d) 0 (Avg.over Ω)

namespace Hall

/-- Calmness at a target cut. It suffices that the grammar constrain
fields **free** through the target cut. -/
structure Calm (H : Hall σ β ρ) (G : Cuts t σ β ρ)
    (s : Set t.Packet) (u : Set t.Note) (v : ℕ → Cases β ρ) : Prop where
  packet : IsLowerSet s
  cut : IsLowerSet u
  sub : t.cut s ⊆ u
  field {i f} : i ∈ H.D → G s i f → (∀ b, Clocks.Free u (f b)) →
    ∀ n, f.slice (v n) = f.slice (v 0)
  ether {f} : H.ether f → ∀ n, f.slice (v n) = f.slice (v 0)

namespace Roll

private theorem vacuum (r : H.Roll L G k τ D v) (c : H.Calm G s u v)
    (hd : d ∈ D) (hr : τ.rate d ≠ 0)
    {F : Cases β ρ → Logic.Meter σ t.key}
    (h : TwistMat τ D (fun n => F (v n)))
    (ok : ∀ i ∈ H.D, Logic.OK (G s).sliced i (fun b => F b i))
    (free : ∀ i ∈ H.D, ∀ b, Clocks.Free u (F b i)) : F (v 0) d = 0 := by
  funext z
  apply Matrix.ext
  intro j l
  refine untwist r.down (h j l) hd hr ?_ (x := z) trivial
  intro n i hi
  have hfree (b : β) : Clocks.Free u
      (fun z : Site t.key ρ => F (b,z.2.1) i (z.1,z.2.2) j l) :=
    fun _ ha θ x y => congrArg (fun m => m j l)
      (free i (r.through hi) (b,y.1) _ ha θ x y.2)
  exact fun z _ => congrFun (c.field (r.through hi) (ok i (r.through hi) j l) hfree n) z

variable [Finite σ] [Finite ρ] [Theory] [Lucid.LucidTheory]

private theorem optic (r : H.Roll L G k τ D v) (c : H.Calm G s u v)
    (hd : d ∈ D) (hr : τ.rate d ≠ 0)
    {F : Cases β ρ → Series σ (GO t.key)}
    (h : Twist τ D (Avg.over (H.Ω (v 0))) (fun n => F (v n)))
    (ok : ∀ i ∈ H.D, Lucid.tint H.ether (G s i) H.Ω (fun b => F b i))
    (free : ∀ i ∈ H.D, ∀ b, Clocks.Free u (F b i)) :
    EqOn (F (v 0) d) 0 (Avg.over (H.Ω (v 0))) := by
  refine untwist r.down h hd hr ?_
  intro n i hi
  have link := r.played.chain.guided.link c.packet isLowerSet_univ (subset_univ _)
  rw [Tune.cut_univ] at link
  -- Apply tensor projection to land in the optical grammar
  -- spun from *constrained* sheets.
  have tint : Lucid.tint H.ether
      (fun f => G s i f ∧ ∀ b, Clocks.Free u (f b)) H.Ω (fun b => F b i) := by
    have proj : (fun b => Clocks.before u (F b i)) = (fun b => F b i) :=
      funext fun b => (free _ (r.through hi) b).before_eq
    rw [← proj]
    exact Lucid.before (ok i (r.through hi)) (fun _ hf =>
      ⟨link.before c.cut c.sub (subset_univ _) (r.through hi) hf,
        fun _ => Clocks.free_before _ _⟩)
  rintro ⟨θ,z⟩ hz
  exact tint.eqAt (by rw [r.port n]; exact hz) hz (fun _ he => congrFun (c.ether he n) z)
    (fun _ hf => congrFun (c.field (r.through hi) hf.1 hf.2 n) _)

variable [ArcTheory] [RawTheory] [Logic.Theory] [Avg.PersistTheory]

/-- No effective response at a degree with nonzero dial rate. -/
theorem empty (r : H.Roll L G k τ D v) (c : H.Calm G s u v)
    (hd : d ∈ D) (hr : τ.rate d ≠ 0) :
    (H.score L (v 0)).EmptyAt (k (v 0)) (H.Ω (v 0)) u d := by
  have p := r.played.correct
  constructor
  · exact r.vacuum c hd hr (F := fun b => (H.score L b).h (k b) u)
      (r.h u) (fun _ => p.h c.packet c.cut c.sub) (fun _ => p.h_free c.cut)
  · exact r.vacuum c hd hr (F := fun b => (H.score L b).e (k b) u)
      (r.e u) (fun _ => p.e c.packet c.cut c.sub) (fun _ => p.e_free c.cut)
  · exact r.optic c hd hr (F := fun b => (H.score L b).ham (k b) u)
      (r.ham c.cut) (p.ham c.packet c.cut c.sub).ok (fun _ => p.ham_free c.cut)

end Roll
end Hall

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Score
