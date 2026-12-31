module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Reader.Open
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Funded.Activate
public import OAI.NumberTheory.Langlands.LatticeModifications.RushWeather
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Wind
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vice.Book.Time.Flow

/-!
# Opening the reader at a climate-certified coast
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Supply Emission

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable {L : Ac.{0}} [Tensor L] [Serre.Available.{0}]
variable {G : GGov g L}
variable {D : Depot L}
variable {I J : Type} {U : UFrame I} {V : UFrame J}

open Vice Rush
variable {v : EraStock G} {p : Spark g} {A : Face}
variable {s : Stage g.d.N} {Ang : Type} {P : Nat.Primes}
variable {x y : s.Packet} {Ω : UFrame Ang} {Q : Service g.setup L P}


namespace Service

/-- Climate certificate in deep years. -/
def Harbor (g : Config F) (Q : Service g.setup L P) : Prop :=
  ∀ {s : Stage g.d.N} {p : Spark g} {A : Face},
    p.Short → p.face ⊆ A →
    ∀ {I J : Type} {U : UFrame I} {V : UFrame J}
      {b : U.Branch V} {y : s.Packet} {k z},
      Nub.DeepOver b y k z →
      GoodStage (fork b ⊤) A (fun j => g.coast Q.scope y (k j) (z j) p.colors)

variable {R : Q.Reader v s Ang} {q : Fuel}

lemma Reader.Live.admit (h : R.Live x y Ω) (s : v.Sound)
    (f : Q.Funded q) (m : Harbor g Q) :
    R.Open x y Ω where
  toLive := h
  sound := s
  finale {I J U V B b d W p A} t hp ha := by
    have nt := s U d hp ha
    have u := t.post (stageStep V)
    have c := m hp ha (t.sound y).deep
    exact {
      sunrise := nt.sunrise ⊤
      active := f.active nt.nonempty t.ci (fork_final f.tempo) c.season
        (fun _ => c.inside) t.thick
      ignited := h.lit u
      lets := (h.goes u hp ha).lets _ _
      rolls := fork_rolls
      le ht := staged_le f.tempo ht
    }

end Service

end OAI.NumberTheory.Langlands.ArithmeticShtukas
