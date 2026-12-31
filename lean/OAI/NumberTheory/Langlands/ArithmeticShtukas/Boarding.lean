module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Reader.Park
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Beam.WideHome

/-!
# Through-bill for homes from narrower years
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Lander Rush Supply Emission
open Vice

variable {E : Type} [Field E] [NumberField E] {g : Config E}
variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {C : Costumer K} {S : Script}
variable {G : GGov g K}

variable {s : Stage g.d.N} {Ang : Type} {q : Nat.Primes} {l : g.setup.Scope q}
variable (P : Plate l C S) (v : Variable K G.script Multiplier)
variable (R : P.wideService.service.Reader (v.stock G) s Ang)

open Mountain
variable {P v R} {x y : s.Packet} {Ω : UFrame Ang}
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {B : Book s Ang q J} {b : U.Branch V}
variable {e : I → Multiplier} {W : J → Multiplier}
variable {z : v.Layout} {a : P.wideFilm.reel.Layout}
variable {p : Spark g} {F c : Face} {i : G.Pad U}

omit [Serre.Available] in
/-- The voyage, at every width. -/
private lemma retake (t : B.Time x Ω b e W) (d : I → Multiplier) :
    ∃ w, B.Time x Ω b d w :=
  ⟨fun j => ⟨_,mul_pos (B.t j).2 (d (b.base j)).2⟩, t.pace, fun _ => rfl⟩

lemma Service.Reader.Bascule.arrive (h : R.Bascule P v x y Ω) (t : B.Time x Ω b e W)
    (hz : z.Valid) (ha : a.Valid)
    (conn : ∀ ⦃d w⦄, B.Time x Ω b d w →
      (R.close B b d w).Connects (fun _ => z) (fun _ => a))
    (hp : p.Short) (hF : p.face ⊆ F) (ne : c.Nonempty)
    (hi : (G.workPatch p F).Fits ⊤ c F i)
    {beam : Beam c} (hl : beam.Positive) {r : ℚ} {Y}
    (hY : Y ∈ beam.wideHome (v.dress z) e U i.data r) :
    P.Arrival a ((v.dress z).years e) F (P.wideService.service.pages y p B) (wide W)
      ((R.close B b e W).resize (fun _ => z) (fun _ => a)) i beam r Y := by
  obtain ⟨d, _, q, X, hX, ⟨f⟩⟩ := hY
  obtain ⟨w, tw⟩ := retake t d
  exact (h tw t q hz ha (conn tw) (conn t) hp hF ne hi hl X hX).iso f.symm

end OAI.NumberTheory.Langlands.ArithmeticShtukas
