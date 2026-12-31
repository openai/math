module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Soundcheck.Decay
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Reverb
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Gala

/-!
# Sample replay closure from the Gala kit
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
open ArithmeticIntersections Arith LatticeModifications Supply Emission Choreo Cuisine Tide Stereo
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Serre.Available.{0}]
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {W : Palace S} {X : I → WireSys W.bg.N}
  {p : Nat.Primes} {e : (W.B.prime p).Eval} {l : S.Scope p} {a : S.QuakeShape}
  {D : Daylight S} {K : Career W.shop U X}
  {u : Tune l a} {j : ℚ} {wide : PIT.Qty → Prop} {x : K.Draft}

open Rush

lemma Gala.jingle (g : Gala W D) (hp : S.Strong p) (pos : 0 < j)
    (small : ∀ q, wide q → (u.high j).Wide q)
    {w T n b k} (s : Soundcheck W D e V w T n u j wide K x b k) :
    ∃ y, Jingle (Seat.seller W e V w u.pair.face n)
      D u j (T ∘ Sigma.fst)
      ((hut W l (g.pol hp e)).film (Rush.stage V) (w ∘ Sigma.fst) n u.pair) wide y := by
  obtain ⟨_,_,_,_,air,here⟩ := s.act
  obtain ⟨r,m⟩ := (g.scala hp e l air pos).plays here
  exact ⟨_,_,_,air.stage_sky,m.engages.mono small⟩

theorem Gala.reverb (g : Gala W D) : Reverb W D where
  sample π σ := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ hp pos small s rows
    have root := g.jingle hp pos small s
    refine s.sample g.movie.beacon g.movie.slide π σ root ?_
    refine rows.mono ?_
    rintro i ⟨_,_,s',z⟩
    have r := g.jingle hp pos small s'
    exact ⟨_,_,s',z,r⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
