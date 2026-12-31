module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Soundcheck
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Vibrato
public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.StereoBeacon

/-!
# Decay of a remote replay

Actual clips at root and rows suffice whenever film stock resamples
literally. No requirement to make remote runs or calendars agree.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
open ArithmeticIntersections Arith LatticeModifications Supply Emission Stereo Choreo Rush Filter Cuisine.Tide

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Serre.Available.{0}]

variable {W : Palace S} {D : Daylight S}
  {I J L : Type} {U : UFrame I} {V : UFrame J} {Z : UFrame L}
  {I' J' : L → Type} {U' : ∀ i, UFrame (I' i)} {V' : ∀ i, UFrame (J' i)}
  {p : Nat.Primes} {e : (W.B.prime p).Eval} {l : S.Scope p} {a : S.QuakeShape}
  {X : I → WireSys W.bg.N} {K : Career W.shop U X}
  {u : Tune l a} {j : ℚ} {wide : PIT.Qty → Prop} {x : K.Draft}

lemma Soundcheck.decay (beacon : Beacon W.shop)
    {w T n b k} (sc : Soundcheck W D e V w T n u j wide K x b k)
    {w' F y}
    (jy : Jingle (Seat.seller W e V w u.pair.face n)
      D u j (T ∘ Sigma.fst) (w := w') F wide y) :
    Clip K (Seat.seller W e V w u.pair.face n) b k wide x y ∧ K.Audible wide x := by
  obtain ⟨_,_,escrow,pay⟩ := sc.reserve
  obtain ⟨P,step⟩ := sc.step
  obtain ⟨_,_,_,earn⟩ := jy
  have sail := beacon.actual step pay.toBroker earn escrow
  exact ⟨⟨pay.runs, earn.runs, step.escapes sc.face, _,step,pay.sail sail.1⟩,pay.audible⟩

lemma Soundcheck.sample (beacon : Beacon W.shop) (slide : Slide W.shop)
    (π : (Z.bind U').Reindex U)
    (σ : (Z.bind V').Reindex V)
    {x' : ∀ i, (K.row π i).Draft}
    {w T n b k} (sc : Soundcheck W D e V w T n u j wide K x b k)
    {w' F}
    (jy : ∃ y, Jingle (Seat.seller W e V w u.pair.face n)
      D u j (T ∘ Sigma.fst) (w := w') F wide y)
    (rows : ∀ᶠ i in Z.f, ∃ b' k',
      Soundcheck W D e (V' i) (w ∘ σ.piece i) (T ∘ σ.piece i)
        (n.pull ((stageSample σ).piece i)) u j wide (K.row π i) (x' i) b' k' ∧
      Ricochet b k (π.piece i) ((stageSample σ).piece i) b' k' ∧
      ∃ y, Jingle ((Seat.seller W e V w u.pair.face n).row (stageSample σ) i)
        D u j ((T ∘ σ.piece i) ∘ Sigma.fst) (F.row (stageSample σ) i) wide y) :
    K.Resampled π (Both Z wide) x x' := by
  obtain ⟨y,jy⟩ := jy
  obtain ⟨clip,aud⟩ := sc.decay beacon jy
  let S := Seat.seller W e V w u.pair.face n
  let ρ := stageSample σ
  have pick : ∀ᶠ i in Z.f, ∃ y',
      Jingle (S.row ρ i) D u j ((T ∘ σ.piece i) ∘ Sigma.fst) (F.row ρ i) wide y' ∧
      ∃ b' k',
        Clip (K.row π i) (S.row ρ i) b' k' wide (x' i) y' ∧
        Ricochet b k (π.piece i) (ρ.piece i) b' k' := by
    filter_upwards [rows] with i
    rintro ⟨b',k',sc',r,y',j'⟩
    exact ⟨_,j',_,_,(sc'.decay beacon j').1,r⟩
  let : ∀ i, Nonempty (S.row ρ i).Draft := fun _ => ⟨⟨fun _ _ => ⊥⟩⟩
  obtain ⟨y',rows⟩ := pickRows pick
  refine slide.back π ρ _ (fun _ => wide) (y' := y') clip aud (fun _ _ h _ => h)
    (rows.mono fun _ h => h.2) ?_
  exact jingle_sample slide ρ rfl jy (rows.mono fun _ h => h.1)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
