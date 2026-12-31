module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Folio
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Coast

/-!
# URI sample motion at fixed appointment
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.UV

open LatticeModifications

open _root_.Filter Supply Stereo Cuisine Tide Emission PIT Anchor

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {g : Foundry B S} {s : g.Shop}
variable {I : Type} {W : I → WireSys B.N} {U : UFrame I}
variable [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
variable {o : Outpost B} {l : S.Scope o.p} {a : S.QuakeShape}
variable {J : Type} {M : UFrame J} {N : J → Type} {V : ∀ j, UFrame (N j)}
variable (π : (M.bind V).Reindex U)

abbrev district (K : Career s U W) (j : J) :
    Career s (V j) (fun k => W (slice π j k)) :=
  ⟨fun k => K.studio (slice π j k), fun k => K.m (slice π j k), K.f⟩

abbrev beat (r : Mission.Run W o l (fun _ => a)) (j : J) :
    Mission.Run (fun k => W (slice π j k)) o l (fun _ => a) :=
  fun k => r (slice π j k)

namespace Origin

variable (z : Origin l a) (K : Career s U W) (r : Mission.Run W o l (fun _ => a))
variable (x : ℕ) (D : Face) (f : Pose l)

lemma sample (w) :
    SampleSails π w (z.imprint K r x f D)
      (fun j => z.imprint (district π K j) (beat π r j) x f D) := by
  intro t qs _ v _ Ω
  by_cases e : () ∈ Ω
  · simp only [imprint, ink, ite_eq_left e]
    refine ⟨(K.radio t).play (z.postal K r x f _), rfl, ?_⟩
    apply tendsto_const_nhds.congr'
    filter_upwards with j
    exact (dist_self _).symm
  · simp only [imprint, ink, ite_eq_right e]
    exact Settles.top v.holds

variable {z K r x D f} {b : Bay D} {R : Recipe U (gloss K) (Set Unit)}

theorem Lit.sample [Coast] {p : K.years.Buttons} {code}
    (pr : Primed U p code D K.m)
    (prs : ∀ᶠ j in M.f, Primed (V j) (rowButtons π p j) code D (rowRecords π K.m j))
    (w : Qty → (J → Qty) → Prop)
    (wid : ∀ q qs, w q qs → b.Wide q ∧ ∀ᶠ j in M.f, b.Wide (qs j))
    (h : z.Lit K r x b f R)
    {R' : ∀ j, Recipe (V j) (rowLamp π K.years K.m j) (Set Unit)}
    (hs : ∀ᶠ j in M.f, z.Lit (district π K j) (beat π r j) x b f (R' j)) :
    SampleCross π K.years D K.m w R R' := by
  refine Coast.sample_high (R := fun _ => b.Wide) pr prs
    (fun q qs h => ⟨(wid q qs h).1, (wid q qs h).2.mono fun _ v => ⟨v,v.1⟩⟩)
    h.lamp.live (hs.mono fun _ i => i.lamp.live)
    h.backs ?_ (Origin.sample π z K r x D f w)
  exact hs.mono fun _ i => i.backs

end Origin

end OAI.NumberTheory.Langlands.ArithmeticShtukas.UV
