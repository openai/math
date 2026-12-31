module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pit.Studio
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Call
public import OAI.NumberTheory.Langlands.LatticeModifications.TerrainFire
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording.Placed.YearTransfer
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Cog

/-!
# Annual records

From certified direct pulses to a root radio, with the crossing
statement for every actual placed mission listening to it through
a specialization.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pit
open LatticeModifications FundamentalCurve EN FieldSetup Supply _root_.Filter Compression

variable {F : Type} [Field F] [NumberField F]
  {B : Base} [B.R.NeutralTensor] {T : Tower B} [T.ProductLaws]
  {K : LabelKit} {S : FieldSetup F} {L : T.Lock} {R : RateAtlas K}
  [GenericKit.{0}] [VelocityKit.{0}]

variable {P : Pit S L R} {E : Set P.Mic} {J : Type} [Fintype J] [DecidableEq J]
  {V : WireSys B.R.N} [V.Complete]

private lemma transfer (airLaw : P.audition.Air) {d : P.Mic} {m k w M} {z : Msg S.Main Unit M} {ℓ : S.Ledger J} {t dial j a}
    {q : (L.prod (Option J)).Flag (P.staff.wire (R w M))}
    (reach : d.ear.Reach m k w z ℓ t dial j a q)
    (air : P.airy _ w q)
    {μ : (L.prod (Option J)).Spec V}
    {I : Type} {U : UFrame I} {c : V.Junction (fun _ : I => d.sys)} {θ}
    (placed : d.r.Placed μ a U c θ) (valid : c.Valid U) :
    ∃ v, c.Matched U (μ.flag q) v ∧
      ∀ᶠ i in U.f, P.airy d.sys w (v i) ∧ d.ear.Close m k w z ℓ t dial j (θ i) (v i) := by
  apply placed.transfer valid q
    (fun y u => P.airy d.sys w u ∧ d.ear.Close m k w z ℓ t dial j y u)
  · intro lag esc
    filter_upwards [reach.lags esc] with i hi g hg
    exact ⟨airLaw.spec air g, hi g hg⟩
  · intro lag y esc
    filter_upwards [reach.stems esc] with i hi g hg f hf
    refine ⟨airLaw.spec (airLaw.spec air g) f, ?_⟩
    have u := hi g hg _ f hf
    rw [Function.update_eq_self] at u
    exact u
  · intro lag y esc
    filter_upwards [reach.disk esc] with i hi g hg
    exact (airLaw.echo (airLaw.spec air g) _).and (hi g hg)

variable [HaveTrajectory] [HaveLocale] [∀ p : Nat.Primes, Fr.DegreeAPI p.val]
  [ShellAPI]

section

variable {f : Face} {α : S.CMPlan} {M : S.Maple J} {gear : Gears}

@[expose] public def Long (E : Set P.Mic) (M : S.Maple J) (α : S.CMPlan) (h : S.Ink)
    (n : Note S none) (τ : Trigger S f) (q : n.Tape P (L.prod (Option J))) : Prop :=
  let ℓ := (M.ink h).offset τ.offset
  P.airy _ n.w q ∧ ∀ d ∈ E, ∀ {t dial a},
    ℓ.At t (α τ.col τ.variant) dial → (∀ j, P.rep (a j) (t.x j)) →
    d.ear.Reach n.m n.k n.w n.z ℓ t dial τ.shift a q

variable {μ : (L.prod (Option J)).Spec V} {d : P.Mic} [Subsingleton (Eval d.C)]
  {I : Type} {s : d.scope.Rigging J I} {i : I}
  {x : Mission V (d.outpost gear) d.scope (fun _ => s.nest.shape)}

omit [VelocityKit] [HaveTrajectory] [HaveLocale] [∀ p : Nat.Primes, Fr.DegreeAPI p.val]
  [ShellAPI] in
public lemma Mic.Meets.anchors (meet : d.Meets μ M f α s i x) :
    Anchored (L.axis none) μ x := by
  obtain ⟨_,_,_,placed,_⟩ := meet.placed
  exact fun _ q => placed.low meet.valid q

public lemma Long.redeems {h : S.Ink} {c : x.Seat f} {n : Note S none} {τ : Trigger S f} {q}
    (ticket : Long E M α h n τ q)
    (air : P.audition.Air) (law : S.RingLaw) (ok : M.OK) (write : S.Writable P.ban h)
    (hd : d ∈ E) (good : d.choir.Valid) (meet : d.Meets μ M f α s i x)
    (ripe : n.Ripe) (ready : s.nest.Ready) (A)
    (paths : ∀ᶠ j in x.U.f,
      τ.path (c j) none = τ.path (x.center ready (s.label M i h) A j) none) :
    Redeems μ c n τ q := by
  obtain ⟨a,θ,rep,placed,weather⟩ := meet.placed
  obtain ⟨side,dial,aligns,calls⟩ := weather.call (x := x) ok write meet.fresh law ready A τ
  obtain ⟨v,sync,hv⟩ := transfer air (ticket.2 d hd aligns rep) ticket.1 placed meet.valid
  refine ⟨v,sync,?_⟩
  filter_upwards [calls, hv, paths] with j call hj path
  obtain ⟨q,y,call,full⟩ := call
  rw [← path] at full
  refine ⟨hj.1, ?_⟩
  intro t hot
  let t' := (y.site side).path dial none τ.shift
  have hot' : t'.Hot n.k := full.hot ((y.site side).plate.step_path _ _ _) hot
  have e : d.choir.sing n.m n.z t = d.choir.sing n.m n.z t' :=
    good.sing_eq n.m ripe.valid hot.1 hot'.1 full
  unfold Note.Close Mic.beat
  rw [e]
  exact hj.2 q y call hot'.1 hot'.2

end

namespace Certified

variable [IsEmpty S.clock.Aux] (cert : P.Certified E)
include cert

public theorem annual {N : ℝ} (gear : Gears)
    (good : ∀ d ∈ E, d.choir.Valid)
    (direct : ∀ m : Micro, N ≤ m.M → P.audition.Direct (Mic.ear '' E) m J)
    (law : S.RingLaw) {f : Face} {α : S.CMPlan} {M : S.Maple J}
    (ok : M.OK) (still : M.Still f α) (h : S.Ink) :
    ∃ r : Radio S (P.backdrop gear) (L.prod (Option J)) f, S.Writable P.ban h →
    ∀ {V : WireSys B.R.N} [V.Complete] (μ : (L.prod (Option J)).Spec V),
      ∀ d ∈ E, ∀ [Subsingleton (Eval d.C)]
        {I : Type} {s : d.scope.Rigging J I} {i : I}
        {x : Mission V (d.outpost gear) d.scope (fun _ => s.nest.shape)},
        d.Meets μ M f α s i x →
        ∀ hr A, (r.along μ).Live x (x.center hr (s.label M i h) A) N := by
  let t : Tickets P (L.prod (Option J)) f
    | none => Long E M α h
    | some _ => fun _ _ _ => False
  have stock (write : S.Writable P.ban h) : Stocked (.id _) t N := by
    rintro (_|b) n τ hm hz
    · have ok' := (M.ok_ink ok write).offset τ.offset
      obtain ⟨q,a,r⟩ := direct _ hm hz ok' (still.ledger h τ) τ.shift n.w
      exact ⟨q,.id _,a,fun d hd => r d.ear ⟨d,hd,rfl⟩⟩
    · exfalso; exact isEmptyElim b
  obtain ⟨r,play⟩ := (cert.ready (L.axis none)).radio gear stock
  refine ⟨r.along (WireSys.Emb.id _).spec, ?_⟩
  intro write V _ μ d hd _ I s i x meet ready A
  apply play write μ d hd meet.valid meet.anchors
  rintro (_|b) n τ q ripe ticket
  · exact Long.redeems ticket cert.air law ok write hd (good d hd) meet ripe ready A
      (.of_forall fun _ => rfl)
  · exfalso; exact isEmptyElim b

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pit.Certified
