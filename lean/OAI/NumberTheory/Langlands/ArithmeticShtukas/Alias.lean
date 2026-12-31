module

public import OAI.NumberTheory.Langlands.MotionArtin
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dulcimer.Stage

/-! The dulcimer display allowing aliases at conjugate sectors.
We haven't replaced the sample by an alias sample; at the sample itself
we can listen through any compatible conjugated performance too. -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Dulcimer

open CategoryTheory.Langlands

open LatticeModifications ArithmeticIntersections Arith FundamentalCurve GlobalLanglandsGroup

variable {F : Type} [Field F] [NumberField F]
variable {B : Base} [HaveSun] [B.R.Full] [SlopeTensor B.R]
variable [B.Regular] [B.R.Grouping] [B.R.GroupingEval]
variable {P : PlaceTower} {K : LabelKit} {R : RateAtlas K}
variable (T : Tower B) [HasPicard T.K] [LevelPolicy T.K]
variable (f : Festival B P R) (g : Config F) (b : Shell g) (S : Finset Nat.Primes)
variable [GenericKit.{0}] [T.ProductLaws]

section

variable (d : Donor T.K) [(B.prime d.p).Central]
variable (h : d.p ∉ g.S₀)
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    [LocalCore C] [SemTensor C] [TailTensor C] [TensorMeasured (FG C)] [Subsingleton (Eval C)]
variable (s : SkySample (B.prime d.p) C)

structure Alias (t : Still T.D.sub.sys s.projection) (a : Cantata d s.projection) :
    Prop where
  actual : s.Actual
  twirl : ∃ (k : T.K) (u : AbovePrime g.split d.p) (t₀ : Still T.D.sub.sys s.projection),
    B.sector d.p s.e g.split = u.val ∧
    (∀ x, P.cast g.split (g.scope P d h).v x =
      P.cast g.split u ((GalCompact.artin T.K g.split k)⁻¹ x)) ∧
    s.Portrays t₀ ∧ t = t₀.comp (T.D.action.act (1,k))
  chorus : Chorus d t a
  mixed : ∃ mix, (f.lift.vocal s).Hosts (f.choir s.e) mix ∧ mix.Valid ∧
    ∀ {U g}, mix.watch U g → a.Refrain U g

variable {T f d s}

omit [HasPicard T.K] [LevelPolicy T.K] [T.ProductLaws] in
lemma alias_of_concert {t a} (hc : Bandstand.Concert T f d s t a) :
    Alias T f g d h s t a := by
  refine ⟨hc.actual, ⟨1,(g.scope P d h).v,t,?_,?_,hc.portrait,?_⟩, hc.chorus, hc.mixed⟩
  · rw [hc.site]; rfl
  · simp
  · ext X x
    change t x = t (T.D.action.act 1 x)
    simp

end

inductive InvitedK : (pit T f g b S).Mic → Prop
  | mk (d : Donor T.K) [(B.prime d.p).Central] (h : d.p ∉ g.S₀)
      (hv : Nonempty ((setup g b).Scope d.p)) (hs : d.p ∉ S)
      {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
      [LocalCore C] [SemTensor C] [TailTensor C] [TensorMeasured (FG C)] [Subsingleton (Eval C)]
      (s : SkySample (B.prime d.p) C)
      {t : Still T.D.sub.sys s.projection} {a : Cantata d s.projection}
      (hc : Alias T f g d h s t a)
      (r) (hr : r.Plays t a) : InvitedK (mic T f g b S d h hv s r)

def crowdK : Set (pit T f g b S).Mic := {d | InvitedK T f g b S d}

variable {T f g b S}
lemma crowd_sub : crowd T f g b S ⊆ crowdK T f g b S := by
  rintro _ ⟨d,h,hv,hs,s,hc,r,hr⟩
  exact ⟨d,h,hv,hs,s,alias_of_concert _ _ hc,r,hr⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dulcimer

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Dulcimer

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup

/-- Dulcimer forecast display from a headliner. -/
class AliasLaw : Prop where
  multitalented
    [HaveSun] [GenericKit.{0}] [VelocityKit.{0}]
    {B : Base} [B.Valid] [SlopeTensor B.R] [B.R.Grouping] [B.R.GroupingEval]
    (T : Tower B) [T.Valid] [SecondCountableTopology T.K] [T.ProductLaws]
    [HasPicard T.K] [Picard T.K] [Absorption T.K] [ScopeAPI T] [Hushing T] [LevelPolicy T.K]
    {F : Type} [Field F] [NumberField F]
    {P : PlaceTower} {K : LabelKit} {R : RateAtlas K}
    {f : Festival B P R} (g : Config F) [AuthenticPolicy g T.K]
    (b : Shell g) {S : Finset Nat.Primes} :
    (∃ n, g.split = P.K n) → f.Headliner → g.S₀ ⊆ S →
      (pit T f g b S).Multitalented (crowdK T f g b S) (KF T.K g.i)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dulcimer

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pit

open LatticeModifications FundamentalCurve Compression Filter EN
variable {F : Type} [Field F] [NumberField F]
variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable {K : LabelKit}
variable {S : FieldSetup F} {L : T.Lock} {R : RateAtlas K}
variable [GenericKit.{0}] [VelocityKit.{0}] [T.ProductLaws]
variable {P : Pit S L R} {E E' : Set P.Mic} {G : Subgroup T.K}

lemma Multitalented.restrict (h : P.Multitalented E G) (i : E' ⊆ E) :
    P.Multitalented E' G where
  direct := by
    filter_upwards [h.direct] with m hm
    intro M k z hz b c hb hc j w
    obtain ⟨x,y,f,d⟩ := hm hz hb hc j w
    exact ⟨x,y,f,fun _ e => d _ (i e)⟩
  brief ι _ _ := by
    filter_upwards [h.brief ι] with m hm
    intro M k z hz v hv w
    obtain ⟨x,y,f,d⟩ := hm hz hv w
    exact ⟨x,y,f,fun _ e => d _ (i e)⟩
  air := h.air
  signal _ e := h.signal _ (i e)
  anchor M w :=
    let ⟨x,f,d⟩ := h.anchor M w
    ⟨x,f,fun _ e => d _ (i e)⟩
  hum m ι _ w :=
    let ⟨x,f,d⟩ := h.hum m ι w
    ⟨x,f,fun _ e => d _ (i e)⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pit

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Dulcimer

lemma AliasLaw.festivalLaw (a : AliasLaw) : FestivalLaw where
  multitalented T := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ g _ b S hsplit hf hs
    exact (AliasLaw.multitalented T g b hsplit hf hs).restrict crowd_sub

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dulcimer
