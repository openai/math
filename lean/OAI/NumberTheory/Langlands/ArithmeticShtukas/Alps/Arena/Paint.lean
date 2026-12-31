module
public import OAI.NumberTheory.Langlands.Chinaware
public import OAI.NumberTheory.Langlands.Crawl

/-!
# From matching terms to matching swarms

This gives the EP air rim equalities, then the gear certificate and,
once both banks separately provide their own credit certificates, the
whole porcelain certificate.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena
open Filter LatticeModifications Place Supply PIT
open scoped Ac

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face}
variable {D ι : Type}
variable {a : Arena x t s U f D ι}

open scoped _root_.Topology

namespace Trail
variable (c : a.Trail)

/-- Matching at a word. -/
def Reunion (d : Option D) (b : Bool) (A : I → Tokens) (μ : I → Marker) : Prop :=
  Tendsto (fun i => (a.j.factor i *
    gap (c.moteD d b i (A i)) (c.moteA d b i (A i))) / a.old.st.unit μ i) U.f (𝓝 0) ∧
  Tendsto (fun i => (a.j.factor i *
    gap (c.moteA d b i (A i)) (c.moteD d b i (A i))) / a.old.st.unit μ i) U.f (𝓝 0)

/-- The recipe pieces required to put two halves of a packet picture
together. -/
lemma reunited (adj : a.old.st.Adjusted) {x p}
    (h : Swarm a.old.st x p)
    {d : Option D} {b : Bool}
    (sp : ∀ᶠ i in U.f, c.Seasoned d b i)
    (meet : ∀ A μ, Mark a.old.st x A μ → RoleSpare U A →
      (∀ᶠ i in U.f, A i ⊆ p.use i) → c.Reunion d b A μ) :
    c.coatD d b p = c.coatA d b p := by
  obtain ⟨_,_,hg⟩ := h.width
  have use : ∀ A : I → Tokens, (∀ᶠ i in U.f, ∃ j, p.words i j = A i) →
      ∀ᶠ i in U.f, A i ⊆ p.use i := by
    intro A picks
    filter_upwards [picks] with i hi
    obtain ⟨j,e⟩ := hi
    rw [← e]
    exact p.subset_use i j
  apply le_antisymm
  · refine h.funnel_shard adj (fun i T => gap (c.moteD d b i T) (c.moteA d b i T)) ?_ ?_
    · filter_upwards [sp, hg] with i w e
      exact (w.glaze_cost (fun j => (e j).1)).1
    · exact fun A m t s pick => (meet A m t s (use A pick)).1
  · refine h.funnel_shard adj (fun i T => gap (c.moteA d b i T) (c.moteD d b i T)) ?_ ?_
    · filter_upwards [sp, hg] with i w e
      exact (w.glaze_cost (fun j => (e j).1)).2
    · exact fun A m t s pick => (meet A m t s (use A pick)).2
end Trail

namespace Trail
variable (c : a.Trail) (d : Option D) (b : Bool) (i : I)

/-- Criterion on the two gears (not EP air). -/
lemma season_of_cylinder
    (left : ∀ A X, a.office.quoteAtom d b i ⟨deg A, X⟩ =
      ((c.foam i).D.socket (a.j.level i)).lcyl X (a.office.quoteWord d b i A))
    (right : ∀ j A X, c.office.quoteAtom d b ⟨i,j⟩ ⟨deg A, X⟩ =
      ((c.foam i).A.socket (a.j.level i)).lcyl X (c.office.quoteWord d b ⟨i,j⟩ A)) :
    c.Seasoned d b i where
  left X A := by
    unfold crumbD
    rw [left A X]
    exact (c.foam i).priceDs_eq _ _ X (a.office.quoteWord d b i A)
  right X A := by
    unfold crumbA
    have e := (c.foam i).priceAs_eq (a.j.level i) (deg A) X
      (fun j => c.office.quoteWord d b ⟨i,j⟩ A)
    refine Eq.trans ?_ e
    exact congrArg ((c.chipDish i ⟨deg A,X⟩).feeA) (funext fun j => right j A _)

/-- Gear case of seasoning is automatic. -/
lemma season_gear : c.Seasoned none b i := by
  apply c.season_of_cylinder
  · intro A X
    cases b
    · exact (((c.foam i).D.socket (a.j.level i)).lcyl_top X).symm
    · exact (((c.foam i).D.socket (a.j.level i)).lcyl_bot X).symm
  · intro j A X
    cases b
    · exact (((c.foam i).A.socket (a.j.level i)).lcyl_top X).symm
    · exact (((c.foam i).A.socket (a.j.level i)).lcyl_bot X).symm

end Trail

lemma make_ceramic (adj : a.old.st.Adjusted)
    (meet : ∀ (c : a.Trail) {x A μ}, Mark a.old.st x A μ → RoleSpare U A →
      ∀ b, c.Reunion none b A μ) :
    a.Ceramic where
  gear c _ _ h b := (c.gearD _ b).trans <|
    c.reunited adj h (.of_forall (c.season_gear b)) fun _ _ m s _ => meet c m s b

lemma make_porcelain (adj : a.old.st.Adjusted)
    (v : a.Vitrified) (w : a.Ceramic)
    (reader : ∀ c : a.Trail, Nonempty (c.office.Retail c.edict c.reader))
    (sp : ∀ (c : a.Trail) d b, ∀ᶠ i in U.f, c.Seasoned (some d) b i)
    (meet : ∀ (c : a.Trail) {x d A μ}, Mark a.old.st x A μ → a.old.st.Open A →
      a.old.head.live x d →
      ∀ b, c.Reunion (some d) b A μ) :
    a.Porcelain where
  toVitrified := v
  toCeramic := w
  retail := reader
  charge c _ h b := (v.chargeD c h.toValuable b).trans <|
    c.reunited adj h.swarm (sp c _ b)
      fun _ _ m spare pick => meet c m
        ⟨spare, (h.op.regular.and pick).mono fun _ z => z.1.mono z.2⟩ h.live b

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena
