module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Corona.Zenith
public import OAI.NumberTheory.Langlands.FundamentalCurve.Corona.Flare
import OAI.NumberTheory.Langlands.Profile.MeanOps

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Corona

open ArithmeticIntersections Arith ED
open scoped InnerProductSpace

variable [Division]
open Extension Transform.Apogee

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G]
variable {R : Arith} [Ambient R] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
  {s : Scalar R} {l : t.Label G} {a : Sample P G}

variable [T2Space G] [SecondCountableTopology G]
variable [API]
open WireSys

omit [Division] in
lemma dil {c : Bool} {M : Model a.D} (v : Valid a.D c M)
    (setup : SlotSetup l a)
    {w : ℝ} {f : Profile G} (ok : l.SlotOK w f)
    {i : AddMap M.R M.R} (lamp : Lamp l a M w f i) :
    let σ := Extension.scalar a.D s M
    σ.Dilates σ i (t.mult * f.mass) (t.mult * f.moment) (l.slots.slot w f).deg := by
  exact ⟨fun z => (API.apogee setup).linear v ok lamp (s z), lamp.rank, lamp.aff⟩

variable [Division.Laws] [PencilExtension.{0}]
variable {S : Arith} [Ambient S] {Q : PrimePlaces S}
  {g : Map R S} {b : Sample Q G} {r : Scalar S}
variable [BasedLiftAPI true] [BasedUniqueAPI] [BasedTestAPI]
variable {M : Model a.D}

omit [T2Space G] [SecondCountableTopology G] [API] in
theorem stars {c : Bool} [BasedLiftAPI c]
    (d : Dawn l a s) (h : High l a s g b r) (v : Valid a.D c M) :
    ∃ H k, Star a s M (H := H) k := by
  obtain ⟨N,H,k,n⟩ := h.zenith
  obtain ⟨e,he⟩ := exists_lift h.compat v n.model (Bool.le_true _)
  have mark := he.marked_pull v n.model d.scales n.scales d.valid n.valid h.scalar n.good
  obtain ⟨K,x,u,xg,xt⟩ := flare (scalar_valid d.valid) mark n.unitary
  exact ⟨K,x,xg,xt,u⟩

theorem back {c : Bool} [BasedLiftAPI c]
    (d : Dawn l a s) (h : High l a s g b r) (v : Valid a.D c M)
    {K : HilbRep (TimeGroup G)} {x : Marks M.R K} (star : Star a s M x)
    {w : ℝ} {f : Profile G} (reg : l.Regular f) (short : Short L f)
    {i} (lamp : Lamp l a M w f i) :
    Heat (Extension.scalar a.D s M) K (fun A => x.vec A) i f := by
  obtain ⟨N,H,k,n⟩ := h.zenith
  obtain ⟨e,he⟩ := exists_lift h.compat v n.model (Bool.le_true _)
  have mark := he.marked_pull v n.model d.scales n.scales d.valid n.valid h.scalar n.good
  obtain ⟨u,hu⟩ := Marks.exists_relates star.good mark star.total
  obtain ⟨j,lj,hj⟩ := n.noon w f (h.regular f reg) short
  have ok := d.slot w f reg short
  have ok' := n.slot w f (h.regular f reg) short
  obtain ⟨p⟩ := API.natural h.conn h.compat d.setup n.setup v n.model he ok ok' lamp lj
  have sim := based_similarity e d.valid n.valid h.scalar
  exact hj.back (fun ha hb iso => LinearMap.congr_fun (n.good.iso ha hb iso))
    e.toMap sim u hu.equiv hu.vec p d.setup.tape.mult_pos (dil v d.setup ok lamp)

theorem solar [BasedLiftAPI false]
    (d : Dawn l a s) (h : High l a s g b r)
    (models : ∀ c, ∃ M, Valid a.D c M) : Solar l a s where
  toFacts := API.apogee d.setup
  models := models
  slot := d.slot
  shift {M c} v := by
    have : BasedLiftAPI c := by cases c <;> infer_instance
    exact v.translate_similarity d.valid d.scales
  stars {M c} v := by
    have : BasedLiftAPI c := by cases c <;> infer_instance
    exact ⟨scalar_valid d.valid, stars d h v⟩
  law {M c H k w f i} v star reg short lamp := by
    have : BasedLiftAPI c := by cases c <;> infer_instance
    exact ⟨dil v d.setup (d.slot w f reg short) lamp,
      back d h v star reg short lamp, fun x => ⟨f.mean_integrable H x, f.mean_apply H x⟩⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Corona
