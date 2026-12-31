module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pit.MaxLaw
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pit.YearPlay

/-!
# Mixed year play

Same studio as play: one note per message (independently for each trigger).
Mix long and short tickets; now also require landing in the specified subsystem.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pit

open LatticeModifications FundamentalCurve EN FieldSetup Supply _root_.Filter

variable {F : Type} [Field F] [NumberField F]
  {B : Base} [B.R.NeutralTensor] {T : Tower B} [T.ProductLaws]
  {K : LabelKit} {S : FieldSetup F} {L : T.Lock} {R : RateAtlas K}
  [GenericKit.{0}] [VelocityKit.{0}]
variable (P : Pit S L R)
  {W : WireSys B.R.N} [W.Complete]

open Compression WireSys
variable {P} {E : Set P.Mic} {gear : Gears} {t : Tuner} {G : Subgroup T.K}
  {V : WireSys B.R.N} [V.Complete] {axis : L.unary.Emb V}
  (multi : P.Multitalented E G)

include multi in
private lemma ready {i : W.Emb V} (low : CoversLow G i axis) : HumReady E i axis := by
  refine ⟨multi.air, fun d hd _ _ _ => multi.signal d hd _ _ _ _, ?_, ?_⟩
  · intro M w
    obtain ⟨x,hx,p⟩ := multi.anchor M w
    exact ⟨x,low x hx,p⟩
  · intro m ι _ w
    obtain ⟨x,hx,p⟩ := multi.hum m ι w
    exact ⟨x,low x hx,p⟩

private def Forecast (P : Pit S L R) (E : Set P.Mic) (G : Subgroup T.K)
    (m : Micro) : Prop :=
  P.spool E G m ∧ ∀ b, P.clip E G m (S.Idx b)

include multi in
private lemma forecast : ∀ᶠ m in comap Micro.M atTop, Forecast P E G m :=
  multi.direct.and (eventually_all.mpr fun _ => multi.brief _)

private lemma short {i : W.Emb V} (low : CoversLow G i axis)
    {b} {n : Note S b} (good : Forecast P E G n.m)
    (z : n.Ripe) {v : S.Viol (S.Idx b)} (step : v.Step) :
    ∃ q, Recorded i q ∧ Short E axis (fun d => v.Reads d.scope) n q := by
  obtain ⟨x,a,hx,p⟩ := good.2 b z step n.w
  exact ⟨_,low x hx,x,rfl,a,fun d hd _ read hot => p d hd read hot.1 hot.2⟩

variable [W.Independent] [BT.AptAPI.{0}] [ThermalAPI] [ThermalNaturalAPI]
include multi

public theorem reinforce (tuned : P.Tuned gear E t) (ample : Ample gear E)
    (i : W.Emb L.unary) (cover : CoversUnary G i) :
    P.Reinforcement gear E t i := by
  obtain ⟨N,D,H,good,speak⟩ := tuned.uniform ample (forecast multi)
  use D
  intro f pool step
  let t : Tickets P L.unary f := fun b n τ =>
    Short E (.id _) (fun d => (pool b τ).Reads d.scope) n
  have low : CoversLow G i (.id _) := by
    intro X x hx
    have e : (Emb.id _).flag x = x := by
      ext; rw [Emb.ge_flag]; rfl
    rw [e]
    exact cover x hx
  have stock : True → Stocked i t N :=
    fun _ b _ τ hm hz => short low (good _ hm) hz (step b τ)
  obtain ⟨r,play⟩ := (ready multi low).radio gear stock
  obtain ⟨s,-,hs⟩ := speak r
  refine ⟨s, ?_⟩
  intro d hd _ y x c valid still reads
  have anchored : Anchored (.id _) (.id _) x := anchors still
  apply hs d hd
  apply Radio.Live.through
  exact play trivial (.id _) d hd valid anchored
    (fun b _ τ _ _ z => Short.redeems z multi.air hd anchored (reads b τ))

variable [HaveTrajectory] [HaveLocale] [∀ p : Nat.Primes, Fr.DegreeAPI p.val] [ShellAPI]

public theorem receive (law : S.RingLaw) (tuned : P.Tuned gear E t) (ample : Ample gear E)
    (i : W.Emb (L.prod (Option Unit))) (cover : CoversAxes G i)
    (low : CoversLow G i (L.axis none)) :
    P.Reception gear E t i := by
  obtain ⟨N,D,H,good,speak⟩ := tuned.uniform ample (forecast multi)
  use D
  intro M f α ok still pool step
  let t (h : S.Ink) : Tickets P (L.prod (Option Unit)) f
    | none => Long E M α h
    | some b => fun n τ => Short E (L.axis none) (fun d => (pool b τ).Reads d.scope) n
  have stock h (write : S.Writable P.ban h) : Stocked i (t h) N := by
    rintro (_|b) n τ hm hz
    · have ok' := (M.ok_ink ok write).offset τ.offset
      obtain ⟨x,a,hx,p⟩ := (good _ hm).1 hz ok' (still.ledger h τ) τ.shift n.w
      exact ⟨x,cover x hx,a,p⟩
    · exact short low (good _ hm) hz (step b τ)
  choose r play using fun h => (ready multi low).radio gear (stock h)
  choose c _ hc using fun h => speak (r h)
  refine ⟨c, ?_⟩
  intro d hd _ I rig k x meet ready h write seat A path reads
  apply hc h d hd
  apply Radio.Live.through
  apply play h write (.id _) d hd meet.valid meet.anchors
  rintro (_|b) n τ q ripe z
  · exact Long.redeems z multi.air law ok write hd (tuned.valid d hd).choir
      meet ripe ready A (path τ)
  · exact Short.redeems z multi.air hd meet.anchors (reads b τ)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pit
