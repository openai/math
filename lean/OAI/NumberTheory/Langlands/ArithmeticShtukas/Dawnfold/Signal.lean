module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Navigate
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pit.Show
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording.Place

/-!
# Lobby signal
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Dawnfold

open LatticeModifications FundamentalCurve FieldSetup _root_.Filter

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  {B : Base} [B.R.NeutralTensor] {T : Tower B}
  {K : LabelKit} {L : T.Lock} {R : RateAtlas K} {P : Pit g.setup L R}
  {gear : Gears} {I : Type} {U : UFrame I}

variable [GenericKit.{0}] [T.ProductLaws]
  {X : WireSys (P.backdrop gear).N}
  {tie : (L.prod (Option Unit)).Spec X}
  {m : g.setup.Maple Unit} {x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I}
  {E : Set P.Mic} {t : Tuner}
  [VelocityKit.{0}]

abbrev plan (x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I) (i : I) : g.setup.CMPlan :=
  fun c => g.setup.dial (x.colors i c)

def Sounds (E : Set P.Mic) (m : g.setup.Maple Unit)
    (a : Alliance (B := P.backdrop gear) g U tie x.shape t) : Prop :=
  ∃ D : ℝ, ∀ᶠ i in U.f,
    P.Serves E (gear := gear) D m x.shape (plan x i) (.id _) (a.far i) ∧
    P.Serves E (gear := gear) D m x.shape (plan x i) tie (a.near i)

lemma sounds [X.Complete] [X.Independent]
    (showYear : P.YearShow gear E t) (ok : m.OK)
    (st : ∀ᶠ i in U.f, m.Still x.shape (plan x i)) :
    ∃ a : Alliance (B := P.backdrop gear) g U tie x.shape t, Sounds (x := x) E m a := by
  classical
  obtain ⟨D,h⟩ := showYear Unit
  obtain ⟨j,hj⟩ := st.exists
  let f i := if m.Still x.shape (plan x i) then i else j
  have hf i : m.Still x.shape (plan x (f i)) := by
    unfold f
    split <;> assumption
  choose c hc hc' using fun i => h ok (hf i)
  choose d fi hd using fun i => hc' i tie
  refine ⟨⟨c,d,.of_forall fi⟩,D,?_⟩
  filter_upwards [st] with i hi
  simpa [f,hi] using And.intro (hc i) (hd i)

variable {a : Alliance (B := P.backdrop gear) g U tie x.shape t}
  [HaveKinematics] {d : P.Mic} [Subsingleton (Eval d.C)]

lemma Sounds.hears
    (sounds' : Sounds (x := x) E m a) (rep : P.rep 1 1)
    (mem : d ∈ E) (fresh : d.p ∉ P.ban)
    {s : Slip (L.prod (Option Unit)) (d.outpost gear)}
    {e : X.Emb (d.outpost gear).sys}
    (aligns : s.Aligns tie e)
    (lags : ∀ k, d.r.Lags 1 (fun _ : Unit => k) (s.sight k))
    {v : Hover d.scope I} (h : v.Navigable U x m) (z) :
    (v.sea s h.glides.ready z).Hears U P.ban m a.far ∧
    (v.beach e h.glides.ready z).Hears U P.ban m a.near := by
  obtain ⟨D,hs⟩ := sounds'
  refine ⟨⟨D,?_⟩,D,?_⟩
  · filter_upwards [hs,h.glides.floats,h.pressure] with i serve fl b
    refine serve.1 d mem ⟨fresh,(aligns.floats v i).valid,
      1,_,fun j => ?_,?_,fl.weather b Night.f (fun k => k)⟩ _
    · rw [h.unit]
      exact rep
    · exact .single _ _ s.sight lags aligns.shows
  · filter_upwards [hs,h.glides.floats,h.pressure] with i serve fl b
    refine serve.2 d mem ⟨fresh,(aligns.docked v i).valid,
      1,_,fun j => ?_,?_,fl.weather b _ (fun _ => 0)⟩ _
    · rw [h.unit]
      exact rep
    · exact .single _ _ (fun _ => s.sight 0) (fun _ => lags 0) (aligns.docked v i).shows

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dawnfold
