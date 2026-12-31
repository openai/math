module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Holiday
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Bank
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cinema
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Cornice
public import OAI.NumberTheory.Langlands.LatticeModifications.Chord.Play
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Sleigh.Snowfall
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Sleigh.Tinsel
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Sleigh.Yoke.Ready.Powder
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Sleigh.Harmony
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge.Scan
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Clippings.Spindles

/-!
# Sampling motions in D

Flat and row Day mechanics give a strand and retaken mint.
For bare stations solve on the clips, giving full sample and pin density.
For paid stations we can work directly on cropped clips.
The guard reduction square connects back to the bare station at base height.
-/

noncomputable section

/-! Putting together the funding and screen-session conditions. -/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Sleigh

open LatticeModifications PIT Lab _root_.CategoryTheory DG _root_.Filter

-- Control projection costs
set_option backward.isDefEq.lazyProjDelta false

open Probe

variable {I D ι σ : Type} [AddCommGroup D] [Fintype σ] {p : Pattern σ D}
    {L : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab ι} {x : Stencil σ ι} {n : ℕ}

lemma funded [Forge.DialLaw] {M : Machine I}
    (A : Lobby M D ι) (v : Vault p M)
    (a : A.full.Polished L n) (c : v.Open A.full L x) :
    Funded L n x A v.count v.allow :=
  let t := c.ready (.id _)
  ⟨a, c.valid _, t.clutch _ _ _ (c.valid _), t.enters⟩

variable [CastLaw] [CanvasLaw] [Test.RFLaw] [PackLaw] [PileLaw]
    [Serre.Available.{0}] [Forge.DialLaw]

variable {J : I → Type} {U : UFrame I} [U.CI] {M : Machine (Sigma J)}
    {s : Sleigh U M Sigma.mk D ι} {R : Screen M}

theorem timely_session
    (c : s.clip.Valid) (z : s.StableHeading)
    (v : Vault p M) (g : ∀ i, Allow (M.retake (Sigma.mk i)) D)
    (h : s.flat.full.Polished L n)
    (k : v.Open s.flat.full L x)
    (j : ∀ᶠ i in U.f, Funded L n x (s.row i)
      (p.count (v.t ∘ Sigma.mk i) (fun j => v.ink ⟨i,j⟩)) (g i))
    (V : ∀ i, UFrame (J i))
    {d : R.Prices D} {S : R.Session D ι}
    (flat : S.Active (U.bind V) d)
    (T : ∀ i, (R.retrace (Sigma.mk i)).Session D ι)
    (row : ∀ᶠ i in U.f, (T i).Active (V i) (R.reprint d (Sigma.mk i)))
    (a : S.desk (U.bind V) = (fullLeg s.flat.full v.count v.allow).desk)
    (b : ∀ i, (T i).desk (V i) =
      (fullLeg (s.row i).full (v.count.retake (Sigma.mk i)) (g i)).desk) :
    s.Timely L := by
  refine timely_strand (g := g) c z k.covers (funded _ _ h k) ?_ ?_
  · refine j.mono fun i h => ?_
    rw [Vault.count, Pattern.retake_count]
    exact h
  rw [← a, ← funext b]
  exact Screen.strand flat row

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Sleigh

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open _root_.CategoryTheory _root_.Filter DG
open LatticeModifications Place Supply PIT Cart
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

/-! Stability of live windows under drift (bare, paid). -/
section
open Wall
variable {f : Face}
variable {R : Roster} {K : Wall.Shape R} {Q : Counter K f}

private lemma raise {x y} (a : f.White x) (b : f.supports y) (c : 0 ≤ y) :
    f.White (x + y) :=
  ⟨fun i h => by rw [Pi.add_apply, a.supports i h, b i h, add_zero],
    add_nonneg a.nonneg c, fun r h =>
    let ⟨k,e⟩ := a.positive r h
    ⟨k,add_pos_of_pos_of_nonneg e (c _)⟩⟩

private lemma live (h : Q.Healthy) (k : f.HasOneSlot) {x y d}
    (a : Q.ledger.live x d) (b : f.supports y) (c : 0 ≤ y) :
    Q.ledger.live (x + y) d := by
  by_cases e : y = 0
  · rwa [e, add_zero]
  · have u := (h.valid_ledger k).live_add a (h.live_hor b c e)
    rwa [add_zero] at u

end

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}

/-! Literal clip retake; squares under guard reduction. -/
section

variable {x : Rise l y (Σ _ : I, J)} {r : x.Forms t} {f : Face}

omit [VelocityKit] in
lemma Rise.RawD.clipValid (rd : x.RawD s r) (v : t.Valid) (U : UFrame I) (V : UFrame J)
    (f : Face) (H : (Σ _ : I, J) → ℝ) (α : x.Reads) :
    (rd.sleigh v U V f H α).clip.Valid :=
  ⟨fun _ => U.eventually_bind, .of_forall fun _ => ⟨rfl,rfl,rfl,rfl,rfl⟩⟩

open Rise Lab Venue Graph

omit [VelocityKit] in
lemma Rise.RawD.square_drain [BookLaw] [Price.InitialAPI] [SealLaw] [U.CI]
    (rd : x.RawD s r) (v : t.Valid) (H K) (α : x.Reads)
    (h : (rd.sleigh v U V f H α).Sings f.cone)
    (k : (rd.sleigh v U V f K α).Sings f.cone)
    (a : (rd.drainPtr v (U.bindConst V) f H K α).Ray)
    (b : ∀ᶠ i in U.f, ((rd.sprig i).drainPtr v V f
        (H ∘ rowIn J i) (K ∘ rowIn J i) (α.pre (rowIn J i))).Ray) :
    let s := rd.sleigh v U V f H α
    let t := rd.sleigh v U V f K α
    s.scan f.cone ≫ mixMap U (s.chorus f.cone) (t.chorus f.cone)
      (fun i => (rd.sprig i).drain v V f (H ∘ rowIn J i)
        (K ∘ rowIn J i) (α.pre (rowIn J i))) =
    rd.drain v (U.bindConst V) f H K α ≫ t.scan f.cone := by
  intro s t
  refine h.square_sluice k (.id _) (Sleigh.sameDuct _)
    (Sleigh.Sluice.widen t.flat.hedge (g := s.flat.hedge.guard) a.ok) a.direct ?_
  exact b.mono fun i p => ⟨Sleigh.Sluice.widen (t.row i).hedge
    (g := (s.row i).hedge.guard) p.ok, p.direct⟩

end

/-! Yoke: bare to paid under this maze, at this height. -/
section

open Wall Rise
variable {f : Face} {Flt : Fleet B.rates p}
variable {z : Island l y} {Z : Finset ℕ} {σ : Type} {L : Legend l y Z σ}
variable {R : Roster} {K : Wall.Shape R} {Q : Counter K f}
variable {c : t.DayRights s l y Flt}

namespace Maze
variable (c)

variable (M : Maze t c.mood z L Q) (k : Floor z (U.bindConst V))
  (e : I → Deck V) {r : k.x.Forms t} (rd : k.x.RawD s r) (α : k.x.Reads)

local notation "v" => c.amber.valid

abbrev toboggan : Sleigh U (k.x.engine s r) (rowIn J) Q.Yaw Q.ι where
  flat := M.loftPaid k r rd v α
  seat i := M.loftPaid (k.flurry e i) _ (rd.sprig i) v (α.pre (rowIn J i))

open Graph

@[instance_reducible]
def reins :
    Sleigh.Yoke Q (rd.sleigh v U V f k.H α) (M.toboggan c k e rd α) where
  bill := Q.bill
  front := (M.hutch k r rd v α).login
  row i := (M.hutch (k.flurry e i) _ (rd.sprig i) v (α.pre (rowIn J i))).login
  key := (Map.id _).box (relief.reindex 0 (fun _ _ => Q.costs.E.zero_mem))
  square := by
    unfold Map.comp
    apply congrArg
    funext x y e
    cases e <;> rfl

lemma overlap_reins (i) :
    let y := M.reins c k e rd α
    Nonempty (Dap.Overlap (((M.toboggan c k e rd α).lift i).pre y.key)
      ((rd.sleigh v U V f k.H α).lift i) (y.rim i).gen (y.rim i).seed) := by
  intro y
  refine ⟨⟨fun _ _ _ => Iso.refl _,?_⟩⟩
  intro x z u _ _ _ _ _ _
  erw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp]
  cases u <;> rfl

end Maze
end

/-! Day resources and production. -/
variable [JacketKit]
variable {Flt : Fleet B.rates p}
variable (μ : Mist l y t) (c : t.DayRights s l y Flt)

/-- Resources used in bare and paid sampling. -/
public structure Parcels : Prop where
  bank : Florin.Bank μ c
  dd : Cornice μ c
  stove : Hearth c μ
  glazed {I : Type} {U : UFrame I} {f : Face} {x : Rise l y I}
      {D ι : Type} [AddCommGroup D] [Module ℚ D] {a : Arena x t s U f D ι} :
    Tale μ c a → a.Vitrified ∧ a.old.st.Adjusted
  station {I : Type} {U : UFrame I} {x : Rise l y I} {r : x.Forms t} {f : Face}
      {d : Deck U} (h : x.Stay t f d r) {H} (q : Tale μ c (h.bare c H)) (α : x.Reads) :
    ((h.bare c H).platform α).full.Polished f.cone (f.light (dims S))

variable {μ c}
open Rise

private lemma down (w : Parcels μ c)
    {x : Rise l y I} {f : Face} {d : Deck U} {r : x.Forms t}
    (h : x.Stay t f d r) {H} (q : Tale μ c (h.bare c H)) (α : x.Reads) :
    ((h.bare c H).rd.drainPtr c.amber.valid U f H x.W₀ α).Ray :=
  w.dd.drain h α q (.thin _) q.story.ground.paper

variable [CastLaw] [CanvasLaw] [Test.RFLaw] [PackLaw] [PileLaw] [Forge.DialLaw]

/-! Bare station. -/
section
variable {x : Rise l y (Σ _ : I, J)} {r : x.Forms t} {f : Face}
variable {d : Deck (U.bindConst V)} {e : I → Deck V}
  {H : (Σ _ : I, J) → ℝ}

lemma Parcels.chime [U.CI] (w : Parcels μ c)
    (rd : x.RawD s r) (h : x.Stay t f d r)
    (q : Tale μ c (h.bare c H))
    (j : ∀ᶠ i in U.f, ∃ g : (x.pre (rowIn J i)).Stay t f (e i) (x.form r (rowIn J i)),
      Tale μ c (g.bare c (H ∘ rowIn J i)))
    (α : x.Reads) :
    (rd.sleigh c.amber.valid U V f H α).Timely f.cone := by
  let v := c.amber.valid
  let a := h.bare c H
  let vault := a.silver a.note
  let π : I → J → _ := rowIn J
  let b i := (x.pre (π i)).mug s (x.form r (π i)) V f
  let g i := (b i).allow (rd.sprig i) v
  let z := x.pose v α
  refine Sleigh.timely_session (rd.clipValid ..) ?_ vault g (w.station h q α)
    ((w.bank.silver h H q .rfl).cash α) ?_ (fun _ => V)
    (h.active_bare c H (w.glazed q).1 z vault.marker)
    (fun i => (b i).session (rd.sprig i) (z.footage (π i)) (vault.marker ∘ π i)) ?_ rfl ?_
  · intro x _ live
    exact .of_forall fun _ => raise live
  · exact j.mono fun i ⟨k,t⟩ =>
      let a' := k.bare c (H ∘ π i)
      let β := α.pre (π i)
      Sleigh.funded (a'.platform β) (a'.silver a'.note) (w.station k t β)
        ((w.bank.silver k _ t .rfl).cash β)
  · exact j.mono fun i ⟨k,t⟩ => k.active_bare c _ (w.glazed t).1
      (z.footage (π i)) (vault.marker ∘ π i)
  · intro i; cases α <;> rfl

end

variable [Lab.BookLaw]

public lemma Parcels.canticle (w : Parcels μ c) : Canticle μ c where
  rings {I J U V x r f d e H} rd h q ci j := by
    -- A common clip for all readers. Evaluate once for its syntax.
    let s := rd.sleigh c.amber.valid U V f H
    let α₀ : x.Reads := .ep false (fun _ _ => 1)
    let t := s α₀
    have v : t.clip.Valid := rd.clipValid ..
    have scent := w.stove.thyme h q
    have crop := scent.clip v (v.slack_bij Function.bijective_id)
    have sings (α) : (s α).Sings f.cone :=
      (w.chime rd h q j α).bare (crop.dense α)
    refine ⟨sings, fun α => Sleigh.pinned (w.station h q α).toProduction scent.basic
      (crop.dense α), ?_⟩
    refine Wedge.Picture.scan_issues (u := t.forget) ?_ t.lift ?_ ?_
    · exact crop.crops
    · exact fun α => (sings α).crew.stock.inPrint.valid
    · exact fun α => (sings α).samples

/-! Paid station. -/
variable [Custodian.PrintingKit] [Custodian.Period.TillKit]

namespace Maze
open Wall Rise
variable {f : Face}
variable {z : Island l y} {Z : Finset ℕ} {σ : Type} {L : Legend l y Z σ}
variable {R : Roster} {K : Wall.Shape R} {Q : Counter K f}

variable [U.CI] {M : Maze t c.mood z L Q}
  {k : Floor z (U.bindConst V)} {e : I → Deck V} {r : k.x.Forms t}
  (w : Parcels μ c) (pay : M.Finance c.amber.valid) (rd : k.x.RawD s r)
  (α : k.x.Reads)
  (h : k.Tower μ f r)
  (j : ∀ᶠ i in U.f, (k.flurry e i).Tower μ f (k.x.form r (rowIn J i)))

include w pay h j

omit [Lab.BookLaw] in
private lemma paid_timely : (M.toboggan c k e rd α).Timely Q.footing.cone := by
  let v := c.amber.valid
  let a := pay.paid k h
  let vault := a.gold Q (M.sparkle k r) a.note
  let π : I → J → _ := rowIn J
  let l := k.flurry e
  let b i := M.cup (l i) (k.x.form r (π i)) ((l i).x.lit t s (l i).H)
  let g i := (b i).allow (rd.sprig i) v
  let o := k.x.pose v α
  obtain ⟨glaze, adj⟩ := w.glazed (.paid M pay k h)
  refine Sleigh.timely_session (s := M.toboggan c k e rd α)
    (rd.clipValid v U V f k.H α) ?_ vault g
    (w.stove.booth pay k h α).on_.polished ((w.bank.gold pay k h .rfl).cash α) ?_ (fun _ => V)
    (pay.active_paid k h adj glaze o vault.marker)
    (fun i => (b i).session (rd.sprig i) (o.footage (π i)) (vault.marker ∘ π i)) ?_ rfl ?_
  · intro x _ hx
    exact .of_forall fun _ => live pay.healthy h.unary hx
  · exact j.mono fun i k' =>
      let a' := pay.paid (l i) k'
      let β := α.pre (π i)
      Sleigh.funded (a'.platform β) (a'.gold Q (M.sparkle (l i) _) a'.note)
        (w.stove.booth pay (l i) k' β).on_.polished ((w.bank.gold pay (l i) k' .rfl).cash β)
  · exact j.mono fun i k =>
      let ⟨gi,ai⟩ := w.glazed (.paid M pay (l i) k)
      pay.active_paid (l i) k ai gi (o.footage (π i)) (vault.marker ∘ π i)
  · intro i; cases α <;> rfl

lemma ready_reins : (M.reins c k e rd α).Ready (f.light (dims S)) where
  valid := w.stove.booth pay k h α
  row := j.mono fun i r => w.stove.booth pay (k.flurry e i) r _
  bare := (w.canticle.rings (e := e) rd h.stay (.wide M pay k h) inferInstance
    (j.mono fun i r => ⟨r.stay,.wide M pay (k.flurry e i) r⟩)).sings α
  paid := (paid_timely w pay rd α h j).paid
  clip := rd.clipValid c.amber.valid U V f k.H α
  overlap := .of_forall fun i => M.overlap_reins c k e rd α i

end Maze

variable [Price.InitialAPI] [SealLaw] [Chord.PlayLaw]

public lemma Parcels.holiday (w : Parcels μ c) : Holiday μ c where
  spray {I J U V f _ _ _ _ _ _ _ M} pay k {_ e} rd α h ci j := by
    let v := c.amber.valid
    have z := Maze.ready_reins w pay rd α h j
    have a := (w.canticle.thin (e := e) rd h.stay ci (j.mono fun _ t => t.stay)).sings α
    exact z.spray _ _ (rd.square_drain v k.H k.x.W₀ α z.bare a
      (down w h.stay (.wide M pay k h) α)
      (j.mono fun i t => down w t.stay (.wide M pay (k.flurry e i) t) (α.pre (rowIn J i))))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
