module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Badger.Medal
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Trait.ClipTag
public import OAI.NumberTheory.Langlands.BinderPayout
public import OAI.NumberTheory.Langlands.LatticeModifications.Author.ClerkLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.ClerkDuet

/-!
# Interchange of currency

During any Pose eligibility, **the WT wage at the ruler's indicated booth equals the
wage at the finely minted Pose**. This is Recall for Badge coarsening: a still
jog compares both deposits after resizing; at matching currencies the leg relation
is Recall, so the resulting income schedules agree.

Grades interest us at half-dimension. The Hero (*Rule*) ensures that the grant
is invoiced by exactly the Creator's income at the fine appointment.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Badger

open LatticeModifications Wall FieldSetup

variable {F : Type} [Field F] [NumberField F]
  {g : Config F} {p : Nat.Primes} {l : g.setup.Scope p}


section
open AG Space

variable [ChowBM l.ground.k] [Biv (Space l.ground.k)] [Good (pt l.ground.k)]
  [MarkActionLaws p l.ground.k g.n g.Emb]
  [Orientation l.ground.k]
  [ChainOrientation p l.ground.k g.n g.Emb]
  [TileOrientation p l.ground.k g.n g.Emb]
  [WTProgram (l.roster Unit)]
  [HaveLocale]

namespace Medal

/-- Voucher locale refined to a fine trait for Gold glint. -/
def Glitter (M : Medal g l) (a : Census) (u : ℕ) (z : Bundle g p) : Prop :=
  ∃ b, b.z = z ∧ M.Voucher a u b ∧ b.A.T.Fine 1

/-- Eligible for Campaign issuance on a Lantern. -/
structure Rule (M : Medal g l) (a : Census) (u : ℕ) : Prop extends M.Constant where
  glitter : Lantern (M.Glitter a u)
  payscale : g.Issues l M.f.made

lemma Rule.admits {M : Medal g l} {a u} (law : M.Rule a u) :
    Lantern (M.Admits a u) :=
  law.glitter.mono fun _ ⟨_, e, v, _⟩ => ⟨_, e, v⟩

end Medal
end

open scoped Ac
open Supply Rush Lander Author Emission

variable {a : Census} {u : ℕ}
variable {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D} {H : Fleet R p}
  {shelf : Album x U} {t : shelf.Snap}

namespace Badge

/-- Annual Badge-specific chamber photograph at arbitrary tags. -/
abbrev photo (b : Badge g l) (t : shelf.Snap) (j : ℕ) (c : Face) (z : Bundle g p) :=
  t.capture j (b.desk t.t c z)

variable {b : Badge g l} {r : Sash g l u}

omit [GenericKit] in
lemma Good.prom (good : b.Good a u) {y} {t : Terrain l y} {j c} (poses : b.Poses t j c)
    (dv : (g.arcDial l c (t.sched.paint c)).Valid) :
    r.Prom t j c :=
  ⟨⟨poses.shape, poses.slots, by rw [poses.tag]; exact good.ribbon⟩, dv⟩

private theorem recall (b : Badge g l) (r : Sash g l u) (t : shelf.Snap) (j : ℕ) (c : Face)
    (h : b.D.stamp.t = (l.twilight u).t) :
    ∀ x y, (r.photo t j c).compare (b.photo t j c (t.t.venue.tag j)) .still x y →
      b.A.called r.A x y := by
  rintro _ _ ⟨u, v, rel, rfl, rfl⟩
  have e : u = v := eq_of_heq rel.2
  subst u
  unfold Ordnance.called
  change (⟨_, (l.twilight u).t, _, _⟩ : (r.A.usingLabels b.A.D).Call) = ⟨_, b.D.stamp.t, _, _⟩
  rw [h]
  rfl

structure Date (b : Badge g l) (t : shelf.Snap) (j : ℕ) (c : Face) : Prop where
  poses : b.Poses t.t j c
  valid : (g.arcDial l c (t.t.sched.paint c)).Valid
  clear : ∃ f, t.Clear f ∧ c ⊆ f
  ci : U.CI
  age : ∃ d, shelf.run.years.Age U shelf.run.buttons (fun _ => g.clock.totalDim) d c t.m

variable {j : ℕ} {c : Face}

lemma Date.fits (e : b.Date t j c) : t.t.Fits c :=
  e.clear.choose_spec.1.fits.mono e.clear.choose_spec.2

lemma Date.global (e : b.Date t j c) (good : b.Good a u) (hr : r.Hired a) :
    (r.photo t j c).Visible (a.emblem l) (fun _ => g.clock.totalDim) :=
  ⟨⟨hr.active (good.prom e.poses e.valid).toHolds e.fits, e.clear⟩, e.ci, e.age, rfl⟩

lemma Date.fine [Bunker.EstateAPI l.ground]
    (e : b.Date t j c) (good : b.Good a u) :
    (b.photo t j c (t.t.venue.tag j)).Visible (a.emblem l) (fun _ => g.clock.totalDim) :=
  ⟨⟨good.active e.poses.shape e.poses.slots e.poses.tag e.fits.legal, e.clear⟩, e.ci, e.age, rfl⟩

end Badge

open AG Space

variable [ChowBM l.ground.k] [Biv (Space l.ground.k)] [Good (pt l.ground.k)]
  [MarkActionLaws p l.ground.k g.n g.Emb]
  [Orientation l.ground.k]
  [ChainOrientation p l.ground.k g.n g.Emb]
  [TileOrientation p l.ground.k g.n g.Emb]
  [WTProgram (l.roster Unit)]
  [HaveLocale]

variable [Serre.Available.{0}]

namespace Medal

variable [WTCoarsenAPI (l.roster Unit)]
open Lab
variable [BookLaw] [SealLaw] [DayLaw]
variable {M : Medal g l} {b : Badge g l} {r : Sash g l u} {j : ℕ} {c : Face}
  {N : ℕ → ℕ} {yr : shelf.run.years.Layouts}

/--
In a competing salary scene, at a visible badge, the WT fee simply
equals that of the Creator. Here we state it in terms of *any* eligible
visible pair.
-/
theorem Voucher.exchange (v : M.Voucher a u b) (law : M.Rule a u)
    (hired : r.Hired a)
    (clerk : shelf.Clerk (a.emblem l))
    (vis : (r.photo t j c).Visible (a.emblem l) N)
    (vis' : (b.photo t j c (t.t.venue.tag j)).Visible (a.emblem l) N)
    (dv : (g.arcDial l c (t.t.sched.paint c)).Valid)
    (grow : (shelf.run.years.resize yr).Grown U shelf.run.buttons N c t.m)
    (n : Seal.Mode) (w : l.Weight) :
    ((r.photo t j c).salary yr n).income () (g.clock.totalDim / 2) 0 (g.grant l w) =
      M.play.salary ((b.photo t j c (t.t.venue.tag j)).salary yr n) (l.weightsUnit w) := by
  let f := b.desk t.t c (t.t.venue.tag j)
  let wb := (r.photo t j c).salary yr n
  let wa := (b.photo t j c (t.t.venue.tag j)).salary yr n
  have same : wb.Duet (b.A.called r.A) LinearMap.id wa Eq :=
    (Album.Clerk.duet (r.photo t j c) t.t f (J := .still) clerk vis vis'
      ⟨rfl, fun _ _ _ => ⟨rfl,rfl⟩⟩ grow n).enlarge (Badge.recall b r t j c v.twilight)
  have fee : wb.income () (g.clock.totalDim / 2) 0 = wa.income () (g.clock.totalDim / 2) 0 :=
    Ordnance.ChartBook.Bounty.income_recall b.A r.A v.ready hired.ready v.floor v.depth
      rfl dv same (grow.choose_spec.lights n).staffed ((clerk.salaried vis grow).pays n)
        ((clerk.salaried vis' grow).pays n) () _ 0
  refine (DFunLike.congr_fun fee _).trans ?_
  funext Z
  symm
  refine (Ordnance.ChartBook.Bounty.price_no_aux wa () (g.holder_no_aux l)
    M.f.m M.f.made Z _).trans ?_
  exact congrArg₂ (fun d h => wa.income () d 0 h Z) law.degree (law.payscale w).symm

end Medal
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Badger
