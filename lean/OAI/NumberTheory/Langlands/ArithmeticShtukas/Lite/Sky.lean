module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lite.Active
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.BareLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Depot.Flock
import OAI.NumberTheory.Langlands.DG.DMap.DMapExact

/-!
# Lite: score broadcast

Years can be checked with one score (per play) at fixed fares and wages.
Samples broadcast scores whenever leaf wages have a uniform cap and wages
at the root are dues (pull of BUP wages). Cappedness is inherited.
At a walk scores agree for wages pulled along the walk. At the end of a
relay, score-money for the play vanishes if wages pull to zero at the
intermediate Year. With the sensor action and separation (`Active`) at
leaf Years, this is the score transport mechanism needed to supply a Race.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Lite
noncomputable section

open _root_.CategoryTheory
open LatticeModifications Supply Emission Filter Topology
open scoped Ac

variable {Λ : Type}
variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {c : Seal.Mode}
variable {I J : Type} {S : Theme I} {T : Theme J} {U : UFrame I} {V : UFrame J}
variable {x : Years K S} {y : Years K T} {b : U.Branch V} {k : Shift x b y}
variable {p : x.Buttons} {q : y.Buttons} {s : ℕ → ℕ}
variable {g : Face} {m : S.Records} {n : T.Records} {r : ℝ}

open DG

variable {L : Type} {W : UFrame L} {H : L → Type} {Z : ∀ i, UFrame (H i)}
variable (π : (W.bind Z).Reindex U)

abbrev flat (x : Years K S) (π : (W.bind Z).Reindex U)
    (c : Seal.Mode) (g : Face) (m : S.Records) (i : L) :=
  Room (x.pull (π.piece i)) (Z i) c g (m.pull (π.piece i))

abbrev FDish (Λ : Type) (x : Years K S) (π : (W.bind Z).Reindex U)
    (c : Seal.Mode) (g : Face) (m : S.Records) (i : L) :=
  Dish Λ (x.pull (π.piece i)) (Z i) c g (m.pull (π.piece i))

variable (X : Dish Λ x U c g m) (Y : ∀ i, FDish Λ x π c g m i)
variable (w : (Room x U c g m).C.triCat → ℂ)
    (v : ∀ i, (flat x π c g m i).C.triCat → ℂ)

/-- Wage at root of a sample. -/
def dues : (Room x U c g m).C.triCat → ℂ :=
  stipend (a := Room x U c g m) (b := flat x π c g m) ((bareDepot K c).scan x π g m) v

abbrev home (x : Years K S) (π : (W.bind Z).Reindex U) (c : Seal.Mode)
    (g : Face) (m : S.Records) := (x.repeatBook π g m c).bup

def peg (p : Arch.SamplePeg x π c g m) :
    Peg (K := home x π c g m) (S := (Room x U c g m).C.triCat)
      ((bareDepot K c).scan x π g m).h
      (Arch.W x U c g m) (fun i => Arch.W _ (Z i) c g (m.pull (π.piece i))) :=
  ⟨p.seat, p.iso, fun _ => True, eventually_true _, fun i _ => p.rowIso i⟩

def Sample : Prop :=
  ∀ p : Arch.SamplePeg x π c g m, ∀ l, (peg π p).Spans (X.u l) (fun i => (Y i).u l)

variable {π X Y w v}

variable [Finite Λ] [BareLaw] [Price.InitialAPI] [BUP.Law] [Lab.BookLaw] [Arch.ServiceAPI]

omit [Price.InitialAPI] [BUP.Law] in
theorem Sample.hears (s' : Sample π X Y) (h : x.Choir π p s g m)
    (a : Λ → Arch.Note x) :
    Hears (K := home x π c g m) (S := (Room x U c g m).C.triCat)
      ((bareDepot K c).scan x π g m).h (today X a)
      (fun i => today (Y i) (fun l => (a l).pull (π.piece i))) := by
  obtain ⟨q⟩ := (Arch.ServiceAPI.works c h.full).sample h
  have := h.ci
  have : Stable (home x π c g m).pre :=
    (Depot.crowd_stock (bareLaw K c).toBasicLaw h.ci h.rows).inPrint.valid.pre_stable
  exact (peg π q).hears (DMap.exact _) (s' q) (fun l =>
    ⟨q.sing (a l), q.sing_scan (a l), .of_forall fun i _ => q.sing_row (a l) i⟩)

theorem sample_pass (h : x.Choir π p s g m) (s' : Sample π X Y) {z}
    (hz : z ∈ (orth g).tube) {C : ℝ}
    (c' : ∀ᶠ i in W.f, ((flat x π c g m i).P.price z).Capped (v i) C)
    (r : dues π v = w) :
    ((Room x U c g m).P.price z).Capped w C ∧ ∀ a : Λ → Arch.Note x,
      Tendsto
        (fun i => SSP.measure ((flat x π c g m i).P.price z) (v i)
          (today (Y i) (fun l => (a l).pull (π.piece i))))
        W.f
        (𝓝 (SSP.measure ((Room x U c g m).P.price z) w (today X a))) := by
  have := h.ci
  have l := bareLaw K c
  obtain ⟨g, b⟩ := stipend_pass (a := Room x U c g m) (b := flat x π c g m)
    hz (l.base.bench h.full) (Depot.crowd_stock l.toBasicLaw h.ci h.rows)
    (l.scanRules.passport h) c' r
  exact ⟨g, fun a => b (s'.hears h a)⟩

/-! ### Score transport at fixed fares -/
section

abbrev rates (x : Years K S) (U : UFrame I) (c : Seal.Mode)
    (g : Face) (m : S.Records) :=
  (Room x U c g m).P.price

abbrev Wages (x : Years K S) (U : UFrame I) (c : Seal.Mode)
    (g : Face) (m : S.Records) :=
  (Room x U c g m).C.triCat → ℂ

/-- With Era fare z and wages, score at play f. -/
def check {E : Type} (X : Dish Λ x U c g m) (z : g → ℂ) (w : Wages x U c g m)
    (d : Arch.Knob x E) (f : Λ → I → E) : SSP.Score :=
  (server X (rates x U c g m z) w d).score f

variable {E : Type} {z : g → ℂ} {C : ℝ}

theorem broadcast (d : Arch.Knob x E) (h : x.Choir π p s g m)
    (s' : Sample π X Y) (hz : z ∈ (orth g).tube)
    (c' : ∀ᶠ i in W.f, ((flat x π c g m i).P.price z).Capped (v i) C)
    (r : dues π v = w) :
    (rates x U c g m z).Capped w C ∧ ∀ f,
      Tendsto
        (fun i => check (Y i) z (v i) (d.pull (π.piece i))
          (fun l t => f l (π.piece i t))) W.f
        (𝓝 (check X z w d f)) := by
  obtain ⟨a, b⟩ := sample_pass h s' hz c' r
  exact ⟨a, fun f => b (d.note ∘ f)⟩

open Travel

variable [Theme.GrowLaw]
variable {β : TempoBand U} {A : S.Patch} {F : Face}

abbrev shuttle (c : Seal.Mode) (x : Years K S) (A : S.Patch) (g F : Face) (i j : S.Pad U) :
    (Room x U c g i.data).C ⟶ (Room x U c g j.data).C :=
  (bareDepot K c).walk x A g F i j

omit [Price.InitialAPI] [BUP.Law] [Lab.BookLaw] in
lemma check_walk
    {X : ∀ i : S.Pad U, Dish Λ x U c g i.data}
    (u : Joint β A F X) (h : x.Ground β p s A g F)
    {i j : S.Pad U} (hi : A.Fits β g F i) (hj : A.Fits β g F j)
    (t : i.tempo ≤ j.tempo) (wi : i.pal = F) (wj : j.pal = F)
    (hz : z ∈ (orth g).tube) {v : Wages x U c g j.data}
    (c' : (rates x U c g j.data z).Capped v C)
    {w} (r : v ∘ (shuttle c x A g F i j).obj = w) (d : Arch.Knob x E) :
    (rates x U c g i.data z).Capped w C ∧
    check (X i) z w d = check (X j) z v d := by
  have l := bareLaw K c
  have m := shows (h.passport l.toBasicLaw hi hj t)
    (l.base.bench (h.grown hi)) (l.base.bench (h.grown hj)) hz
  refine ⟨show_cap m c' r, funext fun f => ?_⟩
  exact ((u.walk l.toBasicLaw h hi hj t wi wj (d.note ∘ f)).measure m c'.charge r).symm
end

variable {L' : Type} {S' : Theme L'} {W' : UFrame L'} {y' : Years K S'}
    {d : V.Branch W'} {l : Shift y d y'} {j : Shift x (b.trans d) y'}
    {q' : y'.Buttons} {o : S'.Records} {D : Dish Λ y' W' c g o}

omit [Price.InitialAPI] [BUP.Law] [Lab.BookLaw] in
lemma check_silent {E : Type} {z : g → ℂ}
    (u : Air X D j) (ch : k.Chains l j)
    (h : k.Air p q s g m n 1) (i : l.Air q q' s g n o 1)
    (e : j.Air p q' s g m o 1)
    (hz : z ∈ (orth g).tube)
    {w : Wages y' W' c g o} (hw : IsCharge w)
    (r : w ∘ (airMap l c g n o).obj = 0)
    {a : Λ → Arch.Note y} {f : Λ → L' → E} {d : Arch.Knob y' E}
    (t : ∀ v, Arch.Tune l g n o (a v) (d.note (f v))) :
    (check D z w d f).2 = 0 := by
  have b := bareLaw K c
  obtain ⟨_, ship⟩ := u.picked ch h i e (a' := d.note ∘ f) t
  exact silent ship (shows (b.air.passport i)
    (b.base.bench i.src) (b.base.bench i.tgt) hz) hw r
