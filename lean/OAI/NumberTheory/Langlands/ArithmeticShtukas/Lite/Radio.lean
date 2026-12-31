module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lite.Ledger
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lite.Sky
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Cross
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.Court
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Dial

/-!
# Radio for an Era

No pricing yet. `Receiver` is a target for Aura-UV movement. Only asked
on authorized Era stations: on the R side these are at booked, late,
eligible afterglows. The only G-side uses are from the common foyer
through illuminations, and the foyer sensors are independent of itinerary.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Lite
noncomputable section

open _root_.CategoryTheory LatticeModifications Filter Topology Telemetry Supply

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {s : Stage g.d.N} {q p : Donor K} {b : Spark g} {S : Finset Nat.Primes}
variable {I J : Type} {U : UFrame I} {V : UFrame J} {w : Wave g s q p I}
open Emission Lab
variable {Λ H : Type}
open scoped Ac
variable {L : Ac.{0}} [Tensor L] [Serre.Available.{0}]
variable {D : Street g K L} {o : Seal.Mode}

structure Radio (D : Street g K L) (o : Seal.Mode) (s : Stage g.d.N) (q : Donor K)
    (b : Spark g) (Λ : Type) where
  here : Dish Λ ((D.G g.S₀ s).years _) mainU o b.face (foyer (D.G g.S₀ s) b).data
  listen {I : Type} {U : UFrame I} (x : Afterglow g s q I) (i : D.R.Pad U) :
    Dish Λ (D.R.years I) U o b.face i.data

variable {x : Afterglow g s q I} {N : ℕ} {i : D.R.Pad U}

structure Live (U : UFrame I) (N : ℕ) (b : Spark g) (x : Afterglow g s q I) : Prop where
  good : x.Good U b
  late : x.Late U N
  ci : U.CI

structure Heard (D : Street g K L) (N : ℕ) (b : Spark g) (x : Afterglow g s q I)
    (i : D.R.Pad U) : Prop extends Live U N b x where
  apt : (stage D b x).Apt b.union b.union i

structure Feed (D : Street g K L) (N : ℕ) (b : Spark g)
    (x : Afterglow g s q (Σ _ : I, J)) (i : D.R.Pad (spool U V))
    (y : I → Afterglow g s q J) (t : Tempo V) : Prop where
  sees : Heard D N b x i
  ci : U.CI
  sync (k : I) : i.tempo.Sync (Sigma.mk k) t
  reads (k : I) : x.Reads (y k) (fun j => ⟨k, j⟩)
  hears : ∀ᶠ k in U.f, Heard D N b (y k) (row D i t k)

structure Receiver (r : Radio D o s q b Λ) (N : ℕ) : Prop where
  adjusts {I : Type} {U : UFrame I} {x : Afterglow g s q I} {i : D.R.Pad U} :
    Heard D N b x i → Adjusts (r.listen x i)
  joint {I : Type} {U : UFrame I} {x : Afterglow g s q I} :
    Live U N b x → Joint (U := U) ⊤ (stage D b x) b.union (r.listen x)
  sample {I J : Type} {U : UFrame I} {V : UFrame J} {x y}
      {i : D.R.Pad (spool U V)} {t : Tempo V} :
    Feed D N b x i y t →
    Sample (W := U) (Z := fun _ => V) (.id _) (r.listen x i)
      (fun k => r.listen (y k) (row D i t k))
  air {I : Type} {U : UFrame I} {x : Afterglow g s q I} {i : D.R.Pad U}
      {f : mainU.Branch U} {h} :
    Heard D N b x i → Journey b (D.traffic g.S₀ s) x f h i →
    Air r.here (r.listen x i) ((D.traffic g.S₀ s).fly f h)

lemma Live.ground (l : Live U N b x) (h : RUp D.R D.q) :
    D.R.Ground U (stage D b x) b.face b.union :=
  (h.noon l.good.eligible.ok).ground l.good.eligible.toVariegated b.nonempty b.sub_union

lemma Heard.aged (l : Heard D N b x i) (h : RUp D.R D.q) :
    (D.R.years _).Grown U (D.R.coupon _) g.dimensions b.face i.data :=
  (l.ground h).grown (partial_pad l.apt)

lemma Feed.choir {x y} {i : D.R.Pad (spool U V)} {t : Tempo V} (l : Feed (s := s) (q := q) D N b x i y t)
    (h : RUp D.R D.q) :
    (D.R.years _).Choir (W := U) (Z := fun _ => V) (.id (spool U V))
      (D.R.coupon _) g.dimensions b.face i.data :=
  ⟨l.ci, Function.bijective_id, l.sees.aged h, l.hears.mono (fun _ hk => hk.aged h)⟩

section
variable (D) (N : ℕ) [StandardLaw]

lemma hears_cup (hr : RUp D.R D.q) (hw : w.OK U) (hb : b.Short) (hf : w.Fits b) :
    Heard D N b w.cup.glow (w.cupPad D.R U b) :=
  let hg := hw.cup.glow hb
  ⟨⟨hg, hg.late rfl N, cup_ci⟩, hw.cupPad hf hr⟩

lemma cupFeed (hr : RUp D.R D.q) (hw : w.OK U) (hb : b.Short) (hf : w.Fits b) (ci : U.CI) :
    Feed (U := U) (V := mainU) D N b w.cup.glow (w.cupPad D.R U b)
      (fun k => w.flash k MainIdx) mainTempo :=
  ⟨hears_cup D N hr hw hb hf, ci, cupTempo_reads U, w.flash_reads,
    (hw.flash hf mainU N).mono fun k hk =>
      ⟨⟨hk.1, hk.2, main_ci⟩, hw.stopPad hf hr k⟩⟩

lemma labFeed (hr : RUp D.R D.q) (hw : w.OK U) (hb : b.Short) (hf : w.Fits b) :
    Feed (U := mainU) (V := cupF U) D N b w.lab.glow (w.labFast D.R U b)
      (fun _ => w.cup.glow) (cupTempo U) :=
  let hg := hw.lab.ok.glow hb
  letI := main_ci
  ⟨⟨⟨hg, hg.late rfl N, inferInstance⟩, hw.labFast hf hr⟩,
   main_ci, labTempo_reads U, w.lab_reads,
   .of_forall fun _ => hears_cup D N hr hw hb hf⟩

lemma tableFeed (hr : RUp D.R D.q)
    {field : J → Donor K} {ws : ∀ j, Wave g s q (field j) I}
    (hw : ∀ j, (ws j).OK U) (hb : b.Short) (hf : ∀ j, (ws j).Fits b)
    (V : UFrame J) {Δ : Type} (A : UFrame Δ) :
    Feed (U := headF V A) (V := cupF U) D N b (timing ws Δ).glow
      (tableFast D.R U V A b ws) (fun i => (ws i.2.2).cup.glow) (cupTempo U) :=
  let hg := (timing_ready ws V A hw).ok.glow hb
  ⟨⟨⟨hg, hg.late rfl N, dial_table_ci ..⟩, tableFast_apt hw hf hr V A⟩,
    head_ci V A, tableTempo_reads U V A, timing_reads ws,
    .of_forall fun _ => hears_cup D N hr (hw _) hb (hf _)⟩
end


section
open Travel

/-- All cards see both slots. -/
structure Gallery {T : Theme I} (A : T.Patch) (F : Face) (d : Deck U) (m : T.Records) : Prop where
  under : d.Under F
  full : d.Covers F
  ok : A.OK d m

variable {T : Theme I} {A : T.Patch} {F g : Face}

omit [Serre.Available] in
lemma lone_gallery (ne : F.Nonempty) {i : T.Pad U} (hi : A.Apt F F i) :
    Gallery A F ({i.card} : Deck U) i.data := by
  have e : i.card.shape = F := le_antisymm hi.pal.2 hi.pal.1
  refine ⟨⟨hi.valid, Finset.singleton_nonempty _, ?_, ?_⟩, ?_, hi.works⟩ <;>
    intro c h <;> rw [Finset.mem_singleton.mp h, e]
  exact ne

omit [Serre.Available] in
private lemma seat {i : T.Pad U} (hi : A.Apt g F i) (e : i.pal = F) : A.Apt F F i :=
  Theme.Patch.fits (β := ⊤) ⟨e.ge, hi.pal.2⟩ hi.in_time hi.works
end


/-- Joint criterion by full-deck qualification. -/
lemma Live.joint [Theme.GrowLaw] (l : Live U N b x) (hr : RUp D.R D.q)
    [BareLaw] (r : Radio D o s q b Λ)
    (qualify : ∀ (d : Deck U) m, Gallery (stage D b x) b.union d m →
      ∃ Z : Dish Λ (D.R.years _) U o b.face m,
        ∀ i : D.R.Pad U, Heard D N b x i → i.card ∈ d → Theme.Agree ({i.card} : Deck U) i.data m →
          (D.R.years _).Incl U (D.R.coupon _) g.dimensions b.face i.data m 1 →
          Incl (r.listen x i) Z) :
    Joint (U := U) ⊤ (stage D b x) b.union (r.listen x) := by
  intro i j m tile hi hj
  classical
  let d : Deck U := {i.card, j.card}
  have e c (h : c ∈ d) : c.shape = b.union := by
    rcases Finset.mem_insert.mp h with rfl | h
    · exact hi
    rw [Finset.mem_singleton.mp h]; exact hj
  have gal : Gallery (stage D b x) b.union d m :=
    ⟨⟨tile.station.valid, Finset.insert_nonempty ..,
      fun c h => (e c h).symm ▸ b.union_nonempty, fun c h => (e c h).le⟩,
      fun c h => (e c h).ge, tile.station.works⟩
  obtain ⟨Z,a⟩ := qualify d m gal
  have ride := (l.ground hr).step (bareLaw L o).toBasicLaw tile
  exact ⟨Z, a i ⟨l, seat tile.src hi⟩ (by simp [d]) tile.agree₁ ride.left,
    a j ⟨l, seat tile.tgt hj⟩ (by simp [d]) tile.agree₂ ride.right⟩
