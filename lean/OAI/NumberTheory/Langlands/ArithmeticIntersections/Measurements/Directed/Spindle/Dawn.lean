module
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle.Skipper
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle.Cableway
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Ground
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.ScrollAPI

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle

open CategoryTheory.Langlands
open scoped Ac
open Arith Filter

variable {I : Type} {c : Clock I} {A S : Arith}

variable {J : Ribbon A.B} {p : Passage c.U (ebb A c) S} {F : Frame c S.B}

variable [Full S]

private theorem sunrise_recovery {m} (r : HasRecovery F m) :
    ∃ (h : (F.push S.genT).Valid) (x : Fin m → Assignment (F.push S.genT)),
      Recovered h.toLaw x ∧ ∀ i y t, Bundle.Clear (F y) (((x i).flag y).ge t) := by
  let G := F.generic
  let H := F.push S.genT
  change ∃ (h : ({G with mul := H.mul, unit := H.unit} : Frame c S.G).Valid)
    (x : Fin m → _), Recovered h.toLaw x ∧ ∀ i y t, Bundle.Clear (F y) (((x i).flag y).ge t)
  have e : H.mul = G.mul := by
    funext i j
    apply IsoA.ext
    exact Mor.aid_seq _
  have d : H.unit = G.unit := by
    apply IsoA.ext
    exact Mor.aid_seq _
  rw [e, d]
  obtain ⟨h,x,t,u⟩ := r
  exact ⟨h.valid,x,t,u⟩

variable {W : Set A.Place} {N : Type} [Full A] [BandAPI A] [GenScrollAPI A]

theorem obs_law : (Spring.obs c W).Law c.timer (genKit W) where
  tendsto := tendsto_id
  reads _ := GenScrollAPI.genScroll_law W
  base := GenScrollAPI.genScroll_law W
  scan _ _ _ _ := tendsto_const_nhds

variable [PairAPI.{0}] [SingAPI A.G] [SingAPI S.G]

theorem dawn [p.PairTwistRules] (b : Spring J p F) (j : J.Valid)
    (ta : Twin A) (ts : Twin S) (op : OppAPI W)
    {m : ℕ} (e : N ≃ Fin m) (r : HasRecovery F m) : Nonempty (Skipper b W N) := by
  obtain ⟨g,hg⟩ := b.exists_sound (W := W) b.stream
  obtain ⟨h,x,t,u⟩ := sunrise_recovery r
  have n : ∀ y, Bundle.Neutral (F y) := by
    obtain ⟨h,_⟩ := r
    exact h.neutral
  have d := b.day j ts n
  let z : Cloud (genKit W) h := ⟨g.motor, d.sky g, Spring.obs c W⟩
  have hz : z.Valid :=
    ⟨g.law, g.mass j (fun _ _ => rfl), obs_law, b.scan j d ta hg z.ink rfl (Vapor.read_zero _)⟩
  exact ⟨j, ta, n, g, hg, d, sunrise op hz (fun _ => rfl) t e, fun i => u _⟩

theorem Skipper.law {b : Spring J p F} (s : Skipper b W N) :
    s.deck.Law c.timer (genKit W) :=
  s.sun.law (s.day.sky s.gush) (Spring.obs c W) s.gush.law s.mass obs_law <|
    b.scan s.ribbon s.day s.twin s.sound s.ink rfl (by exact s.sun.zero)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle
