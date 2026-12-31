module

public import OAI.NumberTheory.Langlands.Rack.MarkGeo
public import OAI.NumberTheory.Langlands.Rack.DeleteAPI.Delete
public import OAI.NumberTheory.Langlands.Rack.TransferAPI
public import OAI.NumberTheory.Langlands.Fr.FramedAPI
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital.API
public import OAI.NumberTheory.Langlands.Fr.ObservationAPI
public import OAI.NumberTheory.Langlands.Digit.CatalystAPI
public import OAI.NumberTheory.Langlands.Rack.NatTransfer

import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital.Post
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital.LiftProof
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital.Sample
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital.Song
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Plays
import OAI.NumberTheory.Langlands.VocalLantern
import OAI.NumberTheory.Langlands.Tits.TitsCone
import OAI.NumberTheory.Langlands.ConeContraction
import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.Score.ScoreAffine

/-! # Performing the recital -/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital

open CategoryTheory.Langlands Langlands

variable [Rack.DeleteAPI.{0,0}] [Rack.MarkGeoAPI.{0,0}] [Rack.NatTransferWorks.{0,0}]
  [Rack.TransferAPI.{0,0}]
  [Fr.Observation] [Digit.CatalystAPI] [∀ p : Nat.Primes, Fr.API p]

section
open Langlands.Cyc
open Langlands.LatticeModifications Langlands.ArithmeticIntersections Meters Langlands.EN

variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C]
  [GenericKit.{0}] [LMS.CompletionTheory.{0}]
variable {p : Nat.Primes}

variable [VelocityKit.{0}] [TensorMeasured (FG C)] {N : Ac.{0}} [Tensor N]
  {S : WireSys N} [S.Complete] {F : TFun N (FB C)}
  {s : Soundcheck p S F} {t : s.Stems}

variable [Subsingleton (Eval C)]
variable {G : Geo finiteKit}
variable {M : PhysicalModel p G} {w : ℝ} (hp : Player M w) (hs : s.Valid)
variable {r : KitRep finiteKit N} {V : Vocal (r.seq F.core) G} (hv : V.Good)
variable {u : Tour p C} (hu : u.Valid) (he : s.toMixer = u.mixer) (hm : Motion u M V)
variable (hl : Lift t M r.wire V.draw)
include hp hs hv hu he hm hl
variable {m : ℕ}

private lemma single (b : Tone p m) (i : ℕ) (hi : b.I = {i}) :
    ∃ f : S.Flag (r.wire (leaf p m)), ∀ l, (t.rung (b.n+i+1)).mem (f.ge l) ∧
      s.Plays (f.ge l) (fun z => (note V M b z).ge l) := by
  obtain ⟨f,hf,k⟩ := hl b i hi
  refine ⟨f, fun l => ⟨hf l, ?_, ?_⟩⟩
  · intro j
    have h : (s.still j).flag f = note V M b (s.z j) := by
      let L := LForm.base (F (r.wire (leaf p m)))
      have : CAT0 L.Cell := (LForm.baseCoord (hv.lantern_active _).row).cat
      refine L.velocity.injective (Tits.unique 0 fun T hT => ?_)
      obtain rfl|hT' := hT.eq_or_lt
      · simp
      exact (k j T hT').trans (by rw [ray_scale]; exact (sing_note hv hp b (hs.good _) hT).symm)
    exact congrArg (fun x => x.ge l) h.symm
  · intro d hd
    rw [he]
    exact (pitch hv hp hm b).mood hu l hd

private lemma separates : Separates t := by
  rintro (_|n) hn i j hi hj hab
  · exact False.elim (lt_irrefl _ hn)
  let β : Band p := ⟨-Real.log 2, 0,
    neg_le_neg (Real.log_le_log (by norm_num) (by exact_mod_cast p.prop.two_le)),
    neg_neg_of_pos (Real.log_pos (by norm_num)), le_rfl, by simp⟩
  let b : Tone p 1 := ⟨β,n,{0},by simp⟩
  obtain ⟨f,hf⟩ := single hp hs hv hu he hm hl b 0 rfl
  by_contra! h
  have eq : note V M b (s.z i) = note V M b (s.z j) := by
    apply Score2.ext
    funext l
    rw [(hf l).2.sample i, (hf l).2.sample j]
    exact h _ _ (hf l).1 ⟨_,(hf l).2⟩
  rw [t.z_eq, t.z_eq, hi, hj] at eq
  exact b.sep hp rfl _ _ hab ((post_iso hv).injective eq)

variable {g : Film p S F} (hg : s.Shows g)
include hg

private lemma viewed (b : Tone p m) (hb : b.I.Nonempty) :
    ∃ f : S.Flag (r.wire (leaf p m)), ∀ z, Good z → (g.view z).flag f = note V M b z := by
  refine Tone.dir_induct hp (fun c => ∃ f : S.Flag (r.wire (leaf p m)), ∀ z, Good z →
    (g.view z).flag f = note V M c z) ?_ ?_ b hb
  · rintro c ⟨i,hi⟩
    obtain ⟨f,hf⟩ := single hp hs hv hu he hm hl c i hi
    refine ⟨f,fun z hz => Score2.ext ?_⟩
    funext l
    exact hg.eq (hf l).2 hs hz
  · rintro a b c ⟨f,hf⟩ ⟨k,hk⟩ hc
    refine ⟨coneAdd f k, fun z hz => ?_⟩
    rw [(g.view z).isometry_flag.coneAdd (g.view z).spec.flag_zero, hf _ hz, hk _ hz]
    rw [note, note, note, hc z hz, (post_iso hv).coneAdd (post_zero hv)]

private lemma canto : Cantabile g M r.wire V.draw := by
  intro n m hm' a b T ω ha hab hb hk ht hw Z j hj hw'
  obtain ⟨c,hc,h⟩ := plays_song hp n hm' ⟨a,b,ha,hab,hb,hk⟩ ht.le hw
  obtain ⟨f,hf⟩ := viewed hp hs hv hu he hm hl hg c hc
  have eq (z : Z) :
      V.draw (Cantabile.song M n m a b T (j z)) =
        shine ((note V M c (j z)).scale T) := by
    exact (congrArg V.draw (h (j z) (hj z) (hw' z))).symm.trans
      (sing_note hv hp c (hj z) ht.le).symm
  rw [funext eq]
  refine g.bright_shine j _ (fun t => ⟨f.ge (t/T), fun z => ?_⟩)
  rw [← hf _ (hj z), Score2.toScore_scale, Score.ge_scale _ ht]
  rfl

end

public theorem proof : API where
  perform hq hp hs _ _ hv _ hu he hm ht :=
    ⟨separates hp hs hv hu he hm (sung_lift hq hp ht), fun _ =>
      canto hp hs hv hu he hm (sung_lift hq hp ht)⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital
