module

public import OAI.NumberTheory.BSD.C07.Apply.Descent
public import OAI.NumberTheory.BSD.C07.Persistence.Packet.Link
public import OAI.NumberTheory.BSD.C07.Persistence.Plus
public import OAI.NumberTheory.BSD.C07.Pair.Plus.VoiceBuild
import OAI.NumberTheory.BSD.C07.Apply.Assemble

noncomputable section

namespace OAI.NumberTheory.BSD.C07.Apply

open ShaFiniteness Stage Obj OrderDual Set
open RankCircuits.EC (Geo)
open Spin
open Herm (diag)

attribute [-instance] IntermediateField.instSMulSubtypeMem IntermediateField.instModuleSubtypeMem

variable {E : Geo} {S T U : ArithSys} {V : Visit S T U}

private theorem fits : x.Fits .E := fits_vAxis

private def keys [GeoMarkAlg] (E : Geo) : Keys E x (geoMarkAlg E .E) where
  read := key x
  mem a := fits.key_mem a
  one := key_one x
  add h := (key_addRel x h).symm
  mul := key_mul x
  scalar r := (key_scalar x r).trans (Algebra.algebraMap_eq_smul_one _)
  coprime h := (fits.key_coprime ..).mpr h.1.2
  onto h := ⟨_, qwt_keyOut .., fits.key_keyOut h⟩

public abbrev plus (V : Visit S T U) : S.Plus T :=
  V.ext.plusAmp V.J

variable [RFClosed] {κ : Type} [Finite κ] {X : PacketSys S E κ} {Y : PacketSys T E κ}

public abbrev Link (V : Visit S T U) (X : PacketSys S E κ) (Y : PacketSys T E κ) := ((plus V).map E).DPLink X Y


public abbrev Gates (X : PacketSys S E κ) :=
  ∀ (_ : Gate) A, X.W A ⟶ₒ X.W A

public structure Gated (M : Marks X E .E) (g : Gates X) : Prop where
  idem (b A) : g b A ∘ₒ g b A = g b A
  comm (b c A) : g b A ∘ₒ g c A = g c A ∘ₒ g b A
  mark (b i a A C) : g b C ∘ₒ (M i a).run A C = (M i a).run A C ∘ₒ g b A
  wall (b p A C) : g b C ∘ₒ (X.D p).run A C = (X.D p).run A C ∘ₒ g b A
  respects (b A) : X.Respects (g b A)

@[expose] public def voice (M : Marks X E .E) (g : Gates X) (i : κ) (f : ℚ → κ → ℚ) :
    GVoice (fun d => X.W (diag (f d))) where
  toVoice := M.voice x i f
  gate b _ := g b _

/-- A new action realizing the rotation on every voice. -/
public structure Turns (m : κ → Motion V.g) (l : Link V X Y)
    (M : Marks X E .E) (g : Gates X) (N : Marks Y E .E) : Prop where
  valid : N.Valid
  sings {i f} (hf : LineFit i f) :
    Sings (m i) (Ioi 0) (fun d => l.d (diag (f d))) (voice M g i f) (N.voice x i f)

private def lines (M : Marks X E .E) : Lines X.W := M.voice x

variable {M : Marks X E .E} {g : Gates X} {N : Marks Y E .E} {m : κ → Motion V.g}
variable {l : Link V X Y} {c : ℝ}

private lemma plays [GeoMarkAlg] (M : Marks X E .E) : (lines M).Plays (keys E) M.axes :=
  fun hf _ _ _ _ _ ha => (M.voice_key fits hf _ ha).symm

public theorem gated_valid [MarksVoiceAPI] (hX : X.Base .axial c) (hM : M.Valid)
    (hg : Gated M g) {i f} (hf : LineFit i f) :
    (voice M g i f).Valid E (S.kRF E) x (Ioi 0) where
  voice := hM.valid_voice hX fits hf
  idem b _ _ := hg.idem ..
  comm b c _ _ := hg.comm ..
  gate b := by intro d _ d' _ s _; exact hg.mark ..

private def PlaysMove (m : κ → Motion V.g) (l : Link V X Y)
    (M : Marks X E .E) (g : Gates X) (N : Marks Y E .E) : Prop :=
  ∀ {i f}, LineFit i f →
    Sings (m i) (Ioi 0) (fun d => l.d (diag (f d))) (voice M g i f) (N.voice x i f)

private lemma playsMove [SlotAPI] [MarksVoiceAPI] [MarkAPI] [GeoMarkAlg]
    (hm : ∀ i, V.Good E (m i))
    (hX : X.Base .axial c) (hM : M.Valid) (hg : Gated M g) (hY : Axial Y.W) :
    ∃ N, PlaysMove m l M g N := by
  have : ∀ i f, ∃ w, LineFit i f →
      Sings (m i) (Ioi 0) (fun d => l.d (diag (f d))) (voice M g i f) w := by
    intro i f
    by_cases hf : LineFit i f
    · exact (exists_sings (hm _) (gated_valid hX hM hg hf)).imp (fun _ h _ => h)
    · exact ⟨⟨fun _ _ _ => 0⟩,fun h => False.elim (hf h)⟩
  choose w hw using this
  have hv : Lines.Valid w E (T.kRF E) x := fun hf => (hw _ _ hf).valid
  obtain ⟨n,hn⟩ := Lines.exists_plays (keys E) hY hv
  let N : Marks Y E .E := ⟨n⟩
  refine ⟨N, ?_⟩
  intro i f hf
  have h := hw _ _ hf
  refine ⟨h.good,h.source,?_⟩
  intro j d d' s hd hd' hs
  obtain ⟨a,ha,rfl⟩ := (keys E).onto hs
  have e : (N.voice x i f).op d d' ((keys E).read a) = (w i f).op d d' ((keys E).read a) :=
    (N.voice_key fits hf a ha).trans (hn hf hd hd' ha)
  rw [e]
  exact h.rel _ hd hd' hs

namespace PlaysMove

variable (moved : PlaysMove m l M g N)
variable (hM : M.Valid) (hg : Gated M g)
include moved

private lemma valid [MarkAPI] : (lines N).Valid E (T.kRF E) x :=
  fun hf => (moved hf).valid

variable [GeoMarkAlg]

include hM in
private lemma commuting [MarkAPI] (hY : Axial Y.W)
    (hc : ∀ i j, i ≠ j → (m i).Concurrent (m j) E S.k.G.toScalars U.k.G.toScalars) :
    N.axes.Commuting := by
  refine Lines.Plays.commuting (K := T.kRF E) (plays N) hY ?_
  intro i j hij G h₁ h₂
  have hv : (lines M).Valid E (S.kRF E) x := fun hf => (moved hf).source.voice
  let u : GDuet _ := ⟨(lines M).duet i j G,fun b _ _ => g b _⟩
  exact concurrent (u := u) (L := fun _ _ => l.d _) (hc i j hij)
    (Lines.Plays.concurrent (plays M) hv hM.commuting hij G h₁ h₂)
    (fun _ he => moved (h₁ he)) (fun _ hd => moved (h₂ hd))

include hM hg in
private lemma shifts (p) : (lines N).Shifts E x (Y.D p) := by
  intro i f f' r hf hf' hr hff
  have hff' : ∀ d, diag (f d) + (X.D p).deg = diag (f' (d+r)) := by
    simpa only [X.D.deg,Y.D.deg] using hff
  refine (moved hf).shift (moved hf') (fun _ hd => add_pos_of_pos_of_nonneg hd hr)
    (fun _ _ => l.wall p _ _) ⟨?_,?_⟩
  · exact Lines.Plays.shifts (plays M) (fun i a => (hM.mark i).commutes a p) hf hf' hr hff'
  · exact fun _ _ _ => ⟨(hg.wall ..).symm⟩

private lemma cover [VoiceBuildAPI] [MarkAPI] (hY : Axial Y.W) (i) : (N i).Cover := by
  refine Lines.Plays.cover (plays N) hY i ?_
  intro f hf d hd q hq s hs t ht hst
  have hc := add_pos hd hq
  have pen := Voice.Valid.pencil (moved.valid hf) hd hc (add_pos hc hq)
    (by rw [add_sub_cancel_left, add_sub_cancel_left]) (by rwa [add_sub_cancel_left])
    (by rwa [add_sub_cancel_left]) hst
  apply top_unique
  intro z _
  obtain ⟨p,rfl⟩ := pen.surjective z
  rw [Hom.desc_apply, Hom.neg_apply]
  have add {Z : (T.R E).Obj} {a b : Z} {A B : Z.Cut} (ha : a ∈ B) (hb : b ∈ A) :
      -a+b ∈ (A ⊔ B : Z.Cut) :=
    Cut.add_mem _ ((show B ≤ A ⊔ B from le_sup_right) (B.neg_mem ha))
      ((show A ≤ A ⊔ B from le_sup_left) hb)
  exact add (Hom.range_mem ..) (Hom.range_mem ..)

include hM hg in
private lemma respects [MarksVoiceAPI] (hX : X.Base .axial c) (hY : Axial Y.W) (i a A C) :
    Y.Respects ((N i a).run A C) := by
  intro B w v τ t
  change (((rfG _ (.slot B w)).map ((N i a).run A C)).map _ ≤ _)
  by_cases h : (N i a).run A C = 0
  · rw [h, AddFun.map_zero, Hom.zero_map]
    exact bot_le
  obtain ⟨f,d,d',hf,hd,hd',ha,rfl,rfl⟩ := Lines.Plays.of_run_ne hY h
  have le : d ≤ d' := by
    rw [← sub_nonneg, ← ha]
    exact MarkAlg.Lbl.qwt_nonneg (fun h0 => h ((N i).zero_val h0 ..))
  rw [← N.voice_key fits hf _ ha]
  exact (moved hf).tail_map (.slot B w) (hM.packet_voice hX fits hf B w v τ t)
    (fun _ _ _ => hg.respects _ _ ..)
    (fun _ _ => l.pkt ..) hd le (by rw [← ha]; exact fits.key_mem _)

end PlaysMove

public theorem exists_turns [SlotAPI] [MarksVoiceAPI] [MarkAPI] [GeoMarkAlg] [VoiceBuildAPI]
    (hm : ∀ i, V.Good E (m i))
    (hc : ∀ i j, i ≠ j → (m i).Concurrent (m j) E S.k.G.toScalars U.k.G.toScalars)
    (hX : X.Base .axial c) (hM : M.Valid) (hg : Gated M g) (hY : Y.Base .axial c) :
    ∃ N, Turns m l M g N := by
  have hy := axial_of_wall hY.wall
  obtain ⟨N,h⟩ := playsMove (l := l) hm hX hM hg hy
  exact ⟨N, {
    valid := {
      commuting := h.commuting hM hy hc
      mark i := {
        linear := Lines.Plays.linear (plays N) hy h.valid i
        commutes a p := Lines.Plays.comm (plays N) hy (h.shifts hM hg p)
          (by rw [Y.D.deg]; exact WallPos.weight_nonneg _) i a
        cover := h.cover hy i
        respects := h.respects hM hg hX hy i
      }
    }
    sings := h
  }⟩

/-- An endomorphism at a vertex commutes with markers. -/
@[expose] public def Respects (M : Marks X E .E) (j)
    (p : ∀ A, (rfG _ j).obj (X.W A) ⟶ₒ (rfG _ j).obj (X.W A)) : Prop :=
  ∀ i a A C, p C ∘ₒ (rfG _ j).map ((M i a).run A C) =
    (rfG _ j).map ((M i a).run A C) ∘ₒ p A

/-- The new markers still commute with any vertex endomorphism that
commuted with old ones and with all gates (in particular slot masks). -/
public theorem Turns.respects [GeoMarkAlg] (t : Turns m l M g N)
    (hY : Y.Base .axial c)
    {j p} {q : ∀ A, (rfG _ j).obj (Y.W A) ⟶ₒ (rfG _ j).obj (Y.W A)}
    (hp : Respects M j p)
    (comm : ∀ b A, p A ∘ₒ (rfG _ j).map (g b A) = (rfG _ j).map (g b A) ∘ₒ p A)
    (rel : ∀ A, ((l.d A).app j).fiber.relHom ((l.d A).app j).fiber (p A) (q A)) :
    Respects N j q := by
  intro i a A C
  by_cases h : (N i a).run A C = 0
  · rw [h, AddFun.map_zero, Hom.comp_zero, Hom.zero_comp]
  obtain ⟨f,d,d',hf,hd,hd',ha,rfl,rfl⟩ := Lines.Plays.of_run_ne (axial_of_wall hY.wall) h
  rw [← N.voice_key fits hf _ ha]
  let v := (voice M g i f).push (rfG _ j)
  have hf' : v.Intertwines v E x (Ioi 0) (fun _ => p _) :=
    ⟨by intro _ _ _ _ _ _; exact hp .., fun b _ _ => ⟨comm b _⟩⟩
  exact (t.sings hf).respects j (fun _ _ => rel _) hf' hd hd' (by rw [← ha]; exact fits.key_mem _)

end OAI.NumberTheory.BSD.C07.Apply
