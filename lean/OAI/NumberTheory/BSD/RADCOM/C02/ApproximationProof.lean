module
public import OAI.NumberTheory.BSD.RADCOM.C02.Approximation
public import OAI.NumberTheory.BSD.RADCOM.C02.ProductiveService
public import OAI.NumberTheory.BSD.RADCOM.C02.Festival
public import OAI.NumberTheory.BSD.RADCOM.C02.Witt.BoxAPI
public import OAI.NumberTheory.BSD.RADCOM.C02.Witt.DigitAPI
public import OAI.NumberTheory.HeckeWeil.AR.CallLaw
import OAI.NumberTheory.BSD.RADCOM.C02.PadRaw
import OAI.NumberTheory.BSD.RADCOM.C02.Width.Adjust

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Tape

open OAI.NumberTheory.HeckeWeil AR Ent G C02 OAI.NumberTheory.RankCircuits
open Witt hiding shift

namespace Width

variable {F : NF} {M : WeightPlan} {C : ℝ}

open Filter

variable {D : ℕ → ℕ} {A : Finset Nat.Primes} {q : Nat.Primes}

abbrev placeNorm (F : NF) (v : FinPlace F) (x : F) := ‖v.2 x‖

abbrev Active (B : Finset Nat.Primes) (v : FinPlace F) := v.1 ∈ B

abbrev Ok (F : NF) (D : ℕ → ℕ) := fun active =>
  Productive F (placeNorm F) active D (ν := weight F)

def Hosts (F : NF) (D : ℕ → ℕ) (B : Finset Nat.Primes) (S : System F M) : Prop :=
  ∃ U, Ok F D (Active B) U ∧ ∃ g : GaussianLift S U, g.Persistent

section

variable [Inputs]

/-- Model blueprints and cuts over a finite set. -/
def Harvest (C : ℝ) (A : Finset Nat.Primes) (S : System F M) [S.FullEA] : Prop :=
  ∃ b : ∀ v : FinPlace F, v.1 ∈ A → Blueprint v.1 (S.L v),
  ∀ (R : Request F M) (N), Wide R N →
  ∃ x : Ticket S R N, Paid C x ∧
    ∀ v hv, Usable R N v.1 → ExactAt x (b v hv).model

lemma harvest (hA : two ∈ A) (hq : q ∉ A) {T : Stage (weight F)} {a : Anchored M.scale T}
    (hr : Raw F M C (insert q A) Subtype.val a)
    {S : System F M} [S.FullEA] (c : Continuation a S) :
    Harvest C A S := by
  obtain ⟨b,h⟩ := hr
  refine ⟨fun v hv => (b ⟨v, Finset.mem_insert_of_mem hv⟩).continueWith c, ?_⟩
  intro R N hn
  obtain ⟨P,_,hp,hu⟩ := width_for R N.width (insert q A)
  obtain ⟨W, hw, z, hz, hs, hcost, meets⟩ := h R P.width
  have quote : Quoted C z := ⟨hz,hs,hcost⟩
  have req (v : FinPlace F) (hv : v.1 ∈ insert q A) :
      Requested z (b ⟨v,hv⟩) :=
    ⟨(hu v.1 hv).mono hw, meets ⟨v,hv⟩⟩
  have away (v : FinPlace F) (hv : v.1 ∈ A) : v.1 ≠ q := fun e => hq (e ▸ hv)
  obtain ⟨v,hv⟩ := place_over F two
  have hvA : v.1 ∈ A := hv.symm ▸ hA
  have req₂ := req v (Finset.mem_insert_of_mem hvA)
  obtain ⟨X,hX,tok⟩ := recognize c quote req₂
  let s := W.width - N.width
  have spos : 0 ≤ s := sub_nonneg.mpr (hp.trans hw)
  have e : N.width + s = W.width := add_sub_cancel ..
  refine ⟨scaleBack q s N X, adjust_paid hX spos e
    (fun w hw => ⟨_, recognize_exact c quote (req w (by simp [hw])) tok⟩)
    (recognize_exact c quote req₂ tok) (away v hvA) (hv.symm ▸ hn.1), ?_⟩
  intro u huA usable
  exact scale_exact hX (recognize_exact c quote (req u (Finset.mem_insert_of_mem huA)) tok)
    (away u huA) spos e.le usable

lemma camp [ProductiveService] (festival : Festival C D F M (insert q A))
    (hA : two ∈ A) (hq : q ∉ A) :
    ∃ (S : System F M) (_ : S.FullEA), Hosts F D (insert q A) S ∧ Harvest C A S := by
  obtain ⟨T,ht,a,raw⟩ := festival
  have hp := Padding.productive (active := Active (insert q A)) (weight_pos F) (placeNorm F) ht
  obtain ⟨S,U,ok,ea,g,hg,⟨c⟩⟩ :=
    ProductiveService.builder M.scale F _ _ D hp (Padding.anchors (weight_pos F) a)
  exact ⟨S,ea,⟨U,ok.1,g,hg⟩, harvest hA hq (Padding.raw raw) c⟩

lemma global_station {A : ℕ → Finset Nat.Primes}
    (hA : ∀ p, ∀ᶠ i in atTop, p ∈ A i)
    (S : ℕ → System F M) [∀ i, (S i).FullEA]
    (h : ∀ i, Harvest C (A i) (S i))
    {T : Stage (weight F)} {a : Anchored M.scale T}
    (r : Replay atTop S a)
    {G : System F M} [G.FullEA] (c : Continuation a G) :
    Nonempty (Station C G) := by
  choose b hb using h
  let d (v) : Roll S v := ⟨_, hA v.1, fun i hi => b i v hi⟩
  let m (v : FinPlace F) := (((d v).modelMaps r).continueWith c).model
  suffices ∀ R N, Wide R N → ∃ X : Ticket G R N,
      Paid C X ∧ ∀ v, Usable R N v.1 → ExactAt X (m v) by
    choose X hx he using this
    exact ⟨m,X,hx,he⟩
  intro R N hn
  choose x hx he using fun i => hb i R N hn
  have hz := replay_quoted r (.of_forall hx)
  have req (v : FinPlace F) (hu : Usable R N v.1) :=
    replay_requested r (d v) (.of_forall hx) hu (.of_forall fun i hi => he i v hi hu)
  obtain ⟨v,hv⟩ := place_over F two
  obtain ⟨X,hX,tok⟩ := recognize c hz (req v (hv.symm ▸ hn.1))
  exact ⟨X,hX,fun v hu => recognize_exact c hz (req v hu) tok⟩

omit [Inputs] in
lemma exhaust : ∃ A : ℕ → Finset Nat.Primes, (∀ i, two ∈ A i) ∧
    ∀ p, ∀ᶠ i in atTop, p ∈ A i := by
  obtain ⟨f,h⟩ := exists_surjective_nat Nat.Primes
  refine ⟨fun i => insert two ((Finset.range i).image f), by simp, ?_⟩
  intro p
  obtain ⟨n,rfl⟩ := h p
  exact (eventually_gt_atTop n).mono fun i hi => Finset.mem_insert_of_mem
    (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi))

lemma assemble [ProductiveService] [FestivalTheorem] : Approximation := by
  constructor
  obtain ⟨C,hC,D,fest⟩ := FestivalTheorem.exists_festival
  refine ⟨C,hC,D,?_⟩
  intro F hF M
  obtain ⟨A,ha,hA⟩ := exhaust
  choose q hq using fun i => Infinite.exists_notMem_finset (A i)
  let B (i) := insert (q i) (A i)
  choose S full host field using fun i =>
    camp (fest F hF M (B i) (Finset.insert_nonempty ..)) (ha i) (hq i)
  obtain ⟨T,ok,a,⟨r⟩⟩ :=
    ProductiveService.cycle M.scale F (placeNorm F) (fun i => Active (B i)) D
      (fun v => (hA v.1).mono fun _ hv => Finset.mem_insert_of_mem hv) S host
  obtain ⟨G,U,ok',ea,g,_,⟨c⟩⟩ := ProductiveService.builder M.scale F _ _ D ok a
  obtain ⟨s⟩ := global_station hA S field r c
  exact ⟨G,U,ea,ok'.2,ok'.1,⟨g⟩,⟨s.transmitter⟩⟩

end
end Width

public theorem approximation
    [IntegralAPI] [RecognitionAPI.{1}] [DisplAPI.{1}]
    [DigitAPI] [BoxAPI] [ProductiveService] [FestivalTheorem] :
    Approximation := by
  let : Width.Inputs := ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩
  exact Width.assemble

end OAI.NumberTheory.BSD.RADCOM.Tape
