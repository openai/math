module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Regen.Cradle
public import OAI.NumberTheory.Langlands.BlochKato.TP.SpinRaw
public import OAI.NumberTheory.Langlands.BlochKato.TP.Regen.Dime
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.Binding.Meridian.Chord
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Stage.Primed
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Raw.Slurry
import OAI.NumberTheory.Langlands.BlochKato.TP.Regen.Drop
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Forest
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Pay

/-!
# Quenching at a chip

One feedback record, at the q-labelled chip in a cut slot,
is divisible by q on degree-zero cohomology.
Allocate chips at large finite stages and transfer through migration.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Regen

open Scale Studio Studio.Fabric Local Filter

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K]


private lemma timeChip {n} {q : Nat.Primes} {d : ℝ} (x : ℕ)
    (hd : d = 0 ∨ d = duration n q) :
    ∃ s, 0 ≤ s ∧ s ≤ time n / (100*q.val) ∧
      timer q.val (tack K x) s = tack K x (tag q d) := by
  have hn := time_nonneg n
  have hq : (0 : ℝ) < q.val := by exact_mod_cast q.prop.pos
  rcases hd with rfl|rfl
  · exact ⟨0,le_rfl,by positivity,by simp [tag]⟩
  refine ⟨time n / (1000*q.val), by positivity, ?_, ?_⟩
  · gcongr
    norm_num
  rw [timer_apply,Spot.tick_apply,Spot.pin_top,
    show time n / (1000*q.val) * Real.log q.val = duration n q by unfold duration; ring]
  rfl

variable {I : Batch} {T : Finset ℕ}

private lemma dropping {P : Packets K} {b} {c : Set (HD I K)} {d d'}
    (h : Seat (P.hbed I b) (hRoad I K) T c d) (hd : Draw d d') :
    ∃ c', Cart c c' ∧ ∀ᶠ n in uf.f, ∀ i,
      Seat (P.bed b) (shortRoad K) T (c' n i) (d' n i) := by
  obtain ⟨l,hl,rfl,u,p⟩ := h.spindle
  refine ⟨_,hl.cart, ?_⟩
  filter_upwards [hl.drop, hd.hot h.hot] with n leg hot i
  exact ⟨⟨_,leg i,rfl,by rwa [Route.used_drop],by rwa [Route.pay_drop]⟩,hot i⟩

private lemma remap {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D]
    [IsOrderedAddMonoid D] {F : Fabric R D} {f g : F.A.End} {a}
    (hf : F.Carries F f a) (hg : F.Carries F g a) (h : f = g)
    (c) {d e} (he : d+a ≤ e) :
    hf.map c he = hg.map c he := by
  cases h
  rfl

variable {A : Aura K} {G : ℕ → Globe} {g : A.D.Gnomon G} {p : A.L.Meridian g}
  {C : Carillon A.fixed.stage.spools (tack K) G}
  (pr : A.fixed.stage.Primed) (ch : Chimes C) (agree : p.Chord C) {x : ℕ} {U : ℕ → Coef}

include pr ch agree

private lemma quench_row (ok : (A.raw U).OK)
    {c} {d e : Paint K} (seat : Seat (A.P.bed A.b) (shortRoad K) T c e)
    {n} (aud : Audible (G x) n) (hn : 0 < time n)
    (de : d + (dime K x).stamp n ≤ e)
    {q : Nat.Primes} (hq : q ∈ basket n)
    {r} (hr : r = 0 ∨ r = duration n q)
    (mem : tack K x (tag q r) ∈ c)
    (v : (((A.raw U).base n).slot c d).H 0) :
    ∃ u, ((((stroke p x U).carriesBase ok n).map c de).H 0) v = (q.val : ℤ) • u := by
  obtain ⟨s,ns,le,eq⟩ := timeChip (K := K) x hr
  have guard (N) : (A.fixed.stage.spools.F N).Guard c (timer q.val (tack K x) s) :=
    guard_mem _ (eq.symm ▸ mem) (by
      simpa using (timer q.val (tack K x)).monotone' ns)
  simp only [natCast_zsmul]
  rw [remap ((stroke p x U).carriesBase ok n)
    ((C.act x (U n)).carries (record_cost _ n)) ((agree ..).symm)]
  exact drop_H ch aud hn hq ns le guard pr.vertical
    (fun N => (pr.loom N).reg seat.spindle.forest)
    (fun N => seat.atMost (pr.boost N) 1 (by decide)) de v

variable {c : Set (HD I K)} {d e : HD I K}
  {π : I.Blocks} {q : RowSeq I Nat.Primes} {r : HB I}

lemma quench (ok : (A.raw U).OK)
    (s : Splinters π q r) (hz : Batch.QEntries (fun n i => (q n i).val))
    (de : d + (dime K x).charge I = e)
    (seat : Seat (A.P.hbed I A.b) (hRoad I K) T c e)
    (mem : mark x (HP.tagPrime q r) ∈ c)
    (bij : Function.Bijective (((ok.migrate_goes I).map c e).H 0))
    (v : (((A.raw U).F I).slot c d).H 0) :
    ∃ u, ((((stroke p x U).carriesRaw I ok).map c de.le).H 0) v =
      (((A.raw U).spin I ok).act (I.diag _ hz) c e).H 0 u := by
  obtain ⟨d',e',hd,he,hde⟩ :
      ∃ d' e', Draw d d' ∧ Draw e e' ∧ ∀ n i, d' n i + (dime K x).stamp n ≤ e' n i :=
    ⟨_, _, draw d, de ▸ (draw d).add ((dime K x).draw I), fun _ _ => le_rfl⟩
  obtain ⟨c',cart,row⟩ := dropping seat he
  have chip : Draw (mark x (HP.tagPrime q r)) (fun n i =>
      tack K x (tag (q n i) (reps r n i))) := ((draw r).tagPrime q).mark x
  refine (stroke p x U).divide ok cart hd hz 0 he de.le hde bij ?_ v
  filter_upwards [row, s.layout, cart.mem chip mem, ae_audible (G x), ae_time]
    with n seat lay chip aud hn i
  exact quench_row pr ch agree ok (seat i) aud hn (hde n i) (lay.mem i) (lay.size i) (chip i)

end OAI.NumberTheory.Langlands.BlochKato.TP.Regen
